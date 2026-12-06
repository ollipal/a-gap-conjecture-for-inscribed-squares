//! Three-room family search for small counterexamples to Conjecture C (Pettersson, Tverberg,
//! Ostergard, DCG 51 (2014)): grid curves with 2 S^2 < i^2.  Integer arithmetic only.
//!
//! Family F(k, R, D, C): union of the k x k block [0,k)^2 and two rooms, each an axis rectangle
//! (x, y, w, h) with its four corners cut by a staircase of depth c (cells with dx + dy < c
//! counted from a corner are removed), x, y in [-R, k+R-w], w, h in [2, D], c in [0, C].
//! Every member is evaluated exactly: hole-free and pinch-free (traced boundary uses every
//! boundary edge), i(J) = k exactly (DP), and no four lattice points of J form a square with
//! 2 s^2 >= k^2.  Qualifiers are grouped by the vector (a, b), a >= b >= 0, of their largest
//! square (the "target": its size and rotation), and the fewest-cell member per target is kept,
//! deduplicated under the 8 rotations/reflections by canonical form.  "Smallest in the family"
//! is exact for the stated ranges; nothing is claimed outside the family.
//!
//!   tvrooms validate
//!   tvrooms run K R D C NMAX THREADS OUTDIR
//!   tvrooms vec FILE.txt          (largest square vector of a curve, for the anatomy)
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

type C = (i32, i32);
const W: i32 = 64;
const OFF: i32 = 24;

#[derive(Clone)]
struct G { c: Vec<bool> }
impl G {
    fn new() -> G { G { c: vec![false; (W * W) as usize] } }
    #[inline] fn get(&self, x: i32, y: i32) -> bool { x >= 0 && y >= 0 && x < W && y < W && self.c[(y * W + x) as usize] }
    #[inline] fn set(&mut self, x: i32, y: i32) { self.c[(y * W + x) as usize] = true }
    fn cells(&self) -> Vec<C> { let mut v = vec![]; for y in 0..W { for x in 0..W { if self.get(x, y) { v.push((x, y)) } } } v }
    fn trace(&self, start: C, cap: usize) -> Option<Vec<C>> {
        let (mut p, mut d) = (start, (1i32, 0i32));
        let mut pts = Vec::with_capacity(cap);
        let mut seen = vec![false; ((W + 1) * (W + 1)) as usize];
        loop {
            // a lattice point visited twice is a pinch: not a simple curve
            let k = (p.1 * (W + 1) + p.0) as usize; if seen[k] { return None } seen[k] = true;
            pts.push(p);
            if pts.len() > cap { return None }
            p = (p.0 + d.0, p.1 + d.1);
            if p == start { break }
            let al = (p.0 + (d.0 - d.1 - 1) / 2, p.1 + (d.1 + d.0 - 1) / 2);
            let ar = (p.0 + (d.0 + d.1 - 1) / 2, p.1 + (d.1 - d.0 - 1) / 2);
            if self.get(ar.0, ar.1) { d = (d.1, -d.0) } else if self.get(al.0, al.1) {} else { d = (-d.1, d.0) }
        }
        Some(pts)
    }
}

/// Exact evaluation.  Returns None unless: simple curve, i == k, no square with 2 s^2 >= k^2,
/// cells <= nmax.  Otherwise (cells, edges, s2, vector (a,b) of a largest square, pts).
struct Q { n: usize, m: usize, s2: i64, v: C, pts: Vec<C> }
fn eval(g: &G, k: i64, nmax: usize, on: &mut Vec<u8>, stamp: u8) -> Option<Q> { eval2(g, k, nmax, on, stamp, false).filter(|q| 2 * q.s2 < k * k) }
/// near = true: do not stop at the first too-large square; return the largest (excess = 2 s2 - k^2 + 1 > 0 means not a violator).
fn eval2(g: &G, k: i64, nmax: usize, on: &mut Vec<u8>, stamp: u8, near: bool) -> Option<Q> {
    let mut n = 0usize; let mut nb = 0usize; let mut start = None;
    let mut dp = [0u8; (W * W) as usize]; let mut i = 0i64;
    for y in 0..W { for x in 0..W { if g.get(x, y) {
        n += 1;
        if start.is_none() { start = Some((x, y)) }
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { if !g.get(x + dx, y + dy) { nb += 1 } }
        let kk = (y * W + x) as usize;
        let a = if x > 0 { dp[kk - 1] } else { 0 }; let b = if y > 0 { dp[kk - W as usize] } else { 0 }; let c = if x > 0 && y > 0 { dp[kk - W as usize - 1] } else { 0 };
        dp[kk] = 1 + a.min(b).min(c); i = i.max(dp[kk] as i64);
    } } }
    if n > nmax || i != k { return None }
    let pts = g.trace(start?, nb)?;
    if pts.len() != nb { return None }
    let w1 = W + 1;
    for p in &pts { on[(p.1 * w1 + p.0) as usize] = stamp }
    let at = |on: &Vec<u8>, x: i32, y: i32| x >= 0 && y >= 0 && x <= W && y <= W && on[(y * w1 + x) as usize] == stamp;
    let m = pts.len(); let lim = k * k; // reject if 2 l >= k^2
    let (mut s2, mut vbest) = (0i64, (0, 0));
    for a in 0..m { for b in a + 1..m {
        let (p, q) = (pts[a], pts[b]);
        let v = (q.0 - p.0, q.1 - p.1);
        let l = (v.0 * v.0 + v.1 * v.1) as i64;
        if l <= s2 && (near || 2 * l < lim) { continue }
        for r in [(-v.1, v.0), (v.1, -v.0)] {
            if at(on, p.0 + r.0, p.1 + r.1) && at(on, q.0 + r.0, q.1 + r.1) {
                if 2 * l >= lim && !near { return None }
                if l > s2 { s2 = l; vbest = v }
            }
        }
    } }
    let (a, b) = (vbest.0.abs(), vbest.1.abs());
    Some(Q { n, m, s2, v: (a.max(b), a.min(b)), pts })
}

fn canon(cells: &[C]) -> Vec<C> {
    let mut best: Option<Vec<C>> = None;
    for t in 0..8 {
        let mut v: Vec<C> = cells.iter().map(|&(x, y)| { let (x, y) = if t & 4 != 0 { (y, x) } else { (x, y) }; ((if t & 1 != 0 { -x } else { x }), (if t & 2 != 0 { -y } else { y })) }).collect();
        let (mx, my) = (v.iter().map(|c| c.0).min().unwrap(), v.iter().map(|c| c.1).min().unwrap());
        for c in v.iter_mut() { c.0 -= mx; c.1 -= my }
        v.sort();
        if best.as_ref().map_or(true, |b| v < *b) { best = Some(v) }
    }
    best.unwrap()
}

#[derive(Clone, Copy)]
struct Room { x: i32, y: i32, w: i32, h: i32, c: i32 }
fn paint(g: &mut G, r: Room) {
    for dy in 0..r.h { for dx in 0..r.w {
        let ex = dx.min(r.w - 1 - dx); let ey = dy.min(r.h - 1 - dy);
        if ex + ey < r.c { continue }
        g.set(r.x + dx + OFF, r.y + dy + OFF);
    } }
}
fn build(k: i32, a: Room, b: Room) -> G {
    let mut g = G::new();
    for y in 0..k { for x in 0..k { g.set(x + OFF, y + OFF) } }
    paint(&mut g, a); paint(&mut g, b); g
}

fn rows_to_pts(path: &str) -> Vec<C> {
    let t = std::fs::read_to_string(path).unwrap();
    let mut out = vec![];
    for l in t.lines() { if l.starts_with('#') { continue } let v: Vec<i32> = l.split_whitespace().filter_map(|s| s.parse().ok()).collect(); if v.len() == 2 { out.push((v[0], v[1])) } }
    out
}
fn grid_from_pts(pts: &[C]) -> G {
    // cells inside the closed lattice curve (vertical-edge crossing parity), placed at OFF
    let m = pts.len(); let mut g = G::new();
    let (x0, x1) = (pts.iter().map(|p| p.0).min().unwrap(), pts.iter().map(|p| p.0).max().unwrap());
    let (y0, y1) = (pts.iter().map(|p| p.1).min().unwrap(), pts.iter().map(|p| p.1).max().unwrap());
    for y in y0..y1 { for x in x0..x1 {
        let cr = (0..m).filter(|&i| { let (p, q) = (pts[i], pts[(i + 1) % m]); p.0 == q.0 && p.0 > x && p.1.min(q.1) == y }).count();
        if cr % 2 == 1 { g.set(x - x0 + 4, y - y0 + 4) }
    } }
    g
}
fn write_pts(path: &str, pts: &[C], head: &str) {
    let mut s = String::new(); for l in head.lines() { s += &format!("# {l}\n") } for p in pts { s += &format!("{} {}\n", p.0, p.1) }
    std::fs::write(path, s).unwrap();
}


/// Nearest-neighbour rescale by num/den (integers), then repair: largest 4-component, holes
/// filled, diagonal pinches closed by adding a cell; repeated until the boundary traces.
fn rescale(g: &G, num: i32, den: i32) -> Option<G> {
    let mut h = G::new();
    for y in 0..W { for x in 0..W {
        // source cell containing the centre of target cell: floor((2x+1) den / (2 num))
        let (sx, sy) = (((2 * x + 1) * den).div_euclid(2 * num), ((2 * y + 1) * den).div_euclid(2 * num));
        if g.get(sx, sy) { h.set(x, y) }
    } }
    for _ in 0..50 {
        // largest component
        let cells = h.cells(); if cells.is_empty() { return None }
        let mut comp = vec![0i32; (W * W) as usize]; let mut id = 0; let mut best = (0usize, 0);
        for &c in &cells { if comp[(c.1 * W + c.0) as usize] != 0 { continue } id += 1; let mut st = vec![c]; comp[(c.1 * W + c.0) as usize] = id; let mut sz = 0;
            while let Some(p) = st.pop() { sz += 1; for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if h.get(q.0, q.1) && comp[(q.1 * W + q.0) as usize] == 0 { comp[(q.1 * W + q.0) as usize] = id; st.push(q) } } }
            if sz > best.0 { best = (sz, id) } }
        let mut n = G::new(); for &c in &cells { if comp[(c.1 * W + c.0) as usize] == best.1 { n.set(c.0, c.1) } }
        // fill holes: flood the outside from (0,0)
        let mut out = vec![false; (W * W) as usize]; let mut st = vec![(0, 0)]; out[0] = true;
        while let Some(p) = st.pop() { for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if q.0 >= 0 && q.1 >= 0 && q.0 < W && q.1 < W && !n.get(q.0, q.1) && !out[(q.1 * W + q.0) as usize] { out[(q.1 * W + q.0) as usize] = true; st.push(q) } } }
        for y in 0..W { for x in 0..W { if !out[(y * W + x) as usize] { n.set(x, y) } } }
        let mut changed = false;
        for y in 0..W - 1 { for x in 0..W - 1 {
            let q = |a: i32, b: i32| n.get(a, b);
            if q(x, y) && q(x + 1, y + 1) && !q(x + 1, y) && !q(x, y + 1) { n.set(x + 1, y); changed = true }
            else if !q(x, y) && !q(x + 1, y + 1) && q(x + 1, y) && q(x, y + 1) { n.set(x, y); changed = true }
        } }
        h = n;
        if !changed { return Some(h) }
    }
    None
}
fn boundary(g: &G) -> Option<Vec<C>> {
    let cells = g.cells(); let start = *cells.first()?;
    let mut nb = 0; for &(x, y) in &cells { for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { if !g.get(x + dx, y + dy) { nb += 1 } } }
    let t = g.trace(start, nb)?; if t.len() == nb { Some(t) } else { None }
}

/// Penalty evaluation for annealing (floats never decide: the result is re-verified exactly).
/// Returns (cells, i, pen, s2, pts) where pen = sum over ordered point pairs spanning a square
/// with 2 l >= i^2 of (2 l - i^2 + 1); pen = 0 <=> violator.  None if not a simple curve.
fn eval_pen(g: &G, bb: (i32, i32, i32, i32), on: &mut Vec<u32>, stamp: u32) -> Option<(usize, i64, i64, i64, Vec<C>)> {
    let (x0, y0, x1, y1) = bb;
    let mut n = 0usize; let mut nb = 0usize; let mut start = None; let mut i = 0i64;
    let mut dp = vec![0u8; (W * W) as usize];
    for y in y0..=y1 { for x in x0..=x1 { if g.get(x, y) {
        n += 1; if start.is_none() { start = Some((x, y)) }
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { if !g.get(x + dx, y + dy) { nb += 1 } }
        let kk = (y * W + x) as usize;
        let a = dp[kk - 1]; let b = dp[kk - W as usize]; let c = dp[kk - W as usize - 1];
        dp[kk] = 1 + a.min(b).min(c); i = i.max(dp[kk] as i64);
    } } }
    let pts = g.trace(start?, nb)?;
    if pts.len() != nb { return None }
    let w1 = W + 1;
    for p in &pts { on[(p.1 * w1 + p.0) as usize] = stamp }
    let at = |on: &Vec<u32>, x: i32, y: i32| x >= 0 && y >= 0 && x <= W && y <= W && on[(y * w1 + x) as usize] == stamp;
    let m = pts.len(); let lim = i * i; let (mut pen, mut s2) = (0i64, 0i64);
    for a in 0..m { for b in a + 1..m {
        let (p, q) = (pts[a], pts[b]); let v = (q.0 - p.0, q.1 - p.1);
        let l = (v.0 * v.0 + v.1 * v.1) as i64;
        if 2 * l < lim && l <= s2 { continue }
        for r in [(-v.1, v.0), (v.1, -v.0)] {
            if at(on, p.0 + r.0, p.1 + r.1) && at(on, q.0 + r.0, q.1 + r.1) { s2 = s2.max(l); if 2 * l >= lim { pen += 2 * l - lim + 1 } }
        }
    } }
    Some((n, i, pen, s2, pts))
}
fn bbox(g: &G) -> (i32, i32, i32, i32) {
    let (mut x0, mut y0, mut x1, mut y1) = (W, W, -1, -1);
    for y in 0..W { for x in 0..W { if g.get(x, y) { x0 = x0.min(x); x1 = x1.max(x); y0 = y0.min(y); y1 = y1.max(y) } } }
    (x0, y0, x1, y1)
}
fn anneal(path: &str, iters: u64, seed: u64, lam: f64, t0: f64, imin: i64, out: &str) {
    let mut g = grid_from_pts(&rows_to_pts(path));
    // centre the shape
    let (x0, y0, x1, y1) = bbox(&g); let (sx, sy) = ((W - (x1 - x0 + 1)) / 2 - x0, (W - (y1 - y0 + 1)) / 2 - y0);
    let mut h = G::new(); for (x, y) in g.cells() { h.set(x + sx, y + sy) } g = h;
    let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut stamp = 1u32;
    let mut bb = bbox(&g);
    let Some(mut e) = eval_pen(&g, bb, &mut on, stamp) else { println!("ANNEAL start not a simple curve"); return };
    let score = |e: &(usize, i64, i64, i64, Vec<C>)| e.0 as f64 + lam * e.2 as f64 + if e.1 < imin { 1e9 } else { 0.0 };
    let mut cur = score(&e);
    let mut best: Option<(usize, Vec<C>, i64, i64)> = None;
    if e.2 == 0 && e.1 >= imin { best = Some((e.0, e.4.clone(), e.1, e.3)) }
    let mut rng = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
    let mut rnd = move || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    for it in 0..iters {
        let t = t0 * (0.02f64 / t0).powf(it as f64 / iters as f64);
        let saved = g.clone(); let sbb = bb;
        let r = rnd();
        if r % 40 >= 2 {
            let p = e.4[(rnd() % e.4.len() as u64) as usize];
            let (x, y) = (p.0 - (rnd() % 2) as i32, p.1 - (rnd() % 2) as i32);
            if x < 2 || y < 2 || x >= W - 2 || y >= W - 2 { continue }
            let k = (y * W + x) as usize; g.c[k] = !g.c[k];
            bb = (bb.0.min(x), bb.1.min(y), bb.2.max(x), bb.3.max(y));
        } else {
            // delete a row/column through a boundary point (r%40 == 0) or duplicate it (== 1)
            let p = e.4[(rnd() % e.4.len() as u64) as usize]; let vert = rnd() % 2 == 0; let c0 = if vert { p.0 } else { p.1 };
            let old = g.clone(); let del = r % 40 == 0;
            for y in 1..W - 1 { for x in 1..W - 1 {
                let (a, b) = if vert { (x, y) } else { (y, x) };
                let src = if del { if a >= c0 { a + 1 } else { a } } else { if a > c0 { a - 1 } else { a } };
                let (qx, qy) = if vert { (src, b) } else { (b, src) };
                g.c[(y * W + x) as usize] = old.get(qx, qy) && qx > 0 && qy > 0 && qx < W - 1 && qy < W - 1;
            } }
            bb = bbox(&g);
            if bb.0 < 2 || bb.1 < 2 || bb.2 >= W - 2 || bb.3 >= W - 2 { g = saved; bb = sbb; continue }
        }
        stamp += 1;
        let ok = eval_pen(&g, bb, &mut on, stamp);
        let acc = match &ok { Some(e2) => { let d = score(e2) - cur; d <= 0.0 || ((rnd() >> 11) as f64 / (1u64 << 53) as f64) < (-d / t).exp() } None => false };
        if acc {
            e = ok.unwrap(); cur = score(&e);
            if e.2 == 0 && e.1 >= imin && best.as_ref().map_or(true, |b| e.0 < b.0) { best = Some((e.0, e.4.clone(), e.1, e.3)) }
            if it % 64 == 0 { bb = bbox(&g) }
        } else { g = saved; bb = sbb }
    }
    match best {
        Some((n, pts, i, s2)) => { println!("ANNEAL {path} seed {seed} lam {lam} T0 {t0}: best violator cells {n} edges {} i {i} S^2 {s2} (floating point search, exact recheck pending)", pts.len());
            write_pts(out, &pts, &format!("tvrooms anneal {path} {iters} {seed} {lam} {t0}\ncells {n} perim {} i {i} S^2 {s2}", pts.len())) }
        None => { println!("ANNEAL {path} seed {seed} lam {lam} T0 {t0}: no violator (end state cells {} i {} pen {})", e.0, e.1, e.2);
            write_pts(&format!("{out}.end"), &e.4, &format!("tvrooms anneal end state (not a violator)\ncells {} i {} pen {}", e.0, e.1, e.2)) }
    }
}

fn delete_lines(g: &G, cols: &[i32], rows: &[i32]) -> G {
    let mut h = G::new();
    for y in 0..W { for x in 0..W { if g.get(x, y) && !cols.contains(&x) && !rows.contains(&y) {
        let nx = x - cols.iter().filter(|&&c| c < x).count() as i32; let ny = y - rows.iter().filter(|&&r| r < y).count() as i32;
        h.set(nx, ny)
    } } }
    h
}
/// shrink FILE DR DC TOP OUTDIR: delete every combination of DR rows and DC columns (within the
/// bounding box); keep simple curves; rank by (penalty, cells); write the TOP best.
fn shrink(path: &str, dr: usize, dc: usize, top: usize, out: &str) {
    std::fs::create_dir_all(out).unwrap();
    let g = grid_from_pts(&rows_to_pts(path)); let (x0, y0, x1, y1) = bbox(&g);
    fn combos(lo: i32, hi: i32, k: usize) -> Vec<Vec<i32>> { if k == 0 { return vec![vec![]] } let mut v = vec![]; for a in lo..=hi { for mut r in combos(a + 1, hi, k - 1) { r.insert(0, a); v.push(r) } } v }
    let mut res = vec![]; let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 0u32;
    for rs in combos(y0, y1, dr) { for cs in combos(x0, x1, dc) {
        let h = delete_lines(&g, &cs, &rs); st += 1;
        let ti: i64 = std::env::var("TV_I").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        if let Some(e) = eval_pen(&h, bbox(&h), &mut on, st) { if ti == 0 || e.1 == ti { res.push((e.2, e.0, e.1, e.3, e.4, format!("rows {rs:?} cols {cs:?}"))); if res.len() > 20000 { res.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1))); res.truncate(500) } } }
    } }
    res.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    println!("shrink {path} rows {dr} cols {dc}: {} simple results", res.len());
    for (j, r) in res.iter().take(top).enumerate() {
        println!("  pen {:>5} cells {} i {} S^2 {}  {}", r.0, r.1, r.2, r.3, r.5);
        write_pts(&format!("{out}/shr_{dr}{dc}_{j:02}.txt"), &r.4, &format!("tvrooms shrink {path}: {}\npen {} cells {} i {} S^2 {}", r.5, r.0, r.1, r.2, r.3));
    }
}

/// repair FILE IMIN DEPTH BEAM OUTDIR: beam search over single-cell toggles at boundary cells
/// (both sides of every boundary edge), minimising (pen, cells) with i >= IMIN; every state is
/// evaluated exactly (eval_pen, integers); states deduplicated by canonical form.
fn repair(path: &str, imin: i64, depth: usize, beam: usize, out: &str, forbid: Option<C>) {
    std::fs::create_dir_all(out).unwrap();
    let raw = rows_to_pts(path);
    let (rx0, ry0) = (raw.iter().map(|p| p.0).min().unwrap(), raw.iter().map(|p| p.1).min().unwrap());
    let mut g0 = grid_from_pts(&raw);
    let (x0, y0, x1, y1) = bbox(&g0); let (sx, sy) = ((W - (x1 - x0 + 1)) / 2 - x0, (W - (y1 - y0 + 1)) / 2 - y0);
    let mut h = G::new(); for (x, y) in g0.cells() { h.set(x + sx, y + sy) } g0 = h;
    // forbidden lattice point, given in file coordinates: never on the boundary
    let fb = forbid.map(|(x, y)| (x - rx0 + 4 + sx, y - ry0 + 4 + sy));
    let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 1u32;
    let e0 = eval_pen(&g0, bbox(&g0), &mut on, st).expect("start not simple");
    println!("repair {path}: start cells {} i {} pen {} S^2 {}", e0.0, e0.1, e0.2, e0.3);
    let mut seen: std::collections::HashSet<Vec<C>> = Default::default();
    let mut layer: Vec<(i64, usize, G, Vec<C>)> = vec![(e0.2, e0.0, g0, e0.4)];
    let mut found = 0;
    for d in 1..=depth {
        let mut next: Vec<(i64, usize, G, Vec<C>)> = vec![];
        for (_, _, g, pts) in &layer {
            let mut cand: std::collections::HashSet<C> = Default::default();
            for w in 0..pts.len() { let (p, q) = (pts[w], pts[(w + 1) % pts.len()]);
                let (cx, cy) = (p.0.min(q.0), p.1.min(q.1));
                if p.1 == q.1 { cand.insert((cx, cy)); cand.insert((cx, cy - 1)); } else { cand.insert((cx, cy)); cand.insert((cx - 1, cy)); } }
            for (x, y) in cand {
                if x < 2 || y < 2 || x >= W - 2 || y >= W - 2 { continue }
                let mut h = g.clone(); let k = (y * W + x) as usize; h.c[k] = !h.c[k];
                st = st.wrapping_add(1);
                let Some(e) = eval_pen(&h, bbox(&h), &mut on, st) else { continue };
                if e.1 < imin { continue }
                if let Some(f) = fb { if e.4.contains(&f) { continue } }
                let cf = canon(&h.cells()); if !seen.insert(cf) { continue }
                if e.2 == 0 && (e0.2 > 0 || e.0 < e0.0) {
                    found += 1;
                    println!("  depth {d}: VIOLATOR cells {} edges {} i {} S^2 {} (exact recheck pending)", e.0, e.4.len(), e.1, e.3);
                    write_pts(&format!("{out}/viol_{found:03}_n{}.txt", e.0), &e.4, &format!("tvrooms repair {path} depth {d}\ncells {} perim {} i {} S^2 {}", e.0, e.4.len(), e.1, e.3));
                }
                next.push((e.2, e.0, h, e.4));
            }
        }
        next.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1))); next.truncate(beam);
        if let Some(b) = next.first() { println!("  depth {d}: {} states kept, best pen {} cells {}", next.len(), b.0, b.1) }
        if next.is_empty() { break }
        layer = next;
    }
    if let Some(b) = layer.first() { write_pts(&format!("{out}/best_end.txt"), &b.3, &format!("tvrooms repair best end state\npen {} cells {}", b.0, b.1)) }
    println!("repair done: {found} violators written");
}

/// plant K A B SEED ITERS LAM T0 WEQ OUTPREFIX: random seed = k x k block + 2-3 random rooms
/// (corner cuts), and four target lattice points forming a square with side vector (A, B)
/// near the block (the planted spine).  Anneal: cells + LAM * (sum over too-large squares of
/// (excess + WEQ) + 20 * spine corners not on the curve), floor i >= K.  Floats only steer;
/// the best violator (if any) is written and must be re-checked by `tverberg check`.
fn plant(k: i32, va: i32, vb: i32, seed: u64, iters: u64, lam: f64, t0: f64, weq: i64, out: &str) {
    let mut rs = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
    let mut rnd = move || { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; rs };
    let base = W / 2 - k / 2;
    let mut g = G::new();
    for y in 0..k { for x in 0..k { g.set(base + x, base + y) } }
    let nrooms = 2 + (rnd() % 2) as i32;
    for _ in 0..nrooms {
        let (w, h) = (3 + (rnd() % (k as u64)) as i32, 3 + (rnd() % (k as u64)) as i32);
        let x = base - w + 1 + (rnd() % ((k + w - 1) as u64)) as i32; let y = base - h + 1 + (rnd() % ((k + h - 1) as u64)) as i32;
        let c = (rnd() % 3) as i32;
        paint(&mut g, Room { x: x - OFF, y: y - OFF, w, h, c: c.min(w.min(h) / 2) });
    }
    // planted spine: corner P near the block, vector v = (va, vb) rotated randomly
    let rot = rnd() % 4; let (mut a, mut b) = (va, vb); for _ in 0..rot { let t = a; a = -b; b = t }
    if rnd() % 2 == 0 { b = -b }
    let p = (base - 4 + (rnd() % ((k + 8) as u64)) as i32, base - 4 + (rnd() % ((k + 8) as u64)) as i32);
    let spine = [p, (p.0 + a, p.1 + b), (p.0 + a - b, p.1 + b + a), (p.0 - b, p.1 + a)];
    if spine.iter().any(|q| q.0 < 3 || q.1 < 3 || q.0 > W - 3 || q.1 > W - 3) { println!("PLANT seed {seed}: spine off grid"); return }
    // fix up seed into a simple curve
    let Some(g2) = rescale(&g, 1, 1) else { println!("PLANT seed {seed}: seed repair failed"); return }; g = g2;
    let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 1u32;
    let pen_of = |e: &(usize, i64, i64, i64, Vec<C>), on: &Vec<u32>, st: u32| -> i64 {
        let _ = (on, st);
        let miss = spine.iter().filter(|q| !e.4.contains(q)).count() as i64;
        e.2 + 20 * miss
    };
    // eval with counted penalty: recompute squares count via eval_pen's pen (excess sum) plus WEQ per bad square
    let full = |g: &G, on: &mut Vec<u32>, st: u32| -> Option<((usize, i64, i64, i64, Vec<C>), i64)> {
        let e = eval_pen(g, bbox(g), on, st)?;
        // count too-large squares (ordered pairs counted as in eval_pen)
        let w1 = W + 1; let lim = e.1 * e.1; let m = e.4.len(); let mut cnt = 0i64;
        if e.2 > 0 { for x in 0..m { for y in x + 1..m { let (p, q) = (e.4[x], e.4[y]); let v = (q.0 - p.0, q.1 - p.1); let l = (v.0 * v.0 + v.1 * v.1) as i64; if 2 * l < lim { continue }
            for r in [(-v.1, v.0), (v.1, -v.0)] { let (u1, u2) = ((p.0 + r.0, p.1 + r.1), (q.0 + r.0, q.1 + r.1));
                if u1.0 >= 0 && u1.1 >= 0 && u2.0 >= 0 && u2.1 >= 0 && u1.0 <= W && u1.1 <= W && u2.0 <= W && u2.1 <= W && on[(u1.1 * w1 + u1.0) as usize] == st && on[(u2.1 * w1 + u2.0) as usize] == st { cnt += 1 } } } } }
        Some((e, cnt))
    };
    let Some((mut e, mut cnt)) = full(&g, &mut on, st) else { println!("PLANT seed {seed}: seed not simple"); return };
    let score = |e: &(usize, i64, i64, i64, Vec<C>), cnt: i64| e.0 as f64 + lam * (pen_of(e, &vec![], 0) + weq * cnt) as f64 + if e.1 < k as i64 { 1e9 } else { 0.0 };
    let mut cur = score(&e, cnt);
    let mut best: Option<(usize, Vec<C>, i64, i64)> = None;
    let mut bestnear: (f64, Vec<C>, usize, i64, i64) = (f64::INFINITY, vec![], 0, 0, 0);
    let mut bb = bbox(&g);
    for it in 0..iters {
        let t = t0 * (0.02f64 / t0).powf(it as f64 / iters as f64);
        let saved = g.clone(); let sbb = bb;
        let q = e.4[(rnd() % e.4.len() as u64) as usize];
        let (x, y) = (q.0 - (rnd() % 2) as i32, q.1 - (rnd() % 2) as i32);
        if x < 2 || y < 2 || x >= W - 2 || y >= W - 2 { continue }
        let kk = (y * W + x) as usize; g.c[kk] = !g.c[kk];
        bb = (bb.0.min(x), bb.1.min(y), bb.2.max(x), bb.3.max(y));
        st += 1;
        let acc = match full(&g, &mut on, st) { Some((e2, c2)) => { let d = score(&e2, c2) - cur; if d <= 0.0 || ((rnd() >> 11) as f64 / (1u64 << 53) as f64) < (-d / t).exp() { Some((e2, c2)) } else { None } } None => None };
        match acc {
            Some((e2, c2)) => { e = e2; cnt = c2; cur = score(&e, cnt); if it % 64 == 0 { bb = bbox(&g) }
                if e.2 == 0 && e.1 >= k as i64 && best.as_ref().map_or(true, |b| e.0 < b.0) { best = Some((e.0, e.4.clone(), e.1, e.3)) }
                if e.2 > 0 && e.1 >= k as i64 { let nv = e.2 as f64 * 1000.0 + e.0 as f64; if nv < bestnear.0 { bestnear = (nv, e.4.clone(), e.0, e.1, e.2) } } }
            None => { g = saved; bb = sbb }
        }
    }
    match best {
        Some((n, pts, i, s2)) => { println!("PLANT k {k} v ({va},{vb}) seed {seed}: VIOLATOR cells {n} edges {} i {i} S^2 {s2} (exact recheck pending)", pts.len());
            write_pts(&format!("{out}_viol.txt"), &pts, &format!("tvrooms plant {k} {va} {vb} {seed}\ncells {n} perim {} i {i} S^2 {s2}", pts.len())) }
        None => { println!("PLANT k {k} v ({va},{vb}) seed {seed}: no violator; best near miss pen {} cells {} i {}", bestnear.4, bestnear.2, bestnear.3);
            if !bestnear.1.is_empty() { write_pts(&format!("{out}_near.txt"), &bestnear.1, &format!("tvrooms plant near miss\ncells {} i {} pen {}", bestnear.2, bestnear.3, bestnear.4)) } }
    }
}

/// window FILE IMIN THREADS OUT x0 y0 x1 y1 [x0 y0 x1 y1 ...]: exhaustive over all 2^n fillings of
/// the cells (x, y) with x0 <= x <= x1, y0 <= y <= y1 (file coordinates, cell = lower-left
/// corner), rest of the shape fixed.  Every filling evaluated exactly (eval_pen); reports all
/// violators with i >= IMIN, and the 20 best non-violators by (penalty, cells).
fn window(path: &str, imin: i64, threads: usize, out: &str, rects: &[(i32, i32, i32, i32)]) {
    std::fs::create_dir_all(out).unwrap();
    let raw = rows_to_pts(path);
    let (rx0, ry0) = (raw.iter().map(|p| p.0).min().unwrap(), raw.iter().map(|p| p.1).min().unwrap());
    let g0 = grid_from_pts(&raw);
    let mut cells: Vec<C> = vec![];
    for &(x0, y0, x1, y1) in rects { for y in y0..=y1 { for x in x0..=x1 { let c = (x - rx0 + 4, y - ry0 + 4); if !cells.contains(&c) { cells.push(c) } } } }
    let n = cells.len(); assert!(n <= 30, "window too large: {n} cells");
    let base_n = g0.cells().len();
    println!("window {path}: {n} cells, {} fillings, base cells {base_n}", 1u64 << n);
    let cells = Arc::new(cells); let g0 = Arc::new(g0);
    let next = Arc::new(AtomicU64::new(0)); let total = 1u64 << n; let chunk = 1u64 << 12;
    let res: Arc<Mutex<(Vec<(usize, i64, Vec<C>)>, Vec<(i64, usize, Vec<C>)>, u64)>> = Arc::new(Mutex::new((vec![], vec![], 0)));
    let mut hs = vec![];
    for _ in 0..threads {
        let (cells, g0, next, res) = (cells.clone(), g0.clone(), next.clone(), res.clone());
        hs.push(std::thread::spawn(move || {
            let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 0u32;
            let mut g = (*g0).clone(); let mut simple = 0u64;
            let mut viol: Vec<(usize, i64, Vec<C>)> = vec![]; let mut near: Vec<(i64, usize, Vec<C>)> = vec![];
            loop {
                let a = next.fetch_add(chunk, Ordering::Relaxed); if a >= total { break }
                for mask in a..(a + chunk).min(total) {
                    for (j, c) in cells.iter().enumerate() { g.c[(c.1 * W + c.0) as usize] = mask >> j & 1 == 1 }
                    st = st.wrapping_add(1); if st == 0 { on.iter_mut().for_each(|v| *v = 0); st = 1 }
                    let Some(e) = eval_pen(&g, bbox(&g), &mut on, st) else { continue };
                    simple += 1;
                    if e.1 < imin { continue }
                    if e.2 == 0 { viol.push((e.0, e.1, e.4)) }
                    else if near.len() < 20 || (e.2, e.0) < (near[near.len() - 1].0, near[near.len() - 1].1) { near.push((e.2, e.0, e.4)); near.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1))); near.truncate(20) }
                }
            }
            let mut r = res.lock().unwrap(); r.0.extend(viol); r.1.extend(near); r.2 += simple;
        }));
    }
    for h in hs { h.join().unwrap() }
    let mut r = res.lock().unwrap();
    r.0.sort_by_key(|v| v.0); r.1.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1))); r.1.truncate(20);
    println!("  simple curves {}; violators with i >= {imin}: {}", r.2, r.0.len());
    for (j, v) in r.0.iter().take(5).enumerate() { println!("  VIOLATOR cells {} i {} (exact recheck pending)", v.0, v.1); write_pts(&format!("{out}/viol_{j}_n{}.txt", v.0), &v.2, &format!("tvrooms window {path}\ncells {} perim {} i {}", v.0, v.2.len(), v.1)) }
    for (j, v) in r.1.iter().take(5).enumerate() { println!("  near: pen {} cells {}", v.0, v.1); write_pts(&format!("{out}/near_{j}_p{}_n{}.txt", v.0, v.1), &v.2, &format!("tvrooms window near miss\npen {} cells {}", v.0, v.1)) }
}

/// Partial line deletion: delete row r only for x on one side of a split column s
/// (side 0: x < s, side 1: x >= s), shifting those cells above row r down by one; vert = true
/// does the same with x and y exchanged.  Shears the design locally.
fn pdel(g: &G, vert: bool, r: i32, s: i32, side: i32) -> G {
    let mut h = G::new();
    for y in 0..W { for x in 0..W { if !g.get(x, y) { continue }
        let (u, v) = if vert { (y, x) } else { (x, y) }; // v = coordinate along which we delete, u = split coordinate
        let affected = if side == 0 { u < s } else { u >= s };
        if affected && v == r { continue }
        let nv = if affected && v > r { v - 1 } else { v };
        let (nx, ny) = if vert { (nv, u) } else { (u, nv) };
        h.set(nx, ny)
    } }
    h
}
/// pshrink FILE IMIN TOP OUT: all single and pairs of partial deletions; rank (penalty, cells).
fn pshrink(path: &str, imin: i64, top: usize, out: &str) {
    std::fs::create_dir_all(out).unwrap();
    let g = grid_from_pts(&rows_to_pts(path)); let (x0, y0, x1, y1) = bbox(&g);
    let mut ops = vec![];
    for vert in [false, true] { let (a0, a1, b0, b1) = if vert { (x0, x1, y0, y1) } else { (y0, y1, x0, x1) };
        for r in a0..=a1 { for s in b0 + 1..=b1 { for side in 0..2 { ops.push((vert, r, s, side)) } } } }
    println!("pshrink {path}: {} single partial deletions", ops.len());
    let ops = Arc::new(ops); let g = Arc::new(g);
    let next = Arc::new(AtomicUsize::new(0));
    let res: Arc<Mutex<Vec<(i64, usize, i64, Vec<C>, String)>>> = Arc::new(Mutex::new(vec![]));
    let mut hs = vec![];
    for _ in 0..14 { let (ops, g, next, res) = (ops.clone(), g.clone(), next.clone(), res.clone());
        hs.push(std::thread::spawn(move || { let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 0u32; let mut loc = vec![];
            loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= ops.len() { break }
                let o1 = ops[i]; let h1 = pdel(&g, o1.0, o1.1, o1.2, o1.3);
                for j in i..ops.len() {
                    let h = if j == i { h1.clone() } else { let o2 = ops[j]; pdel(&h1, o2.0, o2.1, o2.2, o2.3) };
                    st = st.wrapping_add(1); if st == 0 { on.iter_mut().for_each(|v| *v = 0); st = 1 }
                    let Some(e) = eval_pen(&h, bbox(&h), &mut on, st) else { continue };
                    if e.1 < imin { continue }
                    loc.push((e.2, e.0, e.1, e.4, format!("{:?} {:?}", ops[i], if j == i { None } else { Some(ops[j]) })));
                    if loc.len() > 4000 { loc.sort_by(|a: &(i64, usize, i64, Vec<C>, String), b| (a.0, a.1).cmp(&(b.0, b.1))); loc.truncate(200) }
                }
            }
            res.lock().unwrap().extend(loc); }));
    }
    for h in hs { h.join().unwrap() }
    let mut r = res.lock().unwrap(); r.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    let mut seen = std::collections::HashSet::new(); let mut k = 0;
    for v in r.iter() { if k >= top { break } let mut cs = v.3.clone(); cs.sort(); if !seen.insert(cs) { continue }
        println!("  pen {} cells {} i {}  {}", v.0, v.1, v.2, v.4); write_pts(&format!("{out}/ps_{k:02}_p{}_n{}.txt", v.0, v.1), &v.3, &format!("tvrooms pshrink {path}: {}\npen {} cells {} i {}", v.4, v.0, v.1, v.2)); k += 1 }
}

/// shift FILE IMIN TOP OUT: for every axis rectangle R inside the bounding box and every unit
/// direction d, move the shape's cells inside R by d (vacated cells become empty; union with the
/// rest).  Rank simple results with i >= IMIN by (penalty, cells).  Also pairs of shifts? no:
/// single shifts, every result exact.
fn shift(path: &str, imin: i64, top: usize, out: &str) {
    std::fs::create_dir_all(out).unwrap();
    let g = grid_from_pts(&rows_to_pts(path)); let (x0, y0, x1, y1) = bbox(&g);
    let mut rects = vec![];
    for ax in x0 - 1..=x1 + 1 { for bx in ax..=x1 + 1 { for ay in y0 - 1..=y1 + 1 { for by in ay..=y1 + 1 { for d in [(1, 0), (-1, 0), (0, 1), (0, -1)] { rects.push((ax, ay, bx, by, d)) } } } } }
    println!("shift {path}: {} moves", rects.len());
    let rects = Arc::new(rects); let g = Arc::new(g); let next = Arc::new(AtomicUsize::new(0));
    let res: Arc<Mutex<Vec<(i64, usize, i64, Vec<C>, String)>>> = Arc::new(Mutex::new(vec![]));
    let mut hs = vec![];
    for _ in 0..14 { let (rects, g, next, res) = (rects.clone(), g.clone(), next.clone(), res.clone());
        hs.push(std::thread::spawn(move || { let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 0u32; let mut loc = vec![];
            loop { let i = next.fetch_add(256, Ordering::Relaxed); if i >= rects.len() { break }
                for &(ax, ay, bx, by, d) in &rects[i..(i + 256).min(rects.len())] {
                    let mut h = G::new();
                    for y in 0..W { for x in 0..W { if g.get(x, y) { let inside = x >= ax && x <= bx && y >= ay && y <= by; if inside { h.set(x + d.0, y + d.1) } else { h.set(x, y) } } } }
                    st = st.wrapping_add(1); if st == 0 { on.iter_mut().for_each(|v| *v = 0); st = 1 }
                    let Some(e) = eval_pen(&h, bbox(&h), &mut on, st) else { continue };
                    if e.1 < imin { continue }
                    loc.push((e.2, e.0, e.1, e.4, format!("rect x {ax}..{bx} y {ay}..{by} by {d:?}")));
                    if loc.len() > 4000 { loc.sort_by(|a: &(i64, usize, i64, Vec<C>, String), b| (a.0, a.1).cmp(&(b.0, b.1))); loc.truncate(300) }
                } }
            res.lock().unwrap().extend(loc); }));
    }
    for h in hs { h.join().unwrap() }
    let mut r = res.lock().unwrap(); r.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    let mut seen = std::collections::HashSet::new(); let mut k = 0;
    for v in r.iter() { if k >= top { break } let mut cs = v.3.clone(); cs.sort(); if !seen.insert(cs) { continue }
        println!("  pen {} cells {} i {}  {}", v.0, v.1, v.2, v.4); write_pts(&format!("{out}/sh_{k:02}_p{}_n{}.txt", v.0, v.1), &v.3, &format!("tvrooms shift {path}: {}\npen {} cells {} i {}", v.4, v.0, v.1, v.2)); k += 1 }
}

/// attach FILE K TOP OUT: find every k x k block of the shape; for each block, each side midpoint
/// M, and each rectangle (w, h <= 10) placed outside that side so that it covers M (M becomes
/// interior), add the rectangle.  Rank simple results with i == K by (penalty, cells); results
/// must have M off the curve.  Writes the TOP best.
fn attach(path: &str, k: i32, top: usize, out: &str) {
    std::fs::create_dir_all(out).unwrap();
    let g = grid_from_pts(&rows_to_pts(path)); let (x0, y0, x1, y1) = bbox(&g);
    let mut blocks = vec![];
    for by in y0..=y1 - k + 1 { for bx in x0..=x1 - k + 1 { if (0..k).all(|dy| (0..k).all(|dx| g.get(bx + dx, by + dy))) { blocks.push((bx, by)) } } }
    println!("attach {path}: {} blocks of side {k}", blocks.len());
    let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 0u32;
    let mut res: Vec<(i64, usize, Vec<C>, String)> = vec![];
    let h = k / 2;
    for &(bx, by) in &blocks {
        // side midpoints (lattice points) and outward normals
        for (m, n) in [((bx + h, by), (0, -1)), ((bx + h, by + k), (0, 1)), ((bx, by + h), (-1, 0)), ((bx + k, by + h), (1, 0))] {
            for w in 2..=10 { for d in 1..=10 { for off in 1..w {
                // rectangle along the side with width w (tangential), depth d (outward), M at tangential offset off from its start
                let (rx0, ry0, rw, rh) = match n {
                    (0, -1) => (m.0 - off, m.1 - d, w, d + 1), (0, 1) => (m.0 - off, m.1 - 1, w, d + 1),
                    (-1, 0) => (m.0 - d, m.1 - off, d + 1, w), _ => (m.0 - 1, m.1 - off, d + 1, w) };
                let mut g2 = g.clone();
                for yy in ry0..ry0 + rh { for xx in rx0..rx0 + rw { if xx > 1 && yy > 1 && xx < W - 2 && yy < W - 2 { g2.set(xx, yy) } } }
                st += 1;
                let Some(e) = eval_pen(&g2, bbox(&g2), &mut on, st) else { continue };
                if e.1 != k as i64 || e.4.contains(&m) { continue }
                res.push((e.2, e.0, e.4, format!("block ({bx},{by}) midpoint {m:?} rect w {w} d {d} off {off}")));
            } } }
        }
    }
    res.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    let mut seen = std::collections::HashSet::new(); let mut j = 0;
    for r in &res { if j >= top { break } let mut c = r.2.clone(); c.sort(); if !seen.insert(c) { continue }
        println!("  pen {} cells {}  {}", r.0, r.1, r.3); write_pts(&format!("{out}/at_{j:02}_p{}_n{}.txt", r.0, r.1), &r.2, &format!("tvrooms attach {path}: {}\npen {} cells {}", r.3, r.0, r.1)); j += 1 }
    println!("  {} candidates", res.len());
}

/// local FILE T THREADS: exhaustive over every set of at most T cell toggles (T <= 3) with net
/// cell change <= 0, among cells within L1 distance T-1 of a boundary-adjacent cell (a toggle
/// further away cannot give a simple curve: it would leave a hole or a separate piece).
/// Reports violators with fewer cells than the start, and distinct ones with as many.
fn local(path: &str, tmax: usize, threads: usize) {
    let g0 = grid_from_pts(&rows_to_pts(path));
    let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize];
    let e0 = eval_pen(&g0, bbox(&g0), &mut on, 1).expect("start not simple");
    let k = e0.1; let n0 = e0.0;
    // band: cells on either side of a boundary edge
    let mut band = std::collections::HashSet::new();
    let pts = &e0.4; for w in 0..pts.len() { let (p, q) = (pts[w], pts[(w + 1) % pts.len()]); let (cx, cy) = (p.0.min(q.0), p.1.min(q.1));
        if p.1 == q.1 { band.insert((cx, cy)); band.insert((cx, cy - 1)); } else { band.insert((cx, cy)); band.insert((cx - 1, cy)); } }
    let r = tmax as i32 - 1;
    let mut cand: Vec<C> = vec![];
    let (x0, y0, x1, y1) = bbox(&g0);
    for y in y0 - 3..=y1 + 3 { for x in x0 - 3..=x1 + 3 { if band.iter().any(|b| (b.0 - x).abs() + (b.1 - y).abs() <= r) { cand.push((x, y)) } } }
    let nc = cand.len();
    println!("local {path}: start cells {n0} i {k} pen {}; {} candidate cells (L1 <= {r} from the boundary band), toggles <= {tmax}, net change <= 0", e0.2, nc);
    let cand = Arc::new(cand); let g0 = Arc::new(g0); let next = Arc::new(AtomicUsize::new(0));
    let out: Arc<Mutex<(u64, u64, Vec<(usize, Vec<C>)>, std::collections::HashSet<Vec<C>>)>> = Arc::new(Mutex::new((0, 0, vec![], Default::default())));
    let mut hs = vec![];
    for _ in 0..threads { let (cand, g0, next, out) = (cand.clone(), g0.clone(), next.clone(), out.clone());
        hs.push(std::thread::spawn(move || { let mut on = vec![0u32; ((W + 1) * (W + 1)) as usize]; let mut st = 1u32; let mut g = (*g0).clone();
            let (mut tested, mut simple) = (0u64, 0u64); let mut better = vec![]; let mut equal = std::collections::HashSet::new();
            let mut test = |g: &G, tested: &mut u64, simple: &mut u64, st: &mut u32, on: &mut Vec<u32>, better: &mut Vec<(usize, Vec<C>)>, equal: &mut std::collections::HashSet<Vec<C>>| {
                *tested += 1; *st = st.wrapping_add(1); if *st == 0 { on.iter_mut().for_each(|v| *v = 0); *st = 1 }
                if let Some(e) = eval_pen(g, bbox(g), on, *st) { *simple += 1; if e.2 == 0 { if e.0 < n0 { better.push((e.0, e.4)) } else if e.0 == n0 { equal.insert(canon(&g.cells())); } } } // violators of every i(J) are counted
            };
            loop { let a = next.fetch_add(1, Ordering::Relaxed); if a >= cand.len() { break }
                let ia = (cand[a].1 * W + cand[a].0) as usize; let da: i32 = if g.c[ia] { -1 } else { 1 };
                g.c[ia] = !g.c[ia];
                if da <= 0 { test(&g, &mut tested, &mut simple, &mut st, &mut on, &mut better, &mut equal) }
                if tmax >= 2 { for b in a + 1..cand.len() {
                    let ib = (cand[b].1 * W + cand[b].0) as usize; let db = if g.c[ib] { -1 } else { 1 };
                    g.c[ib] = !g.c[ib];
                    if da + db <= 0 { test(&g, &mut tested, &mut simple, &mut st, &mut on, &mut better, &mut equal) }
                    if tmax >= 3 { for c in b + 1..cand.len() {
                        let ic = (cand[c].1 * W + cand[c].0) as usize; let dc = if g.c[ic] { -1 } else { 1 };
                        if da + db + dc > 0 { continue }
                        g.c[ic] = !g.c[ic]; test(&g, &mut tested, &mut simple, &mut st, &mut on, &mut better, &mut equal); g.c[ic] = !g.c[ic];
                    } }
                    g.c[ib] = !g.c[ib];
                } }
                g.c[ia] = !g.c[ia];
            }
            let mut o = out.lock().unwrap(); o.0 += tested; o.1 += simple; o.2.extend(better); o.3.extend(equal); }));
    }
    for h in hs { h.join().unwrap() }
    let o = out.lock().unwrap();
    println!("  tested {} toggle sets, {} simple curves; violators with fewer cells: {}; distinct violators with {} cells (the start itself is never tested): {}", o.0, o.1, o.2.len(), n0, o.3.len());
    for (n, p) in o.2.iter().take(5) { println!("  FEWER: cells {n} (exact recheck pending)"); write_pts(&format!("local_fewer_{n}.txt"), p, "tvrooms local") }
}

fn validate() -> bool {
    let mut ok = true;
    let mut chk = |name: &str, c: bool| { println!("  [{}] {name}", if c { "ok" } else { "FAILED" }); ok &= c };
    let mut on = vec![0u8; ((W + 1) * (W + 1)) as usize];
    // block alone: i = k, the k x k square itself has 2k^2 >= k^2, so rejected for every k
    let g = build(10, Room { x: 0, y: 0, w: 2, h: 2, c: 0 }, Room { x: 0, y: 0, w: 2, h: 2, c: 0 });
    chk("10x10 block rejected (its own square)", eval(&g, 10, 9999, &mut on, 1).is_none());
    // known shapes: certified by tverberg check (i 10, S^2 41 / 45, cells 271 / 258)
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../results/tvcells");
    for (f, n, s2) in [("best_edges104_box23x21.txt", 271, 41), ("best_cells258.txt", 258, 45)] {
        let p = format!("{dir}/{f}");
        if std::fs::metadata(&p).is_err() { chk(&format!("{f} present"), false); continue }
        let g = grid_from_pts(&rows_to_pts(&p));
        let q = eval(&g, 10, 9999, &mut on, 2);
        chk(&format!("{f}: qualifies, cells {n}, S^2 {s2}"), q.as_ref().map_or(false, |q| q.n == n && q.s2 == s2));
        chk(&format!("{f}: rejected for k = 11 (i != k)"), eval(&g, 11, 9999, &mut on, 3).is_none());
        chk(&format!("{f}: rejected with nmax = {}", n - 1), eval(&g, 10, n - 1, &mut on, 4).is_none());
    }
    // Devigili: i 10, S^2 41, 319 cells
    let p = concat!(env!("CARGO_MANIFEST_DIR"), "/../results/gridall/devigili_curve.txt");
    if std::fs::metadata(p).is_ok() {
        let q = eval(&grid_from_pts(&rows_to_pts(p)), 10, 9999, &mut on, 5);
        chk("Devigili: qualifies, 319 cells, S^2 41", q.map_or(false, |q| q.n == 319 && q.s2 == 41));
    } else { chk("Devigili curve present", false) }
    // canonical form: all 8 images of an asymmetric shape give one form
    let s: Vec<C> = vec![(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 2), (3, 0)];
    let c0 = canon(&s);
    let all = (0..8).all(|t| { let v: Vec<C> = s.iter().map(|&(x, y)| { let (x, y) = if t & 4 != 0 { (y, x) } else { (x, y) }; (if t & 1 != 0 { -x } else { x } + 7, if t & 2 != 0 { -y } else { y } - 3) }).collect(); canon(&v) == c0 });
    chk("canonical form equal for all 8 images", all);
    // pinch rejected
    let mut g = G::new(); g.set(10, 10); g.set(11, 11);
    chk("diagonal pinch rejected", eval(&g, 1, 99, &mut on, 6).is_none());
    // pinch inside a connected shape: an L of 3 cells plus a cell touching its corner diagonally, joined around
    let mut g = G::new(); for (x, y) in [(10, 10), (11, 10), (12, 10), (12, 11), (12, 12), (11, 12), (10, 12)] { g.set(x, y) } g.set(11, 11); g.c[(11 * W + 11) as usize] = false; g.set(9, 11); g.c[(11 * W + 9) as usize] = false;
    // ring with a gap closed only at a corner: cells around (11,11) except (10,11) -> (10,10) and (10,12) touch (9,...)? use explicit pinch: two 2x2 blocks sharing one corner, joined by a bridge
    let mut g = G::new(); for (x, y) in [(10, 10), (11, 10), (10, 11), (11, 11), (12, 12), (13, 12), (12, 13), (13, 13), (14, 12), (14, 11), (14, 10), (13, 10), (12, 10)] { g.set(x, y) }
    let pinched = { let mut on2 = vec![0u32; ((W + 1) * (W + 1)) as usize]; eval_pen(&g, bbox(&g), &mut on2, 1).is_none() };
    chk("pinch inside a connected shape rejected (corner (12,12) shared)", pinched);
    // cut corners: 5x5 room with c = 1 has 21 cells
    let mut g = G::new(); paint(&mut g, Room { x: 0, y: 0, w: 5, h: 5, c: 1 });
    chk("5x5 room with corner cut 1 has 21 cells", g.cells().len() == 21);
    ok
}

fn run(k: i32, r: i32, d: i32, cmax: i32, nmax: usize, threads: usize, out: &str) {
    std::fs::create_dir_all(out).unwrap();
    let mut rooms = vec![];
    for c in 0..=cmax { for w in 2..=d { for h in 2..=d {
        if 2 * c > w.min(h) { continue }
        if w >= k && h >= k { continue } // would only enlarge i or repeat the block
        for x in -r..=(k + r - w) { for y in -r..=(k + r - h) {
            // must touch or overlap the block's closed square [0,k]^2 (else touches only the other room)
            rooms.push(Room { x, y, w, h, c });
        } }
    } } }
    let nr = rooms.len();
    println!("tvrooms run k {k} R {r} D {d} C {cmax} nmax {nmax}: {nr} rooms, {} unordered pairs, {threads} threads", nr * (nr + 1) / 2);
    let rooms = Arc::new(rooms);
    let next = Arc::new(AtomicUsize::new(0));
    let evals = Arc::new(AtomicU64::new(0)); let quals = Arc::new(AtomicU64::new(0));
    // best per target vector: (n, m, canonical cells, pts, rooms)
    let best: Arc<Mutex<HashMap<C, (usize, usize, Vec<C>, Vec<C>, String)>>> = Arc::new(Mutex::new(HashMap::new()));
    let distinct: Arc<Mutex<std::collections::HashSet<Vec<C>>>> = Arc::new(Mutex::new(Default::default()));
    let near: Arc<Mutex<Vec<(i64, usize, Vec<C>, Vec<C>)>>> = Arc::new(Mutex::new(vec![]));
    let t0 = std::time::Instant::now();
    let mut hs = vec![];
    for _ in 0..threads {
        let (rooms, next, evals, quals, best, distinct, near) = (rooms.clone(), next.clone(), evals.clone(), quals.clone(), best.clone(), distinct.clone(), near.clone());
        hs.push(std::thread::spawn(move || {
            let mut on = vec![0u8; ((W + 1) * (W + 1)) as usize]; let mut stamp = 0u8;
            loop {
                let ia = next.fetch_add(1, Ordering::Relaxed);
                if ia >= rooms.len() { break }
                let a = rooms[ia];
                let mut le = 0u64;
                let one = std::env::var("TV_ONE").is_ok();
                for ib in ia..(if one { ia + 1 } else { rooms.len() }) {
                    let b = rooms[ib];
                    // cheap cell upper bound check: k^2 alone; union size computed in eval
                    let g = build(k, a, b);
                    stamp = stamp.wrapping_add(1); if stamp == 0 { on.iter_mut().for_each(|v| *v = 0); stamp = 1 }
                    le += 1;
                    let Some(q) = eval2(&g, k as i64, nmax, &mut on, stamp, true) else { continue };
                    if 2 * q.s2 >= (k * k) as i64 {
                        let ex = 2 * q.s2 - (k * k) as i64 + 1;
                        let mut nm = near.lock().unwrap();
                        if nm.len() < 64 || (ex, q.n) < (nm.last().unwrap().0, nm.last().unwrap().1) {
                            let cf = canon(&g.cells());
                            if !nm.iter().any(|e| e.2 == cf) {
                                nm.push((ex, q.n, cf, q.pts.clone()));
                                nm.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1))); nm.truncate(64);
                            }
                        }
                        continue;
                    }
                    {
                        quals.fetch_add(1, Ordering::Relaxed);
                        let cells = g.cells();
                        let cf = canon(&cells);
                        distinct.lock().unwrap().insert(cf.clone());
                        let mut bm = best.lock().unwrap();
                        let e = bm.get(&q.v);
                        if e.map_or(true, |e| (q.n, q.m, &cf) < (e.0, e.1, &e.2)) {
                            let desc = format!("block {k}x{k}; room A x {} y {} w {} h {} cut {}; room B x {} y {} w {} h {} cut {}", a.x, a.y, a.w, a.h, a.c, b.x, b.y, b.w, b.h, b.c);
                            bm.insert(q.v, (q.n, q.m, cf, q.pts.clone(), desc));
                        }
                    }
                }
                let tot = evals.fetch_add(le, Ordering::Relaxed) + le;
                if ia % 2000 == 0 { eprintln!("  progress: room {ia}/{} evals {tot} qualifiers {} {:.0}s", rooms.len(), quals.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()) }
            }
        }));
    }
    for h in hs { h.join().unwrap() }
    let nm = near.lock().unwrap();
    println!("near misses (i = {k}, not violators; excess = 2 S^2 - k^2 + 1), best {} by (excess, cells):", nm.len());
    for (j, e) in nm.iter().enumerate() {
        if j < 10 { println!("  excess {:>3} cells {:>3}", e.0, e.1) }
        write_pts(&format!("{out}/near_k{k}_{j:02}_x{}_n{}.txt", e.0, e.1), &e.3, &format!("tvrooms near miss k {k}: excess {} cells {}", e.0, e.1));
    }
    drop(nm);
    let secs = t0.elapsed().as_secs_f64();
    let bm = best.lock().unwrap();
    let mut keys: Vec<_> = bm.keys().copied().collect(); keys.sort_by_key(|v| std::cmp::Reverse(v.0 * v.0 + v.1 * v.1));
    println!("done: {} evaluations, {} qualifying members, {} distinct up to symmetry, {:.1}s", evals.load(Ordering::Relaxed), quals.load(Ordering::Relaxed), distinct.lock().unwrap().len(), secs);
    println!("smallest in family per largest-square vector (a,b) [exact for this family]:");
    for v in keys {
        let e = &bm[&v];
        let s2 = v.0 * v.0 + v.1 * v.1;
        println!("  ({},{}) S^2 {s2:>3}: cells {:>3} edges {:>3}   {}", v.0, v.1, e.0, e.1, e.4);
        write_pts(&format!("{out}/k{k}_v{}_{}_n{}.txt", v.0, v.1, e.0), &e.3, &format!("tvrooms run {k} {r} {d} {cmax} {nmax}\ncells {} edges {} i {k} S^2 {s2} vector ({},{})\n{}", e.0, e.1, v.0, v.1, e.4));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    println!("VALIDATION");
    if !validate() { println!("VALIDATION FAILED"); std::process::exit(1) }
    println!("VALIDATION PASSED");
    match a.get(1).map(|s| s.as_str()) {
        Some("validate") => {}
        Some("run") => { let p = |i: usize| a[i].parse::<i64>().unwrap(); run(p(2) as i32, p(3) as i32, p(4) as i32, p(5) as i32, p(6) as usize, p(7) as usize, &a[8]) }
        Some("vec") => {
            let g = grid_from_pts(&rows_to_pts(&a[2]));
            let mut on = vec![0u8; ((W + 1) * (W + 1)) as usize];
            for k in 1..=20 { if let Some(q) = eval(&g, k, 9999, &mut on, k as u8) { println!("k {k}: cells {} edges {} S^2 {} vector {:?}", q.n, q.m, q.s2, q.v) } }
        }
        Some("anneal") => {
            // anneal FILE ITERS SEED LAMBDA T0 IMIN OUT
            anneal(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap(), &a[8])
        }
        Some("shrink") => shrink(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), &a[6]),
        Some("repair") => repair(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), &a[6], if a.len() > 8 { Some((a[7].parse().unwrap(), a[8].parse().unwrap())) } else { None }),
        Some("plant") => { let p = |i: usize| a[i].parse::<f64>().unwrap(); plant(p(2) as i32, p(3) as i32, p(4) as i32, p(5) as u64, p(6) as u64, p(7), p(8), p(9) as i64, &a[10]) }
        Some("window") => { let v: Vec<i32> = a[6..].iter().map(|x| x.parse().unwrap()).collect(); let rects: Vec<_> = v.chunks(4).map(|c| (c[0], c[1], c[2], c[3])).collect(); window(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5], &rects) }
        Some("pshrink") => pshrink(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5]),
        Some("shift") => shift(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5]),
        Some("attach") => attach(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5]),
        Some("local") => local(&a[2], a[3].parse().unwrap(), a[4].parse().unwrap()),
        Some("canon") => {
            // canonical form among the 8 rotations/reflections, printed as one line (for hashing)
            let g = grid_from_pts(&rows_to_pts(&a[2]));
            let c = canon(&g.cells());
            println!("{}", c.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";"));
        }
        Some("scale") => {
            // scale FILE NUM DEN OUT : rescaled curve, with its i and S^2 (it need not be a violator)
            let g = grid_from_pts(&rows_to_pts(&a[2]));
            let (num, den) = (a[3].parse().unwrap(), a[4].parse().unwrap());
            let Some(h) = rescale(&g, num, den) else { println!("scale failed"); return };
            let Some(t) = boundary(&h) else { println!("scale: not a simple curve"); return };
            let mut on = vec![0u8; ((W + 1) * (W + 1)) as usize];
            let n = h.cells().len();
            let mut info = String::new();
            for k in 1..=30 { if let Some(q) = eval2(&h, k, 99999, &mut on, k as u8, true) { info = format!("cells {n} edges {} i {k} S^2 {} violator {}", q.m, q.s2, 2 * q.s2 < k * k) } }
            println!("scale {num}/{den}: {info}");
            write_pts(&a[5], &t, &format!("tvrooms scale {} {num} {den}\n{info}", a[2]));
        }
        _ => println!("usage: tvrooms validate | run K R D C NMAX THREADS OUTDIR | vec FILE"),
    }
}
