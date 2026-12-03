//! Small counterexamples to Tverberg's grid conjecture (Conjecture C of Pettersson, Tverberg and
//! Ostergard, DCG 51 (2014)).  Integer arithmetic throughout; floats appear only in the
//! simulated-annealing acceptance rule (they choose moves, they never decide feasibility).
//!
//! Grid curve J = boundary of a hole-free polyomino without corner pinch (one simple closed
//! curve).  i(J) = side of the largest axis-parallel open square in the interior = largest k
//! such that a k x k block of cells lies in the polyomino (as in gridall.rs; an open square
//! of side s inside a union of closed unit cells can be translated, without leaving it, until
//! its lower-left corner is a lattice point, so s <= largest block side).  S^2 = largest squared side of a
//! square whose four corners are lattice points of J (any orientation), exact.
//!
//! Statements.  (C): S >= i/sqrt2, i.e. 2 S^2 >= i^2.  (C'): S >= i/sqrt2 for i even,
//! S >= sqrt(k^2+(k+1)^2) for i = 2k+1.  (C''): sup of ALL inscribed squares >= i/sqrt2.
//! For integers S^2, i: (C) fails <=> 2S^2 < i^2 <=> (C') fails (for odd i both say
//! S^2 <= 2k^2+2k).  For (C''): every inscribed square of a grid curve is a lattice square or
//! an interior member of a unit sliding family whose side^2 is convex in the parameter and
//! whose two end members are lattice squares (gridall.rs header; PTO Theorem 2), so the sup
//! equals S.  Here this is cross-checked with exact::inscribed_squares (isolated squares).
//!
//!   tverberg validate
//!   tverberg check PATH                       (lattice points "x y" per line, in order)
//!   tverberg sa PATH OBJ ITERS SEED OUT       (OBJ = cells | perim | box)
//!   tverberg rooms OUTDIR                     (rasterised P(m) seeds from data/rooms13.txt)
//!   tverberg enum NMAX                        (all fixed polyominoes n <= NMAX: min S^2 per i)
use doorways::exact;
use std::collections::{HashMap, HashSet};

type C = (i32, i32);

// ------------------------------------------------------------ exact routines (from gridall)
fn trace(cells: &[C]) -> Option<Vec<C>> {
    let set: HashSet<C> = cells.iter().copied().collect();
    let mut nb = 0usize;
    for &(x, y) in cells { for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { if !set.contains(&(x + dx, y + dy)) { nb += 1 } } }
    let start = *cells.iter().min_by_key(|c| (c.1, c.0))?;
    let (mut p, mut d) = (start, (1i32, 0i32));
    let mut pts = Vec::with_capacity(nb);
    let mut seen: HashSet<C> = HashSet::new();
    loop {
        if !seen.insert(p) { return None }
        pts.push(p);
        if pts.len() > nb { return None }
        p = (p.0 + d.0, p.1 + d.1);
        if p == start { break }
        let al = (p.0 + (d.0 - d.1 - 1) / 2, p.1 + (d.1 + d.0 - 1) / 2);
        let ar = (p.0 + (d.0 + d.1 - 1) / 2, p.1 + (d.1 - d.0 - 1) / 2);
        if set.contains(&ar) { d = (d.1, -d.0) } else if set.contains(&al) {} else { d = (-d.1, d.0) }
    }
    if pts.len() == nb { Some(pts) } else { None }
}
fn lattice_squares(pts: &[C]) -> Vec<([usize; 4], i64)> {
    let m = pts.len();
    let ix: HashMap<C, usize> = pts.iter().copied().enumerate().map(|(i, p)| (p, i)).collect();
    let mut out = Vec::new();
    for i in 0..m { for j in 0..m { if i != j {
        let v = (pts[j].0 - pts[i].0, pts[j].1 - pts[i].1);
        let r = (-v.1, v.0);
        if let (Some(&k), Some(&l)) = (ix.get(&(pts[j].0 + r.0, pts[j].1 + r.1)), ix.get(&(pts[i].0 + r.0, pts[i].1 + r.1))) {
            if i < j && i < k && i < l { out.push(([i, j, k, l], (v.0 * v.0 + v.1 * v.1) as i64)) }
        }
    } } }
    out.sort_by(|a, b| b.1.cmp(&a.1));
    out
}
/// i(J): largest k with a k x k block of cells (DP), and an independent brute-force check.
fn inner(cells: &[C]) -> i64 {
    let set: HashSet<C> = cells.iter().copied().collect();
    let (x0, y0) = (cells.iter().map(|c| c.0).min().unwrap(), cells.iter().map(|c| c.1).min().unwrap());
    let (x1, y1) = (cells.iter().map(|c| c.0).max().unwrap(), cells.iter().map(|c| c.1).max().unwrap());
    let w = (x1 - x0 + 1) as usize;
    let mut dp = vec![0i64; w * (y1 - y0 + 1) as usize];
    let mut best = 0;
    for y in y0..=y1 { for x in x0..=x1 {
        let k = (y - y0) as usize * w + (x - x0) as usize;
        if set.contains(&(x, y)) {
            let a = if x > x0 { dp[k - 1] } else { 0 };
            let b = if y > y0 { dp[k - w] } else { 0 };
            let c = if x > x0 && y > y0 { dp[k - w - 1] } else { 0 };
            dp[k] = 1 + a.min(b).min(c);
            best = best.max(dp[k]);
        }
    } }
    best
}
fn inner_brute(cells: &[C]) -> i64 {
    let set: HashSet<C> = cells.iter().copied().collect();
    let mut best = 0;
    for &(x, y) in cells {
        let mut k = 1;
        while (0..k).all(|a| (0..k).all(|b| set.contains(&(x + a, y + b)))) { k += 1 }
        best = best.max(k as i64 - 1);
    }
    best
}
fn cells_of_curve(pts: &[C]) -> Option<(Vec<C>, Vec<C>)> {
    let mut pts = pts.to_vec();
    let m = pts.len();
    let unit = (0..m).all(|i| { let (p, q) = (pts[i], pts[(i + 1) % m]); (p.0 - q.0).abs() + (p.1 - q.1).abs() == 1 });
    let distinct = pts.iter().collect::<HashSet<_>>().len() == m;
    if !unit || !distinct || m < 4 { return None }
    let area2: i64 = (0..m).map(|i| { let (p, q) = (pts[i], pts[(i + 1) % m]); (p.0 * q.1 - p.1 * q.0) as i64 }).sum();
    if area2 < 0 { pts.reverse() }
    let (x0, x1) = (pts.iter().map(|p| p.0).min()?, pts.iter().map(|p| p.0).max()?);
    let (y0, y1) = (pts.iter().map(|p| p.1).min()?, pts.iter().map(|p| p.1).max()?);
    let mut cells = Vec::new();
    for y in y0..y1 { for x in x0..x1 {
        let cr = (0..m).filter(|&i| { let (p, q) = (pts[i], pts[(i + 1) % m]); p.0 == q.0 && p.0 > x && p.1.min(q.1) == y }).count();
        if cr % 2 == 1 { cells.push((x, y)) }
    } }
    if cells.len() as i64 != area2.abs() / 2 { return None }
    let t = trace(&cells)?;
    let a: HashSet<C> = t.iter().copied().collect();
    if t.len() == m && pts.iter().all(|p| a.contains(p)) { Some((cells, t)) } else { None }
}

// ------------------------------------------------------------ report
struct Rep { n: usize, m: usize, bw: i32, bh: i32, i: i64, s2: i64, nsq: usize, c_fails: bool, cp_fails: bool }
fn evaluate(cells: &[C], pts: &[C]) -> Rep {
    let i = inner(cells);
    let sq = lattice_squares(pts);
    let s2 = sq.first().map_or(0, |s| s.1);
    let (x0, x1) = (pts.iter().map(|p| p.0).min().unwrap(), pts.iter().map(|p| p.0).max().unwrap());
    let (y0, y1) = (pts.iter().map(|p| p.1).min().unwrap(), pts.iter().map(|p| p.1).max().unwrap());
    let c_fails = 2 * s2 < i * i;
    let cp_fails = if i % 2 == 0 { 2 * s2 < i * i } else { let k = i / 2; s2 < k * k + (k + 1) * (k + 1) };
    Rep { n: cells.len(), m: pts.len(), bw: x1 - x0, bh: y1 - y0, i, s2, nsq: sq.len(), c_fails, cp_fails }
}
fn ascii(cells: &[C]) -> String {
    let set: HashSet<C> = cells.iter().copied().collect();
    let (x0, x1) = (cells.iter().map(|c| c.0).min().unwrap(), cells.iter().map(|c| c.0).max().unwrap());
    let (y0, y1) = (cells.iter().map(|c| c.1).min().unwrap(), cells.iter().map(|c| c.1).max().unwrap());
    let mut s = String::new();
    for y in (y0..=y1).rev() { s.push_str("    "); for x in x0..=x1 { s.push(if set.contains(&(x, y)) { '#' } else { '.' }) } s.push('\n') }
    s
}
fn full_report(cells: &[C], pts: &[C], with_exact: bool) -> (Rep, String) {
    let r = evaluate(cells, pts);
    let sq = lattice_squares(pts);
    let mut s = String::new();
    s += &format!("  cells {} | boundary edges = lattice points {} | bounding box {} x {} (side {}) | i(J) {} (brute force {}) | lattice squares {} | S^2 {}\n",
        r.n, r.m, r.bw, r.bh, r.bw.max(r.bh), r.i, inner_brute(cells), r.nsq, r.s2);
    s += &format!("  2 S^2 = {} vs i^2 = {}: (C) {}; (C') bound^2 {}: {}; (C'') same as (C) (sup of all inscribed squares = S)\n",
        2 * r.s2, r.i * r.i, if r.c_fails { "FAILS" } else { "holds" },
        if r.i % 2 == 0 { format!("{}/2", r.i * r.i) } else { let k = r.i / 2; format!("{}", k * k + (k + 1) * (k + 1)) },
        if r.cp_fails { "FAILS" } else { "holds" });
    for (c, s2) in &sq { s += &format!("    square side^2 {s2}: {:?}\n", c.iter().map(|&k| pts[k]).collect::<Vec<_>>()) }
    if with_exact {
        // cross-check: rational enumeration of all isolated inscribed squares of the polygon
        let poly: String = { let m = pts.len(); let mut v = Vec::new();
            for k in 0..m { let (a, b, c) = (pts[(k + m - 1) % m], pts[k], pts[(k + 1) % m]); if (b.0 - a.0, b.1 - a.1) != (c.0 - b.0, c.1 - b.1) { v.push(format!("{},{}", b.0, b.1)) } } v.join(";") };
        let p = exact::parse_poly(&poly).unwrap_or_default();
        let ex = exact::inscribed_squares(&p);
        let big = ex.squares.iter().filter(|q| q.side2 > exact::Q::from_integer(r.s2.into())).count();
        let lat: HashSet<Vec<C>> = sq.iter().map(|(c, _)| { let mut v: Vec<C> = c.iter().map(|&k| pts[k]).collect(); v.sort(); v }).collect();
        let mut nonlat = 0; let mut missing = 0;
        for q in &ex.squares {
            let ints: Option<Vec<C>> = q.corners.iter().map(|c| if c.0.is_integer() && c.1.is_integer() { Some((c.0.to_integer().try_into().ok()?, c.1.to_integer().try_into().ok()?)) } else { None }).collect();
            match ints { Some(mut v) => { v.sort(); if !lat.contains(&v) { missing += 1 } } None => nonlat += 1 }
        }
        s += &format!("  exact::inscribed_squares (rational, all edge quadruples): isolated squares {}, of them non-lattice {}, lattice but not in my list {}, larger than S^2 {}; sliding-family quadruples {} (members: unit families between lattice squares, side^2 convex, so <= S^2)\n",
            ex.squares.len(), nonlat, missing, big, ex.families.len());
        if nonlat > 0 || missing > 0 || big > 0 { s += "  CROSS-CHECK FAILED\n" }
    }
    s += &format!("  boundary (lattice points, counter-clockwise): {}\n", pts.iter().map(|p| format!("{} {}", p.0, p.1)).collect::<Vec<_>>().join(", "));
    s += &ascii(cells);
    (r, s)
}
fn read_pts(path: &str) -> Vec<C> {
    std::fs::read_to_string(path).unwrap_or_default().lines().filter_map(|l| { let mut it = l.split_whitespace(); Some((it.next()?.parse().ok()?, it.next()?.parse().ok()?)) }).collect()
}
fn write_pts(path: &str, pts: &[C], head: &str) {
    let mut s = String::new();
    for l in head.lines() { s += &format!("# {l}\n") }
    for p in pts { s += &format!("{} {}\n", p.0, p.1) }
    let _ = std::fs::write(path, s);
}

// ------------------------------------------------------------ validation
fn validate() -> bool {
    let mut ok = true;
    let mut chk = |name: &str, c: bool| { println!("  [{}] {name}", if c { "ok" } else { "FAILED" }); if !c { ok = false } };
    println!("VALIDATION");
    let rect = |w: i32, h: i32| -> Vec<C> { (0..w).flat_map(|x| (0..h).map(move |y| (x, y))).collect() };
    let ev = |cells: Vec<C>| { let p = trace(&cells).unwrap(); let r = evaluate(&cells, &p); println!("    cells {} i {} S^2 {} squares {}", r.n, r.i, r.s2, r.nsq); r };
    let r = ev(rect(1, 1)); chk("unit square: i 1, S^2 1, 1 square", r.i == 1 && r.s2 == 1 && r.nsq == 1);
    let r = ev(rect(2, 2)); chk("2x2: i 2, S^2 4, 2 squares (2x2 and the sqrt2 diamond)", r.i == 2 && r.s2 == 4 && r.nsq == 2);
    let r = ev(rect(3, 3)); chk("3x3: i 3, S^2 9; (C) holds (negative case for the violation test)", r.i == 3 && r.s2 == 9 && !r.c_fails && !r.cp_fails);
    let r = ev(vec![(0, 0), (1, 0), (0, 1)]); chk("L-tromino: i 1, S^2 2, 4 squares", r.i == 1 && r.s2 == 2 && r.nsq == 4);
    let r = ev(vec![(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]); chk("plus: i 1, S^2 5", r.i == 1 && r.s2 == 5);
    let r = ev(rect(5, 3)); chk("5x3 rectangle: i 3, S^2 9", r.i == 3 && r.s2 == 9);
    chk("pinched cells rejected by trace", trace(&[(0, 0), (1, 1)]).is_none());
    chk("ring (hole) rejected by trace", trace(&[(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (0, 2), (1, 2), (2, 2)]).is_none());
    chk("non-unit-step curve rejected", cells_of_curve(&[(0, 0), (2, 0), (2, 1), (0, 1)]).is_none());
    // Devigili
    let pts = read_pts("results/gridall/devigili_curve.txt");
    match cells_of_curve(&pts) {
        Some((cells, t)) => {
            let (r, s) = full_report(&cells, &t, true);
            print!("{s}");
            chk("Devigili: 114 lattice points, 319 cells, box 22 x 23, i 10, 8 lattice squares, S^2 41, (C) and (C') fail",
                r.m == 114 && r.n == 319 && r.bw.min(r.bh) == 22 && r.bw.max(r.bh) == 23 && r.i == 10 && r.nsq == 8 && r.s2 == 41 && r.c_fails && r.cp_fails && !s.contains("CROSS-CHECK FAILED"));
        }
        None => chk("Devigili curve read", false),
    }
    // the (C) <=> (C') equivalence for integer data
    let mut eq = true;
    for i in 1..200i64 { for s2 in 0..20000i64 {
        let c = 2 * s2 < i * i; let cp = if i % 2 == 0 { c } else { let k = i / 2; s2 < k * k + (k + 1) * (k + 1) }; if c != cp { eq = false } } }
    chk("(C) fails <=> (C') fails for all integers i < 200, S^2 < 20000", eq);
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    ok
}

// ------------------------------------------------------------ fast state for the search
const W: i32 = 72;
struct G { c: Vec<bool>, n: usize }
impl G {
    fn get(&self, x: i32, y: i32) -> bool { x >= 0 && y >= 0 && x < W && y < W && self.c[(y * W + x) as usize] }
    fn cells(&self) -> Vec<C> { let mut v = Vec::new(); for y in 0..W { for x in 0..W { if self.get(x, y) { v.push((x, y)) } } } v }
    fn trace(&self, start: C) -> Option<Vec<C>> {
        let (mut p, mut d) = (start, (1i32, 0i32));
        let mut pts = Vec::with_capacity(256);
        let mut seen = vec![false; ((W + 1) * (W + 1)) as usize];
        loop {
            let k = (p.1 * (W + 1) + p.0) as usize;
            if seen[k] { return None }
            seen[k] = true;
            pts.push(p);
            if pts.len() > 4 * self.n + 4 { return None }
            p = (p.0 + d.0, p.1 + d.1);
            if p == start { break }
            let al = (p.0 + (d.0 - d.1 - 1) / 2, p.1 + (d.1 + d.0 - 1) / 2);
            let ar = (p.0 + (d.0 + d.1 - 1) / 2, p.1 + (d.1 - d.0 - 1) / 2);
            if self.get(ar.0, ar.1) { d = (d.1, -d.0) } else if self.get(al.0, al.1) {} else { d = (-d.1, d.0) }
        }
        Some(pts)
    }
}
struct Eval { ok: bool, i: i64, s2: i64, m: usize, n: usize, bx: i32, pts: Vec<C> }
fn eval_g(g: &G) -> Eval {
    let bad = Eval { ok: false, i: 0, s2: 0, m: 0, n: 0, bx: 0, pts: vec![] };
    // boundary-edge count, start cell, bbox, i(J)
    let mut nb = 0usize; let mut start = None; let (mut x0, mut x1, mut y0, mut y1) = (W, -1, W, -1);
    let mut dp = vec![0i64; (W * W) as usize]; let mut i = 0;
    for y in 0..W { for x in 0..W { if g.get(x, y) {
        if start.is_none() { start = Some((x, y)) }
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { if !g.get(x + dx, y + dy) { nb += 1 } }
        x0 = x0.min(x); x1 = x1.max(x); y0 = y0.min(y); y1 = y1.max(y);
        let k = (y * W + x) as usize;
        let a = if x > 0 { dp[k - 1] } else { 0 }; let b = if y > 0 { dp[k - W as usize] } else { 0 }; let c = if x > 0 && y > 0 { dp[k - W as usize - 1] } else { 0 };
        dp[k] = 1 + a.min(b).min(c); i = i.max(dp[k]);
    } } }
    let Some(st) = start else { return bad };
    if x0 == 0 || y0 == 0 || x1 >= W - 1 || y1 >= W - 1 { return bad }
    let Some(pts) = g.trace(st) else { return bad };
    if pts.len() != nb { return bad }
    // largest lattice square; stop early once 2 s2 >= i^2 (then infeasible anyway)
    let mut on = vec![false; ((W + 1) * (W + 1)) as usize];
    for p in &pts { on[(p.1 * (W + 1) + p.0) as usize] = true }
    let at = |x: i32, y: i32| x >= 0 && y >= 0 && x <= W && y <= W && on[(y * (W + 1) + x) as usize];
    let mut s2 = 0i64;
    let m = pts.len();
    'o: for a in 0..m { for b in a + 1..m {
        let (p, q) = (pts[a], pts[b]);
        let v = (q.0 - p.0, q.1 - p.1);
        let l = (v.0 * v.0 + v.1 * v.1) as i64;
        if l <= s2 { continue }
        for r in [(-v.1, v.0), (v.1, -v.0)] {
            if at(p.0 + r.0, p.1 + r.1) && at(q.0 + r.0, q.1 + r.1) { s2 = l; break }
        }
    } }
    Eval { ok: true, i, s2, m, n: g.n, bx: (x1 - x0 + 1).max(y1 - y0 + 1), pts }
}
fn objective(e: &Eval, obj: &str) -> f64 {
    match obj { "cells" => e.n as f64 + e.m as f64 * 1e-3, "perim" => e.m as f64 + e.n as f64 * 1e-4, _ => e.bx as f64 + e.n as f64 * 1e-4 }
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn f(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 } fn u(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }

fn sa(path: &str, obj: &str, iters: u64, seed: u64, out: &str) {
    let pts = read_pts(path);
    let Some((cells, _)) = cells_of_curve(&pts) else { println!("UNDECIDED: input not a simple grid curve"); return };
    let (mx, my) = (cells.iter().map(|c| c.0).min().unwrap(), cells.iter().map(|c| c.1).min().unwrap());
    let (ex, ey) = (cells.iter().map(|c| c.0).max().unwrap() - mx, cells.iter().map(|c| c.1).max().unwrap() - my);
    let mut g = G { c: vec![false; (W * W) as usize], n: 0 };
    for &(x, y) in &cells { let (x, y) = (x - mx + (W - ex) / 2, y - my + (W - ey) / 2); g.c[(y * W + x) as usize] = true; g.n += 1 }
    let mut e = eval_g(&g);
    let feas = |e: &Eval| e.ok && 2 * e.s2 < e.i * e.i;
    if !feas(&e) && std::env::var("TV_LAMBDA").map_or(true, |v| v == "0") { println!("start is not a counterexample (ok {}, i {}, S^2 {})", e.ok, e.i, e.s2); return }
    let lam: f64 = std::env::var("TV_LAMBDA").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
    let t0: f64 = std::env::var("TV_T0").ok().and_then(|v| v.parse().ok()).unwrap_or(2.0);
    // lam = 0: walk through counterexamples only; lam > 0: penalty lam * (2 S^2 - i^2 + 1)_+
    let score = |e: &Eval| objective(e, obj) + lam * ((2 * e.s2 - e.i * e.i + 1).max(0) as f64);
    let mut cur = score(&e);
    let mut best = if feas(&e) { objective(&e, obj) } else { f64::INFINITY }; let mut best_cells = g.cells();
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let t1 = 0.02f64;
    for it in 0..iters {
        let t = t0 * (t1 / t0).powf(it as f64 / iters as f64);
        let saved = (g.c.clone(), g.n);
        let mv = rng.u(40);
        if mv >= 3 || e.pts.is_empty() {
            let p = e.pts[rng.u(e.pts.len())];
            let (x, y) = (p.0 - (rng.u(2) as i32), p.1 - (rng.u(2) as i32));
            let k = (y * W + x) as usize;
            let was = g.c[k];
            g.c[k] = !was; if was { g.n -= 1 } else { g.n += 1 }
        } else {
            // delete (mv 0) or duplicate (mv 1, 2) one row or column through a boundary point
            let p = e.pts[rng.u(e.pts.len())];
            let vert = rng.u(2) == 0; let c0 = if vert { p.0 } else { p.1 };
            let old = g.c.clone(); let mut n = 0;
            for y in 0..W { for x in 0..W {
                let (a, b) = if vert { (x, y) } else { (y, x) }; // a along the cut axis
                let src = if mv == 0 { if a >= c0 { a + 1 } else { a } } else { if a > c0 { a - 1 } else { a } };
                let (sx, sy) = if vert { (src, b) } else { (b, src) };
                let v = sx >= 0 && sy >= 0 && sx < W && sy < W && old[(sy * W + sx) as usize];
                g.c[(y * W + x) as usize] = v; if v { n += 1 }
            } }
            g.n = n;
        }
        let e2 = eval_g(&g);
        let accept = e2.ok && (lam > 0.0 || feas(&e2)) && { let d = score(&e2) - cur; d <= 0.0 || rng.f() < (-d / t).exp() };
        if accept {
            e = e2; cur = score(&e);
            if feas(&e) && objective(&e, obj) < best { best = objective(&e, obj); best_cells = g.cells() }
        } else { g.c = saved.0; g.n = saved.1 }
    }
    // exact re-verification of the best state from scratch
    let t = trace(&best_cells).unwrap();
    let (r, s) = full_report(&best_cells, &t, false);
    println!("SA {path} obj {obj} iters {iters} seed {seed}: best n {} m {} box {} i {} S^2 {} (C) {}", r.n, r.m, r.bw.max(r.bh), r.i, r.s2, if r.c_fails { "FAILS" } else { "holds" });
    if r.c_fails { write_pts(out, &t, &format!("tverberg sa {path} {obj} {iters} {seed}\ncells {} perim {} box {} x {} i {} S^2 {}", r.n, r.m, r.bw, r.bh, r.i, r.s2)); }
    let _ = s;
}

// ------------------------------------------------------------ seeds from P(m)
fn fix_up(mut set: HashSet<C>) -> Option<Vec<C>> {
    for _ in 0..200 {
        if set.is_empty() { return None }
        // largest 4-component
        let mut seen = HashSet::new(); let mut best: Vec<C> = vec![];
        for &c in &set { if seen.contains(&c) { continue } let mut comp = vec![]; let mut st = vec![c]; seen.insert(c);
            while let Some(p) = st.pop() { comp.push(p); for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if set.contains(&q) && seen.insert(q) { st.push(q) } } }
            if comp.len() > best.len() { best = comp } }
        set = best.iter().copied().collect();
        // fill holes
        let (x0, x1) = (best.iter().map(|c| c.0).min()? - 1, best.iter().map(|c| c.0).max()? + 1);
        let (y0, y1) = (best.iter().map(|c| c.1).min()? - 1, best.iter().map(|c| c.1).max()? + 1);
        let mut out = HashSet::new(); let mut st = vec![(x0, y0)]; out.insert((x0, y0));
        while let Some(p) = st.pop() { for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if q.0 >= x0 && q.0 <= x1 && q.1 >= y0 && q.1 <= y1 && !set.contains(&q) && out.insert(q) { st.push(q) } } }
        for y in y0..=y1 { for x in x0..=x1 { if !out.contains(&(x, y)) { set.insert((x, y)); } } }
        // pinches: add a cell
        let mut changed = false;
        for y in y0..y1 { for x in x0..x1 {
            let q = |a: i32, b: i32| set.contains(&(a, b));
            if q(x, y) && q(x + 1, y + 1) && !q(x + 1, y) && !q(x, y + 1) { set.insert((x + 1, y)); changed = true }
            else if !q(x, y) && !q(x + 1, y + 1) && q(x + 1, y) && q(x, y + 1) { set.insert((x, y)); changed = true }
        } }
        let v: Vec<C> = set.iter().copied().collect();
        if !changed && trace(&v).is_some() { return Some(v) }
    }
    None
}
fn rooms(outdir: &str) {
    let text = std::fs::read_to_string("data/rooms13.txt").unwrap_or_default();
    let rows: Vec<[i64; 4]> = text.lines().filter(|l| !l.trim_start().starts_with('#')).filter_map(|l| { let v: Vec<i64> = l.split_whitespace().filter_map(|t| t.parse().ok()).collect(); if v.len() == 4 { Some([v[0], v[1], v[2], v[3]]) } else { None } }).collect();
    println!("rooms13: {} vertices", rows.len());
    for m in 2..=12i64 { for (num, den) in [(1i64, 1i64), (1, 2), (2, 3), (3, 4), (1, 3)] {
        // vertex = (m x + dx, m y + dy) * num/den; cell centre (cx + 1/2, cy + 1/2); compare at scale 2 den
        let v: Vec<(i64, i64)> = rows.iter().map(|r| (2 * num * (m * r[0] + r[2]), 2 * num * (m * r[1] + r[3]))).collect();
        let (x0, x1) = (v.iter().map(|p| p.0).min().unwrap() / (2 * den) - 2, v.iter().map(|p| p.0).max().unwrap() / (2 * den) + 2);
        let (y0, y1) = (v.iter().map(|p| p.1).min().unwrap() / (2 * den) - 2, v.iter().map(|p| p.1).max().unwrap() / (2 * den) + 2);
        let mut set = HashSet::new();
        for cy in y0..=y1 { for cx in x0..=x1 {
            let (px, py) = ((2 * cx + 1) * den, (2 * cy + 1) * den);
            let k = v.len(); let mut inside = false;
            for a in 0..k { let (p, q) = (v[a], v[(a + 1) % k]);
                if (p.1 > py) != (q.1 > py) { // x of crossing > px  <=> (q.0-p.0)(py-p.1) + p.0 (q.1-p.1) > px (q.1-p.1) with sign of (q.1-p.1)
                    let lhs = (q.0 - p.0) as i128 * (py - p.1) as i128 + (p.0 - px) as i128 * (q.1 - p.1) as i128;
                    if (lhs > 0) == (q.1 - p.1 > 0) { inside = !inside } } }
            if inside { set.insert((cx as i32, cy as i32)); }
        } }
        let Some(cells) = fix_up(set) else { continue };
        let pts = trace(&cells).unwrap();
        let r = evaluate(&cells, &pts);
        println!("  m {m} scale {num}/{den}: cells {} perim {} box {}x{} i {} S^2 {} (C) {}", r.n, r.m, r.bw, r.bh, r.i, r.s2, if r.c_fails { "FAILS" } else { "holds" });
        if r.c_fails { write_pts(&format!("{outdir}/rooms_m{m}_{num}_{den}.txt"), &pts, &format!("rasterised P({m}) scaled {num}/{den}")) }
    } }
}

// ------------------------------------------------------------ exhaustive: min S^2 per i
fn enumerate(nmax: usize) {
    // Redelmeier over fixed polyominoes (as in gridall); records, per n and i, the least S^2
    for n in 1..=nmax {
        let t = std::time::Instant::now();
        let mut minsq: HashMap<i64, i64> = HashMap::new();
        let (mut fixed, mut simple, mut fails) = (0u64, 0u64, 0u64);
        let w = 2 * n + 3;
        let mut reach = vec![false; w * (n + 2)];
        let idx = |c: C| (c.1 as usize) * w + (c.0 + n as i32 + 1) as usize;
        let mut p: Vec<C> = Vec::new();
        let mut untried: Vec<C> = vec![(0, 0)];
        reach[idx((0, 0))] = true;
        let mut f = |cells: &[C]| {
            fixed += 1;
            if let Some(pts) = trace(cells) {
                simple += 1;
                let r = evaluate(cells, &pts);
                let e = minsq.entry(r.i).or_insert(i64::MAX); *e = (*e).min(r.s2);
                if r.c_fails || r.cp_fails { fails += 1 }
            }
        };
        fn rec(p: &mut Vec<C>, untried: &mut Vec<C>, from: usize, n: usize, reach: &mut Vec<bool>, idx: &dyn Fn(C) -> usize, f: &mut dyn FnMut(&[C])) {
            let len0 = untried.len();
            for i in from..len0 {
                let c = untried[i];
                p.push(c);
                if p.len() == n { f(p) } else {
                    let st = untried.len();
                    for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
                        let nb = (c.0 + dx, c.1 + dy);
                        if (nb.1 > 0 || (nb.1 == 0 && nb.0 >= 0)) && !reach[idx(nb)] { reach[idx(nb)] = true; untried.push(nb) }
                    }
                    rec(p, untried, i + 1, n, reach, idx, f);
                    for k in st..untried.len() { let j = idx(untried[k]); reach[j] = false }
                    untried.truncate(st);
                }
                p.pop();
            }
        }
        rec(&mut p, &mut untried, 0, n, &mut reach, &idx, &mut f);
        let mut v: Vec<_> = minsq.into_iter().collect(); v.sort();
        println!("n {n}: fixed {fixed}, simple boundary (fixed) {simple}, (C)/(C') failures {fails}; least S^2 per i: {}  ({:.1} s)",
            v.iter().map(|(i, s)| format!("i={i}: {s}")).collect::<Vec<_>>().join(", "), t.elapsed().as_secs_f64());
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("validate") => { if !validate() { std::process::exit(1) } }
        Some("check") => {
            if !validate() { std::process::exit(1) }
            for path in &a[2..] {
                println!("CURVE {path}");
                match cells_of_curve(&read_pts(path)) {
                    Some((cells, t)) => { let (_, s) = full_report(&cells, &t, true); print!("{s}") }
                    None => println!("  UNDECIDED: not a simple grid curve"),
                }
            }
        }
        Some("sa") => { if !validate() { std::process::exit(1) } sa(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), &a[6]) }
        Some("rooms") => rooms(&a[2]),
        Some("enum") => { if !validate() { std::process::exit(1) } enumerate(a[2].parse().unwrap()) }
        _ => println!("usage: tverberg validate | check PATH.. | sa PATH OBJ ITERS SEED OUT | rooms OUTDIR | enum NMAX"),
    }
}
