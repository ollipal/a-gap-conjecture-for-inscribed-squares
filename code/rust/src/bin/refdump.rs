//! refdump: a VERBATIM copy of the grid routines of refined.rs (lines 54-356 of refined.rs at
//! commit of this file: enumeration, trace, rho2, gap2, gmid2, lattice_squares, analyse), used
//! only to obtain refined's per-curve values for the independent checker `refcheck`.
//! It is the program UNDER TEST, not a checker.  Nothing here is changed except `main`.
//!
//!   refdump cells FILE          (one curve per line: cells "x,y;x,y;...")  -> one line per curve
//!   refdump sample N MOD [REM]  (Redelmeier enumeration of n = N, free hole-free curves whose
//!                                fnv hash % MOD == REM; prints their cells, one per line)
//! Output line of `cells`: CELLS|s2|lo2|hi2|mlo2|mhi2|glo2|ghi2  (squared lengths at scale 2^40)
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
const L: u32 = 20;
const SC: i64 = 1 << L;
/// Leaf width of the G branch and bound (parameter units): 2^-14 of an edge.  A leaf contributes
/// its box distance to the lower bound, so the lower end loses at most about 1e-4 there.
const LEAF: i64 = SC >> 14;
type C = (i32, i32);

// ================================================================ enumeration (copied from gridall)
fn redelmeier(n: usize, f: &mut dyn FnMut(&[C])) {
    let w = 2 * n + 3;
    let mut reach = vec![false; w * (n + 2)];
    let idx = |c: C| (c.1 as usize) * w + (c.0 + n as i32 + 1) as usize;
    let mut p: Vec<C> = Vec::new();
    let mut untried: Vec<C> = vec![(0, 0)];
    reach[idx((0, 0))] = true;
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
    rec(&mut p, &mut untried, 0, n, &mut reach, &idx, f);
}
fn normal(cells: &[C]) -> Vec<C> {
    let mx = cells.iter().map(|c| c.0).min().unwrap_or(0);
    let my = cells.iter().map(|c| c.1).min().unwrap_or(0);
    let mut v: Vec<C> = cells.iter().map(|c| (c.0 - mx, c.1 - my)).collect();
    v.sort();
    v
}
fn images(cells: &[C]) -> Vec<Vec<C>> {
    (0..8).map(|k| {
        let t: Vec<C> = cells.iter().map(|&(x, y)| {
            let (x, y) = if k & 4 != 0 { (y, x) } else { (x, y) };
            match k & 3 { 0 => (x, y), 1 => (-y, x), 2 => (-x, -y), _ => (y, -x) }
        }).collect();
        normal(&t)
    }).collect()
}
fn is_canonical(cells: &[C]) -> bool { let me = normal(cells); images(cells).iter().all(|im| me <= *im) }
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
fn fnv(cells: &[C]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for c in cells { for b in [c.0 as u64, c.1 as u64] { h ^= b; h = h.wrapping_mul(0x0000_0100_0000_01b3) } }
    h ^= h >> 31; h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15); h ^ (h >> 29)
}
struct Split<'a> { n: usize, depth: usize, w: usize, reach: Vec<bool>, p: Vec<C>, untried: Vec<C>, counter: usize, target: usize, next: &'a AtomicUsize }
impl<'a> Split<'a> {
    fn new(n: usize, depth: usize, next: &'a AtomicUsize) -> Self {
        let w = 2 * n + 3;
        let mut s = Split { n, depth, w, reach: vec![false; w * (n + 2)], p: Vec::new(), untried: vec![(0, 0)], counter: 0, target: next.fetch_add(1, Ordering::Relaxed), next };
        let j = s.idx((0, 0)); s.reach[j] = true;
        s
    }
    fn idx(&self, c: C) -> usize { (c.1 as usize) * self.w + (c.0 + self.n as i32 + 1) as usize }
    fn rec(&mut self, from: usize, f: &mut dyn FnMut(Option<&[C]>)) {
        let len0 = self.untried.len();
        for i in from..len0 {
            let c = self.untried[i];
            self.p.push(c);
            if self.p.len() == self.n { f(Some(&self.p)) } else {
                let (mut go, mut mine) = (true, false);
                if self.p.len() == self.depth { let k = self.counter; self.counter += 1; if k == self.target { mine = true } else { go = false } }
                if go {
                    let st = self.untried.len();
                    for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
                        let nb = (c.0 + dx, c.1 + dy);
                        if nb.1 > 0 || (nb.1 == 0 && nb.0 >= 0) { let j = self.idx(nb); if !self.reach[j] { self.reach[j] = true; self.untried.push(nb) } }
                    }
                    self.rec(i + 1, f);
                    for k in st..self.untried.len() { let j = self.idx(self.untried[k]); self.reach[j] = false }
                    self.untried.truncate(st);
                }
                if mine { f(None); self.target = self.next.fetch_add(1, Ordering::Relaxed) }
            }
            self.p.pop();
        }
    }
}

// ================================================================ grid geometry (rho, g copied from gridall)
fn gap1(a1: i64, a2: i64, b1: i64, b2: i64) -> i64 { if b1 > a2 { b1 - a2 } else if a1 > b2 { a1 - b2 } else { 0 } }
fn bd2(a: &[i64; 4], b: &[i64; 4]) -> i64 { let (dx, dy) = (gap1(a[0], a[1], b[0], b[1]), gap1(a[2], a[3], b[2], b[3])); dx * dx + dy * dy }
fn isqrt_up(x: i64) -> i64 { let mut r = (x as f64).sqrt() as i64; while r * r < x { r += 1 } while r > 0 && (r - 1) * (r - 1) >= x { r -= 1 } r }
fn sides_of(pts: &[C]) -> (Vec<[i64; 4]>, Vec<C>) {
    let m = pts.len();
    let mut verts = Vec::new();
    for i in 0..m {
        let (a, b, c) = (pts[(i + m - 1) % m], pts[i], pts[(i + 1) % m]);
        if (b.0 - a.0, b.1 - a.1) != (c.0 - b.0, c.1 - b.1) { verts.push(b) }
    }
    let k = verts.len();
    let s = (0..k).map(|i| { let (a, b) = (verts[i], verts[(i + 1) % k]);
        [a.0.min(b.0) as i64 * SC, a.0.max(b.0) as i64 * SC, a.1.min(b.1) as i64 * SC, a.1.max(b.1) as i64 * SC] }).collect();
    (s, verts)
}
fn rho2(cells: &[C], sides: &[[i64; 4]]) -> (i64, i64) {
    let depth2 = |x: i64, y: i64| sides.iter().map(|s| bd2(&[x, x, y, y], s)).min().unwrap_or(0);
    let mut level: Vec<(i64, i64)> = cells.iter().map(|c| (c.0 as i64 * SC, c.1 as i64 * SC)).collect();
    let mut w = SC;
    let mut best = 0i64;
    loop {
        for &(x, y) in &level { for (px, py) in [(x, y), (x + w, y), (x, y + w), (x + w, y + w), (x + w / 2, y + w / 2)] { best = best.max(depth2(px, py)) } }
        let next: Vec<(i64, i64)> = level.iter().copied().filter(|&(x, y)| {
            !sides.iter().any(|s| [(x, y), (x + w, y), (x, y + w), (x + w, y + w)].iter().all(|&(px, py)| bd2(&[px, px, py, py], s) <= best))
        }).collect();
        if next.is_empty() { return (best, best) }
        if w == 2 || next.len() > 20000 {
            let hi = next.iter().map(|&(x, y)| { let r = isqrt_up(depth2(x + w / 2, y + w / 2)) + w; r * r }).max().unwrap_or(best);
            return (best, hi.max(best));
        }
        w /= 2;
        level = next.iter().flat_map(|&(x, y)| [(x, y), (x + w, y), (x, y + w), (x + w, y + w)]).collect();
    }
}
fn gap2(pts: &[C], lo2: i64, hi2: i64) -> (i64, i64) {
    let m = pts.len();
    let ps: Vec<(i64, i64)> = pts.iter().map(|p| (p.0 as i64 * SC, p.1 as i64 * SC)).collect();
    let ebox: Vec<[i64; 4]> = (0..m).map(|i| { let (a, b) = (ps[i], ps[(i + 1) % m]); [a.0.min(b.0), a.0.max(b.0), a.1.min(b.1), a.1.max(b.1)] }).collect();
    let mut u = hi2; let mut lo_left = i64::MAX;
    for i in 0..m {
        let (a, b) = (ps[i], ps[(i + 1) % m]);
        let d = ((b.0 - a.0) / SC, (b.1 - a.1) / SC);
        let mut stack = vec![(0i64, 0i64), (0i64, SC)];
        while let Some((s1, s2)) = stack.pop() {
            let (e1, e2) = ((a.0 + d.0 * s1, a.1 + d.1 * s1), (a.0 + d.0 * s2, a.1 + d.1 * s2));
            let ib = [e1.0.min(e2.0), e1.0.max(e2.0), e1.1.min(e2.1), e1.1.max(e2.1)];
            let (mut fc, mut bc, mut fp, mut bp) = (0usize, 0usize, 0usize, 0usize);
            for k in 1..=m {
                let wv = ps[(i + k) % m];
                let dmin = bd2(&ib, &[wv.0, wv.0, wv.1, wv.1]);
                let q = |e: (i64, i64)| (e.0 - wv.0) * (e.0 - wv.0) + (e.1 - wv.1) * (e.1 - wv.1);
                let dmax = q(e1).max(q(e2));
                if dmin >= hi2 { if fc == 0 { fc = k } bc = k }
                if dmax > lo2 || (s1 == s2 && dmax >= lo2) { if fp == 0 { fp = k } bp = k }
            }
            let arc = |f: usize, bk: usize| -> i64 {
                let mut best = bd2(&ib, &{ let wv = ps[(i + f) % m]; [wv.0, wv.0, wv.1, wv.1] });
                for k in f..bk { best = best.min(bd2(&ib, &ebox[(i + k) % m])) }
                best
            };
            if fc != 0 { let val = arc(fc, bc); if val < u { u = val } }
            if fp == 0 { continue }
            let l = arc(fp, bp);
            if l >= u { continue }
            if s2 - s1 <= 1 { lo_left = lo_left.min(l); continue }
            let mid = (s1 + s2) / 2;
            stack.push((s1, mid)); stack.push((mid, mid)); stack.push((mid, s2));
        }
    }
    (lo2.min(u).min(lo_left), u)
}

/// NEW: midpoint gap of a grid curve.  Returns (Glo2, Ghi2, witnessed, cells, budget_hit), squared
/// lengths at scale SC^2.  Ghi2 is either an explicit qualifying pair's |a-b|^2 or 4 hi2.
fn gmid2(pts: &[C], lo2: i64, hi2: i64, budget: usize) -> (i64, i64, bool, usize, bool) {
    let m = pts.len();
    let ps: Vec<(i64, i64)> = pts.iter().map(|p| (p.0 as i64 * SC, p.1 as i64 * SC)).collect();
    let p2: Vec<(i64, i64)> = ps.iter().map(|p| (2 * p.0, 2 * p.1)).collect();
    let dr: Vec<(i64, i64)> = (0..m).map(|i| ((pts[(i + 1) % m].0 - pts[i].0) as i64, (pts[(i + 1) % m].1 - pts[i].1) as i64)).collect();
    let at = |i: usize, s: i64| (ps[i].0 + dr[i].0 * s, ps[i].1 + dr[i].1 * s);
    let (lo4, hi4) = (4 * lo2, 4 * hi2);
    // forward arc lattice points i+1..=j, backward arc j+1..=i (indices mod m)
    let arcs_pt = |i: usize, j: usize, mx: i64, my: i64| -> (i64, i64) {
        let (mut fw, mut bw) = (0i64, 0i64);
        let mut k = i; loop { k = (k + 1) % m; let (dx, dy) = (p2[k].0 - mx, p2[k].1 - my); fw = fw.max(dx * dx + dy * dy); if k == j { break } }
        let mut k = j; loop { k = (k + 1) % m; let (dx, dy) = (p2[k].0 - mx, p2[k].1 - my); bw = bw.max(dx * dx + dy * dy); if k == i { break } }
        (fw, bw)
    };
    let far = |px: i64, py: i64, b: &[i64; 4]| { let dx = (px - b[0]).abs().max((px - b[1]).abs()); let dy = (py - b[2]).abs().max((py - b[3]).abs()); dx * dx + dy * dy };
    let arcs_box = |i: usize, j: usize, mb: &[i64; 4]| -> (i64, i64) {
        let (mut fw, mut bw) = (0i64, 0i64);
        let mut k = i; loop { k = (k + 1) % m; fw = fw.max(far(p2[k].0, p2[k].1, mb)); if k == j { break } }
        let mut k = j; loop { k = (k + 1) % m; bw = bw.max(far(p2[k].0, p2[k].1, mb)); if k == i { break } }
        (fw, bw)
    };
    let pair = |i: usize, s: i64, j: usize, t: i64| -> (i64, i64) {
        let (a, b) = (at(i, s), at(j, t));
        let d = (a.0 - b.0) * (a.0 - b.0) + (a.1 - b.1) * (a.1 - b.1);
        let (fw, bw) = arcs_pt(i, j, a.0 + b.0, a.1 + b.1);
        (d, fw.max(d).min(bw.max(d)))
    };
    let mut u = hi4;
    let mut wit = false;
    for i in 0..m { for j in i + 1..m { for s in [0, SC / 2, SC] { for t in [0, SC / 2, SC] {
        let (d, r) = pair(i, s, j, t);
        if d > 0 && d < u && r >= hi4 { u = d; wit = true }
    } } } }
    let mut stack: Vec<(u32, u32, i64, i64, i64, i64)> = Vec::new();
    for i in 0..m { for j in i + 1..m { stack.push((i as u32, j as u32, 0, SC, 0, SC)) } }
    let (mut lo_left, mut cells, mut hit) = (i64::MAX, 0usize, false);
    while let Some((i, j, s1, s2, t1, t2)) = stack.pop() {
        let (i, j) = (i as usize, j as usize);
        cells += 1;
        let (a1, a2, b1, b2) = (at(i, s1), at(i, s2), at(j, t1), at(j, t2));
        let ia = [a1.0.min(a2.0), a1.0.max(a2.0), a1.1.min(a2.1), a1.1.max(a2.1)];
        let ib = [b1.0.min(b2.0), b1.0.max(b2.0), b1.1.min(b2.1), b1.1.max(b2.1)];
        let dmin = bd2(&ia, &ib);
        if dmin >= u { continue }
        let mb = [ia[0] + ib[0], ia[1] + ib[1], ia[2] + ib[2], ia[3] + ib[3]];
        let abx = (ia[1] - ib[0]).abs().max((ib[1] - ia[0]).abs());
        let aby = (ia[3] - ib[2]).abs().max((ib[3] - ia[2]).abs());
        let abmax = abx * abx + aby * aby;
        let (fw, bw) = arcs_box(i, j, &mb);
        if fw.max(abmax).min(bw.max(abmax)) < lo4 { continue }
        // DISC: every lattice point x of one arc has (x - a).(x - b) <= 0 for all a, b of the cell
        // (bilinear in (a, b): the four end-point combinations decide it exactly).  Then that arc
        // lies in the closed disc with diameter ab, its reach is |a - b|/2, and a qualifying pair
        // of the cell has |a - b|^2 >= 4 rho^2 >= 4 lo2.
        let in_disc = |from: usize, to: usize| -> bool {
            let mut k = from;
            loop { k = (k + 1) % m; let x = ps[k];
                for a in [a1, a2] { for b in [b1, b2] { if (x.0 - a.0) * (x.0 - b.0) + (x.1 - a.1) * (x.1 - b.1) > 0 { return false } } }
                if k == to { break } }
            true
        };
        if in_disc(i, j) || in_disc(j, i) { lo_left = lo_left.min(dmin.max(lo4)); continue }
        let (sm, tm) = ((s1 + s2) / 2, (t1 + t2) / 2);
        let (d, r) = pair(i, sm, j, tm);
        if d > 0 && d < u && r >= hi4 { u = d; wit = true; if dmin >= u { continue } }
        if (s2 - s1 <= LEAF && t2 - t1 <= LEAF) || cells > budget { if cells > budget { hit = true } lo_left = lo_left.min(dmin); continue }
        if s2 - s1 >= t2 - t1 { stack.push((i as u32, j as u32, s1, sm, t1, t2)); stack.push((i as u32, j as u32, sm, s2, t1, t2)); }
        else { stack.push((i as u32, j as u32, s1, s2, t1, tm)); stack.push((i as u32, j as u32, s1, s2, tm, t2)); }
    }
    // pairs on one unit edge, and pairs closed by FAR against an unwitnessed u, have value >= 2 rho:
    // hence the term 4 lo2.
    (u.min(lo_left).min(lo4), u, wit, cells, hit)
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
    out
}

#[derive(Clone, Debug, Default)]
struct Res { m: usize, s2: i64, lo2: i64, hi2: i64, glo2: i64, ghi2: i64, mlo2: i64, mhi2: i64, mwit: bool, cells: usize, hit: bool, ncyc: usize, q4: i64 }

fn analyse(cells: &[C], pts: &[C], budget: usize) -> Res {
    let m = pts.len();
    let (sides, _) = sides_of(pts);
    let (lo2, hi2) = rho2(cells, &sides);
    let (glo2, ghi2) = gap2(pts, lo2, hi2);
    let (mlo2, mhi2, mwit, nc, hit) = gmid2(pts, lo2, hi2, budget);
    let sq = lattice_squares(pts);
    let mut r = Res { m, lo2, hi2, glo2, ghi2, mlo2, mhi2, mwit, cells: nc, hit, q4: -1, ..Default::default() };
    for (c, s2) in &sq {
        r.s2 = r.s2.max(*s2);
        let o: Vec<usize> = (1..4).map(|j| (c[j] + m - c[0]) % m).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [c[0], c[1], c[2], c[3]] } else if o[2] < o[1] && o[1] < o[0] { [c[0], c[3], c[2], c[1]] } else { continue };
        r.ncyc += 1;
        // (Q): min over i of max over T_i (forward arc from y_i to y_{i-1}) of |2x - y_i - y_{i-1}|^2
        let mut worst = i64::MAX;
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let (mx, my) = ((pts[a].0 + pts[b].0) as i64, (pts[a].1 + pts[b].1) as i64);
            let mut best = 0i64; let mut k = a;
            loop { let (dx, dy) = (2 * pts[k].0 as i64 - mx, 2 * pts[k].1 as i64 - my); best = best.max(dx * dx + dy * dy); if k == b { break } k = (k + 1) % m }
            worst = worst.min(best);
        }
        r.q4 = r.q4.max(worst);
    }
    r
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("cells") => {
            let text = std::fs::read_to_string(&a[2]).expect("read");
            for line in text.lines() {
                let line = line.trim(); if line.is_empty() || line.starts_with('#') { continue }
                let cells: Vec<C> = line.split(';').map(|p| { let mut it = p.split(','); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) }).collect();
                let cells = normal(&cells);
                let pts = trace(&cells).expect("not a simple boundary");
                let r = analyse(&cells, &pts, 2_000_000);
                println!("{}|{}|{}|{}|{}|{}|{}|{}", line, r.s2, r.lo2, r.hi2, r.mlo2, r.mhi2, r.glo2, r.ghi2);
            }
        }
        Some("sample") => {
            let n: usize = a[2].parse().unwrap(); let md: u64 = a[3].parse().unwrap(); let rem: u64 = a.get(4).and_then(|s| s.parse().ok()).unwrap_or(0);
            redelmeier(n, &mut |p: &[C]| { if trace(p).is_some() && is_canonical(p) { let c = normal(p); if fnv(&c) % md == rem {
                println!("{}", c.iter().map(|q| format!("{},{}", q.0, q.1)).collect::<Vec<_>>().join(";")) } } });
        }
        _ => println!("usage: refdump cells FILE | sample N MOD [REM]"),
    }
}
