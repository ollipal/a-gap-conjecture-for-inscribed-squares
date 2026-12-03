//! Tests of the refined (midpoint-gap) statements, on grid curves (exhaustive) and on the polygon
//! library (every .poly file under results/).
//!
//!   G = g_mid = inf{|a-b| : both arcs from a to b leave the OPEN disc B(m, rho), m = (a+b)/2}
//!   g         = inf{|a-b| : both arcs leave the open disc B(a, rho)}            (version 1)
//!   (R) S >= min(sqrt2 rho, G)        (W) S >= G / sqrt2        (O) G >= g
//!   (T) if G > (2/sqrt5) rho then S >= min(sqrt2 rho, G)   (Theorem B of midpoint-fatbody.md)
//!   (Q) midpoint-fatbody.md, "Problem (OPEN). Does every simple polygon have a cyclic square that
//!       is m-large at rho (no T_i inside B(m_i, rho))?"  m-large at sigma: "no T_i lies in the
//!       open disc B(m_i, sigma), that is, F+(y_i, a_i) >= sigma for all i", T_i the arc from p_i
//!       through the other three corners to p_{i-1}, m_i = (p_i + p_{i-1})/2, F+ = max over T_i
//!       of |x - m_i|.  Tested: max over cyclic squares of min_i max_{x in T_i} |x - m_i| >= rho.
//!
//! GRID CURVES (`grid`).  Enumeration, S, rho and g are copies of gridall/gridall2 (Redelmeier,
//! free hole-free polyominoes with simple boundary; S = largest LATTICE square, exact by the
//! completeness lemma of gridall; rho^2 and g^2 integer enclosures at scale SC = 2^20, often
//! exact).  NEW: G^2 by an integer branch and bound over pairs of sub-segments of unit edges
//! (doubled coordinates, so everything is an exact integer):
//!   reach4(a,b) = min over the two arcs of max(|a-b|^2, max_{x lattice pt of arc} |2x-(a+b)|^2)
//!               = 4 reachm(a,b)^2 exactly (the largest distance from m over a polygonal arc is
//!               at a corner of the arc or at a, b).
//!   upper:  G^2 <= 4 rho_hi^2 always (a pair at distance 2 rho qualifies); an explicit pair with
//!           reach4 >= 4 hi2 (so it qualifies whatever rho in its enclosure) gives G^2 <= |a-b|^2.
//!   lower:  a cell (sub-segment of edge i) x (sub-segment of edge j) is closed if
//!           FAR   box distance of the two sub-segments >= current upper bound, or
//!           SHORT for one arc, max over the cell of max(|a-b|^2, max_x |2x - M|^2) < 4 lo2,
//!                 M = a + b ranging over the exact rectangle (sum of two axis-parallel segments),
//!                 maxima at farthest corners: exact.
//!           DISC  every lattice point x of one arc has (x-a).(x-b) <= 0 at the four end-point
//!                 pairs of the cell: that arc lies in the disc with diameter ab, so a qualifying
//!                 pair of the cell has |a-b| >= 2 rho (contributes max(box distance, 4 lo2)).
//!           Cells of width 2^-14 (or beyond the cell budget) contribute their box distance.
//!   Pairs on one unit edge: |a-b| <= 1 <= 2 rho, reach = |a-b|/2: never below the bound 2 rho
//!   except at the end points, which also lie on the adjacent edge.  So i < j over edge pairs.
//! (Q) on grid curves: lattice cyclic squares only (a family's interior members are not tested);
//!   "no lattice witness" is reported as such, never as a violation.
//!
//! LIBRARY (`lib`).  Rational polygons: rho by exact::enclose_rho, g and G by copies of the
//! branch and bounds of midattack.rs (= gapx.rs, gapmid.rs), S and (Q) by
//! exact::inscribed_squares (S exact and (Q) complete only when no sliding family is reported).
//!
//! Every comparison is three-state: holds (proved), fails (proved), undecided.
//!
//!   refined validate
//!   refined grid NMIN NMAX THREADS OUTDIR
//!   refined lib LISTFILE THREADS OUTDIR [MAXVERT]
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Signed, Zero};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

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
fn poly_string(pts: &[C]) -> String { sides_of(pts).1.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }
fn fq(x: i64) -> f64 { x as f64 / (SC as f64 * SC as f64) }

// ---------------------------------------------------------------- three-state verdicts (0 fails, 1 holds, 2 undecided)
fn verdicts(r: &Res) -> [usize; 6] {
    let s = r.s2 as i128 * (SC as i128) * (SC as i128);
    let (lo2, hi2, mlo2, mhi2, glo2, ghi2) = (r.lo2 as i128, r.hi2 as i128, r.mlo2 as i128, r.mhi2 as i128, r.glo2 as i128, r.ghi2 as i128);
    let rr = if s >= 2 * hi2 || s >= mhi2 { 1 } else if s < 2 * lo2 && s < mlo2 { 0 } else { 2 };
    let w = if 2 * s >= mhi2 || s >= 2 * hi2 { 1 } else if 2 * s < mlo2 { 0 } else { 2 };
    let big = if 5 * mlo2 > 4 * hi2 { 1 } else if 5 * mhi2 <= 4 * lo2 { 0 } else { 2 }; // G > (2/sqrt5) rho ?
    let t = if rr == 1 || big == 0 { 1 } else if rr == 0 && big == 1 { 0 } else { 2 };
    let o = if mlo2 >= ghi2 { 1 } else if mhi2 < glo2 { 0 } else { 2 };
    let q = if r.q4 < 0 { 0 } else { let q = r.q4 as i128 * (SC as i128) * (SC as i128); if q >= 4 * hi2 { 1 } else if q < 4 * lo2 { 0 } else { 2 } };
    // index 4: G <= (2/sqrt5) rho  (1 yes, 0 no, 2 undecided)
    [rr, w, t, o, q, match big { 1 => 0, 0 => 1, _ => 2 }]
}

#[derive(Clone, Default)]
struct Min { num: i128, den: i128, who: Option<(Vec<C>, Res)> }
impl Min {
    fn upd(&mut self, num: i128, den: i128, cells: &[C], r: &Res) {
        if den <= 0 { return }
        if self.who.is_none() || num * self.den < self.num * den { self.num = num; self.den = den; self.who = Some((cells.to_vec(), r.clone())) }
    }
    fn merge(&mut self, o: &Min) { if let Some((c, r)) = &o.who { self.upd(o.num, o.den, c, r) } }
    fn val(&self) -> f64 { if self.den == 0 { f64::NAN } else { (self.num as f64 / self.den as f64).sqrt() } }
}
fn describe(cells: &[C], r: &Res) -> String {
    let pts = trace(cells).unwrap_or_default();
    format!("S^2 {} | rho^2 [{:.9},{:.9}]{} | G^2 [{:.9},{:.9}]{}{} | g^2 [{:.9},{:.9}]{} | G/rho in [{:.6},{:.6}] | S/G in [{:.6},{:.6}] | cyclic lattice squares {} (Q) 4*best^2 {} | poly {} | cells {:?}",
        r.s2, fq(r.lo2), fq(r.hi2), if r.lo2 == r.hi2 { " exact" } else { "" }, fq(r.mlo2), fq(r.mhi2), if r.mlo2 == r.mhi2 { " exact" } else { "" }, if r.mwit { "" } else { " (upper end = 4 rho_hi^2)" },
        fq(r.glo2), fq(r.ghi2), if r.glo2 == r.ghi2 { " exact" } else { "" },
        (r.mlo2 as f64 / r.hi2 as f64).sqrt(), (r.mhi2 as f64 / r.lo2 as f64).sqrt(),
        (r.s2 as f64 * (SC * SC) as f64 / r.mhi2 as f64).sqrt(), (r.s2 as f64 * (SC * SC) as f64 / r.mlo2.max(1) as f64).sqrt(),
        r.ncyc, r.q4, poly_string(&pts), normal(cells))
}

#[derive(Clone, Default)]
struct Stats {
    count: usize, v: [[usize; 3]; 6], gexact: usize, gwit: usize, hit: usize, cells: usize, hist: [usize; 21],
    min_r: Min, min_sg: Min, min_grho: Min, min_sg_small: Min, max_cells: usize,
    bad: Vec<(String, Vec<C>, Res)>, nbad: usize,
}
const NAMES: [&str; 6] = ["(R) S >= min(sqrt2 rho, G)", "(W) S >= G/sqrt2", "(T) Theorem B", "(O) G >= g", "(Q) a lattice cyclic square m-large at rho", "G <= (2/sqrt5) rho"];
impl Stats {
    fn add(&mut self, cells: &[C], r: &Res) {
        let sc2 = (SC as i128) * (SC as i128);
        let s = r.s2 as i128 * sc2;
        self.count += 1; self.cells += r.cells; self.max_cells = self.max_cells.max(r.cells);
        let v = verdicts(r);
        for k in 0..6 { self.v[k][v[k]] += 1 }
        if r.mlo2 == r.mhi2 { self.gexact += 1 }
        if r.mwit { self.gwit += 1 }
        if r.hit { self.hit += 1 }
        // histogram of G/rho by the upper end sqrt(mhi2/lo2), bins of 0.1, last bin >= 2
        let mut bin = 0; while bin < 20 { let t = (bin + 1) as i128; if (r.mhi2 as i128) * 100 < t * t * (r.lo2 as i128) { break } bin += 1 } self.hist[bin] += 1;
        let den_r = (2 * r.hi2 as i128).min(r.mhi2 as i128);
        self.min_r.upd(s, den_r, cells, r);
        self.min_sg.upd(s, r.mhi2 as i128, cells, r);
        self.min_grho.upd(r.mhi2 as i128, r.lo2 as i128, cells, r);
        if v[5] != 0 { self.min_sg_small.upd(s, r.mhi2 as i128, cells, r) }
        for k in 0..5 { if v[k] != 1 {
            self.nbad += 1;
            if self.bad.len() < 400 { self.bad.push((format!("{} {}", NAMES[k], if v[k] == 0 { if k == 4 { "NO LATTICE WITNESS" } else { "FAILS (PROVED)" } } else { "UNDECIDED" }), cells.to_vec(), r.clone())) }
        } }
    }
    fn merge(&mut self, o: &Stats) {
        self.count += o.count; self.cells += o.cells; self.max_cells = self.max_cells.max(o.max_cells);
        for k in 0..6 { for j in 0..3 { self.v[k][j] += o.v[k][j] } }
        self.gexact += o.gexact; self.gwit += o.gwit; self.hit += o.hit; self.nbad += o.nbad;
        for i in 0..21 { self.hist[i] += o.hist[i] }
        self.min_r.merge(&o.min_r); self.min_sg.merge(&o.min_sg); self.min_grho.merge(&o.min_grho); self.min_sg_small.merge(&o.min_sg_small);
        for b in &o.bad { if self.bad.len() < 400 { self.bad.push(b.clone()) } }
    }
    fn report(&self, out: &mut dyn Write) -> std::io::Result<()> {
        writeln!(out, "curves {}   verdicts [fails PROVED, holds PROVED, undecided]:", self.count)?;
        for k in 0..6 { writeln!(out, "  {:<45} {:?}{}", NAMES[k], self.v[k], if k == 4 { "   ('fails' = no LATTICE cyclic square is m-large: not a violation, family members untested)" } else if k == 5 { "   (here [no, yes, undecided])" } else { "" })?; }
        writeln!(out, "  G: exact (lo = hi) {}   upper end an explicit pair {}   cell budget hit {}   cells/curve {:.0} (max {})", self.gexact, self.gwit, self.hit, self.cells as f64 / self.count.max(1) as f64, self.max_cells)?;
        writeln!(out, "  histogram of G/rho (UPPER end sqrt(G_hi^2/rho_lo^2)), bins of 0.1 from 0, last >= 2: {:?}", self.hist)?;
        for (nm, mn) in [("min S/min(sqrt2 rho, G) (lower end: S / min(sqrt2 rho_hi, G_hi))", &self.min_r), ("min S/G (lower end S/G_hi)", &self.min_sg),
            ("min S/G (lower end) among curves NOT proved to have G > (2/sqrt5) rho", &self.min_sg_small), ("min G/rho (upper end G_hi/rho_lo)", &self.min_grho)] {
            if let Some((c, r)) = &mn.who { writeln!(out, "  {nm}: {:.9}  (ratio of squares {}/{})\n      {}", mn.val(), mn.num, mn.den, describe(c, r))?; }
        }
        writeln!(out, "  listed (verdict not 'holds' for R, W, T, O, Q): {} (first {} below)", self.nbad, self.bad.len().min(400))?;
        Ok(())
    }
}

fn grid_n(n: usize, threads: usize, dir: &str, budget: usize) -> Stats {
    if n <= 9 { return grid_small(n, threads, dir, budget) }
    let depth = 8.min(n.saturating_sub(1)).max(1);
    let t0 = std::time::Instant::now();
    let dummy = AtomicUsize::new(usize::MAX / 2);
    let mut dry = Split::new(n, depth, &dummy);
    dry.rec(0, &mut |_| {});
    let tasks = dry.counter;
    let next = AtomicUsize::new(0);
    let shared: Mutex<(Stats, u64, u64, u64, usize)> = Mutex::new((Stats::default(), 0, 0, 0, 0));
    let finished = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads { sc.spawn(|| {
            let (mut st, mut fixed, mut free, mut sum) = (Stats::default(), 0u64, 0u64, 0u64);
            let mut cb = |q: Option<&[C]>| match q {
                Some(p) => {
                    fixed += 1;
                    if trace(p).is_some() && is_canonical(p) {
                        let cells = normal(p);
                        free += 1; sum = sum.wrapping_add(fnv(&cells));
                        if let Some(pts) = trace(&cells) { let r = analyse(&cells, &pts, budget); st.add(&cells, &r) }
                    }
                }
                None => { if let Ok(mut g) = shared.lock() { g.0.merge(&st); g.1 += fixed; g.2 += free; g.3 = g.3.wrapping_add(sum); g.4 += 1 } st = Stats::default(); fixed = 0; free = 0; sum = 0; }
            };
            let mut sp = Split::new(n, depth, &next);
            sp.rec(0, &mut cb);
            finished.fetch_add(1, Ordering::Relaxed);
        }); }
        let mut last = 0u64;
        while finished.load(Ordering::Relaxed) < threads {
            std::thread::sleep(std::time::Duration::from_millis(500));
            let el = t0.elapsed().as_secs();
            if el >= last + 60 { last = el; if let Ok(g) = shared.lock() {
                let mut t: Vec<u8> = Vec::new();
                let _ = writeln!(t, "PARTIAL n = {n}: {} of {tasks} subtrees after {el} s (figures cover exactly those subtrees); fixed {} free {}", g.4, g.1, g.2);
                let _ = g.0.report(&mut t);
                let _ = std::fs::write(format!("{dir}/grid_n{n:02}_progress.txt"), t);
            } }
        }
    });
    let g = shared.into_inner().unwrap();
    let mut t: Vec<u8> = Vec::new();
    let _ = writeln!(t, "COMPLETE n = {n}: {} of {tasks} subtrees, {threads} threads, {:.1} s; fixed polyominoes {}, free hole-free with simple boundary {}, checksum {:016x}", g.4, t0.elapsed().as_secs_f64(), g.1, g.2, g.3);
    let _ = g.0.report(&mut t);
    for (why, c, r) in &g.0.bad { let _ = writeln!(t, "  LISTED {why}: {}", describe(c, r)); }
    let s = String::from_utf8_lossy(&t).to_string();
    print!("{s}");
    let _ = std::fs::write(format!("{dir}/grid_n{n:02}.txt"), &s);
    let _ = std::fs::remove_file(format!("{dir}/grid_n{n:02}_progress.txt"));
    g.0
}

/// Small n: plain enumeration into memory (the subtree split needs n > its cut depth).
fn grid_small(n: usize, threads: usize, dir: &str, budget: usize) -> Stats {
    let t0 = std::time::Instant::now();
    let (mut fixed, mut sum) = (0u64, 0u64);
    let mut reps: Vec<Vec<C>> = Vec::new();
    redelmeier(n, &mut |p: &[C]| { fixed += 1; if trace(p).is_some() && is_canonical(p) { let c = normal(p); sum = sum.wrapping_add(fnv(&c)); reps.push(c) } });
    let next = AtomicUsize::new(0);
    let total: Mutex<Stats> = Mutex::new(Stats::default());
    std::thread::scope(|sc| { for _ in 0..threads { sc.spawn(|| {
        let mut st = Stats::default();
        loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= reps.len() { break }
            if let Some(pts) = trace(&reps[i]) { let r = analyse(&reps[i], &pts, budget); st.add(&reps[i], &r) } }
        total.lock().unwrap().merge(&st);
    }); } });
    let st = total.into_inner().unwrap();
    let mut t: Vec<u8> = Vec::new();
    let _ = writeln!(t, "COMPLETE n = {n}: in-memory enumeration, {threads} threads, {:.1} s; fixed polyominoes {fixed}, free hole-free with simple boundary {}, checksum {sum:016x}", t0.elapsed().as_secs_f64(), reps.len());
    let _ = st.report(&mut t);
    for (why, c, r) in &st.bad { let _ = writeln!(t, "  LISTED {why}: {}", describe(c, r)); }
    let s = String::from_utf8_lossy(&t).to_string();
    print!("{s}");
    let _ = std::fs::write(format!("{dir}/grid_n{n:02}.txt"), &s);
    st
}

// ================================================================ rational enclosures (copied from midattack.rs)
fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt { let n = v.len(); let (p, r) = (&v[e], &v[(e + 1) % n]); (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1)) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
#[derive(Clone, Copy, PartialEq)]
enum Mode { A, M }
fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
fn reach2(v: &[Pt], mode: Mode, i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let ab = d2(&a, &b);
    let (c, h) = match mode { Mode::A => (a.clone(), ab.clone()), Mode::M => (mid(&a, &b), &ab / q(4)) };
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &c);
    fw.max(h.clone()).min(bw.max(h))
}
enum Outcome { Proved(u64), Better(usize, Q, usize, Q), Stuck(String) }
fn lower(v: &[Pt], mode: Mode, g_lo2: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo2.clone();
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Outcome::Stuck(format!("more than {max_cells} cells")); }
        let (a0, a1, b0, b1) = (point(v, i, &s0), point(v, i, &s1), point(v, j, &t0), point(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= g_lo2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (point(v, i, &sm), point(v, j, &tm));
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let (da, db) = (sqrt_up(&da2), sqrt_up(&db2));
        let ab2 = d2(&ac, &bc);
        let (fw, bw, end_up, mv) = match mode {
            Mode::A => { let (fw, bw) = arc_maxima(v, i, j, &ac); (fw, bw, sqrt_up(&ab2) + &db, da.clone()) }
            Mode::M => { let dm = (&da + &db) / &two; let (fw, bw) = arc_maxima(v, i, j, &mid(&ac, &bc)); (fw, bw, sqrt_up(&ab2) / &two + &dm, dm) }
        };
        if sqrt_up(&fw).max(end_up.clone()) + &mv < *rho_lo { continue }
        if sqrt_up(&bw).max(end_up) + &mv < *rho_lo { continue }
        if depth >= 70 {
            let h = if mode == Mode::A { ab2.clone() } else { &ab2 / q(4) };
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell ({i},{j}) undecided at depth {depth}: |a-b| ~ {:.9}, reach ~ {:.9}", f(&ab2).sqrt(), f(&r2).sqrt()));
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    Outcome::Proved(cells)
}
/// FLOATING POINT proposal only (grid + local refinement); returns exact dyadic parameters.
fn propose(v: &[Pt], mode: Mode, r: f64, per_edge: usize) -> Option<(f64, usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let reach = |i: usize, s: f64, j: usize, t: f64| -> (f64, f64) {
        let (a, b) = (pt(i, s), pt(j, t));
        let d = dd(a, b);
        let (c, h) = match mode { Mode::A => (a, d), Mode::M => (((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0), d / 2.0) };
        let (mut fw, mut bw) = (h, h);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], c)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        (d, fw.min(bw))
    };
    let mut best: Option<(f64, usize, f64, usize, f64)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (s, t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
            let (d, re) = reach(i, s, j, t);
            if d == 0.0 || best.map_or(false, |x| d >= x.0) { continue }
            if re >= r { best = Some((d, i, s, j, t)); }
        }}
    }}
    let (mut bd, i, mut s, j, mut t) = best?;
    let mut h = 2.0 / per_edge as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 {
            let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0);
            if !(0.0..=1.0).contains(&s2) || !(0.0..=1.0).contains(&t2) { continue }
            let (d, re) = reach(i, s2, j, t2);
            if re >= r && d > 0.0 && d < bd { bd = d; s = s2; t = t2; moved = true; }
        }}
        if !moved { h /= 4.0; }
    }
    let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
    Some((bd, i, ex(s), j, ex(t)))
}
struct Width { lo: Q, hi: Q, hi2: Q }
fn enclose(v: &[Pt], mode: Mode, rho_lo: &Q, rho_hi: &Q, eps: &Q, max_cells: u64) -> Result<Width, String> {
    let rho_hi2 = rho_hi * rho_hi;
    let mut got = None;
    for k in 0..6 {
        let r = f(rho_hi) * (1.0 + 1e-9 * 10f64.powi(k));
        if let Some((_, i, s, j, t)) = propose(v, mode, r, 64) {
            if reach2(v, mode, i, &s, j, &t) >= rho_hi2 && point(v, i, &s) != point(v, j, &t) { got = Some((i, s, j, t)); break }
        }
    }
    let (mut ei, mut s, mut ej, mut t) = got.ok_or("no certified upper-bound pair")?;
    let cap = match mode { Mode::A => rho_lo.clone(), Mode::M => q(2) * rho_lo };
    for _round in 0..400 {
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * &cap);
        match lower(v, mode, &(&g_lo * &g_lo), rho_lo, &rho_hi2, &g_hi2, max_cells) {
            Outcome::Proved(_) => return Ok(Width { lo: g_lo, hi: sqrt_up(&g_hi2), hi2: g_hi2 }),
            Outcome::Better(i2, s2, j2, t2) => { ei = i2; s = s2; ej = j2; t = t2; }
            Outcome::Stuck(w) => return Err(format!("lower bound NOT proved: {w}")),
        }
    }
    Err("kept finding better pairs".into())
}

// ================================================================ library polygons
struct LibRow { o_tie: bool, t: [f64; 4], n: usize, nsq: usize, fam: usize, ncyc: usize, s2: Q, rho: (Q, Q), g: Result<Width, String>, gm: Width, qbest2: Option<Q> }

/// Position of corner p on the boundary: e + t with p = v[e] + t (v[e+1] - v[e]).
fn position(v: &[Pt], e: usize, p: &Pt) -> Q {
    let n = v.len();
    let (a, b) = (&v[e], &v[(e + 1) % n]);
    let (dx, dy) = (&b.0 - &a.0, &b.1 - &a.1);
    let t = ((&p.0 - &a.0) * &dx + (&p.1 - &a.1) * &dy) / (&dx * &dx + &dy * &dy);
    let x = q(e as i64) + t;
    if x >= q(n as i64) { x - q(n as i64) } else { x }
}
/// (Q) value of the isolated cyclic squares: max over them of min_i max_{T_i} |x - m_i|^2.
fn q_value(v: &[Pt], sq: &doorways::exact::Squares) -> (usize, Option<Q>) {
    let n = v.len();
    let mut best: Option<Q> = None; let mut ncyc = 0;
    for s in &sq.squares {
        let pos: Vec<Q> = (0..4).map(|k| position(v, s.edges[k], &s.corners[k])).collect();
        let rel = |k: usize| { let d = &pos[k] - &pos[0]; if d.is_negative() { d + q(n as i64) } else { d } };
        let o = [rel(1), rel(2), rel(3)];
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        ncyc += 1;
        let mut worst: Option<Q> = None;
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let m = mid(&s.corners[a], &s.corners[b]);
            let mut mx = &s.side2 / q(4);
            // vertices strictly inside the forward arc from pos[a] to pos[b]
            let len = { let d = &pos[b] - &pos[a]; if d.is_negative() { d + q(n as i64) } else { d } };
            for k in 0..n {
                let d = { let d = q(k as i64) - &pos[a]; if d.is_negative() { d + q(n as i64) } else { d } };
                if d.is_positive() && d < len { mx = mx.max(d2(&v[k], &m)); }
            }
            worst = Some(match worst { None => mx, Some(w) => w.min(mx) });
        }
        if let Some(w) = worst { best = Some(match best { None => w, Some(b) => b.max(w) }); }
    }
    (ncyc, best)
}
fn lib_eval(v: &[Pt], eps: &Q, rho_eps: &Q, max_cells: u64, want_g: bool) -> Result<LibRow, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let c0 = std::time::Instant::now();
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).unwrap_or_else(Q::zero);
    let (ncyc, qbest2) = q_value(v, &sq);
    let t_sq = c0.elapsed().as_secs_f64();
    let lo2 = enclose_rho(v, rho_eps, 20_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let t_rho = c0.elapsed().as_secs_f64() - t_sq;
    let gm = enclose(v, Mode::M, &rho_lo, &rho_hi, eps, max_cells).map_err(|e| format!("G: {e}"))?;
    let t_gm = c0.elapsed().as_secs_f64() - t_sq - t_rho;
    let g = if want_g { enclose(v, Mode::A, &rho_lo, &rho_hi, eps, max_cells).map_err(|e| format!("g: {e}")) } else { Err("not computed".into()) };
    let t_g = c0.elapsed().as_secs_f64() - t_sq - t_rho - t_gm;
    Ok(LibRow { o_tie: false, t: [t_sq, t_rho, t_gm, t_g], n: v.len(), nsq: sq.squares.len(), fam: sq.families.len(), ncyc, s2, rho: (rho_lo, rho_hi), g, gm, qbest2 })
}
/// [R, W, T, O, Q, G<=(2/sqrt5)rho] three-state as in `verdicts`; S is a lower bound when families exist.
fn rat_sqrt(x: &Q) -> Option<Q> {
    if x.is_negative() { return None }
    let (a, b) = (x.numer().sqrt(), x.denom().sqrt());
    if &(&a * &a) == x.numer() && &(&b * &b) == x.denom() { Some(Q::new(a, b)) } else { None }
}
fn lib_verdicts(r: &LibRow) -> [usize; 6] {
    let (sl, sh) = (sqrt_down(&r.s2), sqrt_up(&r.s2));
    let exact_s = r.fam == 0;
    let s2 = &r.s2;
    let (rl, rh) = (&r.rho.0, &r.rho.1);
    let two = q(2);
    let rr = if *s2 >= &two * rh * rh || sl >= r.gm.hi { 1 } else if exact_s && *s2 < &two * rl * rl && sh < r.gm.lo { 0 } else { 2 };
    let w = if &two * s2 >= &r.gm.hi * &r.gm.hi || *s2 >= &two * rh * rh { 1 } else if exact_s && &two * s2 < &r.gm.lo * &r.gm.lo { 0 } else { 2 };
    let big = if q(5) * &r.gm.lo * &r.gm.lo > q(4) * rh * rh { 1 } else if q(5) * &r.gm.hi * &r.gm.hi <= q(4) * rl * rl { 0 } else { 2 };
    let t = if rr == 1 || big == 0 { 1 } else if rr == 0 && big == 1 { 0 } else { 2 };
    let o = if r.o_tie { 1 } else { match &r.g { Ok(g) => if r.gm.lo >= g.hi { 1 } else if r.gm.hi < g.lo { 0 } else { 2 }, Err(_) => 2 } };
    let qv = match &r.qbest2 { Some(b) if *b >= rh * rh => 1, Some(b) if *b < rl * rl && exact_s => 0, None if exact_s => 0, _ => 2 };
    [rr, w, t, o, qv, match big { 1 => 0, 0 => 1, _ => 2 }]
}

fn lib_run(list: &str, threads: usize, dir: &str, maxv: usize) {
    let files: Vec<String> = std::fs::read_to_string(list).unwrap_or_default().lines().map(|s| s.to_string()).filter(|s| !s.is_empty()).collect();
    // parse, dedupe by the exact vertex list
    let (mut unparsable, mut dup, mut toobig) = (0usize, 0usize, 0usize);
    let mut seen: HashMap<String, String> = HashMap::new();
    let mut items: Vec<(String, Vec<Pt>)> = Vec::new();
    for fname in &files {
        let body = std::fs::read_to_string(fname).unwrap_or_default();
        let Some(line) = body.lines().find(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')) else { unparsable += 1; continue };
        let line = line.rsplit('|').next().unwrap_or(line);
        let Ok(v) = parse_poly(line) else { unparsable += 1; continue };
        let key = v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";");
        if seen.contains_key(&key) { dup += 1; continue }
        seen.insert(key, fname.clone());
        if v.len() > maxv { toobig += 1; continue }
        items.push((fname.clone(), v));
    }
    items.sort_by_key(|x| x.1.len());
    let head = format!("library: {} files listed; unparsable {unparsable}; duplicates (same vertex list) {dup}; more than {maxv} vertices (NOT evaluated) {toobig}; evaluated {}", files.len(), items.len());
    println!("{head}");
    let envq = |k: &str, d: Q| std::env::var(k).ok().and_then(|x| doorways::exact::parse_q(&x).ok()).unwrap_or(d);
    let eps = envq("REFINED_EPS", Q::new(1.into(), 1000.into()));
    let eps1 = Q::new(1.into(), 100.into());
    let _caps = "cell caps: first pass 2e6, second pass 6e6, tie certificate 2e6, inradius 2e7";
    let re = envq("REFINED_RHOEPS", Q::new(1.into(), 100000.into()));
    let tag = std::env::var("REFINED_TAG").unwrap_or_default();
    println!("second-pass eps {eps}, rho-eps {re}");
    let next = AtomicUsize::new(0);
    let rows: Mutex<Vec<(usize, String, Result<LibRow, String>)>> = Mutex::new(Vec::new());
    let t0 = std::time::Instant::now();
    std::thread::scope(|sc| { for _ in 0..threads { sc.spawn(|| loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= items.len() { break }
        // first pass eps 1/100; a second pass with eps 1/1000 only where a verdict is undecided
        let mut r = lib_eval(&items[k].1, &eps1, &re, 2_000_000, true);
        let mut pass = 1;
        let mut tie_ok = false;
        if let Ok(x) = &r { let v = lib_verdicts(x); if v[..4].iter().any(|&z| z == 2) { pass = 2; let r2 = lib_eval(&items[k].1, &eps, &re, 6_000_000, true); if r2.is_ok() { r = r2 } } }
        // (O) tie (G and g enclosures overlap): candidate exact value L^2 = squared distance from a
        // vertex to an edge, inside g's enclosure.  If the pair (vertex, foot) qualifies for g
        // (exact reach from either end >= rho_hi) then g <= L; if no pair with |a-b|^2 < L^2
        // qualifies for G (branch and bound with the CLOSED rule FAR: distance >= L) then G >= L.
        if let Ok(x) = &mut r { if lib_verdicts(x)[3] == 2 { if let Ok(gw) = &x.g {
            let v = &items[k].1; let nv = v.len();
            let rho_hi2 = &x.rho.1 * &x.rho.1;
            let glo2 = &gw.lo * &gw.lo;
            let mut cands: Vec<(Q, usize, usize, Q)> = Vec::new();
            for kv in 0..nv { for e in 0..nv { if e == kv || (e + 1) % nv == kv { continue }
                let (a, b) = (&v[e], &v[(e + 1) % nv]);
                let (dx, dy) = (&b.0 - &a.0, &b.1 - &a.1);
                let t = (((&v[kv].0 - &a.0) * &dx + (&v[kv].1 - &a.1) * &dy) / (&dx * &dx + &dy * &dy)).max(Q::zero()).min(Q::one());
                let l2 = d2(&v[kv], &point(v, e, &t));
                if l2 >= glo2 && l2 <= gw.hi2 && l2 < q(4) * &x.rho.0 * &x.rho.0 { cands.push((l2, kv, e, t)); }
            } }
            cands.sort_by(|a, b| a.0.cmp(&b.0));
            for (l2, kv, e, t) in cands.into_iter().take(6) {
                let okg = reach2(v, Mode::A, kv, &Q::zero(), e, &t) >= rho_hi2 || reach2(v, Mode::A, e, &t, kv, &Q::zero()) >= rho_hi2;
                if !okg { continue }
                if let Outcome::Proved(_) = lower(v, Mode::M, &l2, &x.rho.0, &rho_hi2, &l2, 2_000_000) {
                    x.gm.lo = x.gm.lo.clone().max(sqrt_down(&l2)); // G >= L (stored rounded down; the verdict uses the exact comparison below)
                    tie_ok = true; x.o_tie = true; pass += 10; break;
                }
            }
        } } }
        let line = match &r { Ok(x) => format!("{}\tn {}\tpass {pass}\tsquares {:.1}s rho {:.1}s G {:.1}s g {:.1}s\tdone {:.0}s", items[k].0, x.n, x.t[0], x.t[1], x.t[2], x.t[3], t0.elapsed().as_secs_f64()), Err(e) => format!("{}\tERROR {e}", items[k].0) };
        eprintln!("{line}");
        rows.lock().unwrap().push((k, items[k].0.clone(), r));
    }); } });
    let mut rows = rows.into_inner().unwrap();
    rows.sort_by_key(|x| x.0);
    let mut out: Vec<u8> = Vec::new();
    let _ = writeln!(out, "{head}\neps 1/100 for g and G (second pass eps {eps} where a verdict R, W, T, O was undecided; cell caps 2e6 / 6e6, tie certificate 2e6, inradius 2e7; a cap reached = ERROR = undecided), rho-eps {re}; every number below is a PROVED enclosure (printed as decimals) or exact");
    let mut tally = [[0usize; 3]; 6];
    let (mut notsimple, mut errors, mut fams) = (0, 0, 0);
    let mut ratios: Vec<(f64, f64, String)> = Vec::new();
    let mut listed: Vec<String> = Vec::new();
    let _ = writeln!(out, "# ROW file n squares families cyclic S rho_lo rho_hi g_lo g_hi G_lo G_hi Qbest verdicts[R W T O Q small] (0 fails 1 holds 2 undecided; small: G<=(2/sqrt5)rho 1 yes)");
    for (_, name, r) in &rows {
        match r {
            Err(e) if e == "NOT SIMPLE" => { notsimple += 1; let _ = writeln!(out, "SKIP\t{name}\tNOT SIMPLE"); }
            Err(e) => { errors += 1; let _ = writeln!(out, "ERROR\t{name}\t{e}"); listed.push(format!("{name}: ERROR {e}")); }
            Ok(x) => {
                let v = lib_verdicts(x);
                for k in 0..6 { tally[k][v[k]] += 1 }
                if x.fam > 0 { fams += 1 }
                let lo_ratio = f(&sqrt_down(&x.s2)) / f(&x.gm.hi).min(1.41421357 * f(&x.rho.1));
                ratios.push((lo_ratio, f(&x.gm.lo) / f(&x.rho.1), name.clone()));
                let _ = writeln!(out, "ROW\t{name}\t{}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{}\t{:?}", x.n, x.nsq, x.fam, x.ncyc, f(&x.s2).sqrt(), f(&x.rho.0), f(&x.rho.1), x.g.as_ref().map_or(f64::NAN, |g| f(&g.lo)), x.g.as_ref().map_or(f64::NAN, |g| f(&g.hi)), f(&x.gm.lo), f(&x.gm.hi),
                    x.qbest2.as_ref().map_or("none".to_string(), |b| format!("{:.9}", f(b).sqrt())), v);
                for k in 0..5 { if v[k] != 1 { listed.push(format!("{name}: {} {}", NAMES[k], ["FAILS (PROVED)", "", "UNDECIDED"][v[k]])); } }
            }
        }
    }
    ratios.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let mut s: Vec<u8> = Vec::new();
    let _ = writeln!(s, "{head}");
    let _ = writeln!(s, "not simple {notsimple}; enclosure errors (undecided, listed) {errors}; evaluated {}; with sliding families (S lower bound only, (Q) list incomplete) {fams}", tally[0].iter().sum::<usize>());
    for k in 0..6 { let _ = writeln!(s, "  {:<45} [fails PROVED, holds PROVED, undecided] {:?}", NAMES[k], tally[k]); }
    let _ = writeln!(s, "  ((Q) 'fails' = no isolated cyclic square is m-large; with no families that is a proved failure of (Q) for this polygon)");
    let _ = writeln!(s, "ten smallest lower ends of S/min(sqrt2 rho, G) (decimal rendering of proved bounds):");
    for (a, b, n) in ratios.iter().take(10) { let _ = writeln!(s, "  {a:.6}   G/rho >= {b:.6}   {n}"); }
    let _ = writeln!(s, "listed ({}):", listed.len());
    for l in &listed { let _ = writeln!(s, "  {l}"); }
    print!("{}", String::from_utf8_lossy(&s));
    out.extend_from_slice(&s);
    let _ = std::fs::write(format!("{dir}/library{tag}.txt"), out);
}

// ================================================================ validation
fn validate(budget: usize) -> String {
    use doorways::selfcheck::{poly, rat, Checks, BOWTIE, DUMBBELL, TRI345};
    let mut c = Checks::new("refined");
    c.library();
    let (eps, re) = (rat(1, 1000), rat(1, 100000));
    // --- rational routines (copies of midattack/gapmid/gapx), known answers
    let cases: Vec<(&str, &str, Q, Q, Option<Q>)> = vec![
        ("triangle 3-4-5 (rho 1, g 3/5, G 2/3)", TRI345, rat(1, 1), rat(2, 3), Some(rat(3, 5))),
        ("square 2x2 (rho 1, G 2, S 2)", "0,0;2,0;2,2;0,2", rat(1, 1), rat(2, 1), None),
        ("dumbbell (rho 2, g = G = 1)", DUMBBELL, rat(2, 1), rat(1, 1), Some(rat(1, 1))),
    ];
    for (nm, txt, rho, gm, g) in cases {
        match lib_eval(&poly(txt), &eps, &re, 30_000_000, g.is_some()) {
            Ok(r) => {
                let ok = r.rho.0 <= rho && rho <= r.rho.1 && r.gm.lo <= gm && gm <= r.gm.hi && g.as_ref().map_or(true, |g| r.g.as_ref().map_or(false, |w| w.lo <= *g && *g <= w.hi));
                c.case(&format!("library routine: {nm}"), "rho, G (and g) inside the proved enclosures", &format!("rho [{:.6},{:.6}] G [{:.6},{:.6}] g [{:.6},{:.6}]", f(&r.rho.0), f(&r.rho.1), f(&r.gm.lo), f(&r.gm.hi), r.g.as_ref().map_or(f64::NAN, |w| f(&w.lo)), r.g.as_ref().map_or(f64::NAN, |w| f(&w.hi))), ok);
                if nm.starts_with("square") { c.case("2x2 square: S^2 = 4, (R), (W), (T) hold, (Q) holds (the square itself: T_i has the far corners at distance sqrt5 > 1 from m_i); (O) undecided (g not computed)", "verdicts [1,1,1,2,1,..]", &format!("S^2 {} verdicts {:?}", r.s2, lib_verdicts(&r)), r.s2 == rat(4, 1) && lib_verdicts(&r)[..5] == [1, 1, 1, 2, 1]); }
            }
            Err(e) => c.case(nm, "enclosures", &format!("error {e}"), false),
        }
    }
    match lib_eval(&poly(BOWTIE), &eps, &re, 1_000_000, false) {
        Err(e) => c.case("NEGATIVE bow-tie (not simple: must be refused)", "error NOT SIMPLE", &format!("error {e}"), e == "NOT SIMPLE"),
        Ok(_) => c.case("NEGATIVE bow-tie", "refused", "evaluated", false),
    }
    // NEGATIVE verdict: a fabricated row with S below G and below sqrt2 rho must be reported as a proved failure.
    let fake = LibRow { o_tie: false, t: [0.0; 4], n: 4, nsq: 1, fam: 0, ncyc: 1, s2: rat(1, 1), rho: (rat(1, 1), rat(1, 1)), g: Ok(Width { lo: rat(1, 2), hi: rat(1, 2), hi2: rat(1, 4) }), gm: Width { lo: rat(3, 2), hi: rat(3, 2), hi2: rat(9, 4) }, qbest2: Some(rat(1, 4)) };
    c.case("NEGATIVE fabricated row S = 1, rho = 1, G = 3/2 (> 2/sqrt5), g = 1/2", "R, W, T fail; O holds; Q fails", &format!("{:?}", lib_verdicts(&fake)), lib_verdicts(&fake)[..5] == [0, 0, 0, 1, 0]);
    // --- grid routine: hand cases
    let sc2 = SC * SC;
    let grid = |cells: Vec<C>| { let pts = trace(&cells).unwrap_or_default(); analyse(&cells, &pts, budget) };
    let r = grid(vec![(0, 0)]);
    c.case("grid unit square: rho 1/2, G = 1 = 2 rho (Thales: corner pairs have reach |a-b|/2), S 1", "G^2 = 1 exact, rho^2 = 1/4, S^2 = 1", &format!("G^2 [{},{}] rho^2 [{},{}] S^2 {}", fq(r.mlo2), fq(r.mhi2), fq(r.lo2), fq(r.hi2), r.s2), r.mhi2 == sc2 && r.mlo2 == sc2 && r.lo2 == sc2 / 4 && r.s2 == 1);
    let r = grid(vec![(0, 0), (1, 0), (0, 1), (1, 1)]);
    c.case("grid 2x2 square: G = 2, rho = 1, S = 2", "G^2 in an enclosure containing 4 with explicit upper pair, S^2 = 4", &format!("G^2 [{:.9},{:.9}] wit {} S^2 {}", fq(r.mlo2), fq(r.mhi2), r.mwit, r.s2), r.mlo2 <= 4 * sc2 && r.mhi2 >= 4 * sc2 && r.mhi2 - r.mlo2 < sc2 / 1000 && r.s2 == 4);
    c.case("NEGATIVE grid 2x2 square: the G enclosure excludes 1.9 and 2.1", "1.9^2 < G_lo^2, G_hi^2 < 2.1^2", &format!("[{:.9},{:.9}]", fq(r.mlo2), fq(r.mhi2)), (r.mlo2 as f64) > 3.61 * sc2 as f64 && (r.mhi2 as f64) < 4.41 * sc2 as f64);
    let r = grid(vec![(0, 0), (1, 0), (2, 0)]);
    c.case("grid 3x1 rectangle: rho 1/2, G = 1 (opposite long sides)", "G^2 = 1", &format!("[{:.9},{:.9}]", fq(r.mlo2), fq(r.mhi2)), r.mhi2 == sc2 && r.mlo2 > sc2 - sc2 / 100000);
    // grid dumbbell: two 3x3 rooms joined by a corridor of width 1 and length 2: G = g = 1 expected (corridor walls)
    let mut db: Vec<C> = Vec::new();
    for x in 0..3 { for y in 0..3 { db.push((x, y)); db.push((x + 5, y)); } }
    db.push((3, 1)); db.push((4, 1));
    let r = grid(db.clone());
    c.case("grid dumbbell (3x3 rooms, corridor 1 x 2): rho 3/2, G = g = 1", "G^2 and g^2 enclosures contain 1", &format!("rho^2 [{},{}] G^2 [{:.9},{:.9}] g^2 [{:.9},{:.9}]", fq(r.lo2), fq(r.hi2), fq(r.mlo2), fq(r.mhi2), fq(r.glo2), fq(r.ghi2)),
        r.lo2 == 9 * sc2 / 4 && r.mlo2 <= sc2 && sc2 <= r.mhi2 && r.glo2 <= sc2 && sc2 <= r.ghi2);
    // --- grid routine against the rational routine (small sample here; `refined crosscheck` runs the large one)
    let per_n: usize = std::env::var("REFINED_XCHECK").ok().and_then(|x| x.parse().ok()).unwrap_or(6);
    let (tot, ok, undec, worst, lines) = crosscheck(per_n, 8, budget);
    for l in lines.iter().take(10) { println!("  {l}"); }
    c.case(&format!("grid routines (G, rho, S, Q) against the rational routines (gapmid logic, exact::enclose_rho, exact::inscribed_squares) on {tot} grid curves, n = 4..12, {per_n} per n"),
        "no disagreement (G and rho enclosures intersect; S equal when no family; (Q) verdicts agree where both decided)", &format!("{} disagreements, {undec} rational enclosures not obtained within the cell cap; largest |G_hi(rational) - G_hi(grid)| {worst:.2e}", tot - ok - undec), tot == ok + undec && (ok > 0 || per_n == 0));
    c.finish()
}

/// Grid routines against the rational routines on `per_n` evenly spaced curves for each n = 4..=12.
/// Returns (total, agreeing, rational undecided, largest |G_hi difference|, disagreement lines).
fn crosscheck(per_n: usize, threads: usize, budget: usize) -> (usize, usize, usize, f64, Vec<String>) {
    let mut work: Vec<(usize, Vec<C>)> = Vec::new();
    for n in 4..=12usize {
        let mut reps = Vec::new();
        redelmeier(n, &mut |p: &[C]| { if trace(p).is_some() && is_canonical(p) { reps.push(normal(p)) } });
        let step = (reps.len() / per_n.max(1)).max(1);
        for cells in reps.iter().step_by(step).take(per_n) { work.push((n, cells.clone())) }
    }
    let eps = Q::new(1.into(), 100.into());
    let re = Q::new(1.into(), 100000.into());
    let next = AtomicUsize::new(0);
    let out: Mutex<(usize, usize, usize, f64, Vec<String>)> = Mutex::new((0, 0, 0, 0.0, Vec::new()));
    std::thread::scope(|sc| { for _ in 0..threads { sc.spawn(|| loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= work.len() { break }
        let (n, cells) = (&work[k].0, &work[k].1);
        let pts = trace(cells).unwrap_or_default();
        let r = analyse(cells, &pts, budget);
        let v = parse_poly(&poly_string(&pts)).unwrap_or_default();
        let res = lib_eval(&v, &eps, &re, 20_000_000, false);
        let mut o = out.lock().unwrap();
        o.0 += 1;
        match res {
            Ok(x) => {
                let sc2q = Q::from_integer((SC * SC).into());
                let (glo, ghi) = (Q::from_integer(r.mlo2.into()) / &sc2q, Q::from_integer(r.mhi2.into()) / &sc2q);
                let meet = glo <= &x.gm.hi * &x.gm.hi && &x.gm.lo * &x.gm.lo <= ghi;
                let rmeet = Q::from_integer(r.lo2.into()) / &sc2q <= &x.rho.1 * &x.rho.1 && &x.rho.0 * &x.rho.0 <= Q::from_integer(r.hi2.into()) / &sc2q;
                let sok = x.fam > 0 || Q::from_integer(r.s2.into()) == x.s2;
                let (qg, ql) = (verdicts(&r)[4], lib_verdicts(&x)[4]);
                let qok = x.fam > 0 || qg == 2 || ql == 2 || qg == ql;
                o.3 = o.3.max((f(&x.gm.hi) - fq(r.mhi2).sqrt()).abs());
                if meet && rmeet && sok && qok { o.1 += 1 } else { o.4.push(format!("DISAGREE n {n} {:?}: G grid [{:.9},{:.9}] rational [{:.9},{:.9}] rho ok {rmeet} S ok {sok} Q ok {qok} ({qg} vs {ql})", cells, fq(r.mlo2).sqrt(), fq(r.mhi2).sqrt(), f(&x.gm.lo), f(&x.gm.hi))); }
            }
            Err(e) => { o.2 += 1; o.4.push(format!("rational routine gave no enclosure (n {n}, {:?}): {e}", cells)); }
        }
    }); } });
    out.into_inner().unwrap()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let budget = 2_000_000usize;
    match a.get(1).map(String::as_str) {
        Some("crosscheck") => {
            let per_n: usize = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(40);
            let threads: usize = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(8);
            let t0 = std::time::Instant::now();
            let (tot, ok, undec, worst, lines) = crosscheck(per_n, threads, budget);
            let mut t = format!("crosscheck: grid routines (integer, this program) against the rational routines (copies of midattack/gapmid enclose, exact::enclose_rho, exact::inscribed_squares; eps 1/100) on {tot} grid curves, {per_n} evenly spaced curves per n = 4..12; {:.0} s\n", t0.elapsed().as_secs_f64());
            t += &format!("agree {ok}; disagree {}; rational enclosure not obtained (cell cap) {undec}; largest |G_hi rational - G_hi grid| {worst:.3e}\n", tot - ok - undec);
            for l in &lines { t += &format!("  {l}\n"); }
            print!("{t}");
            if let Some(d) = a.get(4) { let _ = std::fs::write(format!("{d}/crosscheck.txt"), t); }
        }
        Some("validate") => { let s = validate(budget); if let Some(d) = a.get(2) { let _ = std::fs::write(format!("{d}/validation.txt"), s); } }
        Some("grid") => {
            let nmin: usize = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
            let nmax: usize = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(8);
            let threads: usize = a.get(4).and_then(|s| s.parse().ok()).unwrap_or(8);
            let dir = a.get(5).cloned().unwrap_or_else(|| ".".into());
            let v = validate(budget);
            let _ = std::fs::write(format!("{dir}/validation_grid.txt"), v);
            let mut all = Stats::default();
            for n in nmin..=nmax {
                let st = grid_n(n, threads, &dir, budget);
                all.merge(&st);
                let mut t: Vec<u8> = Vec::new();
                let _ = writeln!(t, "TOTAL n = {nmin}..{n}");
                let _ = all.report(&mut t);
                let _ = std::fs::write(format!("{dir}/grid_total.txt"), &t);
            }
        }
        Some("lib") => {
            let threads: usize = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(2);
            let dir = a.get(4).cloned().unwrap_or_else(|| ".".into());
            let maxv: usize = a.get(5).and_then(|s| s.parse().ok()).unwrap_or(40);
            let v = validate(budget);
            let _ = std::fs::write(format!("{dir}/validation_lib.txt"), v);
            lib_run(&a[2], threads, &dir, maxv);
        }
        _ => println!("usage: refined validate [DIR] | grid NMIN NMAX THREADS OUTDIR | lib LISTFILE THREADS OUTDIR [MAXVERT]"),
    }
}
