//! margcert: CERT(P), the "no marginal pair" certificate of Theorem N (referee report on
//! drafts/open-case-deformation.md, section 6), or an exact certificate that a marginal pair exists.
//!
//!   reachm(a, b) = min over the two boundary arcs from a to b of max_{x in arc} |x - m|, m = (a+b)/2.
//!   CERT(P): for all a != b on the boundary with |a - b|^2 <= (4/5) rho_hi^2:
//!            reachm(a, b) < rho_lo  or  reachm(a, b) > rho_hi,
//!   where rho_lo <= rho <= rho_hi is a PROVED enclosure (exact::enclose_rho).
//!
//! PROOF of CERT: branch and bound over cells [s0,s1] x [t0,t1] of pairs of edges (i < j; reachm is
//! symmetric).  The cell quantities are evaluated in INTERVAL arithmetic: f64 with outward rounding
//! (next_down / next_up) after every operation, inputs enclosed by floats checked exactly against
//! the rationals (IEEE operations are correctly rounded, so every interval contains the true value).
//! A cell is closed by
//!   FAR   lower bound of the distance of the two sub-segments^2 > (4/5) rho_hi^2,
//!   LOW   for ONE arc: max(corners |v - m_c|, |a_c - b_c|/2 + dm) + dm < rho_lo
//!         (m moves by at most dm = (|a - a_c| + |b - b_c|)/2 in the cell; the far point of a
//!         polygonal arc from m is a corner or an end, at distance |a - b|/2),
//!   HIGH  for BOTH arcs: max corners |v - m_c| - dm > rho_hi (corners of the arc lie on the
//!         arc for every pair of the cell).
//! Pairs on one edge: reachm = |a - b|/2 <= rho_hi/sqrt5 < rho_lo, checked once: 5 rho_lo^2 > rho_hi^2.
//! A cell open at the depth limit stops the proof: UNDECIDED (never guessed).
//!
//! FAILURE certificate (a marginal pair exists), exact rationals: two pairs (a0,b0), (a1,b1) on the
//! same two edges, |a_k - b_k|^2 <= (4/5) rho_lo^2, reachm(a0,b0)^2 < rho_lo^2,
//! reachm(a1,b1)^2 > rho_hi^2, and a - b != 0 on the straight segment between them in the
//! parameters.  On that segment a - b is affine, so |a - b|^2 is convex and stays <= (4/5) rho_lo^2;
//! reachm is continuous on pairs of distinct points, so some pair on it has reachm = rho and
//! |a - b| <= (2/sqrt5) rho_lo <= (2/sqrt5) rho: a marginal pair.  Candidates are proposed in
//! floating point (grid, local windows around an undecided cell) and decided exactly.
//!
//! Classification of a marginal pair (exact tests on a pair found by exact bisection on the
//! certificate segment, reachm^2 just above rho_hi^2 or inside the band): is the open chord in the
//! interior, in the exterior, or neither; the short arc (the one realising reachm) and the
//! inradius r_p of the polygon "short arc + chord" (enclose_rho, eps 1/1000).  Kinds:
//!   (i)   chord inside, 2 r_p > (6/5) d proved: a room behind a doorway / a passage;
//!   (iii) chord inside, 2 r_p <= (6/5) d proved: a finger or wedge (piece no wider than the chord);
//!   (ii)  chord in the exterior: across a thin exterior wall (or exterior wedge, fin);
//!   (iv)  other (chord meets the boundary, piece not simple, borderline).
//!
//! Census (--census): exact count of cyclic squares, m-large / confined at rho (as mcensus,
//! own code): FT_i = max(side^2/4, |v - m_i|^2 for corners v strictly inside T_i).
//!
//!   margcert --validate
//!   margcert --list FILE [--threads 4] [--max-cells 20000000]   (lines "name|polygon" or a path)
//!   margcert --census FILE...                                    (.poly files)
//! Validation first; exit code 1 if it fails.
use doorways::exact::{enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, sqrt_down, sqrt_up, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{One, Signed, Zero};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }

/// Corners of the forward arc (v[i+1..=j]) and of the backward arc (v[i], v[i-1], ..., v[j+1]), i != j.
fn arc_corners(n: usize, i: usize, j: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut fw, mut bw) = (vec![], vec![]);
    let mut k = (i + 1) % n;
    loop { fw.push(k); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw.push(k); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
/// (largest squared distance from c to the corners of the forward arc, same for backward) (copied from gapmid).
fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let (fwc, bwc) = arc_corners(v.len(), i, j);
    let fw = fwc.iter().map(|&k| d2(&v[k], c)).max().unwrap_or_else(Q::zero);
    let bw = bwc.iter().map(|&k| d2(&v[k], c)).max().unwrap_or_else(Q::zero);
    (fw, bw)
}
/// reachm(a, b)^2, exactly (as gapmid).
fn reachm2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let h = d2(&a, &b) / q(4);
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &mid(&a, &b));
    fw.max(h.clone()).min(bw.max(h))
}

// ------------------------------------------------------------------ interval arithmetic
#[derive(Clone, Copy, Debug)]
struct I { lo: f64, hi: f64 }
fn dn(x: f64) -> f64 { x.next_down() }
fn up(x: f64) -> f64 { x.next_up() }
impl I {
    fn c(x: f64) -> I { I { lo: x, hi: x } }
    fn add(self, o: I) -> I { I { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) } }
    fn sub(self, o: I) -> I { I { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) } }
    fn mul(self, o: I) -> I {
        let p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        I { lo: dn(p.iter().cloned().fold(f64::INFINITY, f64::min)), hi: up(p.iter().cloned().fold(f64::NEG_INFINITY, f64::max)) }
    }
    fn sq(self) -> I {
        if self.lo >= 0.0 { I { lo: dn(self.lo * self.lo).max(0.0), hi: up(self.hi * self.hi) } }
        else if self.hi <= 0.0 { I { lo: dn(self.hi * self.hi).max(0.0), hi: up(self.lo * self.lo) } }
        else { I { lo: 0.0, hi: up((self.lo * self.lo).max(self.hi * self.hi)) } }
    }
}
type IP = (I, I);
fn isub(a: IP, b: IP) -> IP { (a.0.sub(b.0), a.1.sub(b.1)) }
fn inorm2(a: IP) -> I { a.0.sq().add(a.1.sq()) }
/// A float interval that contains the rational x (checked exactly).
fn qi(x: &Q) -> I {
    let g = f(x);
    let (mut lo, mut hi) = (g, g);
    while Q::from_float(lo).map_or(true, |r| r > *x) { lo = dn(lo) }
    while Q::from_float(hi).map_or(true, |r| r < *x) { hi = up(hi) }
    I { lo, hi }
}
fn sqrt_hi(x: f64) -> f64 { up(x.max(0.0).sqrt()) }
fn sqrt_lo(x: f64) -> f64 { dn(x.max(0.0).sqrt()).max(0.0) }
/// Lower bound of the squared distance from p to the segment [a, b].
fn ps_lo(p: IP, a: IP, b: IP) -> f64 {
    let w = isub(p, a);
    let d = isub(b, a);
    let dt = w.0.mul(d.0).add(w.1.mul(d.1));
    let len2 = inorm2(d);
    if dt.hi <= 0.0 { return inorm2(w).lo.max(0.0) }
    if dt.lo >= len2.hi { return inorm2(isub(p, b)).lo.max(0.0) }
    let cr = w.0.mul(d.1).sub(w.1.mul(d.0)).sq();
    if len2.hi <= 0.0 { return 0.0 }
    dn(cr.lo / len2.hi).max(0.0)
}

struct Pre { n: usize, vx: Vec<IP>, ex: Vec<IP>, len_up: Vec<f64>, rlo: f64, rhi: f64, far2: f64, fw: Vec<Vec<Vec<usize>>>, bw: Vec<Vec<Vec<usize>>> }
fn prepare(v: &[Pt], rho_lo: &Q, rho_hi: &Q) -> Pre {
    let n = v.len();
    let vx: Vec<IP> = v.iter().map(|p| (qi(&p.0), qi(&p.1))).collect();
    let ex: Vec<IP> = (0..n).map(|k| isub(vx[(k + 1) % n], vx[k])).collect();
    let len_up = ex.iter().map(|e| sqrt_hi(inorm2(*e).hi)).collect();
    let far2 = qi(&(rho_hi * rho_hi * rat(4, 5))).hi;
    let (mut fw, mut bw) = (vec![vec![vec![]; n]; n], vec![vec![vec![]; n]; n]);
    for i in 0..n { for j in 0..n { if i != j { let (a, b) = arc_corners(n, i, j); fw[i][j] = a; bw[i][j] = b; } } }
    Pre { n, vx, ex, len_up, rlo: qi(rho_lo).lo, rhi: qi(rho_hi).hi, far2, fw, bw }
}
fn ipt(p: &Pre, e: usize, s: f64) -> IP { let sc = I::c(s); (p.vx[e].0.add(sc.mul(p.ex[e].0)), p.vx[e].1.add(sc.mul(p.ex[e].1))) }

#[derive(Debug)]
enum BB { Proved { cells: u64, deepest: u32 }, Open { i: usize, j: usize, s0: f64, s1: f64, t0: f64, t1: f64, cells: u64 }, Budget { cells: u64 } }

fn bnb(p: &Pre, max_depth: u32, max_cells: u64) -> BB {
    let n = p.n;
    if n < 3 { return BB::Budget { cells: 0 } } // not a polygon: never "proved"
    let mut stack: Vec<(usize, usize, f64, f64, f64, f64, u32)> = vec![];
    for i in 0..n { for j in i + 1..n { stack.push((i, j, 0.0, 1.0, 0.0, 1.0, 0)); } }
    let (mut cells, mut deepest) = (0u64, 0u32);
    while let Some((i, j, s0, s1, t0, t1, depth)) = stack.pop() {
        cells += 1;
        deepest = deepest.max(depth);
        if cells > max_cells { return BB::Budget { cells } }
        let (a0, a1, b0, b1) = (ipt(p, i, s0), ipt(p, i, s1), ipt(p, j, t0), ipt(p, j, t1));
        let far = ps_lo(a0, b0, b1).min(ps_lo(a1, b0, b1)).min(ps_lo(b0, a0, a1)).min(ps_lo(b1, a0, a1));
        if far > p.far2 { continue }
        let (sm, tm) = ((s0 + s1) * 0.5, (t0 + t1) * 0.5);
        let (ac, bc) = (ipt(p, i, sm), ipt(p, j, tm));
        let h = I::c(0.5);
        let mc = (ac.0.add(bc.0).mul(h), ac.1.add(bc.1).mul(h));
        let da = up((0.5 * (s1 - s0)) * p.len_up[i]);
        let db = up((0.5 * (t1 - t0)) * p.len_up[j]);
        let dm = up(da + db) * 0.5;
        let mut r = [(0.0f64, 0.0f64); 2];
        for (k, list) in [&p.fw[i][j], &p.bw[i][j]].into_iter().enumerate() {
            for &c in list.iter() { let x = inorm2(isub(p.vx[c], mc)); r[k].0 = r[k].0.max(x.lo); r[k].1 = r[k].1.max(x.hi); }
        }
        let half_hi = up(sqrt_hi(inorm2(isub(ac, bc)).hi) * 0.5 + dm);
        let low = |hi2: f64| up(sqrt_hi(hi2).max(half_hi) + dm) < p.rlo;
        if low(r[0].1) || low(r[1].1) { continue }
        let high = |lo2: f64| dn(sqrt_lo(lo2) - dm) > p.rhi;
        if high(r[0].0) && high(r[1].0) { continue }
        if depth >= max_depth { return BB::Open { i, j, s0, s1, t0, t1, cells } }
        if da >= db {
            stack.push((i, j, s0, sm, t0, t1, depth + 1));
            stack.push((i, j, sm, s1, t0, t1, depth + 1));
        } else {
            stack.push((i, j, s0, s1, t0, tm, depth + 1));
            stack.push((i, j, s0, s1, tm, t1, depth + 1));
        }
    }
    BB::Proved { cells, deepest }
}

// ------------------------------------------------------------------ failure certificate
#[derive(Clone, Debug)]
struct Cert { i: usize, j: usize, sl: Q, tl: Q, sh: Q, th: Q }

fn adjacent(n: usize, i: usize, j: usize) -> bool { (i + 1) % n == j || (j + 1) % n == i }

/// Exact check of a failure certificate; Err names the condition that fails.
fn verify_cert(v: &[Pt], c: &Cert, rho_lo: &Q, rho_hi: &Q) -> Result<(), String> {
    let n = v.len();
    if c.i == c.j { return Err("one edge".into()) }
    for x in [&c.sl, &c.tl, &c.sh, &c.th] { if x.is_negative() || *x > Q::one() { return Err("parameter outside [0,1]".into()) } }
    let bound = rho_lo * rho_lo * rat(4, 5);
    let (al, bl, ah, bh) = (point(v, c.i, &c.sl), point(v, c.j, &c.tl), point(v, c.i, &c.sh), point(v, c.j, &c.th));
    if d2(&al, &bl) > bound { return Err("low pair too long".into()) }
    if d2(&ah, &bh) > bound { return Err("high pair too long".into()) }
    if reachm2(v, c.i, &c.sl, c.j, &c.tl) >= rho_lo * rho_lo { return Err("low pair not below rho_lo".into()) }
    if reachm2(v, c.i, &c.sh, c.j, &c.th) <= rho_hi * rho_hi { return Err("high pair not above rho_hi".into()) }
    if adjacent(n, c.i, c.j) {
        let (w0, w1) = (sub(&al, &bl), sub(&ah, &bh));
        if w0.0.is_zero() && w0.1.is_zero() || w1.0.is_zero() && w1.1.is_zero() { return Err("a = b at an end".into()) }
        if cross(&w0, &w1).is_zero() && dot(&w0, &w1).is_negative() { return Err("a = b on the path".into()) }
    }
    Ok(())
}

/// Float evaluation (proposal only): (|a-b|^2, reachm).
fn reach_f(vf: &[(f64, f64)], i: usize, s: f64, j: usize, t: f64, fwc: &[usize], bwc: &[usize]) -> (f64, f64) {
    let n = vf.len();
    let pt = |e: usize, u: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + u * (r.0 - p.0), p.1 + u * (r.1 - p.1)) };
    let (a, b) = (pt(i, s), pt(j, t));
    let dd = (a.0 - b.0).powi(2) + (a.1 - b.1).powi(2);
    let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
    let mx = |l: &[usize]| l.iter().map(|&k| (vf[k].0 - m.0).powi(2) + (vf[k].1 - m.1).powi(2)).fold(dd / 4.0, f64::max);
    (dd, mx(fwc).min(mx(bwc)).sqrt())
}

struct Ctx { v: Vec<Pt>, vf: Vec<(f64, f64)>, rho_lo: Q, rho_hi: Q, rlo_f: f64, rhi_f: f64, bound_f: f64 }
impl Ctx {
    fn new(v: &[Pt], rho_lo: &Q, rho_hi: &Q) -> Ctx {
        let (rlo_f, rhi_f) = (f(rho_lo), f(rho_hi));
        Ctx { v: v.to_vec(), vf: v.iter().map(|p| (f(&p.0), f(&p.1))).collect(), rho_lo: rho_lo.clone(), rho_hi: rho_hi.clone(), rlo_f, rhi_f, bound_f: 0.8 * rlo_f * rlo_f * (1.0 - 1e-9) }
    }
    /// Candidates (s, t, |a-b|^2) on edges (i, j) at the given float parameters: low list, high list.
    fn sample(&self, i: usize, j: usize, ss: &[f64], ts: &[f64]) -> (Vec<(f64, f64, f64)>, Vec<(f64, f64, f64)>) {
        let (fwc, bwc) = arc_corners(self.v.len(), i, j);
        let (mut lo, mut hi) = (vec![], vec![]);
        for &s in ss { for &t in ts {
            let (dd, r) = reach_f(&self.vf, i, s, j, t, &fwc, &bwc);
            if dd <= 0.0 || dd > self.bound_f { continue }
            if r < self.rlo_f * (1.0 - 1e-9) { lo.push((s, t, dd)) } else if r > self.rhi_f * (1.0 + 1e-9) { hi.push((s, t, dd)) }
        }}
        lo.sort_by(|a, b| a.2.partial_cmp(&b.2).unwrap());
        hi.sort_by(|a, b| a.2.partial_cmp(&b.2).unwrap());
        (lo, hi)
    }
    fn try_lists(&self, i: usize, j: usize, lo: &[(f64, f64, f64)], hi: &[(f64, f64, f64)]) -> Option<Cert> {
        let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
        let pick = |l: &[(f64, f64, f64)]| -> Vec<(f64, f64, f64)> { let k = l.len(); let mut o: Vec<_> = l.iter().take(3).cloned().collect(); if k > 3 { o.push(l[k / 2]); o.push(l[k - 1]); } o };
        for h in pick(hi) { for l in pick(lo) {
            let c = Cert { i, j, sl: ex(l.0), tl: ex(l.1), sh: ex(h.0), th: ex(h.1) };
            if verify_cert(&self.v, &c, &self.rho_lo, &self.rho_hi).is_ok() { return Some(c) }
        }}
        None
    }
    /// Grid search over all edge pairs; returns every edge pair with an exact certificate.
    fn grid(&self, nper: usize) -> Vec<Cert> {
        let n = self.v.len();
        let g: Vec<f64> = (0..=nper).map(|k| k as f64 / nper as f64).collect();
        let mut out = vec![];
        for i in 0..n { for j in i + 1..n {
            let (lo, hi) = self.sample(i, j, &g, &g);
            if hi.is_empty() || lo.is_empty() { continue }
            if let Some(c) = self.try_lists(i, j, &lo, &hi) { out.push(c) }
        }}
        out
    }
    /// Expanding windows around a cell.
    fn around(&self, i: usize, j: usize, sc: f64, tc: f64) -> Option<Cert> {
        let mut w = 1.0f64 / (1u64 << 30) as f64;
        while w <= 2.0 {
            let ss: Vec<f64> = (-8..=8).map(|k| (sc + w * k as f64 / 8.0).clamp(0.0, 1.0)).collect();
            let ts: Vec<f64> = (-8..=8).map(|k| (tc + w * k as f64 / 8.0).clamp(0.0, 1.0)).collect();
            let (lo, hi) = self.sample(i, j, &ss, &ts);
            if !lo.is_empty() && !hi.is_empty() { if let Some(c) = self.try_lists(i, j, &lo, &hi) { return Some(c) } }
            w *= 4.0;
        }
        None
    }
}

// ------------------------------------------------------------------ classification
#[derive(Debug, PartialEq)]
enum Chord { Inside, Outside, InsideTouching, OutsideTouching, Mixed }
/// Exact: where the open chord (a, b) lies.  The chord is cut at every parameter where it meets
/// the boundary (crossings, vertices, ends of collinear overlaps); each open piece is tested at
/// its midpoint: inside, outside, or on the boundary (collinear with an edge).
fn chord_status(v: &[Pt], a: &Pt, b: &Pt) -> Chord {
    let n = v.len();
    let r = sub(b, a);
    let rr = dot(&r, &r);
    let mut lams: Vec<Q> = vec![Q::zero(), Q::one()];
    let mut touch = false;
    for e in 0..n {
        let (q0, q1) = (&v[e], &v[(e + 1) % n]);
        let s = sub(q1, q0);
        let den = cross(&r, &s);
        let w = sub(q0, a);
        if den.is_zero() {
            if cross(&w, &r).is_zero() {
                for l in [dot(&w, &r) / &rr, dot(&sub(q1, a), &r) / &rr] { if l.is_positive() && l < Q::one() { lams.push(l) } }
            }
            continue;
        }
        let lam = cross(&w, &s) / &den;
        let mu = cross(&w, &r) / &den;
        if !mu.is_negative() && mu <= Q::one() && lam.is_positive() && lam < Q::one() { touch = true; lams.push(lam) }
    }
    lams.sort();
    lams.dedup();
    let (mut ins, mut out) = (false, false);
    for w in lams.windows(2) {
        let l = (&w[0] + &w[1]) / q(2);
        let p = (&a.0 + &l * &r.0, &a.1 + &l * &r.1);
        if doorways::exact::bd2(v, &p).is_zero() { touch = true } else if inside(v, &p) { ins = true } else { out = true }
    }
    match (ins, out, touch) {
        (true, false, false) => Chord::Inside,
        (false, true, false) => Chord::Outside,
        (true, false, true) => Chord::InsideTouching,
        (false, true, true) => Chord::OutsideTouching,
        _ => Chord::Mixed,
    }
}

struct Class { kind: String, detail: String }
fn classify(ctx: &Ctx, c: &Cert) -> Class {
    let v = &ctx.v;
    let (lo2, hi2) = (&ctx.rho_lo * &ctx.rho_lo, &ctx.rho_hi * &ctx.rho_hi);
    let at = |l: &Q| -> (Q, Q) { (&c.sl + l * (&c.sh - &c.sl), &c.tl + l * (&c.th - &c.tl)) };
    let (mut a, mut b) = (Q::zero(), Q::one());
    let mut sel = Q::one();
    for _ in 0..40 {
        let m = (&a + &b) / q(2);
        let (s, t) = at(&m);
        let r2 = reachm2(v, c.i, &s, c.j, &t);
        if r2 < lo2 { a = m } else if r2 > hi2 { b = m.clone(); sel = m } else { sel = m; break }
    }
    let (s, t) = at(&sel);
    let (pa, pb) = (point(v, c.i, &s), point(v, c.j, &t));
    let dd = d2(&pa, &pb);
    let r2 = reachm2(v, c.i, &s, c.j, &t);
    let (fw, bw) = arc_maxima(v, c.i, c.j, &mid(&pa, &pb));
    let (fwc, bwc) = arc_corners(v.len(), c.i, c.j);
    let short_fw = fw <= bw;
    let mut piece: Vec<Pt> = vec![pa.clone()];
    let corners: Vec<usize> = if short_fw { fwc } else { bwc };
    for k in corners { if piece.last() != Some(&v[k]) { piece.push(v[k].clone()) } }
    if piece.last() != Some(&pb) { piece.push(pb.clone()) }
    if piece.len() > 2 && piece[0] == piece[piece.len() - 1] { piece.pop(); }
    let st = chord_status(v, &pa, &pb);
    let (mut rp, mut rp_str) = (None, String::from("n/a"));
    if piece.len() >= 3 && is_simple(&piece) {
        if let Ok(l2) = enclose_rho(&piece, &rat(1, 1000), 4_000_000) {
            let h2 = &l2 * (Q::one() + rat(1, 1000)) * (Q::one() + rat(1, 1000));
            rp_str = format!("[{:.6}, {:.6}]", f(&l2).sqrt(), f(&h2).sqrt());
            rp = Some((l2, h2));
        }
    }
    let k36 = rat(36, 25) * &dd;
    let kind = match (&st, &rp) {
        (Chord::Outside, _) => "(ii) exterior wall".to_string(),
        (Chord::OutsideTouching, _) => "(ii) exterior wall (chord partly on the boundary)".to_string(),
        (Chord::Inside | Chord::InsideTouching, Some((l2, h2))) => {
            if q(4) * l2 > k36 { "(i) doorway/passage".into() } else if q(4) * h2 <= k36 { "(iii) finger/wedge".into() } else { "(iv) other: (i)/(iii) borderline".into() }
        }
        (Chord::Inside | Chord::InsideTouching, None) => "(iv) other: chord inside, piece not resolved".into(),
        (Chord::Mixed, _) => "(iv) other: chord partly inside, partly outside".into(),
    };
    let detail = format!("near-marginal pair a = ({:.6}, {:.6}) on edge {}, b = ({:.6}, {:.6}) on edge {}, d = {:.6}, reachm = {:.9} (rho in [{:.9}, {:.9}]), d/rho = {:.4}; chord {:?}; short arc {} ({} corners), its piece has inradius {} (2 r_p / d = {})",
        f(&pa.0), f(&pa.1), c.i, f(&pb.0), f(&pb.1), c.j, f(&dd).sqrt(), f(&r2).sqrt(), f(&ctx.rho_lo), f(&ctx.rho_hi), f(&dd).sqrt() / f(&ctx.rho_lo), st,
        if short_fw { "forward" } else { "backward" }, piece.len().saturating_sub(2), rp_str,
        rp.as_ref().map_or("n/a".to_string(), |(l2, _)| format!("{:.4}", 2.0 * f(l2).sqrt() / f(&dd).sqrt())));
    Class { kind, detail }
}

// ------------------------------------------------------------------ driver
fn rho_enclosure(v: &[Pt], eps: &Q) -> Result<(Q, Q), String> {
    let lo2 = enclose_rho(v, eps, 40_000_000)?;
    Ok((sqrt_down(&lo2), sqrt_up(&lo2) * (Q::one() + eps)))
}

struct Res { status: String, lines: Vec<String> }

fn certify(v: &[Pt], name: &str, max_cells: u64, use_grid: bool) -> Res {
    let mut lines = vec![];
    let fail = |s: &str| Res { status: "UNDECIDED".into(), lines: vec![format!("{name}: {s}")] };
    if !is_simple(v) { return Res { status: "NOTSIMPLE".into(), lines: vec![] } }
    let mut eps = rat(1, 100000);
    let mut last = String::new();
    for round in 0..3 {
        let (rho_lo, rho_hi) = match rho_enclosure(v, &eps) { Ok(x) => x, Err(e) => return fail(&format!("rho: {e}")) };
        if !(q(5) * &rho_lo * &rho_lo > &rho_hi * &rho_hi) { return fail("5 rho_lo^2 > rho_hi^2 fails") }
        let ctx = Ctx::new(v, &rho_lo, &rho_hi);
        let rho_s = format!("rho in [{:.9}, {:.9}] (eps {eps})", f(&rho_lo), f(&rho_hi));
        let report = |certs: Vec<Cert>, how: &str, lines: &mut Vec<String>| {
            lines.push(format!("{name}: MARGINAL PAIR FOUND ({how}); {rho_s}; {} edge pairs with an exact certificate", certs.len()));
            for (k, c) in certs.iter().enumerate() {
                if k < 6 {
                    let cl = classify(&ctx, c);
                    lines.push(format!("{name}: CERT edges ({}, {}) low pair (s, t) = ({}, {}), high pair (s, t) = ({}, {}); KIND {}; {}", c.i, c.j, c.sl, c.tl, c.sh, c.th, cl.kind, cl.detail));
                    lines.push(format!("KIND\t{name}\t{}", cl.kind));
                } else {
                    lines.push(format!("{name}: CERT edges ({}, {}) low (s, t) = ({}, {}), high (s, t) = ({}, {}) (not classified)", c.i, c.j, c.sl, c.tl, c.sh, c.th));
                }
            }
        };
        if use_grid && round == 0 {
            let certs = ctx.grid(48);
            if !certs.is_empty() { report(certs, "grid", &mut lines); return Res { status: "MARGINAL".into(), lines } }
        }
        let pre = prepare(v, &rho_lo, &rho_hi);
        match bnb(&pre, 56, max_cells) {
            BB::Proved { cells, deepest } => {
                lines.push(format!("{name}: CERTIFIED: no marginal pair; {rho_s}; {cells} cells, depth {deepest}"));
                return Res { status: "CERTIFIED".into(), lines };
            }
            BB::Open { i, j, s0, s1, t0, t1, cells } => {
                last = format!("open cell edges ({i}, {j}) s [{s0}, {s1}] t [{t0}, {t1}] after {cells} cells");
                if use_grid {
                    if let Some(c) = ctx.around(i, j, (s0 + s1) / 2.0, (t0 + t1) / 2.0) { report(vec![c], "window around an open cell", &mut lines); return Res { status: "MARGINAL".into(), lines } }
                }
            }
            BB::Budget { cells } => { last = format!("cell budget {cells} exhausted"); }
        }
        lines.push(format!("{name}: round {round}: {rho_s}: {last}; refining rho"));
        eps = eps / q(100);
    }
    lines.push(format!("{name}: UNDECIDED: {last}"));
    Res { status: "UNDECIDED".into(), lines }
}

// ------------------------------------------------------------------ census of cyclic squares
fn pos(v: &[Pt], e: usize, c: &Pt) -> (usize, Q) {
    let n = v.len();
    let d = sub(&v[(e + 1) % n], &v[e]);
    let t = dot(&sub(c, &v[e]), &d) / dot(&d, &d);
    if t == Q::one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn census(v: &[Pt], eps: &Q, allow_families: bool) -> Result<(usize, usize, usize, usize, usize, Vec<String>), String> {
    if !is_simple(v) { return Err("NOTSIMPLE".into()) }
    let sq = inscribed_squares(v);
    if !allow_families && !sq.families.is_empty() { return Err("INCOMPLETE (sliding families)".into()) }
    let (rho_lo, rho_hi) = rho_enclosure(v, eps)?;
    let (lo2, hi2) = (&rho_lo * &rho_lo, &rho_hi * &rho_hi);
    let n = v.len();
    let (mut cyc, mut ml, mut conf, mut und) = (0, 0, 0, 0);
    let mut out = vec![format!("rho in [{:.9}, {:.9}]", f(&rho_lo), f(&rho_hi))];
    for s in &sq.squares {
        let ps: Vec<(usize, Q)> = (0..4).map(|k| pos(v, s.edges[k], &s.corners[k])).collect();
        let mut ord: Vec<usize> = (0..4).collect();
        ord.sort_by(|&a, &b| ps[a].cmp(&ps[b]));
        let steps: Vec<usize> = (0..4).map(|k| (ord[(k + 1) % 4] + 4 - ord[k]) % 4).collect();
        if !(steps.iter().all(|&x| x == 1) || steps.iter().all(|&x| x == 3)) { out.push(format!("square side {:.6}: not cyclic", f(&s.side2).sqrt())); continue }
        cyc += 1;
        let mut fts = vec![];
        for i in 0..4 {
            let (yi, yp) = (ord[i], ord[(i + 3) % 4]);
            let (pa, pb) = (&ps[yi], &ps[yp]);
            let m = mid(&s.corners[yi], &s.corners[yp]);
            let mut ft = &s.side2 / q(4);
            for k in 0..n {
                let x = (k, Q::zero());
                let between = if pa < pb { *pa < x && x < *pb } else { x > *pa || x < *pb };
                if between { ft = ft.max(d2(&v[k], &m)) }
            }
            fts.push(ft);
        }
        let mu = fts.iter().min().unwrap().clone();
        let st = if mu >= hi2 { ml += 1; "m-large" } else if mu < lo2 { conf += 1; "CONFINED" } else { und += 1; "UNDECIDED" };
        out.push(format!("square side {:.6} edges {:?}: mu = {:.6}, FT^2 = {:?}: {st}", f(&s.side2).sqrt(), s.edges, f(&mu).sqrt(), fts.iter().map(|x| x.to_string()).collect::<Vec<_>>()));
    }
    Ok((sq.squares.len(), cyc, ml, conf, und, out))
}

// ------------------------------------------------------------------ validation
const FINGER_DUMBBELL_FALLBACK: &str = "results/sharp/finger_dumbbell.poly";
const OCT: &str = "0,0;18,0;177/10,-7;213/10,-36/5;21,0;40,0;41,11;1,12";
const OCT_TOP37: &str = "0,0;18,0;177/10,-7;213/10,-36/5;21,0;40,0;41,37;1,40";

fn locate(v: &[Pt], p: &Pt) -> Option<(usize, Q)> {
    let n = v.len();
    for e in 0..n {
        let (a, b) = (&v[e], &v[(e + 1) % n]);
        let d = sub(b, a);
        if !cross(&sub(p, a), &d).is_zero() { continue }
        let t = dot(&sub(p, a), &d) / dot(&d, &d);
        if !t.is_negative() && t <= Q::one() { return Some((e, t)) }
    }
    None
}
fn read_poly(path: &str) -> Result<Vec<Pt>, String> {
    let b = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    parse_poly(b.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty")?)
}
fn circle_like() -> String {
    // 20-gon, corners round(100 cos, 100 sin) of 2 pi k / 20 (rational input; any polygon close to a circle)
    (0..20).map(|k| { let a = 2.0 * std::f64::consts::PI * k as f64 / 20.0; format!("{},{}", (100.0 * a.cos()).round(), (100.0 * a.sin()).round()) }).collect::<Vec<_>>().join(";")
}

fn validation() {
    let mut c = Checks::new("margcert");
    c.library();
    // interval arithmetic
    let x = qi(&rat(1, 3));
    c.case("qi encloses 1/3 exactly (checked by rationals)", "lo <= 1/3 <= hi, lo < hi", &format!("[{:e}, {:e}]", x.lo, x.hi), Q::from_float(x.lo).unwrap() <= rat(1, 3) && Q::from_float(x.hi).unwrap() >= rat(1, 3) && x.lo < x.hi);
    let sqp = poly("0,0;2,0;2,2;0,2");
    c.eq("reachm^2 of a = (1,0), b = (1,2) on the 2 x 2 square (m = (1,1), corners at distance sqrt 2)", rat(2, 1), reachm2(&sqp, 0, &rat(1, 2), 2, &rat(1, 2)));
    // finger dumbbell: the referee's hand values
    let fd = read_poly(FINGER_DUMBBELL_FALLBACK).unwrap_or_default();
    let pr = |x: i64, xd: i64, y: i64, yd: i64| -> Pt { (rat(x, xd), rat(y, yd)) };
    let rm = |a: Pt, b: Pt| -> Option<Q> { let (ea, sa) = locate(&fd, &a)?; let (eb, sb) = locate(&fd, &b)?; let (i, s, j, t) = if ea <= eb { (ea, sa, eb, sb) } else { (eb, sb, ea, sa) }; Some(reachm2(&fd, i, &s, j, &t)) };
    for (nm, a, b, want) in [
        ("a = (20, 15/2), b = (21, 15/2): reachm^2 = 17/4 (the wall corners)", pr(20, 1, 15, 2), pr(21, 1, 15, 2), rat(17, 4)),
        ("a = (20, 0), b = (26, 0): reachm^2 = 1/4 (1 + 5)^2 + 361/4 = 397/4", pr(20, 1, 0, 1), pr(26, 1, 0, 1), rat(397, 4)),
        ("a = (20, 0), b = (27, 0): reachm^2 = 49/4 + 361/4 = 205/2", pr(20, 1, 0, 1), pr(27, 1, 0, 1), rat(205, 2)),
    ] { let got = rm(a, b); c.case(&format!("finger_dumbbell, {nm}"), &want.to_string(), &got.as_ref().map_or("not on the boundary".into(), |g| g.to_string()), got == Some(want)); }
    // the referee's certificate with rho = 10 exactly (rho_lo = rho_hi = 10)
    let mk = |a: Pt, b: Pt, a2: Pt, b2: Pt| -> Option<Cert> { let (i, sl) = locate(&fd, &a)?; let (j, tl) = locate(&fd, &b)?; let (i2, sh) = locate(&fd, &a2)?; let (j2, th) = locate(&fd, &b2)?; if i != i2 || j != j2 { return None } Some(Cert { i, j, sl, tl, sh, th }) };
    let ten = rat(10, 1);
    let cc = mk(pr(20, 1, 0, 1), pr(26, 1, 0, 1), pr(20, 1, 0, 1), pr(27, 1, 0, 1));
    let r = cc.as_ref().map(|x| verify_cert(&fd, x, &ten, &ten));
    c.case("verify_cert accepts the referee's certificate on finger_dumbbell ((20,0),(26,0)) / ((20,0),(27,0)), rho = 10", "Ok", &format!("{r:?}"), matches!(r, Some(Ok(()))));
    let cc = mk(pr(20, 1, 0, 1), pr(25, 1, 0, 1), pr(20, 1, 0, 1), pr(26, 1, 0, 1));
    let r = cc.as_ref().map(|x| verify_cert(&fd, x, &ten, &ten));
    c.case("NEGATIVE verify_cert, both pairs below rho ((20,0),(25,0)) / ((20,0),(26,0))", "Err(high pair not above rho_hi)", &format!("{r:?}"), matches!(r, Some(Err(ref e)) if e == "high pair not above rho_hi"));
    let cc = mk(pr(20, 1, 0, 1), pr(26, 1, 0, 1), pr(20, 1, 0, 1), pr(30, 1, 0, 1));
    let r = cc.as_ref().map(|x| verify_cert(&fd, x, &ten, &ten));
    c.case("NEGATIVE verify_cert, high pair (20,0),(30,0) has d = 10 > 8.94", "Err(high pair too long)", &format!("{r:?}"), matches!(r, Some(Err(ref e)) if e == "high pair too long"));
    // chord status
    let st = chord_status(&fd, &pr(20, 1, 15, 2), &pr(21, 1, 15, 2));
    c.case("chord (20,15/2)-(21,15/2) of finger_dumbbell lies in the exterior (the wall)", "Outside", &format!("{st:?}"), st == Chord::Outside);
    let st = chord_status(&sqp, &pr(1, 1, 0, 1), &pr(1, 1, 2, 1));
    c.case("chord (1,0)-(1,2) of the 2 x 2 square lies inside", "Inside", &format!("{st:?}"), st == Chord::Inside);
    let st = chord_status(&fd, &pr(20, 1, 0, 1), &pr(26, 1, 0, 1));
    c.case("NEGATIVE chord (20,0)-(26,0) of finger_dumbbell: over the wall, then along the edge y = 0 (not plainly outside)", "OutsideTouching", &format!("{st:?}"), st == Chord::OutsideTouching);
    let st = chord_status(&fd, &pr(10, 1, 5, 1), &pr(30, 1, 5, 1));
    c.case("NEGATIVE chord (10,5)-(30,5) of finger_dumbbell crosses the wall: partly inside, partly outside", "Mixed", &format!("{st:?}"), st == Chord::Mixed);
    // NEGATIVE: the branch and bound alone must not certify polygons with a marginal pair
    for (nm, p) in [("finger_dumbbell", fd.clone()), ("the 8-gon", poly(OCT))] {
        let (lo, hi) = rho_enclosure(&p, &rat(1, 100000)).unwrap();
        let r = bnb(&prepare(&p, &lo, &hi), 56, 3_000_000);
        c.case(&format!("NEGATIVE branch and bound alone on {nm} (has a marginal pair: must not be proved)"), "not Proved", &format!("{}", match r { BB::Proved { .. } => "Proved".to_string(), BB::Open { i, j, .. } => format!("open cell on edges ({i}, {j})"), BB::Budget { cells } => format!("budget {cells}") }), !matches!(r, BB::Proved { .. }));
    }
    // whole runs
    let s2 = "0,0;2,1/50;2,2;-1/50,2";
    for (nm, p, want) in [
        ("finger_dumbbell P_2 (marginal pair by hand, referee section 2)", fd.clone(), "MARGINAL"),
        ("the 8-gon ...;41,11;1,12 (even number of m-large squares, so a marginal pair by B2)", poly(OCT), "MARGINAL"),
        ("the variant ...;41,37;1,40 (G/rho >= 1.383 > 2/sqrt5)", poly(OCT_TOP37), "CERTIFIED"),
        ("2 x 2 square perturbed 0,0;2,1/50;2,2;-1/50,2 (G > (2/sqrt5) rho)", poly(s2), "CERTIFIED"),
        ("circle-like 20-gon of radius about 100 (G > (2/sqrt5) rho)", poly(&circle_like()), "CERTIFIED"),
    ] {
        let r = certify(&p, "validation", 20_000_000, true);
        c.case(&format!("CERT on {nm}"), want, &r.status, r.status == want);
    }
    // census
    let t = poly("0,0;4,0;0,3");
    let got = census(&t, &rat(1, 100000), true).map(|r| r.5.iter().find(|l| l.contains("1.714286")).cloned().unwrap_or_default());
    let want = "the multiset [\"369/49\", \"484/49\", \"628/49\", \"820/49\"]";
    let gs = got.clone().unwrap_or_else(|e| e);
    c.case("census, 3-4-5 triangle, square in the right angle (side 12/7): FT^2 by hand (the triangle has sliding families, the FT of this square is still defined)", want, &gs, ["369/49", "484/49", "628/49", "820/49"].iter().all(|x| gs.contains(&format!("\"{x}\""))) && gs.matches('/').count() == 4);
    let r = census(&poly("0,0;1,0;1,1;0,1"), &rat(1, 100000), false);
    c.case("NEGATIVE census of the unit square (sliding families: must be refused)", "INCOMPLETE", &format!("{:?}", r.as_ref().err()), matches!(r, Err(ref e) if e.starts_with("INCOMPLETE")));
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    validation();
    let (mut list, mut threads, mut max_cells, mut cen) = (None, 4usize, 20_000_000u64, vec![]);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--validate" => {}
            "--list" => { list = Some(args[i + 1].clone()); i += 1 }
            "--threads" => { threads = args[i + 1].parse().map_err(|_| "threads")?; i += 1 }
            "--max-cells" => { max_cells = args[i + 1].parse().map_err(|_| "max-cells")?; i += 1 }
            "--census" => { cen = args[i + 1..].to_vec(); break }
            o => return Err(format!("unknown argument {o}")),
        }
        i += 1;
    }
    for p in &cen {
        let v = read_poly(p)?;
        match census(&v, &rat(1, 1000000), false) {
            Ok((nsq, cyc, ml, conf, und, lines)) => {
                println!("CENSUS {p}: {}", v.iter().map(|x| format!("{},{}", x.0, x.1)).collect::<Vec<_>>().join(";"));
                for l in lines { println!("  {l}") }
                println!("CENSUS {p}: squares {nsq}, cyclic {cyc}, m-large {ml}, confined {conf}, undecided {und} (exact)");
            }
            Err(e) => println!("CENSUS {p}: ERROR {e}"),
        }
    }
    let Some(list) = list else { return Ok(()) };
    let text = std::fs::read_to_string(&list).map_err(|e| e.to_string())?;
    let mut jobs: Vec<(String, Vec<Pt>)> = vec![];
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let (nm, v) = if let Some((a, b)) = l.split_once('|') { (a.to_string(), parse_poly(b)) } else { (l.to_string(), read_poly(l)) };
        match v { Ok(v) => jobs.push((nm, v)), Err(e) => println!("ROW\t{nm}\t-\tERROR {e}") }
    }
    println!("# ROW name n status seconds");
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let out = Arc::new(Mutex::new(()));
    let hs: Vec<_> = (0..threads).map(|_| { let (jobs, next, out) = (jobs.clone(), next.clone(), out.clone()); std::thread::spawn(move || loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= jobs.len() { break }
        let (nm, v) = &jobs[k];
        let t0 = std::time::Instant::now();
        let r = certify(v, nm, max_cells, true);
        let _g = out.lock().unwrap();
        for l in &r.lines { println!("{l}") }
        println!("ROW\t{nm}\t{}\t{}\t{:.1}", v.len(), r.status, t0.elapsed().as_secs_f64());
        std::io::stdout().flush().ok();
    }) }).collect();
    for h in hs { h.join().ok(); }
    Ok(())
}

fn main() { if let Err(e) = run() { println!("ERROR {e}"); std::process::exit(1); } }
