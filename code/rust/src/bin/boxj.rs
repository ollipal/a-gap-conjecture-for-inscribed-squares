//! boxj: the box theorem (Theorem B) and the region theorem (Theorem R) of the note
//! drafts/moonshot-variable-scale.md (2026-12-02); now Theorem jt:box, Proposition jt:reg of paper D, papers/scales/gap_boxes.tex (see the paper); hypotheses as stated there, on rational polygons.
//!
//! Theorem B (as stated in the note, section 2.5).  c a point of D, r_c = dist(c, J),
//! 0 < tau < (2/sqrt5) r_c.  Boxes j = 1..k: closed sub-arcs I^L, I^R (disjoint interiors, I^L
//! first, or equal); H = arc from the first point of I^L to the last point of I^R; Om = oriented
//! pairs (p, q), p in int I^L, q in int I^R, p before q in H.
//!   (B1) every H is an h_c-set (subset of J in an open half-plane missing c);
//!   (B2) every pair (p, q), p != q, p in I^L, q in I^R, p before q, with p an end point of I^L or
//!        q an end point of I^R, is NOT FAT (w <= d or E <= sqrt2 d or F <= (sqrt5/2) d for its
//!        forward arc, the arc from p to q inside H);
//!   (B3) every p != q with |p - q| < tau are joined by an arc confined at tau (F < (sqrt5/2) tau,
//!        or max |z - p| < r or max |z - q| < r with r = min(sqrt2 tau, r_c), or width < tau), or
//!        form, in one of the two orders, a pair of some Om.
//! Then J has a cyclic square of side >= tau, and (proof of Theorem B) EVERY cyclic square none
//! of whose markings is in W = W_a(tau) u Om_1 u ... has side >= tau.
//!
//! What is computed (all decisions exact: BigRational; floats only propose the point c and print):
//!  (P0) boxed gapj: at a rational tau, (B3) is decided by the branch and bound of gapj.rs
//!       (copied: FAR / MID / END / WIDTH cell tests), with one more way to close a cell: the cell
//!       lies in a box (its boundary lines, which are not in the open box, are split off as
//!       degenerate cells and must be closed by the ordinary tests).  Boxes are chosen
//!       automatically: the edge pairs whose cells cannot be closed are clustered, and for each
//!       cluster the candidate boxes made of whole sides (the smallest runs containing the
//!       cluster, enlarged side by side) are tried in order of size; a candidate is accepted if
//!       (B1) holds exactly, (B2) holds (exact branch and bound on the frontier families: fixed
//!       end point, moving point on a side; certificates by upper bounds of w, E, F against the
//!       least d of the cell, or the two-segment lemma jt:width(4)), and the cluster closes.
//!       GOOD = all of (B1)-(B3) proved -> S >= tau, "given Theorem B, unrefereed".
//!  (P1) component gap g_comp (Theorem R): see fn gcomp.
//!  (P2) the squares: every cyclic square, its markings decided exactly against W; reported:
//!       count with a marking in W (predicted even in general position, note 4.2), and the side
//!       check "no marking in W => side >= tau" (a failure refutes Theorem B or the program).
//!
//! Usage (run from code/):
//!   boxj --validate
//!   boxj --file PATH --tau T[,T..] [--noauto] [--box L:a-b,R:c-d | --box I:a-b] [--squares]
//!   boxj --list FILE [--threads 4] [--budget 60] [--maximize] [--gcomp G] [--covered TABLE]
//!     FILE lines: name<TAB>source<TAB>G_lo<TAB>G_hi<TAB>S<TAB>rho_lo<TAB>rho_hi (jcensus format;
//!     decimals of certified enclosures printed to 9 places; widened here by 1e-9).
use doorways::exact::{bd2, enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, parse_q, seg_d2, segments_cross, sqrt_down, sqrt_up, Pt, Q, Square};
use doorways::selfcheck::{poly, rat, Checks};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

// ------------------------------------------------------------------ exact helpers (from gapj.rs)
fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
/// Corner sets of the two arcs between a point of edge i and a point of edge j (i != j):
/// forward i -> j (vertices i+1..j), backward.
fn arcs(n: usize, i: usize, j: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut fw, mut bw) = (vec![], vec![]);
    let mut k = (i + 1) % n;
    loop { fw.push(k); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw.push(k); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
/// Squared minimal width of the convex hull of a finite point set (exact).
fn width2(pts: &[Pt]) -> Q {
    let mut p: Vec<Pt> = pts.to_vec();
    p.sort();
    p.dedup();
    if p.len() < 3 { return Q::zero(); }
    let mut h: Vec<Pt> = vec![];
    for pass in 0..2 {
        let start = h.len();
        let it: Vec<&Pt> = if pass == 0 { p.iter().collect() } else { p.iter().rev().collect() };
        for x in it {
            while h.len() >= start + 2 && !cross(&sub(&h[h.len() - 1], &h[h.len() - 2]), &sub(x, &h[h.len() - 2])).is_positive() { h.pop(); }
            h.push(x.clone());
        }
        h.pop();
    }
    if h.len() < 3 { return Q::zero(); }
    let mut best: Option<Q> = None;
    for k in 0..h.len() {
        let (a, b) = (&h[k], &h[(k + 1) % h.len()]);
        let e = sub(b, a);
        let l2 = dot(&e, &e);
        let mut mx = Q::zero();
        for x in &h { let c = cross(&e, &sub(x, a)); let c2 = &c * &c; if c2 > mx { mx = c2; } }
        let w = mx / &l2;
        if best.as_ref().map_or(true, |bb| &w < bb) { best = Some(w); }
    }
    best.unwrap()
}
/// Squared distance point-segment; a degenerate segment (a == b) is a point.
fn pseg2(p: &Pt, a: &Pt, b: &Pt) -> Q { if a == b { d2(p, a) } else { seg_d2(p, a, b) } }
fn segseg_d2(a0: &Pt, a1: &Pt, b0: &Pt, b1: &Pt) -> Q {
    if a0 != a1 && b0 != b1 && segments_cross(a0, a1, b0, b1) { return Q::zero(); }
    if a0 == a1 && b0 == b1 { return d2(a0, b0); }
    pseg2(a0, b0, b1).min(pseg2(a1, b0, b1)).min(pseg2(b0, a0, a1)).min(pseg2(b1, a0, a1))
}
/// Exact (jointtest.rs): c is NOT in the closed convex hull of pts, i.e. pts lie in an open
/// half-plane missing c.
fn is_hset(pts: &[Pt], c: &Pt) -> bool {
    let u: Vec<Pt> = pts.iter().map(|p| sub(p, c)).collect();
    if u.iter().any(|x| x.0.is_zero() && x.1.is_zero()) { return false; }
    'k: for k in 0..u.len() {
        for j in 0..u.len() {
            let cr = cross(&u[k], &u[j]);
            if cr.is_negative() || (cr.is_zero() && !dot(&u[k], &u[j]).is_positive()) { continue 'k; }
        }
        return true;
    }
    false
}

// ------------------------------------------------------------------ the point c (floats propose)
fn fbd(vf: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = vf.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        let (dx, dy) = (bx - ax, by - ay);
        let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
    }
    best
}
fn finside(vf: &[(f64, f64)], p: (f64, f64)) -> bool {
    let n = vf.len();
    let mut odd = false;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        if (ay > p.1) != (by > p.1) && p.0 < ax + (p.1 - ay) * (bx - ax) / (by - ay) { odd = !odd; }
    }
    odd
}
/// A rational point strictly inside (exact test) with its exact squared depth r_c^2 (jointtest.rs).
fn deep_point(v: &[Pt]) -> Option<(Pt, Q)> {
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let (mut x0, mut y0, mut x1, mut y1) = (f64::MAX, f64::MAX, f64::MIN, f64::MIN);
    for p in &vf { x0 = x0.min(p.0); y0 = y0.min(p.1); x1 = x1.max(p.0); y1 = y1.max(p.1); }
    let g = 80;
    let mut cands: Vec<(f64, (f64, f64))> = vec![];
    for i in 0..g { for j in 0..g {
        let p = (x0 + (i as f64 + 0.5) * (x1 - x0) / g as f64, y0 + (j as f64 + 0.5) * (y1 - y0) / g as f64);
        if finside(&vf, p) { cands.push((fbd(&vf, p), p)); }
    }}
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best: Option<(Pt, Q)> = None;
    for &(_, p0) in cands.iter().take(8) {
        let mut p = p0;
        let mut val = fbd(&vf, p);
        let mut step = (x1 - x0).max(y1 - y0) / g as f64;
        while step > 1e-13 * (x1 - x0).max(y1 - y0) {
            let mut moved = false;
            for k in 0..16 {
                let a = k as f64 * std::f64::consts::PI / 8.0;
                let qq = (p.0 + step * a.cos(), p.1 + step * a.sin());
                if finside(&vf, qq) { let w = fbd(&vf, qq); if w > val { val = w; p = qq; moved = true; } }
            }
            if !moved { step *= 0.5; }
        }
        let pq = (BigRational::from_float(p.0)?, BigRational::from_float(p.1)?);
        if inside(v, &pq) {
            let dd = bd2(v, &pq);
            if best.as_ref().map_or(true, |b| dd > b.1) { best = Some((pq, dd)); }
        }
    }
    best
}

// ------------------------------------------------------------------ geometry and scale
struct Geo { v: Vec<Pt>, n: usize, c: Pt, rc2: Q }
struct Par { tau2: Q, sig2: Q, r2: Q }
fn par(g: &Geo, tau2: &Q) -> Par {
    Par { tau2: tau2.clone(), sig2: tau2 * q(5) / q(4), r2: (tau2 * q(2)).min(g.rc2.clone()) }
}

/// gapj's cell test: one arc (corner set cs) confined at tau for every pair of the cell.
fn arc_confined_cell(v: &[Pt], cs: &[usize], a: &[Pt; 2], b: &[Pt; 2], p: &Par) -> bool {
    let ms = [mid(&a[0], &b[0]), mid(&a[0], &b[1]), mid(&a[1], &b[0]), mid(&a[1], &b[1])];
    let mut mx = Q::zero();
    for x in a { for y in b { mx = mx.max(d2(x, y) / q(4)); } }
    let mut ok = mx < p.sig2;
    if ok { 'o: for &k in cs { for m in &ms { if d2(&v[k], m) >= p.sig2 { ok = false; break 'o; } } } }
    if ok { return true; }
    for (from, to) in [(a, b), (b, a)] {
        let mut ok = true;
        'e: for x in from {
            for y in to { if d2(x, y) >= p.r2 { ok = false; break 'e; } }
            for &k in cs { if d2(&v[k], x) >= p.r2 { ok = false; break 'e; } }
        }
        if ok { return true; }
    }
    let mut pts: Vec<Pt> = cs.iter().map(|&k| v[k].clone()).collect();
    pts.extend([a[0].clone(), a[1].clone(), b[0].clone(), b[1].clone()]);
    width2(&pts) < p.tau2
}
/// Exact confinement data of one arc given by its point list (end points first and last).
/// Returns (F^2, E^2, w^2) with E = min over the two ends.
fn arc_few(pts: &[Pt]) -> (Q, Q, Q) {
    let (a, b) = (&pts[0], &pts[pts.len() - 1]);
    let m = mid(a, b);
    let mut f2 = Q::zero();
    let (mut ea, mut eb) = (Q::zero(), Q::zero());
    for z in pts { f2 = f2.max(d2(z, &m)); ea = ea.max(d2(z, a)); eb = eb.max(d2(z, b)); }
    (f2, ea.min(eb), width2(pts))
}
fn confined(fw: &(Q, Q, Q), p: &Par) -> bool { fw.0 < p.sig2 || fw.1 < p.r2 || fw.2 < p.tau2 }
fn weakly(fw: &(Q, Q, Q), p: &Par) -> bool { fw.0 <= p.sig2 || fw.1 <= p.r2 || fw.2 <= p.tau2 }
/// FAT (the set Phi of the note, 2.2): w > d, E > sqrt2 d, F > (sqrt5/2) d, all strict.
fn fat(fw: &(Q, Q, Q), dd: &Q) -> bool { &fw.2 > dd && fw.1 > dd * q(2) && &fw.0 * q(4) > dd * q(5) }
fn arc_pts(v: &[Pt], a: &Pt, cs: &[usize], b: &Pt) -> Vec<Pt> {
    let mut pts = vec![a.clone()];
    pts.extend(cs.iter().map(|&k| v[k].clone()));
    pts.push(b.clone());
    pts
}
/// Exact: d < tau and neither arc confined.
fn pair_bad(v: &[Pt], i: usize, a: &Pt, j: usize, b: &Pt, p: &Par) -> bool {
    if a == b || d2(a, b) >= p.tau2 { return false; }
    let (fw, bw) = arcs(v.len(), i, j);
    !confined(&arc_few(&arc_pts(v, a, &fw, b)), p) && !confined(&arc_few(&arc_pts(v, b, &bw, a)), p)
}

// ------------------------------------------------------------------ boxes
/// A run of whole sides s, s+1, .., s+len-1 (mod n); as an arc: from v_s to v_{s+len}.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Run { s: usize, len: usize }
impl Run {
    fn has(&self, e: usize, n: usize) -> bool { (e + n - self.s) % n < self.len }
    fn last(&self, n: usize) -> usize { (self.s + self.len - 1) % n }
    fn endv(&self, n: usize) -> usize { (self.s + self.len) % n }
    fn sides(&self, n: usize) -> Vec<usize> { (0..self.len).map(|k| (self.s + k) % n).collect() }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Bx { l: Run, r: Run, single: bool }
impl Bx {
    /// number of sides of H, None if the pair of runs is not a valid box
    fn hlen(&self, n: usize) -> Option<usize> {
        if self.l.len == 0 || self.r.len == 0 { return None; }
        if self.single { return if self.l.len <= n - 1 { Some(self.l.len) } else { None }; }
        let gap = (self.r.s + n - self.l.endv(n)) % n;
        let h = self.l.len + gap + self.r.len;
        if h <= n - 1 { Some(h) } else { None }
    }
    fn hverts(&self, n: usize) -> Vec<usize> { let h = self.hlen(n).unwrap(); (0..=h).map(|k| (self.l.s + k) % n).collect() }
    fn show(&self, n: usize) -> String {
        if self.single { format!("I = sides {}..{} (v{}..v{})", self.l.s, self.l.last(n), self.l.s, self.l.endv(n)) }
        else { format!("I^L = sides {}..{}, I^R = sides {}..{} (H = v{}..v{})", self.l.s, self.l.last(n), self.r.s, self.r.last(n), self.l.s, self.r.endv(n)) }
    }
}
/// The closed parameter range [s0, s1] of edge e inside the closed arc of the run: None if not;
/// else the list of parameters (0 or 1) at which it touches the end points of the run (these
/// points are NOT in the open arc).  A degenerate range at an end point: None.
fn in_run(r: &Run, e: usize, s0: &Q, s1: &Q, n: usize) -> Option<Vec<Q>> {
    if !r.has(e, n) { return None; }
    let lowb = e == r.s && s0.is_zero();
    let highb = e == r.last(n) && s1.is_one();
    if s0 == s1 && (lowb || highb) { return None; }
    let mut out = vec![];
    if lowb { out.push(Q::zero()); }
    if highb { out.push(Q::one()); }
    Some(out)
}
/// Position of a point of edge e at parameter s, counted from the start vertex of a run (for order).
fn offset(r: &Run, e: usize, s: &Q, n: usize) -> Q { q(((e + n - r.s) % n) as i64) + s }
/// Is the (unordered) cell of pairs inside some box, up to its boundary lines?  Returns the
/// degenerate sub-cells (boundary lines) still to be closed.
fn box_close(boxes: &[Bx], n: usize, i: usize, s0: &Q, s1: &Q, j: usize, t0: &Q, t1: &Q) -> Option<Vec<(Q, Q, Q, Q)>> {
    let mut best: Option<Vec<(Q, Q, Q, Q)>> = None;
    for b in boxes {
        let ors: Vec<(Run, Run)> = if b.single { vec![(b.l, b.l)] } else { vec![(b.l, b.r), (b.r, b.l)] };
        for (x, y) in ors {
            if let (Some(pa), Some(qb)) = (in_run(&x, i, s0, s1, n), in_run(&y, j, t0, t1, n)) {
                let mut subs = vec![];
                for bv in pa { subs.push((bv.clone(), bv, t0.clone(), t1.clone())); }
                for bv in qb { subs.push((s0.clone(), s1.clone(), bv.clone(), bv)); }
                if best.as_ref().map_or(true, |bb| subs.len() < bb.len()) { best = Some(subs); }
            }
        }
    }
    best
}
/// One unordered pair {p on edge i at s, q on edge j at t} in some open box, in one of the orders.
fn pair_in_box(boxes: &[Bx], n: usize, i: usize, s: &Q, j: usize, t: &Q) -> bool {
    box_close(boxes, n, i, s, s, j, t, t).map_or(false, |x| x.is_empty())
}

// ------------------------------------------------------------------ (B3): boxed branch and bound
#[derive(Clone, Debug)]
enum PR { Closed, Bad(usize, Q, usize, Q), Und(String) }
struct Budget { cells: usize, maxc: usize, deadline: Instant, depth: usize }

fn decide_pair(g: &Geo, p: &Par, boxes: &[Bx], i: usize, j: usize, bu: &mut Budget) -> PR {
    let (v, n) = (&g.v, g.n);
    let (fw, bw) = arcs(n, i, j);
    let mut st: Vec<(Q, Q, Q, Q, usize)> = vec![(Q::zero(), Q::one(), Q::zero(), Q::one(), 0)];
    while let Some((s0, s1, t0, t1, dp)) = st.pop() {
        bu.cells += 1;
        if bu.cells > bu.maxc { return PR::Und(format!("cell budget {} exhausted at edges ({i},{j})", bu.maxc)); }
        if bu.cells % 256 == 0 && Instant::now() > bu.deadline { return PR::Und(format!("time limit at edges ({i},{j})")); }
        let a = [point(v, i, &s0), point(v, i, &s1)];
        let b = [point(v, j, &t0), point(v, j, &t1)];
        if segseg_d2(&a[0], &a[1], &b[0], &b[1]) >= p.tau2 { continue; }
        if arc_confined_cell(v, &fw, &a, &b, p) || arc_confined_cell(v, &bw, &a, &b, p) { continue; }
        if let Some(subs) = box_close(boxes, n, i, &s0, &s1, j, &t0, &t1) {
            for (x0, x1, y0, y1) in subs { st.push((x0, x1, y0, y1, dp)); }
            continue;
        }
        let (sm, tm) = ((&s0 + &s1) / q(2), (&t0 + &t1) / q(2));
        let (pa, pb) = (point(v, i, &sm), point(v, j, &tm));
        if pair_bad(v, i, &pa, j, &pb, p) && !pair_in_box(boxes, n, i, &sm, j, &tm) { return PR::Bad(i, sm, j, tm); }
        if s0 == s1 && t0 == t1 {
            if pa == pb { continue; }
            return PR::Und(format!("point cell not closed at edges ({i},{j})"));
        }
        if dp >= bu.depth {
            for (ss, tt) in [(&s0, &t0), (&s0, &t1), (&s1, &t0), (&s1, &t1)] {
                let (qa, qb) = (point(v, i, ss), point(v, j, tt));
                if pair_bad(v, i, &qa, j, &qb, p) && !pair_in_box(boxes, n, i, ss, j, tt) { return PR::Bad(i, ss.clone(), j, tt.clone()); }
            }
            return PR::Und(format!("cell open at depth {dp}: edges ({i},{j})"));
        }
        let la = d2(&a[0], &a[1]);
        let lb = d2(&b[0], &b[1]);
        if la >= lb { st.push((s0.clone(), sm.clone(), t0.clone(), t1.clone(), dp + 1)); st.push((sm, s1, t0, t1, dp + 1)); }
        else { st.push((s0.clone(), s1.clone(), t0.clone(), tm.clone(), dp + 1)); st.push((s0, s1, tm, t1, dp + 1)); }
    }
    PR::Closed
}

// ------------------------------------------------------------------ (B1), (B2)
fn b1(g: &Geo, b: &Bx) -> bool {
    let pts: Vec<Pt> = b.hverts(g.n).iter().map(|&k| g.v[k].clone()).collect();
    is_hset(&pts, &g.c)
}
/// Frontier families: (fixed vertex, moving side, corners strictly between, fixed point is p).
fn frontier(g: &Geo, b: &Bx) -> Vec<(usize, usize, Vec<usize>, bool)> {
    let n = g.n;
    let (lr, rr) = (b.l, if b.single { b.l } else { b.r });
    let mut fam = vec![];
    let pvs: Vec<usize> = if b.single { vec![lr.s] } else { vec![lr.s, lr.endv(n)] };
    for pv in pvs {
        for e in rr.sides(n) {
            let mut cs = vec![];
            let mut k = pv;
            while k != e { k = (k + 1) % n; cs.push(k); }
            fam.push((pv, e, cs, true));
        }
    }
    let qvs: Vec<usize> = if b.single { vec![rr.endv(n)] } else { vec![rr.s, rr.endv(n)] };
    for qv in qvs {
        for e in lr.sides(n) {
            let mut cs = vec![];
            let mut k = (e + 1) % n;
            while k != qv { cs.push(k); k = (k + 1) % n; }
            fam.push((qv, e, cs, false));
        }
    }
    fam
}
/// (B2) on one family: every pair not fat.  Ok(how) / Err(fat pair or undecided).
fn family_notfat(g: &Geo, pv: usize, e: usize, cs: &[usize], fixed_p: bool, depth: usize) -> Result<&'static str, String> {
    let v = &g.v;
    if cs.len() <= 1 { return Ok("two-segment arc (jt:width(4))"); }
    let pp = &v[pv];
    let vs: Vec<Pt> = cs.iter().map(|&k| v[k].clone()).collect();
    let mut st: Vec<(Q, Q, usize)> = vec![(Q::zero(), Q::one(), 0)];
    let mut how = "";
    while let Some((u0, u1, dp)) = st.pop() {
        let m = [point(v, e, &u0), point(v, e, &u1)];
        let dmin = pseg2(pp, &m[0], &m[1]);
        if dmin.is_positive() {
            // W: hull of (corners, P, M0, M1) contains every arc of the cell
            let mut pts = vs.clone();
            pts.extend([pp.clone(), m[0].clone(), m[1].clone()]);
            let e_p = vs.iter().chain(m.iter()).map(|z| d2(z, pp)).max().unwrap();
            if e_p <= &dmin * q(2) { how = "E (fixed end)"; continue; }
            let e_m = vs.iter().chain(std::iter::once(pp)).flat_map(|z| m.iter().map(move |mm| d2(z, mm))).max().unwrap();
            if e_m <= &dmin * q(2) { how = "E (moving end)"; continue; }
            let mids = [mid(pp, &m[0]), mid(pp, &m[1])];
            let f2 = pts.iter().flat_map(|z| mids.iter().map(move |mm| d2(z, mm))).max().unwrap();
            if f2 * q(4) <= &dmin * q(5) { how = "F"; continue; }
            if width2(&pts) <= dmin { how = "W"; continue; }
        }
        let um = (&u0 + &u1) / q(2);
        let mm = point(v, e, &um);
        if mm != *pp {
            let (a, bq) = if fixed_p { (pp.clone(), mm.clone()) } else { (mm.clone(), pp.clone()) };
            let fwd = arc_few(&arc_pts(v, &a, cs, &bq));
            if fat(&fwd, &d2(&a, &bq)) {
                return Err(format!("FAT frontier pair (exact): fixed v{pv}, moving point on side {e} at parameter {um}"));
            }
        }
        if dp >= depth { return Err(format!("UNDECIDED frontier: fixed v{pv}, side {e} [{u0}, {u1}]")); }
        st.push((u0, um.clone(), dp + 1));
        st.push((um, u1, dp + 1));
    }
    Ok(if how.is_empty() { "cells" } else { how })
}
fn b2(g: &Geo, b: &Bx) -> Result<Vec<String>, String> {
    let mut out = vec![];
    for (pv, e, cs, fp) in frontier(g, b) {
        let how = family_notfat(g, pv, e, &cs, fp, 24)?;
        out.push(format!("{} = v{pv}, {} on side {e}: not fat ({how})", if fp { "p" } else { "q" }, if fp { "q" } else { "p" }));
    }
    Ok(out)
}

// ------------------------------------------------------------------ automatic boxes
fn min_run(set: &[usize], n: usize) -> Run {
    let mut s: Vec<usize> = set.to_vec();
    s.sort();
    s.dedup();
    let m = s.len();
    if m == 1 { return Run { s: s[0], len: 1 }; }
    let (mut gk, mut gl) = (0, 0);
    for k in 0..m {
        let gap = (s[(k + 1) % m] + n - s[k]) % n;
        let gap = if gap == 0 { n } else { gap };
        if gap > gl { gl = gap; gk = k; }
    }
    Run { s: s[(gk + 1) % m], len: n - gl + 1 }
}
fn ext(r: Run, a: usize, b: usize, n: usize) -> Option<Run> {
    let len = r.len + a + b;
    if len >= n { return None; }
    Some(Run { s: (r.s + n * 4 - a) % n, len })
}
fn span(x: Run, y: Run, n: usize) -> Option<Run> {
    // run from the start of x forward to the end of y; must contain both
    let mut len = (y.endv(n) + n - x.s) % n;
    if len == 0 { len = n; }
    if len >= n { return None; }
    let r = Run { s: x.s, len };
    if x.sides(n).iter().chain(y.sides(n).iter()).all(|&e| r.has(e, n)) { Some(r) } else { None }
}
fn candidates(ra: Run, rb: Run, n: usize, kmax: usize) -> Vec<Bx> {
    let mut seen = HashSet::new();
    let mut out = vec![];
    for a in 0..=kmax { for b in 0..=kmax { for c in 0..=kmax { for d in 0..=kmax {
        let (Some(x), Some(y)) = (ext(ra, a, b, n), ext(rb, c, d, n)) else { continue };
        for bx in [Bx { l: x, r: y, single: false }, Bx { l: y, r: x, single: false }] {
            if bx.hlen(n).is_some() && seen.insert(bx) { out.push((a + b + c + d, bx)); }
        }
        for s in [span(x, y, n), span(y, x, n)].into_iter().flatten() {
            let bx = Bx { l: s, r: s, single: true };
            if bx.hlen(n).is_some() && seen.insert(bx) { out.push((a + b + c + d, bx)); }
        }
    }}}}
    out.sort_by_key(|(k, b)| (b.hlen(n).unwrap(), *k));
    out.into_iter().map(|x| x.1).collect()
}
fn clusters(fail: &[(usize, usize)], n: usize) -> Vec<Vec<(usize, usize)>> {
    let m = fail.len();
    let mut par: Vec<usize> = (0..m).collect();
    fn root(p: &mut Vec<usize>, x: usize) -> usize { let mut x = x; while p[x] != x { p[x] = p[p[x]]; x = p[x]; } x }
    let near = |a: usize, b: usize| { let d = (a + n - b) % n; d <= 1 || d == n - 1 };
    for x in 0..m { for y in 0..x {
        let (a, b) = (fail[x], fail[y]);
        if (near(a.0, b.0) && near(a.1, b.1)) || (near(a.0, b.1) && near(a.1, b.0)) { let (rx, ry) = (root(&mut par, x), root(&mut par, y)); par[rx] = ry; }
    }}
    let mut groups: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for x in 0..m { let r = root(&mut par, x); groups.entry(r).or_default().push(fail[x]); }
    let mut out: Vec<Vec<(usize, usize)>> = groups.into_values().collect();
    out.sort();
    out
}
fn norm(i: usize, j: usize) -> (usize, usize) { if i < j { (i, j) } else { (j, i) } }

struct Tau { status: String, boxes: Vec<Bx>, msg: String, b2: Vec<String> }

/// Theorem B at one tau: (B1)-(B3), boxes chosen automatically (auto) or given.
fn boxed_at(g: &Geo, tau2: &Q, given: &[Bx], auto: bool, kmax: usize, maxc: usize, deadline: Instant) -> Tau {
    let n = g.n;
    let mk = |st: &str, boxes: &[Bx], msg: String, b2l: Vec<String>| Tau { status: st.into(), boxes: boxes.to_vec(), msg, b2: b2l };
    if !(q(5) * tau2 < q(4) * &g.rc2) { return mk("OUT", &[], "tau not < (2/sqrt5) r_c".into(), vec![]); }
    let p = par(g, tau2);
    let mut bu = Budget { cells: 0, maxc, deadline, depth: 40 };
    let mut boxes: Vec<Bx> = vec![];
    let mut b2log: Vec<String> = vec![];
    let mut b2cache: HashMap<Bx, bool> = HashMap::new();
    for b in given {
        if !b1(g, b) { return mk("BOX_REFUSED", &[], format!("(B1) fails for {}", b.show(n)), vec![]); }
        match b2(g, b) { Ok(l) => b2log.extend(l), Err(e) => return mk("BOX_REFUSED", &[], format!("(B2) fails for {}: {e}", b.show(n)), vec![]) }
        boxes.push(*b);
    }
    let mut pending: Vec<(usize, usize)> = (0..n).flat_map(|i| ((i + 1)..n).map(move |j| (i, j))).collect();
    for _round in 0..6 {
        let mut fail: Vec<(usize, usize, PR)> = vec![];
        for &(i, j) in &pending {
            let r = decide_pair(g, &p, &boxes, i, j, &mut bu);
            if !matches!(r, PR::Closed) { fail.push((i, j, r)); }
        }
        if fail.is_empty() { return mk("GOOD", &boxes, format!("all cells closed ({} cells)", bu.cells), b2log); }
        let show = |r: &PR| match r {
            PR::Bad(i, s, j, t) => { let (a, b) = (point(&g.v, *i, s), point(&g.v, *j, t)); format!("exact pair outside every box with no confined arc: edge {i} s = {s}, edge {j} t = {t}, d = {:.9} (display)", f(&d2(&a, &b)).sqrt()) }
            PR::Und(m) => m.clone(),
            PR::Closed => String::new(),
        };
        let first_bad = fail.iter().find(|x| matches!(x.2, PR::Bad(..)));
        if !auto {
            return match first_bad { Some(x) => mk("BAD", &boxes, show(&x.2), b2log), None => mk("UNDECIDED", &boxes, show(&fail[0].2), b2log) };
        }
        if Instant::now() > deadline || bu.cells > maxc { return mk("UNDECIDED", &boxes, format!("budget: {}", show(&fail[0].2)), b2log); }
        let fl: Vec<(usize, usize)> = fail.iter().map(|x| (x.0, x.1)).collect();
        for cl in clusters(&fl, n) {
            let ra = min_run(&cl.iter().map(|x| x.0).collect::<Vec<_>>(), n);
            let rb = min_run(&cl.iter().map(|x| x.1).collect::<Vec<_>>(), n);
            let mut found = None;
            let mut tried = 0;
            for cand in candidates(ra, rb, n, kmax) {
                if boxes.contains(&cand) { continue; }
                if Instant::now() > deadline { break; }
                if !b1(g, &cand) { continue; }
                tried += 1;
                if tried > 400 { break; }
                let ok2 = *b2cache.entry(cand).or_insert_with(|| b2(g, &cand).is_ok());
                if !ok2 { continue; }
                // acceptance: the cluster and every edge pair near the box closes
                let mut test: Vec<Bx> = boxes.clone();
                test.push(cand);
                let (lx, rx) = (ext(cand.l, 1, 1, n).unwrap_or(cand.l), ext(if cand.single { cand.l } else { cand.r }, 1, 1, n).unwrap_or(cand.r));
                let mut acc: HashSet<(usize, usize)> = cl.iter().cloned().collect();
                for a in lx.sides(n) { for b in rx.sides(n) { if a != b { acc.insert(norm(a, b)); } } }
                let mut accv: Vec<(usize, usize)> = acc.into_iter().collect();
                accv.sort();
                if accv.iter().all(|&(i, j)| matches!(decide_pair(g, &p, &test, i, j, &mut bu), PR::Closed)) { found = Some(cand); break; }
            }
            match found {
                Some(b) => { b2log.extend(b2(g, &b).unwrap_or_default()); boxes.push(b); }
                None => {
                    let x = fail.iter().find(|x| cl.contains(&(x.0, x.1)) && matches!(x.2, PR::Bad(..))).or(fail.iter().find(|x| cl.contains(&(x.0, x.1)))).unwrap();
                    let st = if matches!(x.2, PR::Bad(..)) { "NOTGOOD" } else { "UNDECIDED" };
                    return mk(st, &boxes, format!("no admissible box found for the cluster {:?} (runs {:?} / {:?}, {} candidates with (B1) tried): {}", cl, ra, rb, tried, show(&x.2)), b2log);
                }
            }
        }
        pending = fl;
    }
    mk("UNDECIDED", &boxes, "round limit".into(), b2log)
}

// ------------------------------------------------------------------ (P2) the squares against W
fn edge_pos(v: &[Pt], e: usize, p: &Pt) -> (usize, Q) {
    let n = v.len();
    let (a, b) = (&v[e], &v[(e + 1) % n]);
    let dd = sub(b, a);
    let t = dot(&sub(p, a), &dd) / dot(&dd, &dd);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
struct SqRep { cyclic: usize, noncyc: usize, inw: usize, outw: usize, onb: usize, vertex: usize, min_out: Option<Q>, viol: Vec<String>, lines: Vec<String>, families: usize }
fn squares_vs_w(g: &Geo, tau2: &Q, boxes: &[Bx], sq: &doorways::exact::Squares) -> SqRep {
    let (v, n) = (&g.v, g.n);
    let p = par(g, tau2);
    let mut r = SqRep { cyclic: 0, noncyc: 0, inw: 0, outw: 0, onb: 0, vertex: 0, min_out: None, viol: vec![], lines: vec![], families: sq.families.len() };
    for (k, s) in sq.squares.iter().enumerate() {
        let pos: Vec<(usize, Q)> = (0..4).map(|j| edge_pos(v, s.edges[j], &s.corners[j])).collect();
        let key = |x: &(usize, Q)| q(x.0 as i64) + &x.1;
        let mut ks: Vec<(Q, usize)> = (0..4).map(|j| (key(&pos[j]), j)).collect();
        ks.sort_by(|a, b| a.0.cmp(&b.0));
        let lab: Vec<usize> = ks.iter().map(|x| x.1).collect();
        let distinct = (0..4).all(|w| ks[w].0 != ks[(w + 1) % 4].0);
        let fwd = (0..4).all(|w| (lab[w] + 1) % 4 == lab[(w + 1) % 4]);
        let bwd = (0..4).all(|w| (lab[(w + 1) % 4] + 1) % 4 == lab[w]);
        if !distinct || !(fwd || bwd) { r.noncyc += 1; r.lines.push(format!("square {k}: side {:.6} (display): NOT cyclic", f(&s.side2).sqrt())); continue; }
        r.cyclic += 1;
        let atv = pos.iter().any(|x| x.1.is_zero());
        if atv { r.vertex += 1; }
        let (mut inw, mut onb) = (false, false);
        let mut ms = vec![];
        for w in 0..4 {
            // marking: pair (c_w, c_{w-1}) in polygon order, forward arc from c_w through the other two corners
            let (ia, ib) = (lab[w], lab[(w + 3) % 4]);
            let (pa, pb) = (&pos[ia], &pos[ib]);
            let (ka, kb) = (key(pa), key(pb));
            let kb2 = if kb > ka { kb.clone() } else { &kb + q(n as i64) };
            let mut cs = vec![];
            for jj in 0..(2 * n) { let kj = q(jj as i64); if kj > ka && kj < kb2 { cs.push(jj % n); } }
            let fw = arc_few(&arc_pts(v, &s.corners[ia], &cs, &s.corners[ib]));
            let (ca, wa) = (confined(&fw, &p), weakly(&fw, &p));
            // box: p = corner ia, q = corner ib, forward arc from p to q
            let (mut ib_in, mut ib_cl) = (false, false);
            for b in boxes {
                // offsets along H (from its first vertex); I^L = [0, l.len], I^R = [r0, r0 + r.len]
                let hl = b.hlen(n).unwrap();
                let off = |x: &(usize, Q)| -> Option<Q> { let o = q(((x.0 + n - b.l.s) % n) as i64) + &x.1; if o <= q(hl as i64) { Some(o) } else { None } };
                let (Some(oa), Some(ob)) = (off(pa), off(pb)) else { continue };
                let (rr, r0) = if b.single { (b.l, 0) } else { (b.r, (b.r.s + n - b.l.s) % n) };
                let (l1, r0q, r1q) = (q(b.l.len as i64), q(r0 as i64), q((r0 + rr.len) as i64));
                if oa < ob && oa.is_positive() && oa < l1 && ob > r0q && ob < r1q { ib_in = true; }
                else if oa < ob && !oa.is_negative() && oa <= l1 && ob >= r0q && ob <= r1q { ib_cl = true; }
            }
            if ca || ib_in { inw = true; }
            if (wa && !ca) || (ib_cl && !ib_in) { onb = true; }
            ms.push(format!("({}{}{})", if ca { "Wa" } else if wa { "dWa" } else { "-" }, if ib_in { ",box" } else if ib_cl { ",dbox" } else { "" }, ""));
        }
        let onb = onb && !inw;
        if inw { r.inw += 1; } else {
            r.outw += 1;
            if r.min_out.as_ref().map_or(true, |m| &s.side2 < m) { r.min_out = Some(s.side2.clone()); }
            if &s.side2 < tau2 { r.viol.push(format!("SIDE VIOLATION: square {k} has no marking in W and side^2 = {} < tau^2 = {} (corners {:?})", s.side2, tau2, s.corners)); }
        }
        if onb { r.onb += 1; }
        r.lines.push(format!("square {k}: side {:.6} (display), edges {:?}, cyclic, corner at a vertex: {atv}, markings {}: marking in W: {inw}", f(&s.side2).sqrt(), s.edges, ms.join(" ")));
    }
    r
}

// ------------------------------------------------------------------ (P1) component gap
/// Theorem R with W = int(K n complement of Bad) (see the summary for the derivation):
/// cells of a uniform grid (G pieces per edge) of ORDERED pairs (p in piece u, q in piece v,
/// forward arc from p to q).  For each closed cell, exactly certified: forward arc h_c-set
/// (c outside the hull of the corners of the arc and the four cell end points), backward arc
/// h_c-set, NOT FAT (w <= d or E <= sqrt2 d or F <= (sqrt5/2) d on the whole cell, upper bounds
/// against the least d; or an arc of at most two segments), FAT (lower bounds against the
/// largest d), else UNDECIDED.  U = cells fat or undecided; components of U (8-neighbourhood
/// on the torus of cells); a component is bad if one of its cells is not certified forward
/// h_c-set.  g_comp^2 lower bound = least d^2 over the closed cells that are (in a bad
/// component, or not certified forward h_c-set, or undecided) and whose backward arc is not
/// certified an h_c-set.  Then S >= min(sqrt2 r_c, g_comp) given Theorem R (unrefereed).
fn sector_add(sec: &mut Option<(Pt, Pt)>, w: &Pt, ok: &mut bool) {
    // invariant: every vector added so far lies in the closed counter-clockwise cone from lo to
    // hi, and that cone has angle < pi (cross(lo, hi) > 0, or lo, hi of the same direction)
    if !*ok { return; }
    let Some((lo, hi)) = sec else { *sec = Some((w.clone(), w.clone())); return; };
    let (clw, cwh, clh) = (cross(lo, w), cross(w, hi), cross(lo, hi));
    let inside = if clh.is_zero() { clw.is_zero() && dot(lo, w).is_positive() } else { !clw.is_negative() && !cwh.is_negative() };
    if inside { return; }
    if clw.is_positive() && cross(hi, w).is_positive() { *hi = w.clone(); return; }
    if cross(w, lo).is_positive() && cwh.is_positive() { *lo = w.clone(); return; }
    *ok = false;
}
fn hset_sector(ws: &[Pt]) -> bool {
    let mut s = None;
    let mut ok = true;
    for w in ws { if w.0.is_zero() && w.1.is_zero() { return false; } sector_add(&mut s, w, &mut ok); }
    ok
}
struct GComp { g2: Option<Q>, cells: usize, und: usize, fatc: usize, bad_comps: usize, comps: usize, witness: String }
/// Leaf-level classification of one sub-cell (p in [a0, a1], q in [b0, b1], forward corners fcs).
struct Cls { u_any: bool, m_always: Option<Q>, m_ifbad: Option<Q>, und: usize, fat: usize }
fn qmin(x: &mut Option<Q>, y: Q) { if x.as_ref().map_or(true, |z| &y < z) { *x = Some(y); } }
fn cell_notfat(vs: &[Pt], a: &[Pt; 2], b: &[Pt; 2], dm: &Q) -> bool {
    if !dm.is_positive() { return false; }
    let ep = vs.iter().chain(b.iter()).flat_map(|z| a.iter().map(move |x| d2(z, x))).max().unwrap();
    let eq = vs.iter().chain(a.iter()).flat_map(|z| b.iter().map(move |x| d2(z, x))).max().unwrap();
    if ep <= dm * q(2) || eq <= dm * q(2) { return true; }
    let ms = [mid(&a[0], &b[0]), mid(&a[0], &b[1]), mid(&a[1], &b[0]), mid(&a[1], &b[1])];
    let f2 = vs.iter().chain(a.iter()).chain(b.iter()).flat_map(|z| ms.iter().map(move |m| d2(z, m))).max().unwrap();
    if f2 * q(4) <= dm * q(5) { return true; }
    let mut all = vs.to_vec();
    all.extend(a.iter().cloned());
    all.extend(b.iter().cloned());
    width2(&all) <= *dm
}
fn cell_fat(vs: &[Pt], a: &[Pt; 2], b: &[Pt; 2]) -> bool {
    // every arc of the cell contains the corners, a1 and b0; lower bounds against the largest d
    let dmax = a.iter().flat_map(|x| b.iter().map(move |y| d2(x, y))).max().unwrap();
    let mut inner = vs.to_vec();
    inner.push(a[1].clone());
    inner.push(b[0].clone());
    if !(width2(&inner) > dmax) { return false; }
    let el_p = inner.iter().map(|z| pseg2(z, &a[0], &a[1])).max().unwrap();
    let el_q = inner.iter().map(|z| pseg2(z, &b[0], &b[1])).max().unwrap();
    if !(el_p > &dmax * q(2) && el_q > &dmax * q(2)) { return false; }
    let ms = [mid(&a[0], &b[0]), mid(&a[0], &b[1]), mid(&a[1], &b[1]), mid(&a[1], &b[0])];
    let fl = inner.iter().map(|z| {
        let s: Vec<i32> = (0..4).map(|k| { let c = cross(&sub(&ms[(k + 1) % 4], &ms[k]), &sub(z, &ms[k])); if c.is_positive() { 1 } else if c.is_negative() { -1 } else { 0 } }).collect();
        if s.iter().all(|&x| x >= 0) || s.iter().all(|&x| x <= 0) { Q::zero() } else { (0..4).map(|k| pseg2(z, &ms[k], &ms[(k + 1) % 4])).min().unwrap() }
    }).max().unwrap();
    fl * q(4) > dmax * q(5)
}
fn classify(g: &Geo, fcs: &[usize], bcs: &[usize], a: [Pt; 2], b: [Pt; 2], depth: usize, out: &mut Cls) {
    let v = &g.v;
    let ends: Vec<Pt> = a.iter().chain(b.iter()).map(|x| sub(x, &g.c)).collect();
    let fw: Vec<Pt> = fcs.iter().map(|&k| sub(&v[k], &g.c)).chain(ends.iter().cloned()).collect();
    let bw: Vec<Pt> = bcs.iter().map(|&k| sub(&v[k], &g.c)).chain(ends.iter().cloned()).collect();
    let (fh, bh) = (hset_sector(&fw), hset_sector(&bw));
    let dm = segseg_d2(&a[0], &a[1], &b[0], &b[1]);
    let vs: Vec<Pt> = fcs.iter().map(|&k| v[k].clone()).collect();
    let nf = fcs.len() <= 1 || cell_notfat(&vs, &a, &b, &dm);
    if nf { if !fh && !bh { qmin(&mut out.m_always, dm); } return; }
    if bh { out.u_any = true; return; } // no contribution; in U (conservative)
    if !fh { out.u_any = true; qmin(&mut out.m_always, dm); return; }
    if cell_fat(&vs, &a, &b) { out.u_any = true; out.fat += 1; qmin(&mut out.m_ifbad, dm); return; }
    // undecided leaf with certified h_c-set forward arc: in K; it meets cl(Bad) only if its
    // U-component is bad (closed cells that touch are 8-neighbours), so it counts only then
    if depth == 0 { out.u_any = true; out.und += 1; qmin(&mut out.m_ifbad, dm); return; }
    let (am, bm) = (mid(&a[0], &a[1]), mid(&b[0], &b[1]));
    for (x0, x1) in [(&a[0], &am), (&am, &a[1])] { for (y0, y1) in [(&b[0], &bm), (&bm, &b[1])] {
        classify(g, fcs, bcs, [x0.clone(), x1.clone()], [y0.clone(), y1.clone()], depth - 1, out);
    }}
}
fn gcomp(g: &Geo, gp: usize, refine: usize, deadline: Instant) -> Result<GComp, String> {
    let (v, n) = (&g.v, g.n);
    let nn = n * gp;
    let pts: Vec<Pt> = (0..=nn).map(|u| if u == nn { v[0].clone() } else { point(v, u / gp, &Q::new(((u % gp) as i64).into(), (gp as i64).into())) }).collect();
    let idx = |u: usize, w: usize| u * nn + w;
    let mut inu = vec![false; nn * nn];
    let mut fwd_h = vec![true; nn * nn];
    let mut cls: Vec<Option<Cls>> = (0..nn * nn).map(|_| None).collect();
    let (mut und, mut fatc) = (0, 0);
    for u in 0..nn {
        if Instant::now() > deadline { return Err("time limit".into()); }
        let eu = u / gp;
        for w in 0..nn {
            let ew = w / gp;
            let id = idx(u, w);
            if u == w {
                // diagonal cell: lambda-small part (a sub-segment: not fat, in W) and lambda-large
                // part (backward arc a sub-segment, an h_c-set: no contribution); in U and bad (conservative)
                inu[id] = true; fwd_h[id] = false; continue;
            }
            let fcs: Vec<usize> = if eu == ew && u < w { vec![] } else { let mut c = vec![]; let mut k = eu; loop { k = (k + 1) % n; c.push(k); if k == ew { break; } } c };
            let bcs: Vec<usize> = if eu == ew && w < u { vec![] } else { let mut c = vec![]; let mut k = ew; loop { k = (k + 1) % n; c.push(k); if k == eu { break; } } c };
            let ends: Vec<Pt> = [&pts[u], &pts[u + 1], &pts[w], &pts[w + 1]].iter().map(|x| sub(x, &g.c)).collect();
            let fw: Vec<Pt> = fcs.iter().map(|&k| sub(&v[k], &g.c)).chain(ends.iter().cloned()).collect();
            fwd_h[id] = hset_sector(&fw);
            let mut c = Cls { u_any: false, m_always: None, m_ifbad: None, und: 0, fat: 0 };
            classify(g, &fcs, &bcs, [pts[u].clone(), pts[u + 1].clone()], [pts[w].clone(), pts[w + 1].clone()], refine, &mut c);
            inu[id] = c.u_any;
            und += c.und;
            fatc += c.fat;
            cls[id] = Some(c);
        }
    }
    // components of U (8-neighbourhood on the torus of cells); bad = contains a cell whose
    // forward arc is not certified an h_c-set
    let mut comp = vec![usize::MAX; nn * nn];
    let mut bad: Vec<bool> = vec![];
    for s in 0..nn * nn {
        if !inu[s] || comp[s] != usize::MAX { continue; }
        let k = bad.len();
        let mut st = vec![s];
        comp[s] = k;
        let mut isbad = false;
        while let Some(x) = st.pop() {
            if !fwd_h[x] { isbad = true; }
            let (u, w) = (x / nn, x % nn);
            for du in [nn - 1, 0, 1] { for dw in [nn - 1, 0, 1] {
                let y = idx((u + du) % nn, (w + dw) % nn);
                if inu[y] && comp[y] == usize::MAX { comp[y] = k; st.push(y); }
            }}
        }
        bad.push(isbad);
    }
    let mut best: Option<(Q, usize)> = None;
    for s in 0..nn * nn {
        let Some(c) = &cls[s] else { continue };
        let mut m = c.m_always.clone();
        if inu[s] && bad[comp[s]] { if let Some(x) = &c.m_ifbad { qmin(&mut m, x.clone()); } }
        if let Some(x) = m { if best.as_ref().map_or(true, |b| x < b.0) { best = Some((x, s)); } }
    }
    let witness = best.as_ref().map_or("-".into(), |(_, s)| format!("cell p piece {} (edge {}), q piece {} (edge {})", s / nn, s / nn / gp, s % nn, s % nn / gp));
    Ok(GComp { g2: best.map(|b| b.0), cells: nn * nn, und, fatc, bad_comps: bad.iter().filter(|&&b| b).count(), comps: bad.len(), witness })
}

// ------------------------------------------------------------------ polygon driver
fn load(src: &str) -> Result<Vec<Pt>, String> {
    if src.contains(';') { return parse_poly(src.rsplit('|').next().unwrap()); }
    let text = std::fs::read_to_string(src).map_err(|e| format!("{src}: {e}"))?;
    let first = text.lines().find(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).unwrap_or("");
    parse_poly(first.rsplit('|').next().unwrap_or(first))
}
fn geo(v: Vec<Pt>) -> Result<Geo, String> {
    let n = v.len();
    let (c, rc2) = deep_point(&v).ok_or("no interior point found")?;
    Ok(Geo { v, n, c, rc2 })
}
fn dec(x: &str) -> Option<Q> { let t = x.trim(); let t = if t.starts_with('.') { format!("0{t}") } else { t.to_string() }; parse_q(&t).ok() }

struct Opts { budget: f64, maximize: bool, gcomp: usize, kmax: usize, maxc: usize }

fn run_poly(name: &str, v: Vec<Pt>, glo: Option<Q>, ghi: Option<Q>, rho: Option<(Q, Q)>, o: &Opts) -> (String, Vec<String>) {
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(o.budget);
    let n = v.len();
    let mut extra = vec![];
    if !is_simple(&v) { return (format!("ROW\t{name}\t{n}\tSKIP\tnot simple"), extra); }
    let g = match geo(v) { Ok(g) => g, Err(e) => return (format!("ROW\t{name}\t{n}\tSKIP\t{e}"), extra) };
    let e9 = rat(1, 1_000_000_000);
    let (rlo2, rhi2) = match rho {
        Some((a, b)) => { let (a, b) = (&a - &e9, &b + &e9); (&a * &a, &b * &b) }
        None => match enclose_rho(&g.v, &rat(1, 100000), 40_000_000) { Ok(lo2) => { let one = Q::one() + rat(1, 100000); let hi2 = &lo2 * &one * &one; (lo2, hi2) } Err(e) => return (format!("ROW\t{name}\t{n}\tSKIP\trho: {e}"), extra) },
    };
    let sq = inscribed_squares(&g.v);
    let s2 = sq.squares.iter().map(|s| s.side2.clone()).max().unwrap_or_else(Q::zero);
    let fam = !sq.families.is_empty();
    let (gl, gh) = (glo.map(|x| &x - &e9), ghi.map(|x| &x + &e9));
    // rungs
    let cap2 = &g.rc2 * q(4) / q(5) * (Q::one() - rat(1, 1_000_000));
    let mut rungs: Vec<(String, Q)> = vec![];
    if let Some(gh) = &gh {
        let t = gh * (Q::one() + rat(1, 1_000_000));
        let t2 = &t * &t;
        if q(5) * &t2 < q(4) * &g.rc2 { rungs.push(("G_hi(1+1e-6)".into(), t2)); } else { rungs.push(("cap (2/sqrt5) r_c (1-1e-6)".into(), cap2.clone())); }
    }
    if let Some(gl) = &gl {
        for (c, lab) in [(rat(999, 1000), "0.999"), (rat(99, 100), "0.99"), (rat(9, 10), "0.9"), (rat(1, 2), "0.5")] {
            let t = &c * gl; let t2 = &t * &t;
            if q(5) * &t2 < q(4) * &g.rc2 { rungs.push((format!("{lab} G_lo"), t2)); }
        }
    }
    if rungs.is_empty() { for k in [1i64, 2, 4, 8, 16] { rungs.push((format!("cap/{k}^2"), &cap2 / q(k * k))); } }
    let mut trail = vec![];
    let mut best: Option<(Q, Tau)> = None;
    for (lab, t2) in &rungs {
        let r = boxed_at(&g, t2, &[], true, o.kmax, o.maxc, deadline);
        trail.push(format!("{lab}:{}{}", r.status, if r.status == "GOOD" { format!("[{} box]", r.boxes.len()) } else { String::new() }));
        if r.status == "GOOD" { best = Some((t2.clone(), r)); break; }
        if Instant::now() > deadline { trail.push("time limit".into()); break; }
    }
    if o.maximize {
        // upward: double tau^2 by 9/4 (tau by 3/2) to the cap, then bisect 6 times
        let mut lo = best.as_ref().map(|b| b.0.clone());
        let mut hi: Option<Q> = None;
        if let Some(l) = lo.clone() {
            let mut t2 = &l * rat(9, 4);
            loop {
                if Instant::now() > deadline { break; }
                if t2 >= cap2 { t2 = cap2.clone(); }
                let r = boxed_at(&g, &t2, &[], true, o.kmax, o.maxc, deadline);
                trail.push(format!("up {:.6}:{}", f(&t2).sqrt(), r.status));
                if r.status == "GOOD" { lo = Some(t2.clone()); best = Some((t2.clone(), r)); if t2 == cap2 { break; } t2 = &t2 * rat(9, 4); } else { hi = Some(t2); break; }
            }
            if let (Some(mut l), Some(mut h)) = (lo.clone(), hi.clone()) {
                for _ in 0..6 {
                    if Instant::now() > deadline { break; }
                    let tl = sqrt_down(&l); let th = sqrt_up(&h);
                    let tm = (&tl + &th) / q(2);
                    let tm = parse_q(&format!("{:.9}", f(&tm))).unwrap_or(tm);
                    let tm2 = &tm * &tm;
                    if !(tm2 > l && tm2 < h) { break; }
                    let r = boxed_at(&g, &tm2, &[], true, o.kmax, o.maxc, deadline);
                    trail.push(format!("bis {:.6}:{}", f(&tm2).sqrt(), r.status));
                    if r.status == "GOOD" { l = tm2.clone(); best = Some((tm2, r)); } else { h = tm2; }
                }
            }
        }
    }
    // verdicts (exact)
    let (bstr, cov, sqline, boxes_s) = match &best {
        None => ("-".to_string(), "NOT_COVERED".to_string(), "-".to_string(), "-".to_string()),
        Some((t2, r)) => {
            let tau = sqrt_down(t2);
            let cov = match (&gl, &gh) {
                (Some(gl), Some(gh)) => {
                    if t2 >= &(gh * gh) || t2 >= &(&rhi2 * q(2)) { "COVERED" }
                    else if t2 < &(gl * gl) && t2 < &(&rlo2 * q(2)) { "NOT_COVERED" } else { "UNDECIDED" }
                }
                _ => "NO_G",
            };
            // the squares against W at this tau
            let rep = squares_vs_w(&g, t2, &r.boxes, &sq);
            let par_s = if fam { "parity: n/a (sliding families)".to_string() }
                else if rep.onb > 0 || rep.vertex > 0 || rep.noncyc > 0 { format!("parity: not tested (boundary markings {}, corners at vertices {}, non-cyclic {})", rep.onb, rep.vertex, rep.noncyc) }
                else if rep.inw % 2 == 0 { "parity: in W EVEN (as predicted)".into() } else { "PARITY FAILURE: odd number of cyclic squares with a marking in W".into() };
            let sl = format!("cyclic {} (in W {}, not in W {}, boundary {}), min side not in W {}; side check {}; {}",
                rep.cyclic, rep.inw, rep.outw, rep.onb, rep.min_out.as_ref().map_or("-".into(), |m| format!("{:.6}", f(m).sqrt())),
                if rep.viol.is_empty() { "ok".to_string() } else { format!("VIOLATED ({})", rep.viol.len()) }, par_s);
            for x in &rep.viol { extra.push(format!("ALERT\t{name}\t{x}")); }
            if par_s.starts_with("PARITY FAILURE") { extra.push(format!("ALERT\t{name}\t{par_s}; tau^2 = {t2}; boxes {}; squares:", r.boxes.iter().map(|b| b.show(n)).collect::<Vec<_>>().join("; "))); for l in &rep.lines { extra.push(format!("ALERT\t{name}\t  {l}")); } }
            // b <= S (exact); with sliding families S is only a lower bound
            if t2 > &s2 { extra.push(format!("ALERT\t{name}\tBOUND EXCEEDS S: tau^2 = {t2} > S^2 = {s2}{}", if fam { " (sliding families: S from the list is a lower bound; inconclusive)" } else { " (complete list: REFUTES Theorem B or a bug)" })); }
            (format!("{:.9} (tau^2 = {t2})", f(&tau)), cov.to_string(), sl, if r.boxes.is_empty() { "no box".into() } else { r.boxes.iter().map(|b| b.show(n)).collect::<Vec<_>>().join("; ") })
        }
    };
    let mut gc = String::from("-");
    if o.gcomp > 0 {
        let dl = Instant::now() + Duration::from_secs_f64(o.budget.max(30.0));
        gc = match gcomp(&g, o.gcomp, 3, dl) {
            Ok(r) => {
                let gv = r.g2.as_ref().map_or("inf".into(), |x| format!("{:.9}", f(&sqrt_down(x))));
                let vs = match (&r.g2, &gl, &gh) {
                    (Some(x), Some(gl), Some(gh)) => if x >= &(gh * gh) { "g_comp >= g_mid PROVED" } else if x < &(gl * gl) { "g_comp lower bound < g_mid" } else { "undecided vs g_mid" },
                    (None, _, _) => "no contribution",
                    _ => "-",
                };
                let bnd = match &r.g2 { Some(x) => x.clone().min(&g.rc2 * q(2)), None => &g.rc2 * q(2) };
                if bnd > s2 { extra.push(format!("ALERT\t{name}\tg_comp BOUND EXCEEDS S: min(2 r_c^2, g_comp^2) = {bnd} > S^2 = {s2}{}", if fam { " (families: inconclusive)" } else { "" })); }
                format!("g_comp >= {gv} (grid {} per edge; cells {}, fat {}, undecided {}, U-components {} of which bad {}; {}; least cell: {})", o.gcomp, r.cells, r.fatc, r.und, r.comps, r.bad_comps, vs, r.witness)
            }
            Err(e) => format!("g_comp UNDECIDED ({e})"),
        };
    }
    let gstr = match (&gl, &gh) { (Some(a), Some(b)) => format!("[{:.9}, {:.9}]", f(a), f(b)), _ => "-".into() };
    let mstr = match (&gl, &gh) { (Some(a), Some(b)) => format!("[{:.9}, {:.9}]", f(a).min((2.0 * f(&rlo2)).sqrt()), f(b).min((2.0 * f(&rhi2)).sqrt())), _ => "-".into() };
    (format!("ROW\t{name}\t{n}\t{cov}\tb {bstr}\tS {:.9}{}\tg_mid {gstr}\trho [{:.9}, {:.9}]\tmin(sqrt2 rho, g_mid) {mstr}\tr_c {:.9}\tboxes: {boxes_s}\t{sqline}\t{gc}\ttrail {}\t({:.1} s)",
        f(&s2).sqrt(), if fam { " (lower bound: sliding families)" } else { "" }, f(&rlo2).sqrt(), f(&rhi2).sqrt(), f(&g.rc2).sqrt(), trail.join(" "), t0.elapsed().as_secs_f64()), extra)
}

// ------------------------------------------------------------------ validation
fn parse_box(s: &str) -> Option<Bx> {
    // "L:a-b,R:c-d" (split box) or "I:a-b" (single box); sides inclusive, a <= b
    let mut runs = vec![];
    let mut single = false;
    for part in s.split(',') {
        let (k, rng) = part.split_once(':')?;
        let (a, b) = rng.split_once('-')?;
        let (a, b): (usize, usize) = (a.parse().ok()?, b.parse().ok()?);
        if b < a { return None; }
        if k == "I" { single = true; }
        runs.push(Run { s: a, len: b + 1 - a });
    }
    if single { Some(Bx { l: runs[0], r: runs[0], single: true }) } else if runs.len() == 2 { Some(Bx { l: runs[0], r: runs[1], single: false }) } else { None }
}
fn mkgeo_c(v: Vec<Pt>) -> Geo { geo(v).expect("interior point") }

fn validate() -> String {
    let far = Instant::now() + Duration::from_secs(3600);
    let mut ch = Checks::new("boxj (given Theorem jt:box (and Proposition jt:reg) of paper D (see the paper))");
    let c21 = load("results/barriers/common21b.poly").expect("common21b");
    let n = c21.len();
    // ---- the note's appendix A.1 (vscheck) numbers, recomputed independently here
    ch.eq("common21b: 21 vertices", 21usize, n);
    ch.eq("common21b: |v5 v10|^2 = 40009/250000 (paper B)", rat(40009, 250000), d2(&c21[5], &c21[10]));
    for (lab, t2, want) in [("1/2", rat(1, 4), vec![(4, 9), (4, 10), (5, 9), (5, 10)]),
        ("39/10", rat(1521, 100), vec![(4, 6), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (6, 10), (8, 10), (17, 19), (17, 20), (18, 20)])] {
        let mut got = vec![];
        for i in 0..n { for j in (i + 1)..n {
            if j == i + 1 || (i == 0 && j == n - 1) { continue; }
            if segseg_d2(&c21[i], &c21[(i + 1) % n], &c21[j], &c21[(j + 1) % n]) < t2 { got.push((i, j)); }
        }}
        ch.case(&format!("common21b LIST t = {lab}: non-adjacent side pairs closer than t (note A.1)"), &format!("{want:?}"), &format!("{got:?}"), got == want);
    }
    let ymax = (4..=11).map(|k| c21[k].1.clone()).max().unwrap();
    let ymin = c21.iter().map(|p| p.1.clone()).min().unwrap();
    ch.case("common21b HEIGHT: max y over v4..v11 = 1/9, min y = -71/10 (note A.1)", "1/9, -71/10", &format!("{ymax}, {ymin}"), ymax == rat(1, 9) && ymin == rat(-71, 10));
    let mut ends_ok = true;
    for (k, sides) in [(4usize, [8usize, 9, 10]), (7, [8, 9, 10]), (8, [4, 5, 6]), (11, [4, 5, 6])] {
        for e in sides { if k == e || k == (e + 1) % n { continue; } if seg_d2(&c21[k], &c21[e], &c21[(e + 1) % n]) < rat(1521, 100) { ends_ok = false; } }
    }
    ch.case("common21b ENDS: v4, v7 at distance >= 39/10 from sides 8,9,10; v8, v11 from sides 4,5,6 (note A.1)", "true", &ends_ok.to_string(), ends_ok);
    let g21 = mkgeo_c(c21.clone());
    ch.case("common21b: rational interior point c, r_c in (10.0099, rho_hi] (rho in [10.011084, 10.011185])", "100.2 < r_c^2 <= 10.011185^2", &format!("{:.6}", f(&g21.rc2)), g21.rc2 > rat(1002, 10) && g21.rc2 <= rat(10011185, 1000000) * rat(10011185, 1000000));
    let note_box = parse_box("L:4-6,R:8-10").unwrap();
    ch.case("common21b note box I^L = v4..v7, I^R = v8..v11: (B1) H = v4..v11 is an h_c-set (note 4.1)", "true", &b1(&g21, &note_box).to_string(), b1(&g21, &note_box));
    let fr = b2(&g21, &note_box);
    ch.case("common21b note box: (B2) all 12 frontier families not fat (note A.1 FRONTIER)", "12 families not fat", &match &fr { Ok(l) => format!("{} families not fat", l.len()), Err(e) => e.clone() }, fr.as_ref().map_or(false, |l| l.len() == 12));
    let r = boxed_at(&g21, &rat(1521, 100), &[note_box], false, 3, 3_000_000, far);
    ch.case("common21b tau = 39/10 with the note's box (Proposition 4.1)", "GOOD", &r.status, r.status == "GOOD");
    let r = boxed_at(&g21, &rat(1521, 100), &[], false, 3, 3_000_000, far);
    ch.case("NEGATIVE common21b tau = 39/10 without a box (gapj: every tau in (0.40005, 0.894 rho) BAD)", "BAD", &r.status, r.status == "BAD");
    let r = boxed_at(&g21, &rat(1521, 100), &[], true, 3, 3_000_000, far);
    ch.case(&format!("common21b tau = 39/10, boxes chosen automatically (note: one box) [found: {}]", r.boxes.iter().map(|b| b.show(n)).collect::<Vec<_>>().join("; ")), "GOOD with 1 box", &format!("{} with {} box", r.status, r.boxes.len()), r.status == "GOOD" && r.boxes.len() == 1);
    let auto_box = r.boxes.clone();
    let r = boxed_at(&g21, &rat(395 * 395, 10000), &[note_box], false, 3, 3_000_000, far);
    ch.case("NEGATIVE common21b tau = 395/100 with the note's box (corridor pair at 3.9007 has no confined arc, outside the box)", "BAD", &r.status, r.status == "BAD");
    let r = boxed_at(&g21, &rat(395 * 395, 10000), &[], true, 3, 3_000_000, far);
    ch.case("NEGATIVE common21b tau = 395/100, automatic boxes (the corridor pair cannot be boxed: note 4.3)", "not GOOD", &r.status, r.status != "GOOD");
    let wrong = parse_box("L:9-10,R:4-5").unwrap();
    ch.case("NEGATIVE (B1): box I^L = sides 9..10, I^R = sides 4..5 (H runs round the big rooms, contains c in its hull)", "false", &b1(&g21, &wrong).to_string(), !b1(&g21, &wrong));
    let fatbox = parse_box("L:5-5,R:9-9").unwrap();
    let fb = b2(&g21, &fatbox);
    // hand check: frontier pair (v6, v10): d^2 = 2.5^2 + 0.964^2 = 7.18; the room arc v6 v7 v8 v9 v10 has width about 6, E >= 7.3, F >= 8.2: fat
    let hand = { let cs = vec![7, 8, 9]; let fw = arc_few(&arc_pts(&c21, &c21[6], &cs, &c21[10])); fat(&fw, &d2(&c21[6], &c21[10])) };
    ch.case("NEGATIVE (B2): the frontier pair (v6, v10) of the box I^L = side 5, I^R = side 9 is fat (hand: d = 2.68, w > 5.9, E > 7.3, F > 8.2)", "fat", if hand { "fat" } else { "not fat" }, hand);
    ch.case("NEGATIVE (B2): box I^L = side 5, I^R = side 9 refused", "refused", if fb.is_err() { "refused" } else { "accepted" }, fb.is_err());
    // the squares of common21b against W (note 4.2 / A.2)
    let sq = inscribed_squares(&c21);
    let rep = squares_vs_w(&g21, &rat(1521, 100), &[note_box], &sq);
    let mo = rep.min_out.as_ref().map(|m| f(m).sqrt()).unwrap_or(0.0);
    ch.case("common21b squares vs W(39/10, note box) (note 4.2: 15 cyclic, 2 in W, 13 not, smallest outside 3.966543, boundary 0)",
        "15 2 13 0 3.966543", &format!("{} {} {} {} {:.6}", rep.cyclic, rep.inw, rep.outw, rep.onb, mo), rep.cyclic == 15 && rep.inw == 2 && rep.outw == 13 && rep.onb == 0 && (mo - 3.966543).abs() < 5e-7 && rep.viol.is_empty());
    let inw_sides: Vec<String> = rep.lines.iter().filter(|l| l.ends_with("marking in W: true")).map(|l| l.split("side ").nth(1).unwrap().split(' ').next().unwrap().to_string()).collect();
    ch.case("common21b: the two squares with a marking in W have sides 6.085273, 5.289579 (note A.2)", "[\"6.085273\", \"5.289579\"]", &format!("{inw_sides:?}"), inw_sides == vec!["6.085273".to_string(), "5.289579".to_string()]);
    let rep2 = squares_vs_w(&g21, &rat(1521, 100), &auto_box, &sq);
    ch.case("common21b squares vs W(39/10, automatic box): side check holds, in W even", "no violation, even", &format!("{} violations, in W {}", rep2.viol.len(), rep2.inw), rep2.viol.is_empty() && rep2.inw % 2 == 0);
    // gapj agreement: GOOD cases need no box; BAD cases stay BAD without boxes
    let sqp = poly("0,0;4,0;4,4;0,4");
    let fd = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let ea = load("results/barriers/exampleA.poly").unwrap();
    let tri = poly("0,0;4,0;4,3");
    let dart = load("results/barriers/dart4.poly").unwrap();
    let p100 = load("results/barriers/P100.poly").unwrap();
    let cases: Vec<(&str, Vec<Pt>, Q, &str, bool)> = vec![
        ("4x4 square, tau = 1 (gapj GOOD)", sqp, q(1), "GOOD", true),
        ("dumbbell with finger, tau = 1 (gapj GOOD)", fd.clone(), q(1), "GOOD", true),
        ("NEGATIVE dumbbell with finger, tau = 101/100, no boxes (gapj BAD)", fd.clone(), rat(10201, 10000), "BAD", false),
        ("Example A, tau = 1 (gapj GOOD)", ea.clone(), q(1), "GOOD", true),
        ("NEGATIVE Example A, tau = 11/10, no boxes (gapj BAD)", ea.clone(), rat(121, 100), "BAD", false),
        ("3-4-5 triangle, tau = 1/2 (gapj GOOD)", tri.clone(), rat(1, 4), "GOOD", true),
        ("NEGATIVE 3-4-5 triangle, tau = 1 > (2/sqrt5) r_c", tri.clone(), q(1), "OUT", true),
        ("dart4, tau = 53/100 (gapj GOOD, results/barriers/dart4.gapj.txt)", dart.clone(), rat(2809, 10000), "GOOD", true),
        ("dart4, tau = 1 (gapj GOOD)", dart.clone(), q(1), "GOOD", true),
        ("P(100), tau = 5/4 (gapj GOOD)", p100.clone(), rat(25, 16), "GOOD", true),
    ];
    for (nm, v, t2, want, auto) in cases {
        let gg = mkgeo_c(v.clone());
        let r = boxed_at(&gg, &t2, &[], auto, 3, 5_000_000, far);
        let got = if r.status == "GOOD" && !r.boxes.is_empty() { format!("GOOD with {} boxes", r.boxes.len()) } else { r.status.clone() };
        ch.case(&format!("boxj {nm}"), want, &got, got == want);
        if r.status == "GOOD" {
            let s = inscribed_squares(&v);
            let s2 = s.squares.iter().map(|x| x.side2.clone()).max().unwrap();
            let rp = squares_vs_w(&gg, &t2, &r.boxes, &s);
            ch.case(&format!("boxj {nm}: tau <= S and side check"), "ok", if t2 <= s2 && rp.viol.is_empty() { "ok" } else { "VIOLATION" }, t2 <= s2 && rp.viol.is_empty());
        }
    }
    // Example A at 11/10 with automatic boxes: the corridor pair has an arc round the far room;
    // if that arc is an h_c-set a box may make it GOOD; any GOOD must keep tau <= S = 20.
    {
        let gg = mkgeo_c(ea.clone());
        let r = boxed_at(&gg, &rat(121, 100), &[], true, 3, 5_000_000, far);
        let s = inscribed_squares(&ea);
        let ok = if r.status == "GOOD" { squares_vs_w(&gg, &rat(121, 100), &r.boxes, &s).viol.is_empty() } else { true };
        ch.case(&format!("Example A tau = 11/10 automatic boxes [{}: {}]: GOOD only with no side violation", r.status, r.boxes.iter().map(|b| b.show(ea.len())).collect::<Vec<_>>().join("; ")), "consistent", if ok { "consistent" } else { "VIOLATION" }, ok);
    }
    // h_c-set sector test against the brute-force is_hset (exact; random rational inputs)
    {
        let mut agree = true;
        let mut seed: u64 = 12345;
        let mut rnd = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((seed >> 33) % 21) as i64 - 10 };
        for _ in 0..3000 {
            let k = 1 + (rnd().unsigned_abs() as usize % 6);
            let pts: Vec<Pt> = (0..k).map(|_| (q(rnd()), q(rnd()))).collect();
            if pts.iter().any(|p| p.0.is_zero() && p.1.is_zero()) { continue; }
            let c0 = (q(0), q(0));
            if hset_sector(&pts) != is_hset(&pts, &c0) { agree = false; }
        }
        ch.case("h_c-set by angular sector (used by g_comp) agrees with jointtest's is_hset on 3000 random exact point sets", "agree", if agree { "agree" } else { "DISAGREE" }, agree);
    }
    // g_comp sanity: two-segment arcs are not fat; common21b component gap vs the note's 4.3 claim (corridor: Gamma_W <= 3.9007)
    {
        let r = gcomp(&g21, 4, 3, far).unwrap();
        let gv = r.g2.clone().unwrap_or_else(Q::zero);
        let s2 = inscribed_squares(&c21).squares.iter().map(|x| x.side2.clone()).max().unwrap();
        ch.case("common21b g_comp (grid 4, refine 3): consistency, not a known answer: >= 39/10 (note 4.1, the box region is one of the regions of Theorem R) and <= 3.9007 (note 4.3: the corridor pair, d = 3.900689, is outside every region) and <= S",
            "in [3.9, 3.9007]", &format!("{:.9}", f(&gv).sqrt()), gv >= rat(1521, 100) && gv <= rat(390070 * 390070, 100000 * 100000) && gv <= s2);
    }
    ch.library();
    ch.finish()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    println!("# boxj: Theorem B (box theorem) and Theorem R (region theorem) of drafts/moonshot-variable-scale.md -- given Theorem jt:box of paper D (see the paper)");
    println!("# every bound printed below is PROVED by exact arithmetic GIVEN Theorem jt:box (resp. Proposition jt:reg) of paper D (see the paper)");
    if std::env::var("BOXJ_DEV_SKIP_VALIDATION").is_err() { let _vb = validate(); } else { println!("# DEVELOPMENT RUN: validation skipped; output not citable"); }
    if args.iter().any(|a| a == "--validate") { return; }
    let o = Opts {
        budget: get("--budget").map(|x| x.parse().unwrap()).unwrap_or(60.0),
        maximize: args.iter().any(|a| a == "--maximize"),
        gcomp: get("--gcomp").map(|x| x.parse().unwrap()).unwrap_or(0),
        kmax: get("--kmax").map(|x| x.parse().unwrap()).unwrap_or(3),
        maxc: get("--max-cells").map(|x| x.parse().unwrap()).unwrap_or(3_000_000),
    };
    if let Some(path) = get("--file") {
        let v = load(&path).expect("polygon");
        let g = mkgeo_c(v.clone());
        let n = g.n;
        println!("# {path}: n {n}, c = ({}, {}), r_c = {:.9}", g.c.0, g.c.1, f(&g.rc2).sqrt());
        let given: Vec<Bx> = get("--box").map(|s| s.split(';').map(|b| parse_box(b).expect("box")).collect()).unwrap_or_default();
        let auto = !args.iter().any(|a| a == "--noauto");
        let sq = inscribed_squares(&g.v);
        for t in get("--tau").expect("--tau").split(',') {
            let x = parse_q(t).unwrap();
            let t2 = &x * &x;
            let far = Instant::now() + Duration::from_secs_f64(o.budget);
            let r = boxed_at(&g, &t2, &given, auto, o.kmax, o.maxc, far);
            println!("TAU\t{t}\t{}\tboxes: {}\t{}", r.status, if r.boxes.is_empty() { "none".into() } else { r.boxes.iter().map(|b| b.show(n)).collect::<Vec<_>>().join("; ") }, r.msg);
            for l in &r.b2 { println!("  B2 {l}"); }
            if r.status == "GOOD" && args.iter().any(|a| a == "--squares") {
                let rep = squares_vs_w(&g, &t2, &r.boxes, &sq);
                for l in &rep.lines { println!("  {l}"); }
                for l in &rep.viol { println!("  ALERT {l}"); }
                println!("  SQUARES cyclic {} in W {} not in W {} boundary {} non-cyclic {}", rep.cyclic, rep.inw, rep.outw, rep.onb, rep.noncyc);
            }
        }
        if o.gcomp > 0 {
            let r = gcomp(&g, o.gcomp, 3, Instant::now() + Duration::from_secs_f64(o.budget));
            match r { Ok(r) => println!("GCOMP grid {}: g_comp >= {} ; cells {}, fat {}, undecided {}, comps {}, bad {}; {}", o.gcomp, r.g2.map_or("inf".into(), |x| format!("{:.9}", f(&sqrt_down(&x)))), r.cells, r.fatc, r.und, r.comps, r.bad_comps, r.witness), Err(e) => println!("GCOMP UNDECIDED {e}") }
        }
        return;
    }
    let list = get("--list").expect("--list FILE or --file PATH");
    let threads: usize = get("--threads").map(|x| x.parse().unwrap()).unwrap_or(4).min(4);
    let items: Vec<Vec<String>> = std::fs::read_to_string(&list).expect("list").lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| l.split('\t').map(|s| s.to_string()).collect()).collect();
    println!("# list {list}: {} polygons, threads {threads}, budget {} s per polygon, kmax {}, maximize {}, gcomp grid {}", items.len(), o.budget, o.kmax, o.maximize, o.gcomp);
    println!("# ROW name n verdict b(P) S g_mid rho min(sqrt2 rho,g_mid) r_c boxes squares-vs-W g_comp trail (time)");
    println!("# verdict: COVERED = b(P) >= min(sqrt2 rho, g_mid) PROVED given Theorem B; NOT_COVERED = b(P) < min(..) PROVED (or no GOOD tau); UNDECIDED = enclosures overlap");
    let items = Arc::new(items);
    let next = Arc::new(AtomicUsize::new(0));
    let out = Arc::new(Mutex::new(()));
    let o = Arc::new(o);
    let mut hs = vec![];
    for _ in 0..threads {
        let (items, next, out, o) = (items.clone(), next.clone(), out.clone(), o.clone());
        hs.push(std::thread::spawn(move || loop {
            let k = next.fetch_add(1, Ordering::SeqCst);
            if k >= items.len() { break; }
            let it = &items[k];
            let (line, extra) = match load(&it[1]) {
                Err(e) => (format!("ROW\t{}\t-\tSKIP\tparse error {e}", it[0]), vec![]),
                Ok(v) => {
                    let glo = it.get(2).and_then(|x| dec(x));
                    let ghi = it.get(3).and_then(|x| dec(x));
                    let rho = match (it.get(5).and_then(|x| dec(x)), it.get(6).and_then(|x| dec(x))) { (Some(a), Some(b)) if a.is_positive() => Some((a, b)), _ => None };
                    run_poly(&it[0], v, glo, ghi, rho, &o)
                }
            };
            let _g = out.lock().unwrap();
            println!("{line}");
            for e in extra { println!("{e}"); }
        }));
    }
    for h in hs { h.join().unwrap(); }
}
