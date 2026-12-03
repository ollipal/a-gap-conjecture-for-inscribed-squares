//! refladder: referee's exact recheck of drafts/moonshot-ladders-size.md (the horn 42-gon,
//! Proposition H; the "fat only at long frontier pairs" weakening of the box theorem).
//!
//! Written from the definitions, independently of laddercert and gapmid.  Every decision is made
//! in exact rational arithmetic (BigRational).  Floating point is used (a) for display and (b) to
//! PROPOSE points (an interior point with a large distance to the polygon, a midpoint-admissible
//! pair); every proposed object is then checked exactly, and nothing is concluded from a float.
//! What the program cannot decide it reports as UNDECIDED / NOT CERTIFIED; it never guesses.
//! From the library `doorways::exact` only `parse_poly` and `inscribed_squares` are used, the
//! latter as a source of candidate squares: every square that is used is re-verified here from the
//! definition (corners on the polygon, four equal sides, right angles, cyclic order).
//!
//! Definitions.  Polygon v_0 .. v_{n-1}, positively oriented, side i = [v_i, v_{i+1}]; a point of
//! the polygon has the global parameter g = i + t (t in [0,1) on side i).  A pair (p, q), p != q,
//! has the forward arc A from p in the positive direction to q, chord d = |p - q|, m = (p + q)/2.
//!   fat (jt:fat):  w(A) > d,  E(A) = min(max_A |x-p|, max_A |x-q|) > sqrt2 d,  F(A) = max_A |x-m| > (sqrt5/2) d.
//! For a polygonal arc all three maxima and the width are attained on the set
//! {p, q} u {vertices of the arc} (convexity; the width of a set is the width of its hull).
//!
//! Cells.  Each side is cut into M equal pieces; a cell is (piece s of p) x (piece t of q), s != t.
//! V = the vertices on the forward arc of every pair of the cell.  D = the largest chord of the cell
//! (attained at one of the four corner pairs, |p - q|^2 being convex).  SUFFICIENT TEST:
//!   (w)  width(V) > D;
//!   (Ep) some z in V with dist(z, piece of p)^2 > 2 D^2;   (Eq) some z in V with dist(z, piece of q)^2 > 2 D^2;
//!   (F)  some z in V with dist(z, K)^2 > (5/4) D^2, K = the parallelogram of the midpoints (p+q)/2.
//! Then every pair p != q of the closed cell is fat.  Two certified cells with a common EDGE lie in
//! one component of the fat set (the common edge contains pairs with p != q; a closed cell minus
//! the diagonal is connected).  Corner contacts are not used.  A certified cell (s, s-1) contains
//! pairs whose backward arc is arbitrarily short: a TOP cell.
//!
//!   refladder [--m 8]      (run in code/rust; reads ../results/ladder and ../results/barriers)
use doorways::exact::{inscribed_squares, parse_poly, Pt, Q};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{HashMap, VecDeque};

fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn qr(n: i64, d: i64) -> Q { Q::new(n.into(), d.into()) }
fn qs(s: &str) -> Q { let mut it = s.split('/'); let a: num_bigint::BigInt = it.next().unwrap().trim().parse().unwrap(); match it.next() { Some(b) => Q::new(a, b.trim().parse().unwrap()), None => Q::from_integer(a) } }
fn fl(x: &Q) -> f64 { x.to_f64().unwrap_or(f64::NAN) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn add(a: &Pt, b: &Pt) -> Pt { (&a.0 + &b.0, &a.1 + &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let e = sub(a, b); dot(&e, &e) }
fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1)) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / qi(2), (&a.1 + &b.1) / qi(2)) }
fn l1(a: &Pt, b: &Pt) -> Q { let e = sub(a, b); e.0.abs() + e.1.abs() } // >= |a - b|
/// squared distance from z to the closed segment ab
fn ptseg2(z: &Pt, a: &Pt, b: &Pt) -> Q {
    let ab = sub(b, a); let az = sub(z, a);
    let l = dot(&ab, &ab);
    if l.is_zero() { return dot(&az, &az); }
    let u = dot(&az, &ab);
    if !u.is_positive() { dot(&az, &az) } else if u >= l { d2(z, b) } else { let c = cross(&az, &ab); &c * &c / l }
}
/// squared distance between two closed segments (0 if they meet)
fn segseg2(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
    let o1 = cross(&sub(b, a), &sub(c, a)); let o2 = cross(&sub(b, a), &sub(d, a));
    let o3 = cross(&sub(d, c), &sub(a, c)); let o4 = cross(&sub(d, c), &sub(b, c));
    if (&o1 * &o2).is_negative() && (&o3 * &o4).is_negative() { return Q::zero(); }
    ptseg2(a, c, d).min(ptseg2(b, c, d)).min(ptseg2(c, a, b)).min(ptseg2(d, a, b))
}
/// convex hull, counter-clockwise, no three collinear; fewer than 3 points if degenerate
fn hull(pts: &[Pt]) -> Vec<Pt> {
    let mut ps: Vec<Pt> = pts.to_vec();
    ps.sort(); ps.dedup();
    if ps.len() < 3 { return ps; }
    let turn = |a: &Pt, b: &Pt, c: &Pt| cross(&sub(b, a), &sub(c, b));
    let mut h: Vec<Pt> = Vec::new();
    for p in &ps { while h.len() >= 2 && !turn(&h[h.len() - 2], &h[h.len() - 1], p).is_positive() { h.pop(); } h.push(p.clone()); }
    let lo = h.len() + 1;
    for p in ps.iter().rev().skip(1) { while h.len() >= lo && !turn(&h[h.len() - 2], &h[h.len() - 1], p).is_positive() { h.pop(); } h.push(p.clone()); }
    h.pop();
    h
}
/// squared width of a finite set (least breadth; attained in a direction orthogonal to a hull edge)
fn width2(pts: &[Pt]) -> Q {
    let h = hull(pts);
    if h.len() < 3 { return Q::zero(); }
    let mut best: Option<Q> = None;
    for i in 0..h.len() {
        let (a, b) = (&h[i], &h[(i + 1) % h.len()]);
        let e = sub(b, a); let l = dot(&e, &e);
        let mut mx = Q::zero();
        for z in &h { let c = cross(&e, &sub(z, a)); let c2 = &c * &c; if c2 > mx { mx = c2; } }
        let w = mx / l;
        if best.as_ref().map_or(true, |b| w < *b) { best = Some(w); }
    }
    best.unwrap()
}
/// squared distance from z to the convex hull of pts
fn dist2_hull(z: &Pt, pts: &[Pt]) -> Q {
    let h = hull(pts);
    match h.len() { 0 => panic!("empty"), 1 => return d2(z, &h[0]), 2 => return ptseg2(z, &h[0], &h[1]), _ => {} }
    let k = h.len();
    if (0..k).all(|i| !cross(&sub(&h[(i + 1) % k], &h[i]), &sub(z, &h[i])).is_negative()) { return Q::zero(); }
    (0..k).map(|i| ptseg2(z, &h[i], &h[(i + 1) % k])).min().unwrap()
}
fn area2(v: &[Pt]) -> Q { let n = v.len(); (0..n).map(|i| cross(&v[i], &v[(i + 1) % n])).fold(Q::zero(), |a, b| a + b) }
/// simple polygon: distinct vertices, adjacent sides meet only in their vertex, other sides are disjoint
fn simple(v: &[Pt]) -> bool {
    let n = v.len();
    if n < 3 { return false; }
    for i in 0..n { for j in (i + 1)..n {
        if v[i] == v[j] { return false; }
        let (a, b, c, d) = (&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]);
        if j == i + 1 || (i == 0 && j == n - 1) {
            let (s, x, y) = if j == i + 1 { (b, a, d) } else { (a, b, c) };
            let (e, f) = (sub(x, s), sub(y, s));
            if cross(&e, &f).is_zero() && dot(&e, &f).is_positive() { return false; }
        } else if segseg2(a, b, c, d).is_zero() { return false; }
    }}
    true
}
fn bd2(v: &[Pt], o: &Pt) -> Q { let n = v.len(); (0..n).map(|i| ptseg2(o, &v[i], &v[(i + 1) % n])).min().unwrap() }
/// Some(true) inside, Some(false) outside, None on the polygon (undecided)
fn inside(v: &[Pt], o: &Pt) -> Option<bool> {
    if bd2(v, o).is_zero() { return None; }
    let n = v.len(); let mut c = false;
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        if (a.1 > o.1) != (b.1 > o.1) {
            let x = &a.0 + (&o.1 - &a.1) * (&b.0 - &a.0) / (&b.1 - &a.1);
            if x > o.0 { c = !c; }
        }
    }
    Some(c)
}

struct Poly { v: Vec<Pt>, n: usize }
impl Poly {
    fn new(v: Vec<Pt>) -> Poly { let n = v.len(); Poly { v, n } }
    fn side(&self, i: usize) -> (&Pt, &Pt) { (&self.v[i % self.n], &self.v[(i + 1) % self.n]) }
    fn at(&self, i: usize, t: &Q) -> Pt { let (a, b) = self.side(i); lerp(a, b, t) }
    fn split(g: &Q) -> (usize, Q) { let i = g.floor().to_integer().to_usize().unwrap(); (i, g - qi(i as i64)) }
    fn pt(&self, g: &Q) -> Pt { let (i, t) = Self::split(g); self.at(i, &t) }
    /// indices i+1, ..., j (cyclic); all n indices if i == j
    fn between(&self, i: usize, j: usize) -> Vec<usize> { let mut out = vec![]; let mut k = (i + 1) % self.n; loop { out.push(k); if k == j { break; } k = (k + 1) % self.n; } out }
    /// the vertices on the forward arc from the point with parameter gp to the point with parameter gq
    fn arc_verts(&self, gp: &Q, gq: &Q) -> Vec<usize> {
        let (i, _) = Self::split(gp); let (j, _) = Self::split(gq);
        if i != j { self.between(i, j) } else if gq > gp { vec![] } else { self.between(i, i) }
    }
    /// the exact definition of a fat pair
    fn fat(&self, gp: &Q, gq: &Q) -> bool {
        if gp == gq { return false; }
        let (p, q) = (self.pt(gp), self.pt(gq));
        if p == q { return false; }
        let mut arc: Vec<Pt> = vec![p.clone(), q.clone()];
        for k in self.arc_verts(gp, gq) { arc.push(self.v[k].clone()); }
        let d = d2(&p, &q);
        if !(width2(&arc) > d) { return false; }
        let m = mid(&p, &q);
        let f = arc.iter().map(|x| d2(x, &m)).max().unwrap();
        if !(f * qi(4) > qi(5) * &d) { return false; }
        let ep = arc.iter().map(|x| d2(x, &p)).max().unwrap();
        let eq = arc.iter().map(|x| d2(x, &q)).max().unwrap();
        ep.min(eq) > qi(2) * d
    }
    /// global parameters of a point of the polygon (empty if it is not on the polygon)
    fn locate(&self, c: &Pt) -> Vec<Q> {
        let mut out = vec![];
        for i in 0..self.n {
            let (a, b) = self.side(i);
            let ab = sub(b, a); let ac = sub(c, a);
            if !cross(&ab, &ac).is_zero() { continue; }
            let t = dot(&ac, &ab) / dot(&ab, &ab);
            if !t.is_negative() && t < Q::one() { out.push(qi(i as i64) + t); }
        }
        out
    }
}

/// A verified inscribed square: side^2, the parameters of the corners in the order round the
/// square, cyclic or not, and the parameters sorted along the polygon.
struct Sq { side2: Q, cyclic: bool, pos: Vec<Q> }
/// Checks from the definition that the four points are the corners of a square, in the order round
/// it, and that each lies on the polygon.  None if any of this fails.
fn verify_square(poly: &Poly, c: &[Pt; 4]) -> Option<Sq> {
    let e = sub(&c[1], &c[0]);
    let s2 = dot(&e, &e);
    if s2.is_zero() { return None; }
    let rot = (-e.1.clone(), e.0.clone());
    let nrot = (e.1.clone(), -e.0.clone());
    let ccw = c[2] == add(&c[1], &rot) && c[3] == add(&c[0], &rot);
    let cw = c[2] == add(&c[1], &nrot) && c[3] == add(&c[0], &nrot);
    if !ccw && !cw { return None; }
    // redundant, from the definition: four equal sides and two equal diagonals
    for k in 0..4 { if d2(&c[k], &c[(k + 1) % 4]) != s2 { return None; } }
    if d2(&c[0], &c[2]) != qi(2) * &s2 || d2(&c[1], &c[3]) != qi(2) * &s2 { return None; }
    let mut g = vec![];
    for k in 0..4 { let l = poly.locate(&c[k]); if l.len() != 1 { return None; } g.push(l[0].clone()); }
    let mut ord: Vec<usize> = (0..4).collect();
    ord.sort_by(|&a, &b| g[a].cmp(&g[b]));
    let distinct = (0..3).all(|k| g[ord[k]] != g[ord[k + 1]]);
    let up = (0..4).all(|k| (ord[(k + 1) % 4] + 4 - ord[k]) % 4 == 1);
    let down = (0..4).all(|k| (ord[(k + 1) % 4] + 4 - ord[k]) % 4 == 3);
    let pos: Vec<Q> = ord.iter().map(|&k| g[k].clone()).collect();
    Some(Sq { side2: s2, cyclic: distinct && (up || down), pos })
}
/// marking k of a cyclic square: the closing pair (p, q) = (corner k, corner k-1) in the order along
/// the polygon; its forward arc runs through the other two corners.
fn marking(sq: &Sq, k: usize) -> (Q, Q) { (sq.pos[k].clone(), sq.pos[(k + 3) % 4].clone()) }

// ------------------------------------------------------------------ cells of fat pairs
struct Grid<'a> { poly: &'a Poly, m: usize, nm: usize, w2: HashMap<(usize, usize, bool), Q>, cert: Vec<bool>, dist: Vec<i32>, par: Vec<u32> }
impl<'a> Grid<'a> {
    fn piece(&self, s: usize) -> (Pt, Pt) { let (i, u) = (s / self.m, s % self.m); (self.poly.at(i, &qr(u as i64, self.m as i64)), self.poly.at(i, &qr(u as i64 + 1, self.m as i64))) }
    fn vset(&self, s: usize, t: usize) -> Option<Vec<usize>> {
        let (i, u, j, w) = (s / self.m, s % self.m, t / self.m, t % self.m);
        if s == t { return None; }
        if i != j { Some(self.poly.between(i, j)) } else if w < u { Some(self.poly.between(i, i)) } else { None }
    }
    fn certify(&mut self, s: usize, t: usize) -> bool {
        let Some(idx) = self.vset(s, t) else { return false; };
        let (i, j) = (s / self.m, t / self.m);
        let wrap = i == j;
        let (p0, p1) = self.piece(s); let (q0, q1) = self.piece(t);
        let dd = d2(&p0, &q0).max(d2(&p0, &q1)).max(d2(&p1, &q0)).max(d2(&p1, &q1));
        let poly = self.poly;
        let w = self.w2.entry((i, j, wrap)).or_insert_with(|| { let pts: Vec<Pt> = idx.iter().map(|&k| poly.v[k].clone()).collect(); width2(&pts) });
        if !(*w > dd) { return false; }
        let two = qi(2) * &dd;
        let five4 = qr(5, 4) * &dd;
        let mids = [mid(&p0, &q0), mid(&p0, &q1), mid(&p1, &q0), mid(&p1, &q1)];
        let (mut ep, mut eq, mut f) = (false, false, false);
        for &k in &idx {
            let z = &poly.v[k];
            if !ep && ptseg2(z, &p0, &p1) > two { ep = true; }
            if !eq && ptseg2(z, &q0, &q1) > two { eq = true; }
            if !f && dist2_hull(z, &mids) > five4 { f = true; }
            if ep && eq && f { return true; }
        }
        false
    }
    fn is_top(&self, s: usize, t: usize) -> bool { t == (s + self.nm - 1) % self.nm }
    fn build(poly: &'a Poly, m: usize) -> Grid<'a> {
        let nm = poly.n * m;
        let mut g = Grid { poly, m, nm, w2: HashMap::new(), cert: vec![false; nm * nm], dist: vec![-1; nm * nm], par: vec![u32::MAX; nm * nm] };
        for s in 0..nm { for t in 0..nm { let c = g.certify(s, t); g.cert[s * nm + t] = c; } }
        let mut qu = VecDeque::new();
        for s in 0..nm { let t = (s + nm - 1) % nm; if g.cert[s * nm + t] { g.dist[s * nm + t] = 0; qu.push_back((s, t)); } }
        while let Some((s, t)) = qu.pop_front() {
            for (s2, t2) in [((s + 1) % nm, t), ((s + nm - 1) % nm, t), (s, (t + 1) % nm), (s, (t + nm - 1) % nm)] {
                if s2 == t2 || !g.cert[s2 * nm + t2] || g.dist[s2 * nm + t2] >= 0 { continue; }
                g.dist[s2 * nm + t2] = g.dist[s * nm + t] + 1; g.par[s2 * nm + t2] = (s * nm + t) as u32; qu.push_back((s2, t2));
            }
        }
        g
    }
    fn cells_of(&self, gq: &Q) -> Vec<usize> {
        let x = gq * qi(self.m as i64);
        let f = x.floor().to_integer().to_usize().unwrap() % self.nm;
        let mut c = vec![f];
        if x.is_integer() { c.push((f + self.nm - 1) % self.nm); }
        c
    }
    /// the chain of certified cells from a cell that contains the pair to a TOP cell, if one is certified
    fn chain(&self, gp: &Q, gq: &Q) -> Option<Vec<(usize, usize)>> {
        let mut best: Option<usize> = None;
        for &s in &self.cells_of(gp) { for &t in &self.cells_of(gq) {
            let k = s * self.nm + t;
            if s != t && self.cert[k] && self.dist[k] >= 0 && best.map_or(true, |b| self.dist[k] < self.dist[b]) { best = Some(k); }
        }}
        let mut cur = best?;
        let mut out = vec![];
        loop { out.push((cur / self.nm, cur % self.nm)); if self.par[cur] == u32::MAX { break; } cur = self.par[cur] as usize; }
        Some(out)
    }
    /// independent re-verification of a chain: every cell certified again, consecutive cells share an
    /// edge, the last is a TOP cell, and the exact definition of fat holds at the centre of every cell
    fn recheck(&mut self, ch: &[(usize, usize)], gp: &Q, gq: &Q) -> bool {
        let nm = self.nm;
        let m = qi(self.m as i64);
        let (s0, t0) = ch[0];
        let inp = |s: usize, g: &Q| { let x = g * &m; qi(s as i64) <= x && x <= qi(s as i64 + 1) };
        if !inp(s0, gp) || !inp(t0, gq) { return false; }
        for w in ch.windows(2) {
            let ((s, t), (s2, t2)) = (w[0], w[1]);
            let es = s == s2 && (t2 == (t + 1) % nm || t == (t2 + 1) % nm);
            let et = t == t2 && (s2 == (s + 1) % nm || s == (s2 + 1) % nm);
            if !(es || et) { return false; }
        }
        for &(s, t) in ch {
            if s == t || !self.certify(s, t) { return false; }
            let gc = |x: usize| (qi(x as i64) + qr(1, 2)) / &m;
            if !self.poly.fat(&gc(s), &gc(t)) { return false; }
        }
        let (s, t) = *ch.last().unwrap();
        self.is_top(s, t)
    }
}

// ------------------------------------------------------------------ branch and bound over pairs of pieces
#[derive(Clone)]
struct Cell { i: usize, s0: Q, s1: Q, j: usize, t0: Q, t1: Q, depth: u32 }
fn bb<F: FnMut(&Cell, &[Pt; 4]) -> bool>(poly: &Poly, mut close: F, max_cells: u64, max_depth: u32) -> Result<u64, String> {
    let n = poly.n;
    let mut stack: Vec<Cell> = vec![];
    for i in 0..n { for j in (i + 1)..n { stack.push(Cell { i, s0: Q::zero(), s1: Q::one(), j, t0: Q::zero(), t1: Q::one(), depth: 0 }); } }
    let mut cells = 0u64;
    while let Some(c) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Err(format!("UNDECIDED: more than {max_cells} cells")); }
        let pts = [poly.at(c.i, &c.s0), poly.at(c.i, &c.s1), poly.at(c.j, &c.t0), poly.at(c.j, &c.t1)];
        if close(&c, &pts) { continue; }
        if c.depth >= max_depth {
            return Err(format!("UNDECIDED: cell on sides ({}, {}) at parameters [{:.6},{:.6}] x [{:.6},{:.6}], chord of the centres {:.6} (display), open at depth {}",
                c.i, c.j, fl(&c.s0), fl(&c.s1), fl(&c.t0), fl(&c.t1), fl(&d2(&mid(&pts[0], &pts[1]), &mid(&pts[2], &pts[3]))).sqrt(), c.depth));
        }
        let two = qi(2);
        if l1(&pts[0], &pts[1]) >= l1(&pts[2], &pts[3]) {
            let sm = (&c.s0 + &c.s1) / &two;
            stack.push(Cell { s1: sm.clone(), depth: c.depth + 1, ..c.clone() });
            stack.push(Cell { s0: sm, depth: c.depth + 1, ..c });
        } else {
            let tm = (&c.t0 + &c.t1) / &two;
            stack.push(Cell { t1: tm.clone(), depth: c.depth + 1, ..c.clone() });
            stack.push(Cell { t0: tm, depth: c.depth + 1, ..c });
        }
    }
    Ok(cells)
}
/// g_mid^2 >= glo2, given rho >= rho_lo (rational) and glo2 < 4 rho_lo^2.  A cell is closed if
///  FAR    the two pieces are at distance >= g_lo, or
///  SHORT  for one of the two arcs every vertex z of the arc has |z - m_c| < rho_lo - dm, where m_c is
///         the midpoint of the centres and dm >= |m - m_c| on the cell; then the arc of every pair of
///         the cell with chord < g_lo < 2 rho_lo lies in the open disc B(m, rho): not admissible.
/// Pairs on one side: the arc is the segment, in B(m, d/2).
fn gmid_lower(poly: &Poly, glo2: &Q, rho_lo: &Q, max_cells: u64) -> Result<u64, String> {
    if !(*glo2 < qi(4) * rho_lo * rho_lo) { return Err("UNDECIDED: g_lo >= 2 rho_lo".into()); }
    bb(poly, |c, p| {
        if segseg2(&p[0], &p[1], &p[2], &p[3]) >= *glo2 { return true; }
        let mc = mid(&mid(&p[0], &p[1]), &mid(&p[2], &p[3]));
        let dm = (l1(&p[0], &p[1]) + l1(&p[2], &p[3])) / qi(4);
        if *rho_lo <= dm { return false; }
        let lim = (rho_lo - &dm) * (rho_lo - &dm);
        let ok = |idx: Vec<usize>| idx.iter().all(|&k| d2(&poly.v[k], &mc) < lim);
        ok(poly.between(c.i, c.j)) || ok(poly.between(c.j, c.i))
    }, max_cells, 60)
}
/// reachm(a, b)^2 exactly, for a on side i, b on side j, i != j or i == j
fn reachm2(poly: &Poly, ga: &Q, gb: &Q) -> Q {
    let (a, b) = (poly.pt(ga), poly.pt(gb));
    let m = mid(&a, &b);
    let h = d2(&a, &b) / qi(4);
    let mx = |idx: Vec<usize>| idx.iter().map(|&k| d2(&poly.v[k], &m)).fold(h.clone(), |x, y| x.max(y));
    mx(poly.arc_verts(ga, gb)).min(mx(poly.arc_verts(gb, ga)))
}
/// "sigma rule": all the points of `verts` and of `far` lie weakly on one side of the line through
/// a, b, and no point of `verts` is farther from the line than any point of `far`.  If an arc runs
/// from a point of the line through `verts` to a point q of the hull of `far`, its breadth across
/// the line is dist(q, line) <= chord: the width of the arc is at most its chord.
fn sigma_rule(a: &Pt, b: &Pt, verts: &[Pt], far: &[Pt]) -> bool {
    let dir = sub(b, a);
    let sg = |x: &Pt| cross(&dir, &sub(x, a));
    let fs: Vec<Q> = far.iter().map(sg).collect();
    let vs: Vec<Q> = verts.iter().map(sg).collect();
    let nonneg = fs.iter().chain(vs.iter()).all(|x| !x.is_negative());
    let nonpos = fs.iter().chain(vs.iter()).all(|x| !x.is_positive());
    if !nonneg && !nonpos { return false; }
    let minfar = fs.iter().map(|x| x.abs()).min().unwrap();
    vs.iter().all(|x| x.abs() <= minfar)
}
/// A box in global parameters: pairs (p, q) with h0 < p < h0 + ul and h0 + ur < q < h0 + uh, the
/// forward arc from p to q inside H = [h0, h0 + uh].  The case I^L = I^R = H is ul = uh, ur = 0;
/// then every two distinct points of the interior of H form a pair of the box in one order.
struct BoxP { h0: Q, ul: Q, ur: Q, uh: Q }
impl BoxP {
    fn u(&self, g: &Q, n: usize) -> Q { let x = g - &self.h0; if x.is_negative() { x + qi(n as i64) } else if x >= qi(n as i64) { x - qi(n as i64) } else { x } }
    fn within(&self, i: usize, s0: &Q, s1: &Q, a: &Q, b: &Q, n: usize) -> bool {
        let lo = self.u(&(qi(i as i64) + s0), n); let hi = self.u(&(qi(i as i64) + s1), n);
        lo < hi && *a < lo && hi < *b
    }
    fn cell_in(&self, c: &Cell, n: usize) -> bool {
        let z = Q::zero();
        if self.ul == self.uh && self.ur.is_zero() { return self.within(c.i, &c.s0, &c.s1, &z, &self.uh, n) && self.within(c.j, &c.t0, &c.t1, &z, &self.uh, n); }
        (self.within(c.i, &c.s0, &c.s1, &z, &self.ul, n) && self.within(c.j, &c.t0, &c.t1, &self.ur, &self.uh, n))
            || (self.within(c.j, &c.t0, &c.t1, &z, &self.ul, n) && self.within(c.i, &c.s0, &c.s1, &self.ur, &self.uh, n))
    }
}
/// (B3) of jt:box by the width criterion alone: every two points closer than tau are joined by an arc
/// of width < tau (confined at the scale tau), or form a pair of the open box in one order.
/// Cell closed if FAR (distance >= tau), BOX, WIDTH (the hull of an arc of the cell has width < tau),
/// or SIGMA (the sigma rule: width <= chord < tau).  Pairs on one side: a segment, width 0.
fn b3(poly: &Poly, tau2: &Q, bx: Option<&BoxP>, max_cells: u64) -> Result<u64, String> {
    bb(poly, |c, p| {
        if segseg2(&p[0], &p[1], &p[2], &p[3]) >= *tau2 { return true; }
        if let Some(b) = bx { if b.cell_in(c, poly.n) { return true; } }
        for idx in [poly.between(c.i, c.j), poly.between(c.j, c.i)] {
            let vs: Vec<Pt> = idx.iter().map(|&k| poly.v[k].clone()).collect();
            let (a, b) = poly.side(c.i); if sigma_rule(a, b, &vs, &p[2..4]) { return true; }
            let (a, b) = poly.side(c.j); if sigma_rule(a, b, &vs, &p[0..2]) { return true; }
            let mut all = vs.clone(); all.extend(p.iter().cloned());
            if width2(&all) < *tau2 { return true; }
        }
        false
    }, max_cells, 60)
}
/// Weakened (B2) for the box I^L = I^R = H = v_a .. v_b: no frontier pair with chord < tau is fat.
/// Frontier pairs: (v_a, z) and (z, v_b), z in H.  A piece of z is closed if FAR (distance from the
/// fixed end >= tau), SEGMENT (the forward arc is a segment), or SIGMA (width <= chord: not fat).
fn weak_b2(poly: &Poly, a: usize, b: usize, tau2: &Q) -> Result<u64, String> {
    let n = poly.n;
    let mut cells = 0u64;
    for first in [true, false] {
        let fixed = if first { poly.v[a].clone() } else { poly.v[b].clone() };
        let mut j = a;
        while j != b {
            let mut stack = vec![(Q::zero(), Q::one(), 0u32)];
            while let Some((t0, t1, depth)) = stack.pop() {
                cells += 1;
                let (z0, z1) = (poly.at(j, &t0), poly.at(j, &t1));
                let mut closed = ptseg2(&fixed, &z0, &z1) >= *tau2;
                if !closed && first {
                    if j == a { closed = true; } else {
                        let vs: Vec<Pt> = poly.between(a, j).iter().map(|&k| poly.v[k].clone()).collect();
                        let (x, y) = poly.side(a); closed = sigma_rule(x, y, &vs, &[z0.clone(), z1.clone()]);
                        if !closed { let (x, y) = poly.side(j); closed = sigma_rule(x, y, &vs, &[fixed.clone()]); }
                    }
                }
                if !closed && !first {
                    if (j + 1) % n == b { closed = true; } else {
                        let vs: Vec<Pt> = poly.between(j, b).iter().map(|&k| poly.v[k].clone()).collect();
                        let (x, y) = poly.side((b + n - 1) % n); closed = sigma_rule(x, y, &vs, &[z0.clone(), z1.clone()]);
                        if !closed { let (x, y) = poly.side(j); closed = sigma_rule(x, y, &vs, &[fixed.clone()]); }
                    }
                }
                if closed { continue; }
                if depth >= 50 { return Err(format!("UNDECIDED: frontier family {} with z on side {} at [{:.6},{:.6}]", if first { "(v_a, z)" } else { "(z, v_b)" }, j, fl(&t0), fl(&t1))); }
                let tm = (&t0 + &t1) / qi(2);
                stack.push((t0, tm.clone(), depth + 1)); stack.push((tm, t1, depth + 1));
            }
            j = (j + 1) % n;
        }
    }
    Ok(cells)
}
/// rho <= r: every point x inside has dist(x, J) <= r.  Quadtree over a square that contains the
/// polygon; a cell with centre c and half side h (every point within hu = 3h/2 >= sqrt2 h of c) is
/// closed if dist(c, J) + hu <= r (dist is 1-Lipschitz), or if c is outside and dist(c, J) >= hu
/// (the whole cell is outside).  An inside centre with dist > r refutes the bound.
fn rho_upper(poly: &Poly, r: &Q, max_cells: u64) -> Result<u64, String> {
    let xs: Vec<&Q> = poly.v.iter().map(|p| &p.0).collect(); let ys: Vec<&Q> = poly.v.iter().map(|p| &p.1).collect();
    let (x0, x1) = ((*xs.iter().min().unwrap()).clone(), (*xs.iter().max().unwrap()).clone());
    let (y0, y1) = ((*ys.iter().min().unwrap()).clone(), (*ys.iter().max().unwrap()).clone());
    let h = (&x1 - &x0).max(&y1 - &y0) / qi(2);
    let mut stack = vec![((&x0 + &h, &y0 + &h), h)];
    let mut cells = 0u64;
    while let Some((c, h)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Err(format!("UNDECIDED: more than {max_cells} cells")); }
        let dd = bd2(&poly.v, &c);
        let hu = &h * qr(3, 2);
        let ins = inside(&poly.v, &c);
        if ins == Some(true) && dd > r * r { return Err(format!("REFUTED: the inside point ({}, {}) is farther than r from the polygon", c.0, c.1)); }
        if *r > hu && dd <= (r - &hu) * (r - &hu) { continue; }
        if ins == Some(false) && dd >= &hu * &hu { continue; }
        let k = &h / qi(2);
        for (sx, sy) in [(1, 1), (1, -1), (-1, 1), (-1, -1)] { stack.push(((&c.0 + qi(sx) * &k, &c.1 + qi(sy) * &k), k.clone())); }
    }
    Ok(cells)
}

// ------------------------------------------------------------------ floating point: proposals only
fn fpoly(v: &[Pt]) -> Vec<(f64, f64)> { v.iter().map(|p| (fl(&p.0), fl(&p.1))).collect() }
fn fdist(v: &[(f64, f64)], o: (f64, f64)) -> f64 {
    let n = v.len(); let mut best = f64::INFINITY;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]); let (ex, ey) = (b.0 - a.0, b.1 - a.1); let l = ex * ex + ey * ey;
        let u = (((o.0 - a.0) * ex + (o.1 - a.1) * ey) / l).clamp(0.0, 1.0); let (px, py) = (a.0 + u * ex - o.0, a.1 + u * ey - o.1); best = best.min((px * px + py * py).sqrt()); }
    best
}
fn finside(v: &[(f64, f64)], o: (f64, f64)) -> bool {
    let n = v.len(); let mut c = false;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]); if (a.1 > o.1) != (b.1 > o.1) && a.0 + (o.1 - a.1) * (b.0 - a.0) / (b.1 - a.1) > o.0 { c = !c; } }
    c
}
/// proposes an interior point far from the polygon (grid, then pattern search)
fn propose_centre(v: &[Pt]) -> (f64, f64) {
    let f = fpoly(v);
    let (x0, x1) = (f.iter().map(|p| p.0).fold(f64::INFINITY, f64::min), f.iter().map(|p| p.0).fold(f64::NEG_INFINITY, f64::max));
    let (y0, y1) = (f.iter().map(|p| p.1).fold(f64::INFINITY, f64::min), f.iter().map(|p| p.1).fold(f64::NEG_INFINITY, f64::max));
    let val = |o: (f64, f64)| if finside(&f, o) { fdist(&f, o) } else { -1.0 };
    let g = 400;
    let mut cands: Vec<(f64, (f64, f64))> = vec![];
    for a in 0..=g { for b in 0..=g { let o = (x0 + (x1 - x0) * a as f64 / g as f64, y0 + (y1 - y0) * b as f64 / g as f64); let d = val(o); if d > 0.0 { cands.push((d, o)); } } }
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (-1.0, (0.0, 0.0));
    for &(d0, o0) in cands.iter().take(40) {
        let (mut d, mut o) = (d0, o0);
        let mut h = (x1 - x0).max(y1 - y0) / g as f64;
        while h > 1e-9 {
            let mut moved = false;
            for k in 0..16 { let th = std::f64::consts::PI * k as f64 / 8.0; let o2 = (o.0 + h * th.cos(), o.1 + h * th.sin()); let d2_ = val(o2); if d2_ > d { d = d2_; o = o2; moved = true; } }
            if !moved { h /= 2.0; }
        }
        if d > best.0 { best = (d, o); }
    }
    best.1
}
/// proposes a short pair with both arcs leaving the disc of radius r about the midpoint
fn propose_pair(v: &[Pt], r: f64) -> Option<(usize, f64, usize, f64)> {
    let f = fpoly(v); let n = f.len();
    let pt = |e: usize, t: f64| { let (p, q) = (f[e], f[(e + 1) % n]); (p.0 + t * (q.0 - p.0), p.1 + t * (q.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let qual = |i: usize, s: f64, j: usize, t: f64| -> Option<f64> {
        if !(0.0..=0.999999).contains(&s) || !(0.0..=0.999999).contains(&t) { return None; }
        let (a, b) = (pt(i, s), pt(j, t)); let d = dd(a, b); let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
        let (mut fw, mut bw) = (d / 2.0, d / 2.0);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(f[k], m)); if k == j { break; } k = (k + 1) % n; }
        let mut k = (j + 1) % n; loop { bw = bw.max(dd(f[k], m)); if k == i { break; } k = (k + 1) % n; }
        if fw.min(bw) >= r { Some(d) } else { None }
    };
    let per = 48;
    let mut best: Option<(f64, usize, f64, usize, f64)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue; } for a in 0..per { for b in 0..per {
        let (s, t) = (a as f64 / per as f64, b as f64 / per as f64);
        if let Some(d) = qual(i, s, j, t) { if d > 0.0 && best.map_or(true, |x| d < x.0) { best = Some((d, i, s, j, t)); } }
    }}}}
    let (mut d, i, mut s, j, mut t) = best?;
    let mut h = 2.0 / per as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 { let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0); if let Some(x) = qual(i, s2, j, t2) { if x < d { d = x; s = s2; t = t2; moved = true; } } } }
        if !moved { h /= 4.0; }
    }
    Some((i, s, j, t))
}
/// the largest multiple of 10^-9 whose square is at most x (checked exactly)
fn dec_down(x: &Q) -> Q {
    let mut k = (fl(x).sqrt() * 1e9).floor() as i64 + 2;
    loop { let c = qr(k, 1_000_000_000); if &c * &c <= *x { return c; } k -= 1; }
}
fn read_poly(path: &str) -> Vec<Pt> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let line = text.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).unwrap();
    parse_poly(line.trim()).unwrap()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let m: usize = get("--m").map_or(8, |s| s.parse().unwrap());
    println!("refladder: referee's exact recheck of moonshot-ladders-size.md; validation first");
    let mut ok = true;
    let mut chk = |name: &str, got: bool| { println!("validation: {}: {}", name, if got { "PASS" } else { "FAIL" }); ok &= got; };
    let p = |x: i64, y: i64| -> Pt { (qi(x), qi(y)) };

    // ---------------------------------------------------------------- validation: primitives
    chk("ptseg2 (3,4) to (0,0)-(10,0) = 16", ptseg2(&p(3, 4), &p(0, 0), &p(10, 0)) == qi(16));
    chk("ptseg2 (-3,4) to (0,0)-(10,0) = 25 (end point)", ptseg2(&p(-3, 4), &p(0, 0), &p(10, 0)) == qi(25));
    chk("ptseg2 (1,1) to (0,0)-(4,3) = 1/25 (oblique)", ptseg2(&p(1, 1), &p(0, 0), &p(4, 3)) == qr(1, 25));
    chk("segseg2 (0,0)-(1,0) and (3,4)-(3,9) = 20", segseg2(&p(0, 0), &p(1, 0), &p(3, 4), &p(3, 9)) == qi(20));
    chk("NEGATIVE segseg2 of crossing segments = 0", segseg2(&p(0, 0), &p(2, 2), &p(0, 2), &p(2, 0)).is_zero());
    chk("NEGATIVE segseg2 of touching segments (T) = 0", segseg2(&p(0, 0), &p(2, 0), &p(1, 0), &p(1, 5)).is_zero());
    chk("width^2 of the 3-4-5 triangle = 144/25", width2(&[p(0, 0), p(4, 0), p(0, 3)]) == qr(144, 25));
    chk("width^2 of the 2x2 square with an interior point = 4", width2(&[p(0, 0), p(2, 0), p(2, 2), p(0, 2), p(1, 1)]) == qi(4));
    chk("NEGATIVE width^2 of collinear points = 0", width2(&[p(0, 0), p(1, 1), p(3, 3)]).is_zero());
    chk("dist2_hull: (3,1) to the 2x2 square = 1; (5,6) = 9 + 16; NEGATIVE an inside point = 0",
        dist2_hull(&p(3, 1), &[p(0, 0), p(2, 0), p(2, 2), p(0, 2)]) == qi(1) && dist2_hull(&p(5, 6), &[p(0, 0), p(2, 0), p(2, 2), p(0, 2)]) == qi(25) && dist2_hull(&p(1, 1), &[p(0, 0), p(2, 0), p(2, 2), p(0, 2)]).is_zero());
    chk("dist2_hull of a degenerate set (a segment): (1,3) to (0,0),(1,0),(2,0) = 9", dist2_hull(&p(1, 3), &[p(0, 0), p(1, 0), p(2, 0)]) == qi(9));
    let sq2 = Poly::new(parse_poly("0,0;2,0;2,2;0,2").unwrap());
    chk("simple: the 2x2 square; NEGATIVE the bow-tie 0,0;1,1;1,0;0,1; NEGATIVE a spike folded back on its side",
        simple(&sq2.v) && !simple(&parse_poly("0,0;1,1;1,0;0,1").unwrap()) && !simple(&parse_poly("0,0;4,0;2,0;2,3").unwrap()));
    chk("inside: (1,1) in the 2x2 square; NEGATIVE (3,1) outside; NEGATIVE (2,1) on the boundary is undecided",
        inside(&sq2.v, &p(1, 1)) == Some(true) && inside(&sq2.v, &p(3, 1)) == Some(false) && inside(&sq2.v, &p(2, 1)).is_none());
    // ---------------------------------------------------------------- validation: fat pairs
    chk("NEGATIVE fat: three sides of the 2x2 square from (2,0) round to (0,0): equality in all three criteria, not fat", !sq2.fat(&qi(1), &qi(0)));
    chk("NEGATIVE fat: one side (a segment) and two sides are not fat", !sq2.fat(&qr(1, 4), &qr(3, 4)) && !sq2.fat(&qr(1, 2), &qr(3, 2)));
    chk("fat: the 2x2 square from (3/2,0) all the way round to (1/2,0) (d = 1, w = 2, E^2 = 25/4, F^2 = 5)", sq2.fat(&qr(3, 4), &qr(1, 4)));
    {
        // special trapezoid (a,a,a,b) = (13,13,13,3): x1 = (-3/2,0), x4 = (3/2,0), x2 = (-13/2,12), x3 = (13/2,12); jt:trap: its arc is fat
        let t = Poly::new(vec![(qr(-3, 2), qi(0)), (qr(3, 2), qi(0)), (qr(13, 2), qi(12)), (qr(-13, 2), qi(12))]);
        chk("the trapezoid (13,13,13,3): three sides 13, closing side 3, diagonals^2 = 208 = 13^2 + 13*3", d2(&t.v[1], &t.v[2]) == qi(169) && d2(&t.v[2], &t.v[3]) == qi(169) && d2(&t.v[3], &t.v[0]) == qi(169) && d2(&t.v[0], &t.v[1]) == qi(9) && d2(&t.v[0], &t.v[2]) == qi(208));
        chk("fat: the arc x4 x3 x2 x1 of that trapezoid (closing pair; jt:trap, jt:fatlem)", t.fat(&qi(1), &qi(0)));
    }
    // ---------------------------------------------------------------- validation: squares
    {
        let t = Poly::new(parse_poly("0,0;14,0;5,12").unwrap());
        let l = inscribed_squares(&t.v);
        let vs: Vec<Option<Sq>> = l.squares.iter().map(|s| verify_square(&t, &s.corners)).collect();
        chk("triangle 13-14-15: 3 candidate squares, all verified from the definition, all cyclic, side^2 = 4769856/113569, 7056/169, 705600/17161",
            vs.len() == 3 && vs.iter().all(|s| s.as_ref().map_or(false, |s| s.cyclic)) && l.families.is_empty()
            && vs[0].as_ref().unwrap().side2 == qs("4769856/113569") && vs[1].as_ref().unwrap().side2 == qs("7056/169") && vs[2].as_ref().unwrap().side2 == qs("705600/17161"));
        chk("NEGATIVE verify_square: a rectangle 2 x 1 on the triangle's base line is refused; a square off the polygon is refused",
            verify_square(&t, &[p(1, 0), p(3, 0), p(3, 1), p(1, 1)]).is_none() && verify_square(&t, &[p(1, 0), p(2, 0), p(2, 1), p(1, 1)]).is_none());
        let c = Poly::new(parse_poly("0,0;4,0;4,1;1,1;1,3;4,3;4,4;0,4").unwrap());
        // the C-shape: corners (4,1/2),(4,7/2) on the two arms are not neighbours along a cyclic square; test a non-cyclic order
        let nc = verify_square(&sq2, &[p(0, 0), p(2, 0), p(2, 2), p(0, 2)]);
        chk("verify_square: the 2x2 square itself is a cyclic square of side^2 4", nc.as_ref().map_or(false, |s| s.cyclic && s.side2 == qi(4)));
        let _ = c;
    }
    {
        // obtuse triangle (0,0),(10,0),(1,2): angle at (1,2) obtuse; classical: exactly one inscribed square, on the long side, side c h/(c+h) = 10*2/12 = 5/3
        let t = Poly::new(parse_poly("0,0;10,0;1,2").unwrap());
        let l = inscribed_squares(&t.v);
        let good = l.squares.len() == 1 && l.families.is_empty() && { let s = verify_square(&t, &l.squares[0].corners); s.as_ref().map_or(false, |s| s.side2 == qr(25, 9) && s.pos.iter().filter(|g| **g < qi(1)).count() == 2) };
        chk("obtuse triangle 0,0;10,0;1,2 (note, section 4, (I2)): exactly one inscribed square, side^2 = 25/9, two corners on the long side", good);
    }
    // ---------------------------------------------------------------- validation: common21b (refereed facts, refvscale.txt)
    let c21 = Poly::new(read_poly("../results/barriers/common21b.poly"));
    let c21sq: Vec<Sq>;
    {
        chk("common21b: n = 21, simple, positively oriented (refvscale A1)", c21.n == 21 && simple(&c21.v) && area2(&c21.v).is_positive());
        chk("common21b: |v5 v10|^2 = 40009/250000 (refvscale A2)", d2(&c21.v[5], &c21.v[10]) == qr(40009, 250000));
        chk("common21b: the door pair (v5, v10) is fat (laddercert validation; arc v5..v10)", c21.fat(&qi(5), &qi(10)));
        chk("NEGATIVE common21b: the frontier pair (v4, v8) is not fat (refvscale B2)", !c21.fat(&qi(4), &qi(8)));
        let l = inscribed_squares(&c21.v);
        let vs: Vec<Option<Sq>> = l.squares.iter().map(|s| verify_square(&c21, &s.corners)).collect();
        chk("common21b: 15 squares, no family, all verified from the definition, all cyclic (refvscale A3)", vs.len() == 15 && l.families.is_empty() && vs.iter().all(|s| s.as_ref().map_or(false, |s| s.cyclic)));
        c21sq = vs.into_iter().flatten().collect();
        chk("common21b: S^2 = 3480690298185805256297/8783945709097395380 (refvscale A4)", c21sq.iter().map(|s| s.side2.clone()).max().unwrap() == qs("3480690298185805256297/8783945709097395380"));
        let o = p(10, 10);
        chk("common21b: o = (10,10) is inside and r_o^2 = 4913/50 (refvscale B0)", inside(&c21.v, &o) == Some(true) && bd2(&c21.v, &o) == qr(4913, 50));
        // markings in the open box: p in the interior of v4..v7, q in the interior of v8..v11
        let inbox = |s: &Sq| (0..4).filter(|&k| { let (gp, gq) = marking(s, k); qi(4) < gp && gp < qi(7) && qi(8) < gq && gq < qi(11) }).count();
        let nb: Vec<usize> = c21sq.iter().map(inbox).collect();
        let mut sides: Vec<Q> = c21sq.iter().zip(&nb).filter(|x| *x.1 == 0).map(|x| x.0.side2.clone()).collect(); sides.sort();
        chk("common21b: exactly two squares have a marking in the box, one each (refvscale C)", nb.iter().filter(|&&x| x == 1).count() == 2 && nb.iter().all(|&x| x <= 1));
        chk("common21b: least side^2 of the other 13 = 123370290233070018112/7841267846701359845 (refvscale C)", sides[0] == qs("123370290233070018112/7841267846701359845"));
        // the cell machinery against Proposition N(1) + jt:c21: W = W_a u Om has no fat pair on its boundary (refereed), so a
        // marking in the box cannot lie in a component of the fat set that reaches the top.
        let mut g = Grid::build(&c21, 4);
        let mut bad = 0; let mut all4 = 0; let mut ntop = 0;
        for s in &c21sq {
            let mut cnt = 0;
            for k in 0..4 { let (gp, gq) = marking(s, k); let isbox = qi(4) < gp && gp < qi(7) && qi(8) < gq && gq < qi(11);
                if let Some(ch) = g.chain(&gp, &gq) { cnt += 1; ntop += 1; if isbox || !g.recheck(&ch, &gp, &gq) { bad += 1; } } }
            if cnt == 4 { all4 += 1; }
        }
        chk("NEGATIVE common21b (M = 4): no marking in the box is certified in a top component; every chain found passes the recheck", bad == 0);
        println!("validation: (information) common21b, M = 4: {} of 60 markings certified in a top component; squares with all four: {}", ntop, all4);
    }
    {
        // the cell test and the chains on the 2x2 square
        let mut g2 = Grid::build(&sq2, 2);
        let mut g8 = Grid::build(&sq2, 8);
        chk("NEGATIVE cell test: the coarse top cell of the 2x2 square (M = 2: D = 2 = width) is refused", !g2.certify(1, 0));
        chk("NEGATIVE cell test: cells on one side in the forward order, on neighbouring pieces and on the diagonal are refused", !g8.certify(1, 3) && !g8.certify(7, 8) && !g8.certify(5, 5));
        chk("cell test: the fine top cell of the 2x2 square (M = 8) is certified", g8.certify(1, 0));
        let ch = g8.chain(&qr(3, 4), &qr(1, 4));
        chk("chain: the pair (3/2,0) -> (1/2,0) of the 2x2 square (fat, checked above) is joined to a top cell; the chain passes the recheck", ch.as_ref().map_or(false, |c| g8.recheck(c, &qr(3, 4), &qr(1, 4))));
        chk("NEGATIVE chain: the pair (2,0) -> (0,0) (three sides, not fat) is not certified", g8.chain(&qi(1), &qi(0)).is_none());
        chk("NEGATIVE recheck: a chain that does not start at the pair, and a chain that does not end at the top, are refused",
            ch.as_ref().map_or(false, |c| !g8.recheck(c, &qr(7, 4), &qr(1, 4)) && (c.len() < 2 || !g8.recheck(&c[..c.len() - 1], &qr(3, 4), &qr(1, 4)))));
    }
    // ---------------------------------------------------------------- validation: rho, g_mid
    {
        let t = Poly::new(parse_poly("0,0;14,0;5,12").unwrap());
        chk("rho_upper: triangle 13-14-15 (rho = 4): rho <= 401/100 proved", rho_upper(&t, &qr(401, 100), 200000).is_ok());
        chk("NEGATIVE rho_upper: rho <= 399/100 is not proved (refuted or undecided)", rho_upper(&t, &qr(399, 100), 200000).is_err());
        chk("the incentre (6,4) of 13-14-15 is inside with dist^2 = 16", inside(&t.v, &p(6, 4)) == Some(true) && bd2(&t.v, &p(6, 4)) == qi(16));
        let t3 = Poly::new(parse_poly("0,0;4,0;0,3").unwrap());
        chk("gmid_lower: right triangle 3-4-5 (rho = 1, g_mid = 2/3): g_mid^2 >= (66/100)^2 proved", gmid_lower(&t3, &qr(4356, 10000), &qi(1), 2_000_000).is_ok());
        chk("NEGATIVE gmid_lower: g_mid^2 >= (7/10)^2 is not proved", gmid_lower(&t3, &qr(49, 100), &qi(1), 200_000).is_err());
        let db = Poly::new(parse_poly("0,0;4,0;4,3/2;6,3/2;6,0;10,0;10,4;6,4;6,5/2;4,5/2;4,4;0,4").unwrap());
        chk("gmid_lower: dumbbell (rho = 2, g_mid = 1): g_mid^2 >= (99/100)^2 proved", gmid_lower(&db, &qr(9801, 10000), &qi(2), 2_000_000).is_ok());
        chk("NEGATIVE gmid_lower: dumbbell, g_mid^2 >= (101/100)^2 is not proved", gmid_lower(&db, &qr(10201, 10000), &qi(2), 200_000).is_err());
        chk("reachm^2 of (1,0), (1,2) on the 2x2 square = 2; of the corridor pair (5,3/2), (5,5/2) of the dumbbell = 25 + 4 (m = (5,2), the far corners of the rooms)",
            reachm2(&sq2, &qr(1, 2), &qr(5, 2)) == qi(2) && reachm2(&db, &qr(5, 2), &qr(17, 2)) == qi(29));
        chk("b3: dumbbell, tau = 9/10, no box: verified (the corridor walls are at distance 1)", b3(&db, &qr(81, 100), None, 500_000).is_ok());
        chk("NEGATIVE b3: dumbbell, tau = 6/5, no box: not verified (the corridor pair, chord 1: both arcs run round a 4 x 4 room)", b3(&db, &qr(36, 25), None, 300_000).is_err());
    }
    // ---------------------------------------------------------------- validation: (B3) and the weakened (B2)
    {
        let tau2 = qr(1521, 100);
        let bx = BoxP { h0: qi(4), ul: qi(3), ur: qi(4), uh: qi(7) };
        let r = b3(&c21, &tau2, Some(&bx), 3_000_000);
        chk("b3: common21b, tau = 39/10, the box of jt:c21: (B3) verified (refereed: refvscale B)", r.is_ok());
        chk("NEGATIVE b3: common21b, tau = 39/10, without the box: not verified (the door pair has no confined arc)", b3(&c21, &tau2, None, 300_000).is_err());
        let s4 = Poly::new(parse_poly("0,0;4,0;4,4;0,4").unwrap());
        chk("b3: 4x4 square, tau = 1, no box: verified (pairs closer than 1 are on one side or on adjacent sides)", b3(&s4, &qi(1), None, 100_000).is_ok());
        chk("weak_b2: 4x4 square, H = v1 v2 v3 v0, tau = 4: no frontier pair shorter than 4 is fat (they lie on at most two sides)", weak_b2(&s4, 1, 0, &qi(16)).is_ok());
        chk("NEGATIVE weak_b2: common21b, H = v5..v10, tau = 1: not verified (the frontier pair (v5, v10) is fat, chord 0.40)", weak_b2(&c21, 5, 10, &qi(1)).is_err());
    }
    if !ok { println!("VALIDATION FAILED; no result is reported"); std::process::exit(1); }
    println!("validation: all PASS");

    // ================================================================ H. the horn 42-gon
    let horn = Poly::new(read_poly("../results/ladder/horn_m4_G2_T5.poly"));
    println!("\n== H. horn_m4_G2_T5");
    {
        let listed = "13712/97,378/89;-489/97,14961/89;-19391/97,-6;692/97,-21158/89;27423/97,755/89;-979/97,29922/89;-38783/97,-12;1384/97,-42317/89;54847/97,1510/89;-1957/97,59845/89;-77565/97,-24;2768/97,-84633/89;109694/97,3020/89;-3915/97,119690/89;-155130/97,-4271/89;5536/97,-169267/89;219387/97,6041/89;-7829/97,239380/89;-310260/97,-8543/89;11072/97,-338534/89;438774/97,12081/89;3200,0;0,-239487/89;-219486/97,0;0,169343/89;1600,0;0,-119744/89;-109743/97,0;0,84672/89;800,0;0,-59872/89;-54871/97,0;0,42336/89;400,0;0,-29936/89;-27436/97,0;0,21168/89;200,0;0,-14968/89;-13718/97,0;0,10584/89;100,0";
        println!("H1 the file equals the vertex list printed in the note (section 3.2): {}", parse_poly(listed).unwrap() == horn.v);
    }
    let simple_h = simple(&horn.v); let pos_h = area2(&horn.v).is_positive();
    println!("H1 n = {}, simple (exact, own test): {}, positively oriented: {}", horn.n, simple_h, pos_h);
    if !simple_h || !pos_h { println!("UNDECIDED: the polygon must be simple and positively oriented"); std::process::exit(1); }
    // rho
    let cf = propose_centre(&horn.v);
    let o: Pt = (Q::from_float((cf.0 * 1024.0).round() / 1024.0).unwrap(), Q::from_float((cf.1 * 1024.0).round() / 1024.0).unwrap());
    let o_in = inside(&horn.v, &o);
    let ro2 = bd2(&horn.v, &o);
    println!("H2 proposed interior point o = ({}, {}): inside (exact): {:?}; dist(o, J)^2 = {} ; dist = {:.9} (display)", o.0, o.1, o_in, ro2, fl(&ro2).sqrt());
    if o_in != Some(true) { println!("UNDECIDED: no interior point"); std::process::exit(1); }
    let rho_lo = dec_down(&ro2);
    println!("H2 rho >= rho_lo = {} (rho_lo^2 <= dist(o, J)^2 exactly: {})", fl(&rho_lo), &rho_lo * &rho_lo <= ro2);
    let mut rho_hi: Option<Q> = None;
    for (num, den) in [(1i64, 100000i64), (1, 10000), (1, 1000)] {
        let r = &rho_lo * (Q::one() + qr(num, den));
        match rho_upper(&horn, &r, 3_000_000) {
            Ok(cells) => { println!("H2 rho <= {:.9} = rho_lo (1 + {}/{}) PROVED by the quadtree ({} cells)", fl(&r), num, den, cells); rho_hi = Some(r); break; }
            Err(e) => println!("H2 rho <= rho_lo (1 + {}/{}): {}", num, den, e),
        }
    }
    let Some(rho_hi) = rho_hi else { println!("UNDECIDED: no upper bound for rho"); std::process::exit(1); };
    println!("H2 RESULT (independent of enclose_rho): rho in [{:.9}, {:.9}];  the note / gapmid: [471.774930742, 471.779648491]; the two enclosures overlap: {}",
        fl(&rho_lo), fl(&rho_hi), rho_lo <= qs("471779648491/1000000000") && qs("471774930742/1000000000") <= rho_hi);
    // g_mid, upper bound: an explicit admissible pair
    let mut ghi2: Option<Q> = None;
    match propose_pair(&horn.v, fl(&rho_hi) * (1.0 + 1e-9)) {
        Some((i, s, j, t)) => {
            let (ga, gb) = (qi(i as i64) + Q::from_float(s).unwrap(), qi(j as i64) + Q::from_float(t).unwrap());
            let r2 = reachm2(&horn, &ga, &gb);
            let (a, b) = (horn.pt(&ga), horn.pt(&gb));
            let dd = d2(&a, &b);
            let adm = r2 >= &rho_hi * &rho_hi;
            println!("H3 proposed pair: a on side {} at t = {}, b on side {} at t = {} (exact dyadic parameters)", i, &ga - qi(i as i64), j, &gb - qi(j as i64));
            println!("H3   a = ({:.6}, {:.6}), b = ({:.6}, {:.6}) (display); |a - b|^2 = {:.9}, |a - b| = {:.9} (display)", fl(&a.0), fl(&a.1), fl(&b.0), fl(&b.1), fl(&dd), fl(&dd).sqrt());
            println!("H3   reachm(a, b)^2 >= rho_hi^2 exactly (so the pair is midpoint-admissible): {}", adm);
            if adm { println!("H3 RESULT: g_mid <= |a - b| < {:.6};  |a - b|^2 < 3365 = (58.0086..)^2 exactly: {};  the note / gapmid: g_mid <= 58.007308763", fl(&dd).sqrt() + 1e-6, dd < qi(3365)); ghi2 = Some(dd); }
            else { println!("H3 UNDECIDED: the proposed pair is not certified admissible; no upper bound for g_mid from this program"); }
        }
        None => println!("H3 UNDECIDED: no pair proposed"),
    }
    // g_mid, lower bound
    let mut glo2: Option<Q> = None;
    for target in [qi(3358), qi(3300), qi(2500)] {
        match gmid_lower(&horn, &target, &rho_lo, 20_000_000) {
            Ok(cells) => { println!("H4 g_mid^2 >= {} PROVED by this program ({} cells; uses only rho >= rho_lo)", target, cells); glo2 = Some(target); break; }
            Err(e) => println!("H4 g_mid^2 >= {}: {}", target, e),
        }
    }
    let Some(glo2) = glo2 else { println!("UNDECIDED: no lower bound for g_mid"); std::process::exit(1); };
    {
        let g = qs("57949301454/1000000000");
        println!("H4 arithmetic on gapmid's printed bound: 3358 < (57.949301454)^2 exactly: {}", qi(3358) < &g * &g);
        println!("H4 g_mid < (2/sqrt5) rho, i.e. 5 g_hi^2 < 4 rho_lo^2: {}", ghi2.as_ref().map_or("UNDECIDED".to_string(), |x| (qi(5) * x < qi(4) * &rho_lo * &rho_lo).to_string()));
        println!("H4 g_mid < 0.123 rho, i.e. g_hi^2 < (123/1000)^2 rho_lo^2: {}", ghi2.as_ref().map_or("UNDECIDED".to_string(), |x| (*x < qr(123 * 123, 1_000_000) * &rho_lo * &rho_lo).to_string()));
    }
    // squares
    let list = inscribed_squares(&horn.v);
    println!("H5 candidate list (doorways::exact::inscribed_squares): {} squares, {} sliding families (completeness is not used)", list.squares.len(), list.families.len());
    let vs: Vec<Option<Sq>> = list.squares.iter().map(|s| verify_square(&horn, &s.corners)).collect();
    let nver = vs.iter().filter(|s| s.is_some()).count();
    let ncyc = vs.iter().filter(|s| s.as_ref().map_or(false, |s| s.cyclic)).count();
    println!("H5 verified from the definition (corners on the polygon, a square): {} of {}; cyclic: {}  (the note: 3209 squares, 1959 cyclic)", nver, vs.len(), ncyc);
    {
        let big = vs.iter().flatten().max_by(|a, b| a.side2.cmp(&b.side2)).unwrap();
        let lim = qr(424384, 100);
        println!("H5 the largest verified square: side^2 = {}, side {:.6} (display), cyclic {}; side^2 >= (4243.84)^2 exactly: {}", big.side2, fl(&big.side2).sqrt(), big.cyclic, big.side2 >= &lim * &lim);
        println!("H5 corners at the parameters (display) {:?}", big.pos.iter().map(fl).collect::<Vec<f64>>());
        println!("H5 the conjecture S >= min(sqrt2 rho, g_mid) on this polygon: side^2 > 2 rho_hi^2 >= min^2 exactly: {}", big.side2 > qi(2) * &rho_hi * &rho_hi);
        if let Some(g) = &ghi2 { println!("H5 S > 73 g_mid, i.e. side^2 > 73^2 g_hi^2 exactly: {}", big.side2 > qi(73 * 73) * g); }
    }
    let target = qs("236602003367336015876614936048928463261569856/187136659364955886242461715570768015241489");
    let hits: Vec<usize> = (0..vs.len()).filter(|&k| vs[k].as_ref().map_or(false, |s| s.side2 == target)).collect();
    println!("H6 squares of the list with side^2 = 236602003367336015876614936048928463261569856/187136659364955886242461715570768015241489: indices {:?}", hits);
    if hits.len() != 1 { println!("UNDECIDED: the square of the note was not identified"); std::process::exit(1); }
    let q = vs[hits[0]].as_ref().unwrap();
    let cs = &list.squares[hits[0]].corners;
    for k in 0..4 { println!("H6 corner {}: ({}, {})", k, cs[k].0, cs[k].1); }
    println!("H6 corner parameters along the polygon (side + t, exact): {}", q.pos.iter().map(|g| format!("{}", g)).collect::<Vec<_>>().join(" ; "));
    println!("H6 display: parameters {:?}, side {:.9}", q.pos.iter().map(fl).collect::<Vec<f64>>(), fl(&q.side2).sqrt());
    println!("H6 verified from the definition: a square with its four corners on the polygon: true; cyclic: {}; no corner at a vertex: {}", q.cyclic, q.pos.iter().all(|g| !g.is_integer()));
    println!("H6 side^2 < 3358: {};  side^2 < {} (g_mid^2 lower bound proved by this program): {};  100 side^2 < 62^2 g_lo^2 /100, i.e. side < 0.62 g_lo: {}",
        q.side2 < qi(3358), glo2, q.side2 < glo2, qi(10000) * &q.side2 < qi(62 * 62) * &glo2);
    if !q.cyclic { println!("UNDECIDED: the square is not cyclic"); std::process::exit(1); }
    // the four markings
    println!("H7 cells: M = {} pieces per side", m);
    let mut grid = Grid::build(&horn, m);
    let nm = grid.nm;
    let ncert = grid.cert.iter().filter(|&&c| c).count();
    let ntopc = (0..nm).filter(|&s| grid.cert[s * nm + (s + nm - 1) % nm]).count();
    let nconn = grid.dist.iter().filter(|&&d| d >= 0).count();
    println!("H7 {} cells; certified fat {}; TOP cells certified {} of {}; certified cells joined to a TOP cell by edges {}   (laddercert, other test, corner contacts allowed: 54995, 336, 52983)", nm * nm, ncert, ntopc, nm, nconn);
    let mut all_ok = true;
    for k in 0..4 {
        let (gp, gq) = marking(q, k);
        let fat = horn.fat(&gp, &gq);
        let (pp, qq) = (horn.pt(&gp), horn.pt(&gq));
        let dd = d2(&pp, &qq);
        print!("H7 marking {}: p at {:.4}, q at {:.4} (display); chord^2 = side^2: {}; fat by the exact definition: {}; ", k, fl(&gp), fl(&gq), dd == q.side2, fat);
        match grid.chain(&gp, &gq) {
            Some(ch) => {
                let good = grid.recheck(&ch, &gp, &gq);
                let mut seq: Vec<(usize, usize)> = vec![];
                for &(s, t) in &ch { let x = (s / m, t / m); if seq.last() != Some(&x) { seq.push(x); } }
                println!("chain of {} certified cells to a TOP cell, recheck (cells re-certified, edge contacts, exact fat at every cell centre, start contains the pair, end is TOP): {}", ch.len(), good);
                println!("H7   sides (p, q) visited: {:?}", seq);
                all_ok &= good && fat;
            }
            None => { println!("NOT CERTIFIED"); all_ok = false; }
        }
    }
    println!("H7 RESULT: all four markings of the square lie in components of the fat set that reach the top: {}", if all_ok { "CERTIFIED" } else { "NOT CERTIFIED" });
    {
        let mut nall = 0; let mut least: Option<Q> = None;
        for s in vs.iter().flatten() { if !s.cyclic { continue; }
            if (0..4).all(|k| { let (gp, gq) = marking(s, k); grid.chain(&gp, &gq).is_some() }) { nall += 1; if least.as_ref().map_or(true, |l| s.side2 < *l) { least = Some(s.side2.clone()); } } }
        println!("H7 (information) cyclic squares with all four markings certified at the top: {} (laddercert: 1255); least side^2 among them equals the square above: {}", nall, least.as_ref() == Some(&q.side2));
    }

    // ================================================================ W. "fat only at long frontier pairs"
    println!("\n== W. the weakening of (B2) \"no frontier pair SHORTER than tau is fat\" on the hub polygon P(100)");
    let p100 = Poly::new(read_poly("../results/barriers/P100.poly"));
    println!("W1 P100: n = {}, simple: {}, positively oriented: {}", p100.n, simple(&p100.v), area2(&p100.v).is_positive());
    if !simple(&p100.v) || !area2(&p100.v).is_positive() { println!("UNDECIDED"); return; }
    let l100 = inscribed_squares(&p100.v);
    let v100: Vec<Option<Sq>> = l100.squares.iter().map(|s| verify_square(&p100, &s.corners)).collect();
    let s100 = v100.iter().flatten().map(|s| s.side2.clone()).max();
    println!("W1 exact list of squares (library enumeration; its completeness is the one thing taken from the library): {} squares, {} sliding families; all verified: {}; S^2 = {}, S = {:.6} (display)",
        l100.squares.len(), l100.families.len(), v100.iter().all(|s| s.is_some()), s100.as_ref().map_or("-".into(), |s| s.to_string()), s100.as_ref().map_or(f64::NAN, |s| fl(s).sqrt()));
    // H = the arc from h0 on side 0 (x = -300) through the hub and the two lower rooms to h1 on side 10 (t = 1/2)
    let h0 = p100.at(0, &qr(500, 797)); let h1 = p100.at(10, &qr(1, 2));
    let mut v2: Vec<Pt> = vec![p100.v[0].clone(), h0.clone()];
    for k in 1..=10 { v2.push(p100.v[k].clone()); }
    v2.push(h1.clone()); v2.push(p100.v[11].clone()); v2.push(p100.v[12].clone());
    let pp = Poly::new(v2);
    let (ia, ib) = (1usize, 12usize);
    println!("W2 h0 = ({}, {}) on side 0, h1 = ({}, {}) on side 10, inserted as vertices 1 and 12 of a 15-gon P' (same curve): simple: {}", h0.0, h0.1, h1.0, h1.1, simple(&pp.v));
    let o = p(-470, 330); let tau2 = qi(1600);
    let ro2 = bd2(&pp.v, &o);
    println!("W2 o = (-470, 330): inside (exact): {:?}; r_o^2 = {} ({:.4} display); tau = 40: 5 tau^2 < 4 r_o^2 (tau < (2/sqrt5) r_o): {}", inside(&pp.v, &o), ro2, fl(&ro2), qi(5) * &tau2 < qi(4) * &ro2);
    let b1 = (ia..=ib).all(|k| &pp.v[k].0 - &pp.v[k].1 > qi(-700)) && !(&o.0 - &o.1 > qi(-700));
    println!("W3 (B1): H = v'_1 .. v'_12 lies in the open half-plane x - y > -700, which does not contain o: {}", b1);
    let wb2 = weak_b2(&pp, ia, ib, &tau2);
    println!("W4 weakened (B2): no frontier pair (h0, z), (z, h1), z in H, with chord < tau is fat: {}", match &wb2 { Ok(c) => format!("VERIFIED ({} pieces)", c), Err(e) => e.clone() });
    println!("W4 the original (B2) fails, as it must: the frontier pair (h0, h1), chord {:.3} (display) >= tau: fat by the exact definition: {}", fl(&d2(&h0, &h1)).sqrt(), pp.fat(&qi(ia as i64), &qi(ib as i64)));
    let bx = BoxP { h0: qi(ia as i64), ul: qi((ib - ia) as i64), ur: Q::zero(), uh: qi((ib - ia) as i64) };
    let rb3 = b3(&pp, &tau2, Some(&bx), 5_000_000);
    println!("W5 (B3) at tau = 40 with the one box I^L = I^R = H: {}", match &rb3 { Ok(c) => format!("VERIFIED ({} cells)", c), Err(e) => e.clone() });
    let small = s100.as_ref().map_or(false, |s| *s < tau2) && l100.families.is_empty() && v100.iter().all(|s| s.is_some());
    println!("W6 S(P100)^2 < tau^2 = 1600 (no inscribed square of side >= tau, the list being complete): {}", small);
    let all = inside(&pp.v, &o) == Some(true) && qi(5) * &tau2 < qi(4) * &ro2 && b1 && wb2.is_ok() && rb3.is_ok() && small && simple(&pp.v);
    println!("W  RESULT: jt:box with (B2) weakened to \"no frontier pair of chord < tau is fat\" is {}",
        if all { "FALSE: P(100), o, tau = 40 and this box satisfy (B1), the weakened (B2) and (B3), and P(100) has no square of side >= 40" } else { "NOT DECIDED by this example (some hypothesis above is not verified)" });
    println!("\nrefladder: done");
}
