//! trimove: TRIANGLE MOVES and phi (route1-second.md, statement GAP-move, Theorem 4).
//!
//! A move: a simple polygon N, a side [a, b] = [v_k, v_{k+1}], a base point m = a + t (b - a) of
//! the open side, an apex x such that the closed triangle a b x meets N exactly in [a, b].
//! N_s replaces [a, b] by [a, x_s], [x_s, b], x_s = m + s (x - m), 0 <= s <= 1.
//! INWARD move: the open triangle lies inside N (the definition of route1-second.md; the inside
//! shrinks).  OUTWARD move: it lies outside N (the inside grows).  Both are scanned, and labelled.
//! phi_f(P) = max over cyclic squares of mu_f / rho, mu_f = min_i max_{T_i} |x - y_i| (forward),
//! phi_b likewise with the last point of T_i (backward).  As in `rlarge check`.
//!
//! LEVELS.
//! * EXACT rows (tag X): the polygon N_s has rational vertices (decimal input, rational s);
//!   simplicity, the validity of the move, the complete list of squares (a sliding family is
//!   reported and makes the row UNDECIDED), mu^2 (rational).  rho is a PROVED enclosure
//!   (exact::enclose_rho); "large" has three states.  Decimals are renderings; phi is printed
//!   against rho_lo (so it is an upper rendering, as in `rlarge check`).
//! * FLOAT rows (tag F): squares from fp::squares, thresholds and inradius in floating point.
//!   PROPOSALS ONLY ("floating point, unconfirmed").
//! * Everything said about a whole move is a GRID statement on the evaluated s.
//!
//!   trimove validate
//!   trimove scan POLYFILE k t x y [exact|float] [steps]
//!   trimove natural OUTDIR threads POLYFILE...
//!   trimove search OUTDIR secs threads OBJ(abs|ratio|pre) DIR(f|b) FIXED(0|1) seed POLYFILE...
//!   trimove lids OUTDIR threads POLYFILE...
//!   trimove xcheck POLYFILE k t x y s      one exact row at a rational s (p/q)
//!   Run 2 (parallel EXACT scans; rho for s > 0 by a proved shortcut, see xeval_h):
//!   trimove xscan POLYFILE k t x y steps halvings threads secs      exact rows, event table, Proposition 3 check
//!   trimove pull POLYFILE f|b tmax steps halvings threads secs     the threshold vertex moved towards its corner (NOT a triangle move)
//!   trimove targets POLYFILE                                      threshold vertex, corner, exact nature of the pull, candidate moves
//!   trimove searchin ...                                          as search, INWARD moves only, s grid in parallel
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};
use std::fmt::Write as _;
use std::io::Write as _;
use std::sync::Mutex;
use std::time::Instant;

// ------------------------------------------------------------------ exact helpers
fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qor(a: &Pt, b: &Pt, c: &Pt) -> Q { let (u, w) = (qsub(b, a), qsub(c, a)); &u.0 * &w.1 - &u.1 * &w.0 }
fn sg(x: &Q) -> i32 { if x.is_positive() { 1 } else if x.is_negative() { -1 } else { 0 } }
fn on_seg(a: &Pt, b: &Pt, p: &Pt) -> bool {
    qor(a, b, p).is_zero() && !qdot(&qsub(p, a), &qsub(p, b)).is_positive()
}
/// closed segments ab and cd have a common point (exact)
fn seg_meet(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let (o1, o2, o3, o4) = (sg(&qor(a, b, c)), sg(&qor(a, b, d)), sg(&qor(c, d, a)), sg(&qor(c, d, b)));
    if o1 * o2 < 0 && o3 * o4 < 0 { return true }
    on_seg(a, b, c) || on_seg(a, b, d) || on_seg(c, d, a) || on_seg(c, d, b)
}
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b, and that vertex.
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> (Q, usize) {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let (mut m, mut who) = (Q::zero(), usize::MAX);
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { let d = qd2(&v[w], from); if d > m { m = d; who = w } }
    }
    (m, who)
}
/// exact move test: Some(true) inward, Some(false) outward, None not a triangle move
fn move_kind(v: &[Pt], k: usize, x: &Pt) -> Option<bool> {
    let n = v.len();
    let (a, b) = (&v[k], &v[(k + 1) % n]);
    let o = sg(&qor(a, b, x));
    if o == 0 { return None }
    for (i, w) in v.iter().enumerate() {
        if i == k || i == (k + 1) % n { continue }
        let (s1, s2, s3) = (sg(&qor(a, b, w)) * o, sg(&qor(b, x, w)) * o, sg(&qor(x, a, w)) * o);
        if s1 >= 0 && s2 >= 0 && s3 >= 0 { return None }
    }
    for i in 0..n {
        if i == k { continue }
        let (c, d) = (&v[i], &v[(i + 1) % n]);
        if i != (k + n - 1) % n && seg_meet(a, x, c, d) { return None }
        if i != (k + 1) % n && seg_meet(x, b, c, d) { return None }
    }
    let cen = ((&a.0 + &b.0 + &x.0) / qi(3), (&a.1 + &b.1 + &x.1) / qi(3));
    Some(exact::inside(v, &cen))
}
/// N_s as an exact polygon; s = 0 gives N itself (no straight vertex).
fn poly_s(v: &[Pt], k: usize, t: &Q, x: &Pt, s: &Q) -> Vec<Pt> {
    if s.is_zero() { return v.to_vec() }
    let n = v.len();
    let (a, b) = (&v[k], &v[(k + 1) % n]);
    let m = (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1));
    let xs = (&m.0 + s * (&x.0 - &m.0), &m.1 + s * (&x.1 - &m.1));
    let mut w = v.to_vec();
    w.insert(k + 1, xs);
    w
}
fn fl(v: &[Pt]) -> Vec<DVec2> { v.iter().map(|p| DVec2::new(exact::f(&p.0), exact::f(&p.1))).collect() }
fn dec(x: f64) -> Q { exact::parse_q(&format!("{x:.6}")).unwrap_or_else(|_| Q::zero()) }
fn ptd(p: DVec2) -> Pt { (dec(p.x), dec(p.y)) }
fn enc(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", qs(&p.0), qs(&p.1))).collect::<Vec<_>>().join(";") }
/// exact text of a rational: decimal if the denominator allows, else p/q
fn qs(x: &Q) -> String {
    let mut d = x.denom().clone();
    let (two, five) = (num_bigint::BigInt::from(2), num_bigint::BigInt::from(5));
    let mut k = 0usize;
    while (&d % &two).is_zero() { d /= &two; k += 1 }
    let mut k5 = 0usize;
    while (&d % &five).is_zero() { d /= &five; k5 += 1 }
    if !d.is_one() || k.max(k5) > 30 { return format!("{}/{}", x.numer(), x.denom()) }
    let digits = k.max(k5);
    let scaled = (x * Q::from_integer(num_traits::pow(num_bigint::BigInt::from(10), digits))).to_integer();
    let neg = scaled.is_negative();
    let mut st = scaled.abs().to_string();
    if digits > 0 {
        while st.len() <= digits { st.insert(0, '0') }
        st.insert(st.len() - digits, '.');
    }
    if neg { format!("-{st}") } else { st }
}
fn read_poly(path: &str) -> Vec<Pt> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let line = text.lines().rev().find(|l| l.contains(';')).unwrap_or("");
    let line = line.rsplit('|').next().unwrap_or("").rsplit('\t').next().unwrap_or("");
    exact::parse_poly(line).unwrap_or_default()
}

// ------------------------------------------------------------------ the common row
#[derive(Clone, Debug, Default)]
struct SqRow { e: [usize; 4], m: [f64; 2], wv: [usize; 2], side: f64, large: [i32; 2], m2: [Q; 2], cy: [Pt; 2] }
#[derive(Clone, Debug, Default)]
struct Row {
    ok: bool, exact: bool, why: String, n: usize, nall: usize, fam: usize, rho: f64, rho_hi: f64, hi2q: Q, short: bool,
    sq: Vec<SqRow>,            // cyclic squares
    quads: Vec<[usize; 4]>,    // all squares, sorted edge quadruples (rotated to smallest first)
}
impl Row {
    /// (phi, index of carrier) per direction
    fn phi(&self, d: usize) -> (f64, Option<usize>) {
        let mut best = (0.0, None);
        for (i, s) in self.sq.iter().enumerate() { if s.m[d] / self.rho > best.0 { best = (s.m[d] / self.rho, Some(i)) } }
        best
    }
    fn nlarge(&self, d: usize) -> (usize, usize) {
        (self.sq.iter().filter(|s| s.large[d] == 1).count(), self.sq.iter().filter(|s| s.large[d] == 0).count())
    }
}
fn canon(e: [usize; 4]) -> [usize; 4] {
    let mut best = e;
    for r in 1..4 { let c = [e[r % 4], e[(r + 1) % 4], e[(r + 2) % 4], e[(r + 3) % 4]]; if c < best { best = c } }
    best
}
/// EXACT evaluation.  eps: relative width of the rho enclosure.
fn xeval(v: &[Pt], eps: &Q) -> Row { xeval_h(v, eps, None) }
/// EXACT evaluation.  `hint`: a PROVED upper bound of rho^2 (from a polygon whose inside contains this one).  If a rational point of
/// exact depth^2 d2 with d2 (1 + 2 eps)^2 >= hint is found, the enclosure [d2, hint] is used (proved, relative width <= 2 eps);
/// otherwise the full enclosure is computed.
fn xeval_h(v: &[Pt], eps: &Q, hint: Option<&Q>) -> Row {
    let n = v.len();
    let mut r = Row { exact: true, n, ..Default::default() };
    if !exact::is_simple(v) { r.why = "NOT SIMPLE".into(); return r }
    let res = exact::inscribed_squares(v);
    r.nall = res.squares.len();
    r.fam = res.families.len();
    let mut pair: Option<(Q, Q)> = None;
    if let Some(h2) = hint {
        let p = ptd(fincentre(&fl(v)));
        if exact::inside(v, &p) { let d2 = exact::bd2(v, &p); let two = Q::one() + eps * qi(2); if &d2 * &two * &two >= *h2 { pair = Some((d2, h2.clone())); r.short = true } }
    }
    let one = Q::one() + eps;
    let (lo2, hi2) = match pair { Some(x) => x, None => match exact::enclose_rho(v, eps, 20_000_000) { Ok(x) => { let h = &x * &one * &one; (x, h) } Err(e) => { r.why = format!("RHO: {e}"); return r } } };
    r.hi2q = hi2.clone();
    r.rho = exact::f(&lo2).sqrt();
    r.rho_hi = exact::f(&hi2).sqrt();
    let st = |t2: &Q| if t2 >= &hi2 { 1 } else if t2 < &lo2 { -1 } else { 0 };
    for s in &res.squares {
        r.quads.push(canon(s.edges));
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb): (Option<(Q, usize, Pt)>, Option<(Q, usize, Pt)>) = (None, None);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let (rf0, rb0) = (qarc(v, &p[a], &p[b], &s.corners[a]), qarc(v, &p[a], &p[b], &s.corners[b]));
            let mut rf = (rf0.0, rf0.1, s.corners[a].clone());
            let mut rb = (rb0.0, rb0.1, s.corners[b].clone());
            if rf.0 < s.side2 { rf.0 = s.side2.clone(); rf.1 = usize::MAX }
            if rb.0 < s.side2 { rb.0 = s.side2.clone(); rb.1 = usize::MAX }
            tf = Some(match tf { Some(x) => if rf.0 < x.0 { rf } else { x }, None => rf });
            tb = Some(match tb { Some(x) => if rb.0 < x.0 { rb } else { x }, None => rb });
        }
        let (Some(tf), Some(tb)) = (tf, tb) else { continue };
        r.sq.push(SqRow { e: s.edges, m: [exact::f(&tf.0).sqrt(), exact::f(&tb.0).sqrt()], wv: [tf.1, tb.1], side: exact::f(&s.side2).sqrt(), large: [st(&tf.0), st(&tb.0)], m2: [tf.0, tb.0], cy: [tf.2, tb.2] });
    }
    r.quads.sort();
    r.ok = true;
    if r.fam > 0 { r.why = "SLIDING FAMILY: list incomplete, UNDECIDED".into() }
    r
}

// ------------------------------------------------------------------ float helpers (as in phimin.rs)
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c }
    }
    c
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn bbox(v: &[DVec2]) -> (DVec2, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    (lo, hi)
}
/// float guess of the incentre (a proposal; its depth is then computed exactly)
fn fincentre(v: &[DVec2]) -> DVec2 {
    let (lo, hi) = bbox(v);
    let g = 40;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut best = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-10 * (hi - lo).max_element() {
            let mut moved = false;
            for kdir in 0..64 {
                let ang = kdir as f64 * std::f64::consts::TAU / 64.0;
                let (dx, dy) = (ang.cos(), ang.sin());
                let qq = p + DVec2::new(dx, dy) * h;
                if inside(v, qq) { let dq = bdist(v, qq); if dq > d { d = dq; p = qq; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best.0 { best = (d, p) }
    }
    best.1
}
fn inradius(v: &[DVec2]) -> f64 {
    let (lo, hi) = bbox(v);
    let g = 40;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let qq = p + DVec2::new(dx, dy) * h;
                if inside(v, qq) { let dq = bdist(v, qq); if dq > d { d = dq; p = qq; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        best = best.max(d);
    }
    best
}
fn well_simple(v: &[DVec2], tol: f64) -> bool {
    let n = v.len();
    if n < 4 { return false }
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element();
    let o = |a: DVec2, b: DVec2, c: DVec2| cross(b - a, c - a);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (b - a).length() < tol * size { return false }
        for j in 0..n {
            if j == i || j == (i + 1) % n { continue }
            if seg_dist(v[j], a, b) < tol * size { return false }
        }
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) { continue }
            let (c, d) = (v[j], v[(j + 1) % n]);
            let (o1, o2, o3, o4) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
            if (o1 > 0.0) != (o2 > 0.0) && (o3 > 0.0) != (o4 > 0.0) { return false }
        }
    }
    true
}
fn bpos(v: &[DVec2], c: DVec2, e: usize) -> f64 {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    let t = ((c - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    if t >= 1.0 { ((e + 1) % n) as f64 } else { e as f64 + t }
}
fn fwd(a: f64, b: f64, n: usize) -> f64 { let d = b - a; if d < 0.0 { d + n as f64 } else { d } }
fn arc_vmax(v: &[DVec2], a: f64, b: f64, from: DVec2) -> (f64, usize) {
    let n = v.len();
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let (mut m, mut who) = (0.0f64, usize::MAX);
    while k - a < len - 1e-12 {
        if k - a > 1e-12 { let d = (v[(k as usize) % n] - from).length(); if d > m { m = d; who = (k as usize) % n } }
        k += 1.0;
    }
    (m, who)
}
/// FLOAT evaluation (proposal only)
fn feval(v: &[DVec2]) -> Row {
    let n = v.len();
    let mut r = Row { exact: false, n, ..Default::default() };
    r.rho = inradius(v);
    r.rho_hi = r.rho;
    if r.rho <= 0.0 { r.why = "rho 0".into(); return r }
    let all = fp::squares(v);
    r.nall = all.len();
    for s in &all {
        r.quads.push(canon(s.e));
        let p: Vec<f64> = (0..4).map(|j| bpos(v, s.c[j], s.e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb) = ((f64::INFINITY, 0usize), (f64::INFINITY, 0usize));
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let mut rf = arc_vmax(v, p[a], p[b], s.c[a]);
            let mut rb = arc_vmax(v, p[a], p[b], s.c[b]);
            if rf.0 < s.side { rf = (s.side, usize::MAX) }
            if rb.0 < s.side { rb = (s.side, usize::MAX) }
            if rf.0 < tf.0 { tf = rf }
            if rb.0 < tb.0 { tb = rb }
        }
        r.sq.push(SqRow { e: s.e, m: [tf.0, tb.0], wv: [tf.1, tb.1], side: s.side, large: [if tf.0 >= r.rho { 1 } else { -1 }, if tb.0 >= r.rho { 1 } else { -1 }], ..Default::default() });
    }
    r.quads.sort();
    r.ok = true;
    r
}

// ------------------------------------------------------------------ a move and its scan
#[derive(Clone)]
struct Move { v: Vec<Pt>, k: usize, t: Q, x: Pt, pull: bool }
impl Move {
    fn at(&self, s: &Q) -> Vec<Pt> {
        if self.pull { let mut w = self.v.clone(); let p = &self.v[self.k]; w[self.k] = (&p.0 + s * (&self.x.0 - &p.0), &p.1 + s * (&self.x.1 - &p.1)); return w }
        poly_s(&self.v, self.k, &self.t, &self.x, s)
    }
    /// index of the moving vertex in N_s (none at s = 0 of a triangle move)
    fn vx(&self, s: &Q) -> Option<usize> { if self.pull { Some(self.k) } else if s.is_zero() { None } else { Some(self.k + 1) } }
    /// edge quadruple of N_s in the edge names common to all s
    fn nme(&self, s: &Q, e: [usize; 4]) -> [usize; 4] { if !self.pull && s.is_zero() { canon(e.map(|x| if x > self.k { x + 1 } else { x })) } else { canon(e) } }
    /// is the edge e of N_s one of the moving sides
    fn moving(&self, s: &Q, e: usize) -> bool { if self.pull { e == self.k || e == (self.k + self.v.len() - 1) % self.v.len() } else if s.is_zero() { e == self.k } else { e == self.k || e == self.k + 1 } }
    fn text(&self) -> String { format!("side {} t {} x {},{}", self.k, qs(&self.t), qs(&self.x.0), qs(&self.x.1)) }
}
/// per direction: (phi, carrier edges, carrier corners on the moving sides, threshold vertex is the moving vertex,
/// number large, number undecided, every large square has a corner on the moving sides, large squares)
struct Dir { phi: f64, car: Option<[usize; 4]>, con: usize, wmov: bool, nl: usize, nu: usize, allon: bool, side: f64 }
fn dir(mv: &Move, s: &Q, r: &Row, d: usize) -> Dir {
    let (phi, ci) = r.phi(d);
    let (nl, nu) = r.nlarge(d);
    let on = |q: &SqRow| q.e.iter().filter(|e| mv.moving(s, **e)).count();
    let allon = nl > 0 && r.sq.iter().filter(|q| q.large[d] >= 0).all(|q| on(q) > 0);
    match ci {
        Some(i) => Dir { phi, car: Some(r.sq[i].e), con: on(&r.sq[i]), wmov: mv.vx(s) == Some(r.sq[i].wv[d]), nl, nu, allon, side: r.sq[i].side / r.rho },
        None => Dir { phi: 0.0, car: None, con: 0, wmov: false, nl, nu, allon: false, side: 0.0 },
    }
}
fn rowline(mv: &Move, s: &Q, r: &Row) -> String {
    if !r.ok { return format!("s {:.6} {} FAILED: {}", exact::f(s), if r.exact { "X" } else { "F" }, r.why) }
    let mut o = format!("s {:.6} {} rho {:.6} squares {} cyclic {}", exact::f(s), if r.exact { "X" } else { "F" }, r.rho, r.nall, r.sq.len());
    for d in 0..2 {
        let x = dir(mv, s, r, d);
        let _ = write!(o, " | phi_{} {:.6} car {:?} side/rho {:.4} corners-on-moving {}{} large {}{}{}", ["f", "b"][d], x.phi, x.car.unwrap_or([0; 4]), x.side, x.con,
            if x.wmov { " thr@x_s" } else { "" }, x.nl, if x.nu > 0 { format!(" (+{} UNDECIDED)", x.nu) } else { String::new() }, if x.allon { " ALL-LARGE-ON-MOVING" } else { "" });
    }
    if r.fam > 0 { let _ = write!(o, " | {} SLIDING FAMILIES: UNDECIDED", r.fam); }
    o
}
fn evalm(mv: &Move, s: &Q, exactmode: bool, eps: &Q) -> Row {
    let p = mv.at(s);
    if exactmode { xeval(&p, eps) } else { feval(&fl(&p)) }
}
/// quadruples of N_s renamed to the edge names of N_1 (for s = 0: edges after k shift by one)
fn named(mv: &Move, s: &Q, r: &Row) -> Vec<[usize; 4]> {
    let mut q: Vec<[usize; 4]> = r.quads.iter().map(|e| mv.nme(s, *e)).collect();
    q.sort();
    q
}
fn diff(a: &[[usize; 4]], b: &[[usize; 4]]) -> (Vec<[usize; 4]>, Vec<[usize; 4]>) {
    let mut gone: Vec<[usize; 4]> = Vec::new();
    let mut bb = b.to_vec();
    for x in a { if let Some(i) = bb.iter().position(|y| y == x) { bb.remove(i); } else { gone.push(*x) } }
    (gone, bb)
}
struct Scan { rows: Vec<(Q, Row)>, text: String, min: [(f64, Q); 2], start: [f64; 2], end: [f64; 2], pre: [Option<(f64, Q)>; 2] }
/// grid of `steps`, bisection (`bis` halvings) around every change of the quadruple list, refinement round the minimum
fn scan(mv: &Move, steps: usize, bis: usize, exactmode: bool, eps: &Q, verbose: bool) -> Scan {
    let mut rows: Vec<(Q, Row)> = (0..=steps).map(|i| { let s = Q::new((i as i64).into(), (steps as i64).into()); let r = evalm(mv, &s, exactmode, eps); (s, r) }).collect();
    let mut events = String::new();
    // bisection round changes
    let mut i = 0;
    while i + 1 < rows.len() {
        let (qa, qb) = (named(mv, &rows[i].0, &rows[i].1), named(mv, &rows[i + 1].0, &rows[i + 1].1));
        let width = exact::f(&(&rows[i + 1].0 - &rows[i].0));
        if qa != qb && width > 1.0 / steps as f64 / (1u64 << bis) as f64 * 1.5 && !(rows[i].0.is_zero() && width < 1e-3 / steps as f64) {
            let mid = (&rows[i].0 + &rows[i + 1].0) / qi(2);
            let r = evalm(mv, &mid, exactmode, eps);
            rows.insert(i + 1, (mid, r));
            continue;
        }
        if qa != qb {
            let (gone, born) = diff(&qa, &qb);
            let kind = if gone.len() == 1 && born.len() == 1 { "TRANSIT/REPLACE" } else if gone.is_empty() && born.len() == 2 { "BIRTH PAIR" } else if born.is_empty() && gone.len() == 2 { "DEATH PAIR" } else if (gone.len() + born.len()) % 2 == 0 { "EVEN CHANGE" } else { "ODD CHANGE (parity break: suspect, float miss or degenerate)" };
            let _ = writeln!(events, "  EVENT s in ({:.6}, {:.6}) {}: gone {:?} born {:?}", exact::f(&rows[i].0), exact::f(&rows[i + 1].0), kind, gone, born);
        }
        i += 1;
    }
    // refinement round the minimum of phi per direction (two rounds of 8 points each side)
    for d in 0..2 {
        for _ in 0..2 {
            let Some(im) = (0..rows.len()).filter(|&i| rows[i].1.ok).min_by(|&a, &b| rows[a].1.phi(d).0.total_cmp(&rows[b].1.phi(d).0)) else { break };
            let lo = rows[im.saturating_sub(1)].0.clone();
            let hi = rows[(im + 1).min(rows.len() - 1)].0.clone();
            for j in 1..8 {
                let s = &lo + (&hi - &lo) * Q::new(j.into(), 8.into());
                if rows.iter().any(|r| r.0 == s) { continue }
                let r = evalm(mv, &s, exactmode, eps);
                rows.push((s, r));
            }
            rows.sort_by(|a, b| a.0.cmp(&b.0));
        }
    }
    let mut text = String::new();
    let mut min = [(f64::INFINITY, Q::zero()), (f64::INFINITY, Q::zero())];
    let mut pre: [Option<(f64, Q)>; 2] = [None, None];
    let mut lastcar: [Option<[usize; 4]>; 2] = [None, None];
    for (s, r) in &rows {
        if verbose { let _ = writeln!(text, "{}", rowline(mv, s, r)); }
        if !r.ok { continue }
        for d in 0..2 {
            let x = dir(mv, s, r, d);
            if x.phi < min[d].0 { min[d] = (x.phi, s.clone()) }
            if x.allon && pre[d].as_ref().map_or(true, |p| x.phi < p.0) { pre[d] = Some((x.phi, s.clone())) }
            let cn = x.car.map(|e| if s.is_zero() { canon(e.map(|y| if y > mv.k { y + 1 } else { y })) } else { canon(e) });
            if lastcar[d].is_some() && cn != lastcar[d] { let _ = writeln!(events, "  CARRIER CHANGE {} at s <= {:.6}: {:?} -> {:?}", ["f", "b"][d], exact::f(s), lastcar[d].unwrap_or([0; 4]), cn.unwrap_or([0; 4])); }
            lastcar[d] = cn;
        }
    }
    text += &events;
    let ph = |r: &Row| [r.phi(0).0, r.phi(1).0];
    let (start, end) = (ph(&rows[0].1), ph(&rows[rows.len() - 1].1));
    Scan { rows, text, min, start, end, pre }
}
/// exact confirmation of one parameter: the full row, with rho to 1e-6
fn confirm(mv: &Move, s: &Q) -> (Row, String) {
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    let r = xeval(&mv.at(s), &eps);
    let line = rowline(mv, s, &r);
    (r, line)
}

// ------------------------------------------------------------------ validation
fn validate(full: bool) -> bool {
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    let mut all = true;
    let mut pass = |name: &str, ok: bool, got: String| { println!("VALIDATION {name}: {got} -> {}", if ok { "PASS" } else { "FAIL" }); all &= ok; };
    // 1. library: triangle
    let tri = exact::parse_poly("0,0;6,0;2,3").unwrap_or_default();
    let res = exact::inscribed_squares(&tri);
    let mut s2: Vec<String> = res.squares.iter().map(|s| s.side2.to_string()).collect();
    s2.sort();
    pass("1 (triangle (0,0),(6,0),(2,3): 3 squares, side^2 4, 8100/1849, 4212/961, no family)", res.squares.len() == 3 && res.families.is_empty() && s2 == ["4", "4212/961", "8100/1849"], format!("{} squares {:?}", res.squares.len(), s2));
    // 2. convex move: pentagon, outward apex keeping it convex; ends against independently typed polygons; phi >= 2 (C2) everywhere
    let pent = exact::parse_poly("0,0;4,0;5,3;2,5;-1,3").unwrap_or_default();
    let hexa = exact::parse_poly("0,0;2,-1;4,0;5,3;2,5;-1,3").unwrap_or_default();
    let mv = Move { v: pent.clone(), k: 0, t: Q::new(1.into(), 2.into()), x: (qi(2), qi(-1)), pull: false };
    let kind = move_kind(&pent, 0, &mv.x);
    let sc = scan(&mv, 20, 4, true, &eps, false);
    let (r0, r1) = (xeval(&pent, &eps), xeval(&hexa, &eps));
    let same = |a: &Row, b: &Row| a.nall == b.nall && a.quads == b.quads && a.phi(0).0 == b.phi(0).0 && a.phi(1).0 == b.phi(1).0;
    let last = &sc.rows[sc.rows.len() - 1].1;
    let conv2 = sc.rows.iter().all(|(_, r)| r.ok && r.fam == 0 && (0..2).all(|d| { let (_, ci) = r.phi(d); ci.map_or(false, |i| r.sq[i].m[d] >= 2.0 * r.rho_hi) }));
    pass("2 (convex pentagon, outward convex move: valid outward move; s = 0 and s = 1 rows equal the direct exact evaluation of the typed pentagon and hexagon; phi >= 2 at every scanned s as (C2) demands)",
        kind == Some(false) && same(&sc.rows[0].1, &r0) && same(last, &r1) && conv2,
        format!("kind {:?}; phi_f/b start {:.6}/{:.6} end {:.6}/{:.6}; squares {} -> {}; rows {}; all phi >= 2: {}", kind, r0.phi(0).0, r0.phi(1).0, r1.phi(0).0, r1.phi(1).0, r0.nall, r1.nall, sc.rows.len(), conv2));
    // 2b. inward move on the unit-ish square: a notch must be refused when the apex leaves the polygon, accepted inside
    let sq = exact::parse_poly("0,0;4,0;4,4;0,4").unwrap_or_default();
    let k_in = move_kind(&sq, 0, &(qi(2), qi(1)));
    let k_bad = move_kind(&sq, 0, &(qi(2), qi(5)));
    let k_touch = move_kind(&sq, 0, &(qi(2), qi(4)));
    pass("2b (square: apex (2,1) inward, apex (2,5) and (2,4) refused)", k_in == Some(true) && k_bad.is_none() && k_touch.is_none(), format!("{k_in:?} {k_bad:?} {k_touch:?}"));
    // 2c. the rho shortcut (run 2): a notch far from the incircle must take the shortcut and give an enclosure meeting the full one;
    //     a notch that cuts the incircle must be refused by the shortcut
    {
        let h0 = r0.hi2q.clone();
        let small = Move { v: pent.clone(), k: 1, t: Q::new(1.into(), 2.into()), x: (Q::new(22.into(), 5.into()), Q::new(38.into(), 25.into())), pull: false };
        let deep = Move { v: pent.clone(), k: 0, t: Q::new(1.into(), 2.into()), x: (qi(2), qi(2)), pull: false };
        let (ks, kd) = (move_kind(&pent, 1, &small.x), move_kind(&pent, 0, &deep.x));
        let (a, af) = (xeval_h(&small.at(&Q::one()), &eps, Some(&h0)), xeval(&small.at(&Q::one()), &eps));
        let (b, bf) = (xeval_h(&deep.at(&Q::one()), &eps, Some(&h0)), xeval(&deep.at(&Q::one()), &eps));
        let meet = a.rho <= af.rho_hi && af.rho <= a.rho_hi;
        pass("2c (rho shortcut: pentagon, small notch on a side away from the incircle: shortcut taken, enclosure meets the full one, same squares; deep notch to (2,2): shortcut refused, row equal to the full one)",
            ks == Some(true) && kd == Some(true) && a.ok && a.short && meet && a.quads == af.quads && b.ok && !b.short && same(&b, &bf),
            format!("small: short {} rho [{:.7}, {:.7}] full [{:.7}, {:.7}]; deep: short {} rho {:.7} full {:.7}", a.short, a.rho, a.rho_hi, af.rho, af.rho_hi, b.short, b.rho, bf.rho));
    }
    // 3. filed phi at s = 0
    let dirp = concat!(env!("CARGO_MANIFEST_DIR"), "/../results/");
    let mut filed: Vec<(&str, &str, f64, f64, usize, usize)> = vec![("broken1", "onesq/broken1.poly", f64::NAN, f64::NAN, 1, 1)];
    if full {
        filed.push(("b3_best", "phimin/b3_best.poly", 1.430718015, 1.902388620, 31, 23));
        filed.push(("best_r", "greedy/best_r.poly", 1.430740220, 2.165225705, 15, 1));
    }
    for (name, file, pf, pb, nsq, ncyc) in filed {
        let v = read_poly(&format!("{dirp}{file}"));
        if v.is_empty() { pass(&format!("3 ({name})"), false, "file missing".into()); continue }
        let r = xeval(&v, &exact::parse_q("1/10000000").unwrap_or_else(|_| Q::one()));
        let ok = r.ok && r.nall == nsq && r.sq.len() == ncyc && r.fam == 0 && (pf.is_nan() || ((r.phi(0).0 - pf).abs() < 2e-9 && (r.phi(1).0 - pb).abs() < 2e-9));
        pass(&format!("3 ({name} at s = 0: filed by rlarge check: squares {nsq}, cyclic {ncyc}, phi_f {pf:.9}, phi_b {pb:.9})"), ok, format!("squares {} cyclic {} families {} phi_f {:.9} phi_b {:.9}", r.nall, r.sq.len(), r.fam, r.phi(0).0, r.phi(1).0));
        // float evaluator against the exact one on the same polygon
        let f = feval(&fl(&v));
        let okf = f.nall == r.nall && (f.phi(0).0 - r.phi(0).0).abs() < 1e-5 && (f.phi(1).0 - r.phi(1).0).abs() < 1e-5;
        pass(&format!("3f ({name}: float evaluator agrees with the exact one to 1e-5)"), okf, format!("float squares {} phi_f {:.7} phi_b {:.7}", f.nall, f.phi(0).0, f.phi(1).0));
    }
    all
}

// ------------------------------------------------------------------ natural moves
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}
fn parallel<T: Send + Sync, R: Send>(jobs: Vec<T>, threads: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = Mutex::new(0usize);
    let out: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads.max(1) {
            sc.spawn(|| loop {
                let k = { let Ok(mut g) = next.lock() else { break }; let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let r = f(&jobs[k]);
                if let Ok(mut o) = out.lock() { o.push((k, r)) }
            });
        }
    });
    let mut o = out.into_inner().unwrap_or_default();
    o.sort_by_key(|x| x.0);
    o.into_iter().map(|x| x.1).collect()
}
fn natural(outdir: &str, threads: usize, files: &[String]) {
    std::fs::create_dir_all(outdir).ok();
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    for file in files {
        let name = std::path::Path::new(file).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let v = read_poly(file);
        if v.is_empty() { println!("{name}: cannot read"); continue }
        let vf = fl(&v);
        let n = v.len();
        let base = feval(&vf);
        let rho = base.rho;
        // sides: those carrying a corner of a carrier (either direction), and the two sides at the threshold vertex
        let mut sides: Vec<(usize, f64)> = Vec::new();
        for d in 0..2 {
            let (_, ci) = base.phi(d);
            let Some(i) = ci else { continue };
            let all = fp::squares(&vf);
            if let Some(s) = all.iter().find(|s| s.e == base.sq[i].e) {
                for j in 0..4 { let t = bpos(&vf, s.c[j], s.e[j]) - s.e[j] as f64; sides.push((s.e[j], t.clamp(0.05, 0.95))) }
            }
            let w = base.sq[i].wv[d];
            if w < n { sides.push(((w + n - 1) % n, 0.5)); sides.push((w, 0.5)) }
        }
        sides.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        sides.dedup_by(|a, b| a.0 == b.0 && (a.1 - b.1).abs() < 0.02);
        let mut jobs: Vec<Move> = Vec::new();
        for &(k, t) in &sides {
            let (a, b) = (vf[k], vf[(k + 1) % n]);
            let m = a + (b - a) * t;
            let tan = (b - a).normalize();
            let nor = DVec2::new(-tan.y, tan.x);
            for sign in [1.0, -1.0] { for h in [0.05, 0.2, 0.5, 1.0, 2.0] { for th in [0.0f64, 0.6, -0.6] {
                let x = ptd(m + (nor * th.cos() + tan * th.sin()) * sign * h * rho);
                let tq = dec(t);
                if move_kind(&v, k, &x).is_some() { jobs.push(Move { v: v.clone(), k, t: tq, x, pull: false }) }
            } } }
        }
        println!("{name}: {} vertices, float phi_f {:.6} phi_b {:.6}, {} candidate sides, {} valid moves (validity EXACT)", n, base.phi(0).0, base.phi(1).0, sides.len(), jobs.len());
        let res = parallel(jobs, threads, |mv| {
            let sc = scan(mv, 50, 4, false, &eps, false);
            (mv.clone(), sc.start, sc.end, sc.min.clone(), sc.pre.clone())
        });
        let mut out = format!("# natural moves on {name}; FLOAT scan (proposal), 50 steps + bisection; validity of each move exact\n# columns: kind | move | phi_f start end min(s) ratio-end ratio-min | phi_b start end min(s) ratio-end ratio-min | precondition f/b (phi at the lowest s where every large square has a corner on the moving sides)\n");
        let mut bestd: [(f64, usize); 2] = [(f64::INFINITY, 0), (f64::INFINITY, 0)];
        for (i, (mv, st, en, mn, pre)) in res.iter().enumerate() {
            let kind = if move_kind(&mv.v, mv.k, &mv.x) == Some(true) { "IN " } else { "OUT" };
            let _ = write!(out, "{kind} | {}", mv.text());
            for d in 0..2 {
                let _ = write!(out, " | {:.5} {:.5} {:.5}({:.4}) {:.4} {:.4}", st[d], en[d], mn[d].0, exact::f(&mn[d].1), en[d] / st[d], mn[d].0 / st[d]);
                if mn[d].0 / st[d] < bestd[d].0 { bestd[d] = (mn[d].0 / st[d], i) }
            }
            let _ = writeln!(out, " | pre {} {}", pre[0].as_ref().map_or("-".to_string(), |p| format!("{:.5}@{:.4}", p.0, exact::f(&p.1))), pre[1].as_ref().map_or("-".to_string(), |p| format!("{:.5}@{:.4}", p.0, exact::f(&p.1))));
        }
        // exact confirmation of the largest drop per direction: s = 0, the minimum, s = 1
        for d in 0..2 {
            if res.is_empty() { continue }
            let (mv, _, _, mn, _) = &res[bestd[d].1];
            let _ = writeln!(out, "LARGEST DROP direction {}: {} (float ratio {:.5}); EXACT rows:", ["f", "b"][d], mv.text(), bestd[d].0);
            let rows = parallel(vec![Q::zero(), mn[d].1.clone(), Q::one()], 3, |s| confirm(mv, s).1);
            for l in rows { let _ = writeln!(out, "  {l}"); }
        }
        // lowest precondition point
        for d in 0..2 {
            let Some((i, p)) = res.iter().enumerate().filter_map(|(i, r)| r.4[d].clone().map(|p| (i, p))).min_by(|a, b| a.1 .0.total_cmp(&b.1 .0)) else { continue };
            let mv = &res[i].0;
            let _ = writeln!(out, "LOWEST PRECONDITION POINT direction {}: {} s {} float phi {:.5}; EXACT row:\n  {}", ["f", "b"][d], mv.text(), qs(&p.1), p.0, confirm(mv, &p.1).1);
        }
        std::fs::write(format!("{outdir}/natural_{name}.txt"), &out).ok();
        for l in out.lines().filter(|l| l.starts_with("LARGEST") || l.starts_with("LOWEST") || l.starts_with("  s ")) { println!("{l}") }
    }
}

// ------------------------------------------------------------------ adversarial search
#[derive(Clone)]
struct St { v: Vec<DVec2>, k: usize, t: f64, x: DVec2 }
fn fmove_ok(s: &St) -> bool {
    let n = s.v.len();
    let (a, b) = (s.v[s.k], s.v[(s.k + 1) % n]);
    let size = { let (lo, hi) = bbox(&s.v); (hi - lo).max_element() };
    let o = cross(b - a, s.x - a);
    if o.abs() < 1e-5 * size * (b - a).length() { return false }
    for (i, w) in s.v.iter().enumerate() {
        if i == s.k || i == (s.k + 1) % n { continue }
        let sgn = o.signum();
        if cross(b - a, *w - a) * sgn >= 0.0 && cross(s.x - b, *w - b) * sgn >= 0.0 && cross(a - s.x, *w - s.x) * sgn >= 0.0 { return false }
    }
    let mut w = s.v.clone();
    w.insert(s.k + 1, s.x);
    well_simple(&w, 3e-4)
}
fn to_move(s: &St) -> Move { Move { v: s.v.iter().map(|p| ptd(*p)).collect(), k: s.k, t: dec(s.t), x: ptd(s.x), pull: false } }
/// objective on a float scan: (score, phi at the reported s, s)
fn objective(s: &St, obj: &str, d: usize, grid: usize) -> Option<(f64, f64, Q)> {
    let mv = to_move(s);
    let mut best: Option<(f64, f64, Q)> = None;
    let mut phi0 = 0.0;
    // the grid points are evaluated in parallel (run 2: one thread per chain starved on a shared machine)
    let frows: Vec<Row> = parallel((0..=grid).collect::<Vec<usize>>(), grid + 1, |&i| feval(&fl(&mv.at(&Q::new((i as i64).into(), (grid as i64).into())))));
    for i in 0..=grid {
        let sq = Q::new((i as i64).into(), (grid as i64).into());
        let r = &frows[i];
        if !r.ok || r.sq.is_empty() { return None }
        let x = dir(&mv, &sq, &r, d);
        if i == 0 { phi0 = x.phi }
        let sc = match obj {
            "ratio" => x.phi / phi0,
            "pre" => { let off = r.sq.iter().filter(|q| q.large[d] >= 0 && !q.e.iter().any(|e| mv.moving(&sq, *e))).count(); if i == 0 { f64::INFINITY } else { x.phi + off as f64 } }
            _ => x.phi,
        };
        if best.as_ref().map_or(true, |b| sc < b.0) { best = Some((sc, x.phi, sq)) }
    }
    best
}
fn search(outdir: &str, secs: f64, threads: usize, obj: &str, d: usize, fixed: bool, seed: u64, files: &[String], inward: bool) {
    std::fs::create_dir_all(outdir).ok();
    let jobs: Vec<(String, Vec<Pt>, u64)> = files.iter().enumerate().flat_map(|(i, f)| {
        let name = std::path::Path::new(f).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let v = read_poly(f);
        let reps = (threads / files.len().max(1)).max(1);
        (0..reps).map(move |r| (format!("{name}_c{r}"), v.clone(), seed + 7919 * i as u64 + 104729 * r as u64)).collect::<Vec<_>>()
    }).collect();
    println!("FLOATING POINT search (proposal); objective {obj}, direction {}, polygon {}; every record is confirmed by an EXACT row at its s (and the move tested exactly). {} chains of {} s", ["f", "b"][d], if fixed { "fixed" } else { "perturbed too" }, jobs.len(), secs);
    let res = parallel(jobs, threads, |(name, v, sd)| {
        let mut rng = Rng::new(*sd);
        let vf = fl(v);
        let n0 = vf.len();
        let rho = inradius(&vf);
        let mut log = String::new();
        // inward search: the sides of the carrier and those at its threshold vertex are proposed more often
        let hot: Vec<usize> = if inward {
            let b = feval(&vf);
            let mut h = Vec::new();
            if let Some(i) = b.phi(d).1 { h.extend(b.sq[i].e); let w = b.sq[i].wv[d]; if w < n0 { h.push((w + n0 - 1) % n0); h.push(w) } }
            h
        } else { Vec::new() };
        let tri_in = |s: &St| { let n = s.v.len(); inside(&s.v, (s.v[s.k] + s.v[(s.k + 1) % n] + s.x) / 3.0) };
        let new_side = |rng: &mut Rng, vv: &[DVec2]| -> St {
            let n = vv.len();
            let k = if !hot.is_empty() && rng.f() < 0.7 { hot[rng.below(hot.len())] } else { rng.below(n) };
            let (a, b) = (vv[k], vv[(k + 1) % n]);
            let t = if inward { 0.03 + 0.94 * rng.f() } else { 0.2 + 0.6 * rng.f() };
            let tan = (b - a).normalize();
            let nor = DVec2::new(-tan.y, tan.x);
            let h = rho * 2.0 * (if inward { 0.001f64 } else { 0.02f64 }).powf(rng.f()) * if rng.f() < 0.5 { 1.0 } else { -1.0 };
            let side = rng.sym() * h.abs() * 0.5;
            let s = St { v: vv.to_vec(), k, t, x: a + (b - a) * t + nor * h + tan * side };
            if inward && !tri_in(&s) { return St { v: vv.to_vec(), k, t, x: a + (b - a) * t - nor * h + tan * side } }
            s
        };
        let t0 = Instant::now();
        let mut cur: Option<(St, f64)> = None;
        while cur.is_none() && t0.elapsed().as_secs_f64() < secs {
            let s = new_side(&mut rng, &vf);
            if fmove_ok(&s) && (!inward || tri_in(&s)) { if let Some(o) = objective(&s, obj, d, 10) { cur = Some((s, o.0)) } }
        }
        let Some((mut st, mut sc)) = cur else { return (name.clone(), f64::INFINITY, format!("[{name}] no start\n")) };
        let mut best = f64::INFINITY;
        let mut bestline = String::new();
        let (mut evals, mut conf, mut refused) = (0u64, 0u64, 0u64);
        while t0.elapsed().as_secs_f64() < secs {
            let mut c = st.clone();
            let u = rng.f();
            let scale = rho * 1.0 * (0.001f64).powf(rng.f());
            if u < 0.55 { c.x += DVec2::new(rng.sym(), rng.sym()) * scale }
            else if u < 0.65 { c.t = (c.t + rng.sym() * 0.2).clamp(0.02, 0.98) }
            else if u < 0.75 { c = new_side(&mut rng, &st.v) }
            else if !fixed { let i = rng.below(c.v.len()); c.v[i] += DVec2::new(rng.sym(), rng.sym()) * scale * 0.3 }
            else { c.x += DVec2::new(rng.sym(), rng.sym()) * scale * 0.1 }
            if !fmove_ok(&c) || (inward && !tri_in(&c)) { continue }
            if !well_simple(&c.v, 3e-4) { continue }
            evals += 1;
            let Some(o) = objective(&c, obj, d, 10) else { continue };
            if !(o.0 < sc || rng.f() < ((sc - o.0) / 0.002).exp()) { continue }
            if o.0 < best * 0.999 {
                // exact confirmation
                let mv = to_move(&c);
                let kind = move_kind(&mv.v, mv.k, &mv.x);
                if kind.is_none() || (inward && kind != Some(true)) { refused += 1; continue }
                let (r, line) = confirm(&mv, &o.2);
                let (r0, _) = if obj == "ratio" { confirm(&mv, &Q::zero()) } else { (Row::default(), String::new()) };
                if !r.ok || r.fam > 0 || r.sq.is_empty() { refused += 1; continue }
                let x = dir(&mv, &o.2, &r, d);
                let val = match obj {
                    "ratio" => { if !r0.ok || r0.fam > 0 { refused += 1; continue } x.phi / r0.phi(d).0 }
                    "pre" => { if !x.allon { refused += 1; continue } x.phi }
                    _ => x.phi,
                };
                if val < best * 0.9995 {
                    best = val; conf += 1;
                    bestline = format!("[{name}] RECORD {obj} {:.6} ({}) phi_{} {:.6} at s {} after {:.0} s | {} | EXACT {}\nPOLY {}\n", val, if kind == Some(true) { "IN" } else { "OUT" }, ["f", "b"][d], x.phi, qs(&o.2), t0.elapsed().as_secs_f64(), mv.text(), line, enc(&mv.v));
                    log += &bestline;
                    if x.nl == 0 && x.nu == 0 {
                        let other = dir(&mv, &o.2, &r, 1 - d);
                        log += &format!("[{name}] !!! NO RHO-LARGE CYCLIC SQUARE in direction {} at this s (other direction: {} large)\nNS {}\n", ["f", "b"][d], other.nl, enc(&mv.at(&o.2)));
                    }
                    st = c; sc = o.0;
                } else { refused += 1 }
                continue;
            }
            st = c; sc = o.0;
        }
        log += &format!("[{name}] END best {obj} {:.6}; {} vertices at start; float evaluations {} records {} refused {}\n", best, n0, evals, conf, refused);
        std::fs::write(format!("{outdir}/{obj}_{}_{}{}_{name}.txt", ["f", "b"][d], if fixed { "fix" } else { "pert" }, if inward { "_in" } else { "" }), &log).ok();
        (name.clone(), best, bestline)
    });
    for (name, best, line) in &res { println!("{name}: best {obj} {best:.6}\n{line}") }
}

// ------------------------------------------------------------------ lids (the reverse reading)
fn lids(outdir: &str, threads: usize, files: &[String]) {
    std::fs::create_dir_all(outdir).ok();
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    for file in files {
        let name = std::path::Path::new(file).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let v = read_poly(file);
        if v.is_empty() { println!("{name}: cannot read"); continue }
        let n = v.len();
        // EXACT list of lids: vertex pairs p, q, not neighbours, [p,q] meets P only in p, q, midpoint outside
        let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (i + 2..n).filter(move |&j| !(i == 0 && j == n - 1)).map(move |j| (i, j))).collect();
        let lidl: Vec<(usize, usize)> = parallel(pairs, threads, |&(i, j)| {
            let (p, q) = (&v[i], &v[j]);
            for e in 0..n {
                let (c, d) = (&v[e], &v[(e + 1) % n]);
                let touches_p = e == i || (e + 1) % n == i;
                let touches_q = e == j || (e + 1) % n == j;
                if touches_p || touches_q {
                    // the far end of the edge must not lie on [p, q]
                    let far = if e == i || e == j { d } else { c };
                    if on_seg(p, q, far) { return None }
                    continue;
                }
                if seg_meet(p, q, c, d) { return None }
            }
            let mid = ((&p.0 + &q.0) / qi(2), (&p.1 + &q.1) / qi(2));
            if exact::inside(&v, &mid) { None } else { Some((i, j)) }
        }).into_iter().flatten().collect();
        let base = feval(&fl(&v));
        let p0 = [base.phi(0).0, base.phi(1).0];
        // the fill: of the two closings the one of larger area
        let fills: Vec<(usize, usize, Vec<Pt>)> = lidl.iter().map(|&(i, j)| {
            let m1: Vec<Pt> = (0..n).filter(|&w| w <= i || w >= j).map(|w| v[w].clone()).collect();
            let m2: Vec<Pt> = (i..=j).map(|w| v[w].clone()).collect();
            let (a1, a2) = (exact::area2(&m1).abs(), exact::area2(&m2).abs());
            (i, j, if a1 > a2 { m1 } else { m2 })
        }).collect();
        let res = parallel(fills, threads, |(i, j, m)| {
            let r = feval(&fl(m));
            let on = |q: &SqRow, lid: usize| q.e.contains(&lid);
            // the lid is the edge of m joining the images of i and j
            let lid = (0..m.len()).find(|&e| (m[e] == v[*i] && m[(e + 1) % m.len()] == v[*j]) || (m[e] == v[*j] && m[(e + 1) % m.len()] == v[*i])).unwrap_or(usize::MAX);
            let mut d2 = [(0.0, 0usize, 0usize, 0usize); 2];
            for d in 0..2 {
                let nl = r.sq.iter().filter(|q| q.large[d] == 1).count();
                let off = r.sq.iter().filter(|q| q.large[d] == 1 && !on(q, lid)).count();
                let (phi, ci) = r.phi(d);
                d2[d] = (phi, nl, off, ci.map_or(0, |c| r.sq[c].e.iter().filter(|e| **e == lid).count()));
            }
            (*i, *j, m.len(), d2, lid)
        });
        let mut out = format!("# lids of {name} ({n} vertices): EXACT list of lids ({}), fills evaluated in FLOAT (proposal); phi(P) float f {:.6} b {:.6}\n# i j vertices-of-fill | per direction: phi(fill) ratio phi(fill)/phi(P) large large-without-corner-on-lid carrier-corners-on-lid\n", lidl.len(), p0[0], p0[1]);
        let mut lower: Vec<(f64, usize, usize, usize)> = Vec::new();
        let mut nolarge: Vec<(usize, usize, usize)> = Vec::new();
        let mut viol = 0;
        for (i, j, nm, d2, _) in &res {
            let _ = write!(out, "{i} {j} {nm}");
            for d in 0..2 {
                let (phi, nl, off, con) = d2[d];
                let _ = write!(out, " | {:.5} {:.4} {} {} {}", phi, phi / p0[d], nl, off, con);
                if phi < p0[d] * (1.0 - 1e-9) { lower.push((phi / p0[d], *i, *j, d)); }
                if nl == 0 { nolarge.push((*i, *j, d)) }
                // lossless step: a square of the fill with no corner on the lid is a square of P with mu no smaller: so if phi(fill) < phi(P)... no constraint; but
                // max over squares of the fill WITHOUT a corner on the lid of mu_M <= mu_P-max; checked as: nothing to violate here in float.
                let _ = off;
            }
            let _ = writeln!(out);
            let _ = viol;
        }
        viol += 0;
        lower.sort_by(|a, b| a.0.total_cmp(&b.0));
        let _ = writeln!(out, "SUMMARY {name}: lids {} (exact); lids with phi(fill) < phi(P) (float): f {} b {}; lowest ratio {}; fills with NO rho-large square (float): {}", lidl.len(),
            lower.iter().filter(|x| x.3 == 0).count(), lower.iter().filter(|x| x.3 == 1).count(), lower.first().map_or("none".to_string(), |x| format!("{:.5} (lid {} {}, direction {})", x.0, x.1, x.2, ["f", "b"][x.3])), nolarge.len());
        // exact confirmation: P itself, the three lowest ratios, and every fill with no large square
        let px = xeval(&v, &eps);
        let _ = writeln!(out, "EXACT P: phi_f {:.6} phi_b {:.6} squares {} cyclic {} families {}", px.phi(0).0, px.phi(1).0, px.nall, px.sq.len(), px.fam);
        let mut todo: Vec<(usize, usize, usize)> = lower.iter().take(3).map(|x| (x.1, x.2, x.3)).collect();
        todo.extend(nolarge.iter().cloned());
        todo.dedup();
        let conf = parallel(todo, threads, |&(i, j, d)| {
            let Some((_, _, _, _, lid)) = res.iter().find(|r| r.0 == i && r.1 == j) else { return String::new() };
            let m1: Vec<Pt> = (0..n).filter(|&w| w <= i || w >= j).map(|w| v[w].clone()).collect();
            let m2: Vec<Pt> = (i..=j).map(|w| v[w].clone()).collect();
            let m = if exact::area2(&m1).abs() > exact::area2(&m2).abs() { m1 } else { m2 };
            let r = xeval(&m, &eps);
            if !r.ok { return format!("EXACT fill {i} {j}: FAILED {}", r.why) }
            let nl = r.nlarge(d);
            let off = r.sq.iter().filter(|q| q.large[d] >= 0 && !q.e.contains(lid)).count();
            let flag = if nl.0 == 0 && nl.1 == 0 && r.fam == 0 { format!(" !!! NO RHO-LARGE SQUARE (direction {}) FILL {}", ["f", "b"][d], enc(&m)) } else { String::new() };
            format!("EXACT fill {i} {j} direction {}: phi {:.6} ratio to exact phi(P) {:.5}; squares {} cyclic {} families {}; large {} undecided {}; large or undecided without a corner on the lid {}{}{}", ["f", "b"][d], r.phi(d).0, r.phi(d).0 / px.phi(d).0, r.nall, r.sq.len(), r.fam, nl.0, nl.1, off,
                if off > 0 && r.phi(d).0 < px.phi(d).0 * 0.999999 { "" } else { "" }, flag)
        });
        for l in conf { let _ = writeln!(out, "{l}"); }
        std::fs::write(format!("{outdir}/lids_{name}.txt"), &out).ok();
        for l in out.lines().filter(|l| l.starts_with("SUMMARY") || l.starts_with("EXACT")) { println!("{l}") }
    }
}

// ------------------------------------------------------------------ run 2: parallel EXACT scan with an event table
/// exact carrier: the cyclic square of largest mu^2 (rational comparison) in direction d
fn carx(r: &Row, d: usize) -> Option<usize> {
    if !r.exact { return r.phi(d).1 }
    (0..r.sq.len()).max_by(|&a, &b| r.sq[a].m2[d].cmp(&r.sq[b].m2[d]))
}
type Sig = (Vec<[usize; 4]>, Vec<[usize; 4]>, [Option<[usize; 4]>; 2]);
fn sig(mv: &Move, s: &Q, r: &Row) -> Sig {
    let mut cyc: Vec<[usize; 4]> = r.sq.iter().map(|q| mv.nme(s, q.e)).collect();
    cyc.sort();
    (named(mv, s, r), cyc, [0, 1].map(|d| carx(r, d).map(|i| mv.nme(s, r.sq[i].e))))
}
fn lch(x: i32) -> &'static str { if x > 0 { "L" } else if x == 0 { "?" } else { "s" } }
fn onmov(mv: &Move, s: &Q, q: &SqRow) -> usize { q.e.iter().filter(|e| mv.moving(s, **e)).count() }
fn sqdesc(mv: &Move, s: &Q, r: &Row, q: &[usize; 4]) -> String {
    match r.sq.iter().find(|x| &mv.nme(s, x.e) == q) {
        Some(x) => format!("{:?} side {:.5} mu_f {:.6}{} mu_b {:.6}{} corners-on-moving {}", q, x.side / r.rho, x.m[0] / r.rho, lch(x.large[0]), x.m[1] / r.rho, lch(x.large[1]), onmov(mv, s, x)),
        None => format!("{q:?} (not cyclic)"),
    }
}
fn largeset(mv: &Move, s: &Q, r: &Row, d: usize) -> Vec<[usize; 4]> {
    let mut l: Vec<[usize; 4]> = r.sq.iter().filter(|q| q.large[d] == 1).map(|q| mv.nme(s, q.e)).collect();
    l.sort();
    l
}
fn xrow(mv: &Move, s: &Q, r: &Row) -> String {
    if !r.ok { return format!("{} | FAILED: {}", qs(s), r.why) }
    let mut o = format!("{:<14} | sq {:>2} cyc {:>2} | rho {:.6}", qs(s), r.nall, r.sq.len(), r.rho);
    for d in 0..2 {
        let (nl, nu) = r.nlarge(d);
        let lon = r.sq.iter().filter(|q| q.large[d] >= 0 && onmov(mv, s, q) > 0).count();
        match carx(r, d) {
            Some(i) => {
                let q = &r.sq[i];
                let thr = if q.wv[d] == usize::MAX { "side".to_string() } else { format!("v{}{}", q.wv[d], if mv.vx(s) == Some(q.wv[d]) { "*" } else { "" }) };
                let _ = write!(o, " | {} phi {:.7} car {:?} side {:.4} con {} thr {} large {}{} on-moving {}{}", ["f", "b"][d], q.m[d] / r.rho, mv.nme(s, q.e), q.side / r.rho, onmov(mv, s, q), thr, nl,
                    if nu > 0 { format!("(+{nu}?)") } else { String::new() }, lon, if nl + nu > 0 && lon == nl + nu { " ALL" } else { "" });
            }
            None => { let _ = write!(o, " | {} NO CYCLIC SQUARE", ["f", "b"][d]); }
        }
    }
    if r.fam > 0 { let _ = write!(o, " | {} SLIDING FAMILIES: UNDECIDED", r.fam); }
    o
}
/// The scan.  Every row is EXACT (squares, cyclic order, thresholds as rationals; rho a proved enclosure of relative width 1e-6).
/// Statements about intervals between rows are GRID statements.
fn xscan(mv: &Move, steps: usize, bis: usize, threads: usize, secs: f64, inward_move: bool, mono: bool) -> String {
    let t0 = Instant::now();
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    let r0 = xeval(&mv.at(&Q::zero()), &eps);
    let hint: Option<Q> = if mono && r0.ok { Some(r0.hi2q.clone()) } else { None };
    let skipped = std::sync::atomic::AtomicUsize::new(0);
    let ev = |ss: Vec<Q>| -> Vec<(Q, Row)> { parallel(ss, threads, |s| (s.clone(), if s.is_zero() { r0.clone() } else if t0.elapsed().as_secs_f64() > secs * 1.5 { skipped.fetch_add(1, std::sync::atomic::Ordering::Relaxed); Row { why: "SKIP".into(), ..Default::default() } } else { xeval_h(&mv.at(s), &eps, hint.as_ref()) })).into_iter().filter(|r| r.1.why != "SKIP").collect() };
    let mut rows = ev((0..=steps).map(|i| Q::new((i as i64).into(), (steps as i64).into())).collect());
    let mut out = String::new();
    let mut stopped = None;
    for round in 0..bis {
        if t0.elapsed().as_secs_f64() > secs { stopped = Some(round); break }
        let mut mids = Vec::new();
        for i in 0..rows.len() - 1 {
            if !rows[i].1.ok || !rows[i + 1].1.ok { continue }
            if sig(mv, &rows[i].0, &rows[i].1) != sig(mv, &rows[i + 1].0, &rows[i + 1].1) { mids.push((&rows[i].0 + &rows[i + 1].0) / qi(2)) }
        }
        if mids.is_empty() { break }
        rows.extend(ev(mids));
        rows.sort_by(|a, b| a.0.cmp(&b.0));
    }
    // refinement round the minimum of phi (three rounds forward, one backward), 7 points per neighbouring interval pair
    for (d, rounds) in [(0usize, 3usize), (1, 1)] {
        for _ in 0..rounds {
            if t0.elapsed().as_secs_f64() > secs * 1.15 { break }
            let Some(im) = (0..rows.len()).filter(|&i| rows[i].1.ok && !rows[i].1.sq.is_empty()).min_by(|&a, &b| rows[a].1.phi(d).0.total_cmp(&rows[b].1.phi(d).0)) else { break };
            let (lo, hi) = (rows[im.saturating_sub(1)].0.clone(), rows[(im + 1).min(rows.len() - 1)].0.clone());
            let ss: Vec<Q> = (1..8).map(|j| &lo + (&hi - &lo) * Q::new(j.into(), 8.into())).filter(|s| !rows.iter().any(|r| &r.0 == s)).collect();
            rows.extend(ev(ss));
            rows.sort_by(|a, b| a.0.cmp(&b.0));
        }
    }
    let _ = writeln!(out, "ROWS (all EXACT; {} rows; {} grid steps, bisection of every change of the square list, the cyclic list or a carrier, up to {} halvings{}; refinement round the minimum of phi). Edge names are those of N_s for s > 0. thr = vertex realising the carrier's threshold (* = the moving vertex); con = carrier corners on the moving sides; large = squares proved rho-large (?: undecided against the rho enclosure); on-moving = large or undecided squares with a corner on the moving sides; ALL = every one of them.",
        rows.len(), steps, bis, stopped.map_or(String::new(), |r| format!(", STOPPED after {r} halvings by the time budget")));
    for (s, r) in &rows { let _ = writeln!(out, "{}", xrow(mv, s, r)); }
    // events
    let _ = writeln!(out, "EVENT TABLE (between consecutive exact rows; an interval holds at least the changes listed, grid statement)");
    let (mut nev, mut nbp, mut ndp, mut ntr, mut nodd, mut ncar, mut nother) = (0, 0, 0, 0, 0, [0usize; 2], 0);
    for i in 0..rows.len() - 1 {
        let ((sa, ra), (sb, rb)) = (&rows[i], &rows[i + 1]);
        if !ra.ok || !rb.ok { continue }
        let (ga, gb) = (sig(mv, sa, ra), sig(mv, sb, rb));
        let (gone, born) = diff(&ga.0, &gb.0);
        let (cg, cb) = diff(&ga.1, &gb.1);
        let lset = [0, 1].map(|d| diff(&largeset(mv, sa, ra, d), &largeset(mv, sb, rb, d)));
        let larch = lset.iter().any(|(a, b)| a.iter().any(|q| !gone.contains(q)) || b.iter().any(|q| !born.contains(q)));
        let cych = cg.iter().any(|q| !gone.contains(q)) || cb.iter().any(|q| !born.contains(q));
        if gone.is_empty() && born.is_empty() && !cych && !larch && ga.2 == gb.2 { continue }
        nev += 1;
        let _ = writeln!(out, "EVENT {nev}: s in ({}, {}), width {:.3e}", qs(sa), qs(sb), exact::f(&(sb - sa)));
        if !gone.is_empty() || !born.is_empty() {
            let kind = if gone.len() == 1 && born.len() == 1 { ntr += 1; "TRANSIT (one square changes one side: a corner passes a vertex)" } else if gone.is_empty() && born.len() == 2 { nbp += 1; "BIRTH OF A PAIR" } else if born.is_empty() && gone.len() == 2 { ndp += 1; "DEATH OF A PAIR" } else if (gone.len() + born.len()) % 2 == 0 { nother += 1; "EVEN CHANGE (several events in one interval)" } else { nodd += 1; "ODD CHANGE (parity of the count changes: degenerate parameter inside, or a square through a corner of the curve)" };
            let _ = writeln!(out, "   {kind}");
            for q in &gone { let _ = writeln!(out, "   gone (as in the row before): {}", sqdesc(mv, sa, ra, q)); }
            for q in &born { let _ = writeln!(out, "   born (as in the row after):  {}", sqdesc(mv, sb, rb, q)); }
        }
        for q in cg.iter().filter(|q| !gone.contains(q)) { let _ = writeln!(out, "   ceased to be cyclic: {}", sqdesc(mv, sa, ra, q)); }
        for q in cb.iter().filter(|q| !born.contains(q)) { let _ = writeln!(out, "   became cyclic: {}", sqdesc(mv, sb, rb, q)); }
        for d in 0..2 {
            for q in lset[d].0.iter().filter(|q| !gone.contains(q)) { let _ = writeln!(out, "   ceased to be large_{}: before {} | after {}", ["f", "b"][d], sqdesc(mv, sa, ra, q), sqdesc(mv, sb, rb, q)); }
            for q in lset[d].1.iter().filter(|q| !born.contains(q)) { let _ = writeln!(out, "   became large_{}: before {} | after {}", ["f", "b"][d], sqdesc(mv, sa, ra, q), sqdesc(mv, sb, rb, q)); }
            if ga.2[d] != gb.2[d] {
                ncar[d] += 1;
                let _ = writeln!(out, "   CARRIER CHANGE {}: {:?} (phi {:.7}) -> {:?} (phi {:.7})", ["f", "b"][d], ga.2[d].unwrap_or([0; 4]), ra.phi(d).0, gb.2[d].unwrap_or([0; 4]), rb.phi(d).0);
            }
            let (la, lb) = (ra.nlarge(d), rb.nlarge(d));
            let on = |s: &Q, r: &Row| r.sq.iter().filter(|q| q.large[d] >= 0 && onmov(mv, s, q) > 0).count();
            let _ = writeln!(out, "   {}: phi {:.7} -> {:.7}; large {}(+{}?) -> {}(+{}?); large with a corner on the moving sides {} -> {}", ["f", "b"][d], ra.phi(d).0, rb.phi(d).0, la.0, la.1, lb.0, lb.1, on(sa, ra), on(sb, rb));
        }
    }
    let _ = writeln!(out, "EVENTS: {nev} intervals with a change; births of a pair {nbp}, deaths of a pair {ndp}, transits {ntr}, even changes {nother}, ODD changes {nodd}; carrier changes f {} b {}", ncar[0], ncar[1]);
    // summary
    let good: Vec<&(Q, Row)> = rows.iter().filter(|r| r.1.ok && r.1.fam == 0).collect();
    let und = rows.len() - good.len();
    let _ = writeln!(out, "UNDECIDED rows (not simple, rho not enclosed, or a sliding family): {und}");
    if good.is_empty() { return out }
    for d in 0..2 {
        if let Some((s, r)) = good.iter().map(|x| (&x.0, &x.1)).min_by(|a, b| a.1.phi(d).0.total_cmp(&b.1.phi(d).0)) {
            let _ = writeln!(out, "SUMMARY phi_{}: start {:.7}, end {:.7}, MIN over the {} exact rows {:.7} at s = {} (ratio to start {:.7}); at the minimum: {}", ["f", "b"][d], good[0].1.phi(d).0, good[good.len() - 1].1.phi(d).0, good.len(), r.phi(d).0, qs(s), r.phi(d).0 / good[0].1.phi(d).0, xrow(mv, s, r));
        }
        let pre: Vec<(&Q, f64)> = good.iter().filter(|x| { let (nl, nu) = x.1.nlarge(d); let lon = x.1.sq.iter().filter(|q| q.large[d] >= 0 && onmov(mv, &x.0, q) > 0).count(); nl + nu > 0 && lon == nl + nu }).map(|x| (&x.0, x.1.phi(d).0)).collect();
        match pre.iter().min_by(|a, b| a.1.total_cmp(&b.1)) {
            Some(m) => { let _ = writeln!(out, "PRECONDITION {} (every large or undecided square has a corner on the moving sides): holds at {} of {} rows, s from {} to {}; lowest phi there {:.7} at s = {}", ["f", "b"][d], pre.len(), good.len(), qs(pre[0].0), qs(pre[pre.len() - 1].0), m.1, qs(m.0)); }
            None => { let _ = writeln!(out, "PRECONDITION {}: at no row", ["f", "b"][d]); }
        }
        let none: Vec<&&(Q, Row)> = good.iter().filter(|x| x.1.nlarge(d) == (0, 0)).collect();
        if !none.is_empty() {
            let both = none.iter().filter(|x| x.1.nlarge(1 - d) == (0, 0)).count();
            let _ = writeln!(out, "!!! NO RHO-LARGE CYCLIC SQUARE in direction {} at {} rows ({} of them in BOTH directions), first s = {}\nNS {}", ["f", "b"][d], none.len(), both, qs(&none[0].0), enc(&mv.at(&none[0].0)));
        }
    }
    if inward_move {
        // Proposition 3 / Lemma 3 as a test of the program: the largest mu^2 over cyclic squares with no corner on the moving sides never falls (exact rationals)
        for d in 0..2 {
            let ms: Vec<Q> = good.iter().map(|x| x.1.sq.iter().filter(|q| onmov(mv, &x.0, q) == 0).map(|q| q.m2[d].clone()).max().unwrap_or_else(Q::zero)).collect();
            let bad = (1..ms.len()).filter(|&i| ms[i] < ms[i - 1]).count();
            let _ = writeln!(out, "CHECK Proposition 3 ({}): max mu^2 over cyclic squares with no corner on the moving sides is non-decreasing in s over the exact rows (rational comparison): {} violations of {} steps -> {}", ["f", "b"][d], bad, ms.len().saturating_sub(1), if bad == 0 { "PASS" } else { "FAIL" });
        }
        let badr = (1..good.len()).filter(|&i| good[i].1.rho > good[i - 1].1.rho_hi).count();
        let _ = writeln!(out, "CHECK Lemma 4(2): rho non-increasing (lower end of a later enclosure never above the upper end of an earlier one): {} violations -> {}", badr, if badr == 0 { "PASS" } else { "FAIL" });
    }
    let _ = writeln!(out, "rho: {} rows by the shortcut (PROVED: an exact witness point from below, the upper end of the enclosure of rho(N_0) from above, valid because the inside of N_s lies in the inside of N_0; relative width at most 2e-6), {} rows by the full enclosure (relative width 1e-6)", rows.iter().filter(|r| r.1.short).count(), rows.iter().filter(|r| !r.1.short).count());
    let _ = writeln!(out, "elapsed {:.0} s, {} exact rows; parameters NOT EVALUATED because the time budget ran out: {}", t0.elapsed().as_secs_f64(), rows.len(), skipped.load(std::sync::atomic::Ordering::Relaxed));
    out
}
/// threshold data of the carrier in direction d: (row, carrier index, threshold vertex, corner y the threshold is measured from)
fn thr_data(v: &[Pt], d: usize) -> Option<(Row, usize, usize, Pt)> {
    let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
    let r = xeval(v, &eps);
    if !r.ok || r.fam > 0 { return None }
    let i = carx(&r, d)?;
    let w = r.sq[i].wv[d];
    if w >= v.len() { return None }
    let y = r.sq[i].cy[d].clone();
    Some((r, i, w, y))
}
fn lerp(a: &Pt, b: &Pt, c: &Q) -> Pt { (&a.0 + c * (&b.0 - &a.0), &a.1 + c * (&b.1 - &a.1)) }
/// strictly inside the triangle (exact)
fn in_tri(a: &Pt, b: &Pt, c: &Pt, p: &Pt) -> bool {
    let (s1, s2, s3) = (sg(&qor(a, b, p)), sg(&qor(b, c, p)), sg(&qor(c, a, p)));
    s1 != 0 && s1 == s2 && s2 == s3
}
/// facts about moving vertex w to the point x (all exact)
fn pull_facts(v: &[Pt], w: usize, x: &Pt) -> String {
    let n = v.len();
    let (a, p, b) = (&v[(w + n - 1) % n], &v[w], &v[(w + 1) % n]);
    let convex = sg(&qor(a, p, b)) * sg(&exact::area2(v)) > 0;
    let nested_in = in_tri(a, p, b, x);
    let nested_out = in_tri(a, x, b, p);
    let base: Vec<Pt> = (0..n).filter(|&i| i != w).map(|i| v[i].clone()).collect();
    let kb = if w == 0 { n - 2 } else { w - 1 };
    let simple = exact::is_simple(&base);
    let kind0 = if simple { move_kind(&base, kb, p) } else { None };
    let kind1 = if simple { move_kind(&base, kb, x) } else { None };
    let k = |x: Option<bool>| match x { Some(true) => "an INWARD triangle-move apex", Some(false) => "an OUTWARD triangle-move apex", None => "not a triangle-move apex" };
    format!("vertex v{w} is a {} vertex of the polygon. End point in the open triangle (v-, v, v+): {nested_in}; start point in the open triangle (v-, end, v+): {nested_out}. Relative to the polygon B with v{w} deleted (side [v-, v+]; B simple: {simple}): the start position is {}, the end position is {}. Reading: {}",
        if convex { "CONVEX" } else { "REFLEX" }, k(kind0), k(kind1),
        if kind0 == Some(false) && kind1 == Some(false) && nested_in { "the pull runs an OUTWARD nested path of B BACKWARDS (the inside shrinks, the moving vertex is convex). It is NOT an inward triangle move of route1-second.md: Proposition 3 and Theorem 4 do not apply to it, and the height from a corner off the moving sides falls." }
        else if kind0 == Some(true) && kind1 == Some(true) && nested_out { "the pull is a nested INWARD path of B in the sense of Remark 2 of route1-second.md (the removed triangle grows)." }
        else { "neither a nested inward nor a reversed nested outward path; a one-vertex deformation only." })
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map(|s| s.as_str()).unwrap_or("");
    let full = mode == "validate";
    if !validate(full) { println!("VALIDATION FAILED: results below are not to be used"); }
    let us = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    match mode {
        "validate" => {}
        "scan" | "xcheck" => {
            let v = read_poly(&a[2]);
            let (Ok(t), Ok(x), Ok(y)) = (exact::parse_q(&a[4]), exact::parse_q(&a[5]), exact::parse_q(&a[6])) else { println!("bad numbers"); return };
            let mv = Move { v, k: us(3, 0), t, x: (x, y), pull: false };
            let kind = move_kind(&mv.v, mv.k, &mv.x);
            println!("move {}: {}", mv.text(), match kind { Some(true) => "valid INWARD triangle move (exact)", Some(false) => "valid OUTWARD triangle move (exact)", None => "NOT a triangle move (exact)" });
            if kind.is_none() { return }
            if mode == "xcheck" {
                let Ok(s) = exact::parse_q(&a[7]) else { return };
                let (r, line) = confirm(&mv, &s);
                println!("{line}");
                for q in &r.sq { println!("   cyclic square edges {:?} side/rho {:.5} mu_f/rho {:.6} ({}) mu_b/rho {:.6} ({}) corners on moving sides {}", q.e, q.side / r.rho, q.m[0] / r.rho, q.large[0], q.m[1] / r.rho, q.large[1], q.e.iter().filter(|e| mv.moving(&s, **e)).count()) }
                println!("NS {}", enc(&mv.at(&s)));
                return;
            }
            let exactmode = a.get(7).map_or(true, |s| s != "float");
            let eps = exact::parse_q("1/1000000").unwrap_or_else(|_| Q::one());
            let sc = scan(&mv, us(8, 100), 6, exactmode, &eps, true);
            print!("{}", sc.text);
            for d in 0..2 { println!("SUMMARY phi_{}: start {:.6} end {:.6} min {:.6} at s {} ({}); precondition (every large square on the moving sides): {}", ["f", "b"][d], sc.start[d], sc.end[d], sc.min[d].0, qs(&sc.min[d].1), if exactmode { "EXACT rows, grid statement" } else { "FLOAT, unconfirmed" }, sc.pre[d].as_ref().map_or("never on the grid".to_string(), |p| format!("lowest phi {:.6} at s {}", p.0, qs(&p.1)))) }
        }
        "xscan" => {
            // trimove xscan POLYFILE k t x y steps halvings threads secs
            let v = read_poly(&a[2]);
            let (Ok(t), Ok(x), Ok(y)) = (exact::parse_q(&a[4]), exact::parse_q(&a[5]), exact::parse_q(&a[6])) else { println!("bad numbers"); return };
            let mv = Move { v, k: us(3, 0), t, x: (x, y), pull: false };
            let kind = move_kind(&mv.v, mv.k, &mv.x);
            println!("XSCAN {} ({} vertices): move {}: {}", a[2], mv.v.len(), mv.text(), match kind { Some(true) => "valid INWARD triangle move (exact)", Some(false) => "valid OUTWARD triangle move (exact)", None => "NOT a triangle move (exact)" });
            if kind.is_none() { return }
            print!("{}", xscan(&mv, us(7, 100), us(8, 6), us(9, 8), a.get(10).and_then(|s| s.parse().ok()).unwrap_or(600.0), kind == Some(true), kind == Some(true)));
        }
        "pull" => {
            // trimove pull POLYFILE f|b tmax steps halvings threads secs : the threshold vertex of the carrier is moved towards the corner the threshold is measured from
            let v = read_poly(&a[2]);
            let d = if a[3] == "b" { 1 } else { 0 };
            let Ok(tmax) = exact::parse_q(&a[4]) else { println!("bad tmax"); return };
            let Some((r, i, w, y)) = thr_data(&v, d) else { println!("no carrier with a threshold vertex (or undecided)"); return };
            let x = lerp(&v[w], &y, &tmax);
            println!("PULL {} ({} vertices), direction {}: carrier {:?} side {:.5} rho, phi {:.7}; threshold vertex v{w}; corner y = ({:.6}, {:.6}); the vertex goes from v{w} to v{w} + {} (y - v{w}); the scan parameter s in [0, 1] is the fraction of that way, so the pull is t = {} s", a[2], v.len(), ["f", "b"][d], r.sq[i].e, r.sq[i].side / r.rho, r.sq[i].m[d] / r.rho, exact::f(&y.0), exact::f(&y.1), qs(&tmax), qs(&tmax));
            println!("FACTS (exact): {}", pull_facts(&v, w, &x));
            let mono = { let n = v.len(); let base: Vec<Pt> = (0..n).filter(|&i| i != w).map(|i| v[i].clone()).collect(); let kb = if w == 0 { n - 2 } else { w - 1 }; exact::is_simple(&base) && move_kind(&base, kb, &v[w]) == Some(false) && in_tri(&v[(w + n - 1) % n], &v[w], &v[(w + 1) % n], &x) };
            println!("the inside shrinks along the pull (exact test: v{w} is an ear tip and the end point lies in the open ear): {mono}");
            let mv = Move { v, k: w, t: Q::zero(), x, pull: true };
            print!("{}", xscan(&mv, us(5, 100), us(6, 6), us(7, 8), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(600.0), false, mono));
        }
        "targets" => {
            let v = read_poly(&a[2]);
            let n = v.len();
            let q = |s: &str| exact::parse_q(s).unwrap_or_else(|_| Q::one());
            let ks = |x: Option<bool>| match x { Some(true) => "INWARD", Some(false) => "OUTWARD", None => "not a move" };
            for d in 0..2 {
                let Some((r, i, w, y)) = thr_data(&v, d) else { println!("direction {}: no carrier with a threshold vertex", ["f", "b"][d]); continue };
                println!("TARGET {} direction {}: phi {:.7}, carrier {:?} side {:.5} rho, threshold vertex v{w}, measured from the corner y = ({:.6}, {:.6}); squares {} cyclic {}", a[2], ["f", "b"][d], r.sq[i].m[d] / r.rho, r.sq[i].e, r.sq[i].side / r.rho, exact::f(&y.0), exact::f(&y.1), r.nall, r.sq.len());
                println!("  PULL by 1/100: {}", pull_facts(&v, w, &lerp(&v[w], &y, &q("1/100"))));
                for k in [(w + n - 1) % n, w] { for c in ["1/1000", "1/200", "1/50", "1/10"] {
                    let m = lerp(&v[k], &v[(k + 1) % n], &q("1/2"));
                    let x = lerp(&m, &y, &q(c));
                    println!("  NEAR c {c}: {} : args {k} 1/2 {} {}", ks(move_kind(&v, k, &x)), qs(&x.0), qs(&x.1));
                } }
                if let Some(e) = (0..n).find(|&e| on_seg(&v[e], &v[(e + 1) % n], &y) && y != v[(e + 1) % n] && y != v[e]) {
                    let t = qpos(&v, &y, e).1;
                    for c in ["1/200", "1/50", "1/10", "1/3"] {
                        let x = lerp(&y, &v[w], &q(c));
                        println!("  CORNER c {c}: {} : args {e} {} {} {}", ks(move_kind(&v, e, &x)), qs(&t), qs(&x.0), qs(&x.1));
                    }
                } else { println!("  the corner y is at a vertex"); }
            }
        }
        "searchin" => search(&a[2], a[3].parse().unwrap_or(60.0), us(4, 8), &a[5], if a[6] == "b" { 1 } else { 0 }, a[7] == "1", us(8, 1) as u64, &a[9..], true),
        "natural" => natural(&a[2], us(3, 8), &a[4..]),
        "search" => search(&a[2], a[3].parse().unwrap_or(60.0), us(4, 8), &a[5], if a[6] == "b" { 1 } else { 0 }, a[7] == "1", us(8, 1) as u64, &a[9..], false),
        "lids" => lids(&a[2], us(3, 8), &a[4..]),
        _ => eprintln!("usage: see the head of trimove.rs"),
    }
}
