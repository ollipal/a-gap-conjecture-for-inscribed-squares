//! Handover between the hub square and a room square in dominant-room families.
//!
//! Families: P(m) (three rooms, 13-gon), H(m) (three rooms, 16-gon) of the counterexample paper,
//! and a model three-room hub (12-gon); one room is scaled by a rational factor k (its
//! m-coefficient is multiplied by k), the hub and the other rooms stay.
//!
//! For each polygon: inscribed squares EXACTLY (doorways::exact), thresholds
//!   theta_f(Q) = min_i max_{x in T_i} |x - y_i|,  theta_b(Q) = min_i max_{x in T_i} |x - y_{i+3}|
//! as exact rational squared distances (printed through f64), gap extents, and the class of the
//! square by the rooms of the sides its corners lie on.
//!
//! The inradius.  In the scans rho is ENCLOSED, rho_lo <= rho <= rho_hi, by `exact::enclose_rho`
//! (an exact witness point and an exact covering), and "rho-large" is decided by exact comparison
//! with three answers: large (theta >= rho_hi), not large (theta < rho_lo), UNDECIDED.  The
//! enclosure is refined while a threshold lies inside it.  Counts of rho-large squares are exact
//! and are printed as an interval a..b when squares stay undecided.  The floating-point inradius
//! (grid + pattern search) is used for display only, in `detail` and in the header lines of
//! `prove`; nothing is decided with it.  The proofs of `prove` use no inradius at all, only
//! rho^2 <= area / pi < 50 area / 157.
//!
//! Validation (printed): `prove` starts with the sign test on polynomials of known sign and two
//! negative controls that must end in GAP; `scan` starts with the enclosure on polygons of known
//! inradius and the counts at a polygon checked by `rlarge check`.  A failed validation stops the run.
//!
//! Modes
//!   handover scan FAM M BIG KLO KHI STEP [threads [EPS0]]   one row per k (FAM = P | H | M)
//!   handover detail FAM M BIG K                      every cyclic square of one polygon
//!   handover poly FAM M BIG K                        prints the polygon
//!   handover prove FAM M BIG KA KB|inf R|H|A [v]     EXACT proof that the best square of the class at KA
//!                                                    stays inscribed and rho-large for all k in [KA, KB]
//!   handover summary DIR events|phi                  tables from the scan files in DIR
//!   handover validate                                both validations
use doorways::exact::{self, Pt, Q};
use glam::DVec2;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn qi(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }

const HUB: u8 = 9;
/// rows (x, y, dx, dy, room)
fn data(fam: &str) -> Vec<[i64; 5]> {
    match fam {
        "P" => vec![[-8, 0, 0, 3, 2], [0, 0, -3, -3, 9], [-6, 0, 3, -1, 0], [-6, -6, -2, 1, 0], [0, -6, 4, -2, 0], [0, 0, 3, -16, 9],
            [0, -7, 7, -1, 1], [6, -8, 8, 2, 1], [6, 0, 5, 1, 1], [0, 0, 9, 0, 9], [0, 0, 0, 9, 9], [0, 6, 4, 1, 2], [-7, 6, -8, 1, 2]],
        "H" => vec![[-8, 0, -4, 15, 2], [0, 0, 15, 15, 9], [0, 0, -128, -21, 9], [-6, 0, 39, -2, 0], [-6, -6, 6, 16, 0], [0, -6, 39, 13, 0],
            [0, 0, 12, -95, 9], [0, 0, 41, -12, 9], [0, -7, 55, 4, 1], [6, -8, 49, -3, 1], [6, 0, 38, 14, 1], [0, 0, 71, 11, 9],
            [0, 0, -10, 101, 9], [0, 6, 25, 6, 2], [-7, 6, -3, -10, 2], [-8, 3, 5, -3, 2]],
        // model: hub triangle H0 = (0,8), H1 = (-7,-4), H2 = (7,-4); three irregular quadrilateral rooms
        "M" => vec![[0, 0, 0, 8, 9], [-4, 7, 1, 2, 0], [-9, 3, -2, 1, 0], [-6, -1, 3, -2, 0],
            [0, 0, -7, -4, 9], [-4, -5, 2, -1, 1], [1, -10, 1, 3, 1], [5, -6, -1, 2, 1],
            [0, 0, 7, -4, 9], [8, -1, 2, 1, 2], [10, 5, -1, -2, 2], [3, 8, 1, 1, 2]],
        _ => panic!("family P, H or M"),
    }
}
/// The polygon and, per side, the room of the side (HUB if both ends are hub vertices).
fn build(fam: &str, m: &Q, big: usize, k: &Q) -> (Vec<Pt>, Vec<u8>) {
    let d = data(fam);
    let n = d.len();
    let v: Vec<Pt> = d.iter().map(|r| {
        let s = if r[4] == 9 { Q::zero() } else if r[4] as usize == big { m * k } else { m.clone() };
        (&s * qi(r[0]) + qi(r[2]), &s * qi(r[1]) + qi(r[3]))
    }).collect();
    let room: Vec<u8> = (0..n).map(|i| { let (a, b) = (d[i][4] as u8, d[(i + 1) % n][4] as u8); if a != HUB { a } else { b } }).collect();
    (v, room)
}
fn enc(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

// ---------------------------------------------------------------- floating-point inradius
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
fn bdist(v: &[DVec2], p: DVec2) -> f64 { let n = v.len(); (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min) }
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 60;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(8) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-10 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best.0 { best = (d, p) }
    }
    best
}

// ---------------------------------------------------------------- exact thresholds
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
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
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b.
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) }
    }
    m
}
fn sq(x: &Q) -> f64 { exact::f(x).sqrt() }

struct Row {
    side: f64,
    tf: f64,       // theta_f
    tb: f64,       // theta_b
    ext: [f64; 4], // extent of gap j (from y_j to y_{j+1}) measured from y_j, including the end point
    sec: f64,      // second largest of ext
    rooms: [u8; 4],
    edges: [usize; 4],
    centre: DVec2,
    tf2: Q,
    tb2: Q,
    cor: [Pt; 4], // corners in boundary order
    cen2: f64, // second largest gap extent measured from the centre
}
impl Row {
    /// 'R' room square: at least three corners on sides of one room (the fourth may lie on the wall
    /// across the door); 'H' hub-spanning: corners on sides of >= 2 rooms, no room with three;
    /// 'D' sides of one room (fewer than three corners) and hub sides; 'O' hub sides only.
    fn class(&self) -> (char, u8) {
        let mut rs: Vec<u8> = self.rooms.iter().cloned().filter(|&r| r != HUB).collect();
        rs.sort();
        for &r in &rs { if rs.iter().filter(|&&x| x == r).count() >= 3 { return ('R', r) } }
        rs.dedup();
        match rs.len() { 0 => ('O', HUB), 1 => ('D', rs[0]), _ => ('H', HUB) }
    }
}
struct Ev { nsq: usize, fam: usize, rho: f64, c0: DVec2, area: Q, rows: Vec<Row>, enc: Option<Enc> }

// ---------------------------------------------------------------- proved inradius enclosure
/// PROVED bounds `lo2 <= rho^2 <= hi2`.  `eps`: the finest relative width that was run ("area" if
/// only the area bound is available).
struct Enc { lo2: Q, hi2: Q, eps: String }
impl Enc {
    /// Status of a squared threshold against rho: +1 PROVED theta >= rho (rho-large), -1 PROVED
    /// theta < rho (not rho-large), 0 UNDECIDED (theta inside the enclosure of rho).
    fn st(&self, t2: &Q) -> i32 { if t2 >= &self.hi2 { 1 } else if t2 < &self.lo2 { -1 } else { 0 } }
}
/// Steps of the refinement ladder (each divides eps by 20) and the cell budget of one covering.
const LADDER: usize = 4;
const MAX_CELLS: usize = 20_000_000;
/// Enclosure of the inradius by `exact::enclose_rho` (exact witness point and exact covering),
/// starting from the bounds 0 < rho^2 <= area / pi < 50 area / 157.  It starts at relative width
/// `eps0` and is refined (eps / 20, at most LADDER runs) as long as one of the squared thresholds
/// `thr` lies inside the enclosure, i.e. as long as some square is undecided.
fn enclose(v: &[Pt], area: &Q, thr: &[&Q], eps0: &Q) -> Enc {
    let (mut lo2, mut hi2) = (Q::zero(), area * qi(50) / qi(157));
    let (mut eps, mut used) = (eps0.clone(), String::from("area"));
    for _ in 0..LADDER {
        match exact::enclose_rho(v, &eps, MAX_CELLS) {
            Ok(l) => {
                let one = Q::one() + &eps;
                let h = &l * &one * &one;
                if l > lo2 { lo2 = l }
                if h < hi2 { hi2 = h }
                used = eps.to_string();
            }
            Err(_) => break,
        }
        if !thr.iter().any(|t| **t >= lo2 && **t < hi2) { break }
        eps = eps / qi(20);
    }
    Enc { lo2, hi2, eps: used }
}
/// Decimal string of x rounded DOWN (up = false) or UP (up = true) to `d` digits, exactly.
fn dec(x: &Q, d: usize, up: bool) -> String {
    let s = num_traits::pow(BigInt::from(10), d);
    let y = x * Q::from_integer(s.clone());
    let i = if up { y.ceil().to_integer() } else { y.floor().to_integer() };
    let neg = i < BigInt::zero();
    let a = if neg { -i } else { i };
    format!("{}{}.{:0>w$}", if neg { "-" } else { "" }, &a / &s, (&a % &s).to_string(), w = d)
}

/// `eps0 = Some(..)`: also the proved enclosure of the inradius (scans); `None`: only the
/// floating-point inradius (printing in `prove`, where no decision uses rho).
fn eval(v: &[Pt], room: &[u8], eps0: Option<&Q>) -> Option<Ev> {
    let n = v.len();
    if !exact::is_simple(v) { return None }
    let res = exact::inscribed_squares(v);
    let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(exact::f(&p.0), exact::f(&p.1))).collect();
    let (rho, c0) = inradius(&vf);
    let mut rows = Vec::new();
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let rf = qarc(v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone());
            let rb = qarc(v, &p[a], &p[b], &s.corners[b]).max(s.side2.clone());
            tf = Some(match tf { Some(x) => x.min(rf), None => rf });
            tb = Some(match tb { Some(x) => x.min(rb), None => rb });
        }
        let mut ext = [0.0; 4];
        for j in 0..4 {
            let (a, b) = (y[j], y[(j + 1) % 4]);
            ext[j] = sq(&qarc(v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone()));
        }
        let two = qi(2);
        let cq: Pt = ((&s.corners[0].0 + &s.corners[2].0) / &two, (&s.corners[0].1 + &s.corners[2].1) / &two);
        let mut ce = [0.0; 4];
        for j in 0..4 {
            let (a, b) = (y[j], y[(j + 1) % 4]);
            ce[j] = sq(&qarc(v, &p[a], &p[b], &cq).max(&s.side2 / &two));
        }
        ce.sort_by(|a, b| b.partial_cmp(a).unwrap());
        let mut e2 = ext;
        e2.sort_by(|a, b| b.partial_cmp(a).unwrap());
        let c: Vec<DVec2> = s.corners.iter().map(|q| DVec2::new(exact::f(&q.0), exact::f(&q.1))).collect();
        rows.push(Row { side: sq(&s.side2), tf: sq(tf.as_ref().unwrap()), tb: sq(tb.as_ref().unwrap()), ext, sec: e2[1], 
            rooms: [room[s.edges[y[0]]], room[s.edges[y[1]]], room[s.edges[y[2]]], room[s.edges[y[3]]]],
            edges: [s.edges[y[0]], s.edges[y[1]], s.edges[y[2]], s.edges[y[3]]], centre: (c[0] + c[1] + c[2] + c[3]) / 4.0,
            tf2: tf.unwrap(), tb2: tb.unwrap(), cen2: ce[1],
            cor: [s.corners[y[0]].clone(), s.corners[y[1]].clone(), s.corners[y[2]].clone(), s.corners[y[3]].clone()] });
    }
    let area = { let a2 = exact::area2(v); (if a2 < Q::zero() { -a2 } else { a2 }) / qi(2) };
    let enc = eps0.map(|e0| { let thr: Vec<&Q> = rows.iter().flat_map(|r| [&r.tf2, &r.tb2]).collect(); enclose(v, &area, &thr, e0) });
    Some(Ev { nsq: res.squares.len(), fam: res.families.len(), rho, c0, area, rows, enc })
}

// ---------------------------------------------------------------- polynomial certificates in k
type Po = Vec<Q>;
fn padd(a: &Po, b: &Po) -> Po { (0..a.len().max(b.len())).map(|i| a.get(i).cloned().unwrap_or_else(Q::zero) + b.get(i).cloned().unwrap_or_else(Q::zero)).collect() }
fn pscale(a: &Po, c: &Q) -> Po { a.iter().map(|x| x * c).collect() }
fn psub(a: &Po, b: &Po) -> Po { padd(a, &pscale(b, &qi(-1))) }
fn pmul(a: &Po, b: &Po) -> Po {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y } }
    r
}
fn pderiv(a: &Po) -> Po { a.iter().enumerate().skip(1).map(|(i, c)| c * qi(i as i64)).collect() }
fn peval(a: &Po, x: &Q) -> Q { a.iter().rev().fold(Q::zero(), |s, c| s * x + c) }
type PP = (Po, Po);
fn ppsub(a: &PP, b: &PP) -> PP { (psub(&a.0, &b.0), psub(&a.1, &b.1)) }
fn ppcross(a: &PP, b: &PP) -> Po { psub(&pmul(&a.0, &b.1), &pmul(&a.1, &b.0)) }
fn ppdot(a: &PP, b: &PP) -> Po { padd(&pmul(&a.0, &b.0), &pmul(&a.1, &b.1)) }
fn det3(m: &[[Po; 3]; 3]) -> Po {
    let mn = |a: &Po, b: &Po, c: &Po, d: &Po| psub(&pmul(a, d), &pmul(b, c));
    let t0 = pmul(&m[0][0], &mn(&m[1][1], &m[1][2], &m[2][1], &m[2][2]));
    let t1 = pmul(&m[0][1], &mn(&m[1][0], &m[1][2], &m[2][0], &m[2][2]));
    let t2 = pmul(&m[0][2], &mn(&m[1][0], &m[1][1], &m[2][0], &m[2][1]));
    padd(&psub(&t0, &t1), &t2)
}
/// Sign of p on the closed interval [a, b] (b = None: [a, infinity)) if the coefficient test
/// proves it: +1, -1, or 0 (not proved).  [a, inf): coefficients of p(a + x) all of one sign and
/// the constant term nonzero.  [a, b]: the same for (1 + t)^n p((a + b t) / (1 + t)), with a
/// nonzero leading coefficient as well (that is p(b)).
fn psign(p: &Po, a: &Q, b: Option<&Q>) -> i32 {
    let n = p.len();
    if n == 0 { return 0 }
    let mut q: Po = vec![];
    match b {
        None => { let lin = vec![a.clone(), Q::one()]; for c in p.iter().rev() { q = padd(&pmul(&q, &lin), &vec![c.clone()]); } }
        Some(b) => {
            let (num, den) = (vec![a.clone(), b.clone()], vec![Q::one(), Q::one()]);
            for (i, c) in p.iter().enumerate() {
                let mut t = vec![c.clone()];
                for _ in 0..i { t = pmul(&t, &num) }
                for _ in 0..(n - 1 - i) { t = pmul(&t, &den) }
                q = padd(&q, &t);
            }
        }
    }
    let (pos, neg) = (q.iter().all(|c| *c >= Q::zero()), q.iter().all(|c| *c <= Q::zero()));
    if q[0].is_zero() || (b.is_some() && q.len() == n && q[n - 1].is_zero()) { return 0 }
    if pos { 1 } else if neg { -1 } else { 0 }
}
/// Vertices as polynomials in k.
fn build_poly(fam: &str, m: &Q, big: usize) -> Vec<PP> {
    data(fam).iter().map(|r| {
        let c = |x: i64, dx: i64| -> Po { if r[4] == 9 { vec![qi(dx)] } else if r[4] as usize == big { vec![qi(dx), m * qi(x)] } else { vec![m * qi(x) + qi(dx)] } };
        (c(r[0], r[2]), c(r[1], r[3]))
    }).collect()
}
/// EXACT: the polygon is simple for every k in the interval (sufficient test): adjacent sides not
/// parallel, and for every other pair of sides one of them lies strictly on one side of the line
/// of the other, with signs constant on the interval.
fn simple_on(vp: &[PP], ka: &Q, kb: Option<&Q>) -> bool {
    let n = vp.len();
    let side = |i: usize, j: usize| -> bool { // side i strictly on one side of the line of side j
        let dj = ppsub(&vp[(j + 1) % n], &vp[j]);
        let s1 = psign(&ppcross(&dj, &ppsub(&vp[i], &vp[j])), ka, kb);
        s1 != 0 && s1 == psign(&ppcross(&dj, &ppsub(&vp[(i + 1) % n], &vp[j])), ka, kb)
    };
    for i in 0..n {
        let (d0, d1) = (ppsub(&vp[(i + 1) % n], &vp[i]), ppsub(&vp[(i + 2) % n], &vp[(i + 1) % n]));
        if psign(&ppcross(&d0, &d1), ka, kb) == 0 { return false }
        for j in (i + 2)..n { if (j + 1) % n == i { continue } if !side(i, j) && !side(j, i) { return false } }
    }
    true
}
/// Proves, for all k in [ka, kb] (or [ka, inf)), that the square found at k = ka of the given class
/// persists with its corners inside the same sides, and that its thresholds (both directions)
/// are at least sqrt(50 area / 157) > sqrt(area / pi) >= rho.  Returns a report.
fn prove(fam: &str, m: &Q, big: usize, ka: &Q, kb: Option<&Q>, cls: char) -> String {
    let (v, room) = build(fam, m, big, ka);
    let n = v.len();
    let e = match eval(&v, &room, None) { Some(e) => e, None => return "FAILED: not simple at ka".into() };
    let want = |r: &Row| match cls { 'R' => r.class() == ('R', big as u8), 'H' => r.class().0 != 'R', _ => true };
    let mut cand: Vec<&Row> = e.rows.iter().filter(|r| want(r)).collect();
    cand.sort_by(|a, b| (&b.tf2).min(&b.tb2).cmp((&a.tf2).min(&a.tb2)));
    if !simple_on(&build_poly(fam, m, big), ka, kb) { return "FAILED: simplicity on the interval not proved".into() }
    let mut last = String::from("FAILED: no square of that class at ka");
    for row in cand.into_iter().take(6) {
        last = prove_row(fam, m, big, ka, kb, ka, row, &v, e.rho, None).0;
        if last.ends_with("whole interval") { break }
    }
    if last.ends_with("whole interval") { return last }
    // a corner passing through a vertex inside the piece: square A (valid at ka) and square B (valid at
    // kb) on the same sides except one corner, on adjacent sides.  Proved: everything except "that
    // corner inside its side" for both on the whole piece, and the parameter of that corner strictly
    // monotone for both.  Then A is valid up to the unique k* where its corner reaches the vertex; at
    // k* it solves B's (nonsingular) system, so B's parameter vanishes there and B is valid after k*.
    // "A solves B's system" needs the SAME orientation sign sigma for A and B (the systems for
    // sigma = +1 and sigma = -1 are different systems): checked exactly below; a pair with different
    // signs proves nothing and is skipped, so the piece ends "not proved" unless another pair works.
    let mut sigma_refused = 0;
    if let Some(kb_) = kb {
        let (vb, roomb) = build(fam, m, big, kb_);
        if let Some(eb) = eval(&vb, &roomb, None) {
            for ra in e.rows.iter().filter(|r| want(r)) { for rb in eb.rows.iter() {
                let diff: Vec<usize> = (0..4).filter(|&j| ra.edges[j] != rb.edges[j]).collect();
                if diff.len() != 1 { continue }
                let j = diff[0];
                let a0 = if (rb.edges[j] + 1) % n == ra.edges[j] { true } else if (ra.edges[j] + 1) % n == rb.edges[j] { false } else { continue };
                let (pa, sa) = prove_row(fam, m, big, ka, kb, ka, ra, &v, e.rho, Some((j, a0)));
                if !pa.ends_with("whole interval") { continue }
                let (pb, sb) = prove_row(fam, m, big, ka, kb, kb_, rb, &vb, eb.rho, Some((j, !a0)));
                if !pb.ends_with("whole interval") { continue }
                if sa == 0 || sa != sb { sigma_refused += 1; continue }
                return format!("VERTEX CROSSING of corner {j} (orientation sigma = {sa:+} for both squares: checked): sides {:?} -> {:?}; {}", ra.edges, rb.edges, pa);
            } }
        }
    }
    if sigma_refused > 0 { last += &format!("\nFAILED: vertex crossing refused, the two squares have different orientation signs ({sigma_refused} pair(s))") }
    last
}
/// `relax = Some((j, zero))`: corner j may leave its side through the end t = 0 (zero) or t = 1; instead
/// of "inside" its parameter is proved strictly monotone on the piece.  `kref`: where `row` was found.
fn prove_row(fam: &str, m: &Q, big: usize, ka: &Q, kb: Option<&Q>, kref: &Q, row: &Row, v: &[Pt], rho: f64, relax: Option<(usize, bool)>) -> (String, i64) {
    let n = v.len();
    let ed = row.edges;
    // two corners on one side are allowed: the system is the same, and the corners cannot change
    // order along the side while the determinant is nonzero and the side of the square positive
    let vp = build_poly(fam, m, big);
    let a: Vec<PP> = ed.iter().map(|&j| vp[j].clone()).collect();
    let d: Vec<PP> = ed.iter().map(|&j| ppsub(&vp[(j + 1) % n], &vp[j])).collect();
    let neg = |p: &Po| pscale(p, &qi(-1));
    for sigma in [1i64, -1] {
        // unknowns (t0, vx, vy); corner j = y0 + w_j, w_1 = v, w_2 = v + Jv, w_3 = Jv, Jv = sigma (-vy, vx)
        let sg = qi(sigma);
        let cv = |j: usize| -> (Po, Po) { (d[j].1.clone(), neg(&d[j].0)) };                                   // cross(v, D_j)
        let cj = |j: usize| -> (Po, Po) { (pscale(&d[j].0, &-sg.clone()), pscale(&d[j].1, &-sg.clone())) }; // cross(Jv, D_j)
        let mut mat: [[Po; 3]; 3] = Default::default();
        let mut rhs: [Po; 3] = Default::default();
        for j in 1..4 {
            let (c1, c2) = match j { 1 => cv(1), 2 => { let (x, y) = (cv(2), cj(2)); (padd(&x.0, &y.0), padd(&x.1, &y.1)) } _ => cj(3) };
            mat[j - 1] = [ppcross(&d[0], &d[j]), c1, c2];
            rhs[j - 1] = ppcross(&ppsub(&a[j], &a[0]), &d[j]);
        }
        let det = det3(&mat);
        let col = |c: usize| { let mut m2 = mat.clone(); for r in 0..3 { m2[r][c] = rhs[r].clone() } det3(&m2) };
        let (n0, nx, ny) = (col(0), col(1), col(2));
        let d0 = peval(&det, kref);
        if d0.is_zero() { continue }
        // numerators of the corners over det
        let y0: PP = (padd(&pmul(&a[0].0, &det), &pmul(&n0, &d[0].0)), padd(&pmul(&a[0].1, &det), &pmul(&n0, &d[0].1)));
        let jv: PP = (pscale(&ny, &-sg.clone()), pscale(&nx, &sg));
        let ys: Vec<PP> = vec![y0.clone(), (padd(&y0.0, &nx), padd(&y0.1, &ny)),
            (padd(&padd(&y0.0, &nx), &jv.0), padd(&padd(&y0.1, &ny), &jv.1)), (padd(&y0.0, &jv.0), padd(&y0.1, &jv.1))];
        let at = |p: &PP| -> Pt { (peval(&p.0, kref) / &d0, peval(&p.1, kref) / &d0) };
        if (0..4).any(|j| at(&ys[j]) != row.cor[j]) { continue }
        let mut rep = format!("square on sides {:?} (rooms {:?}), class {}, at k_ref: side/rho {:.4} theta_f/rho {:.4} theta_b/rho {:.4} (rho FP)\n", ed, row.rooms, row.class().0, row.side / rho, row.tf / rho, row.tb / rho);
        let sd = psign(&det, ka, kb);
        if sd == 0 { return (rep + "FAILED: sign of the determinant not proved", 0) }
        // corners inside their sides: 0 < dot(y_j - A_j, D_j) / |D_j|^2 < 1
        for j in 0..4 {
            let num = ppdot(&(psub(&ys[j].0, &pmul(&a[j].0, &det)), psub(&ys[j].1, &pmul(&a[j].1, &det))), &d[j]);
            let len = pmul(&ppdot(&d[j], &d[j]), &det);
            let up = psub(&len, &num);
            match relax {
                Some((jr, zero)) if jr == j => {
                    let (g, other) = if zero { (&num, &up) } else { (&up, &num) };
                    let mono = psub(&pmul(&pderiv(g), &len), &pmul(g, &pderiv(&len)));
                    if psign(other, ka, kb) != sd || psign(&mono, ka, kb) == 0 || psign(&len, ka, kb) == 0 { return (rep + &format!("FAILED: relaxed corner {j}"), 0) }
                }
                _ => if psign(&num, ka, kb) != sd || psign(&up, ka, kb) != sd { return (rep + &format!("FAILED: corner {j} not proved inside side {}", ed[j]), 0) }
            }
        }
        rep += "  polygon simple on the whole interval: PROVED\n  corners stay strictly inside the same four sides: PROVED (coefficient test)\n";
        // area
        let mut a2: Po = vec![];
        for i in 0..n { a2 = padd(&a2, &ppcross(&vp[i], &vp[(i + 1) % n])); }
        let sa = psign(&a2, ka, kb);
        if sa == 0 { return (rep + "FAILED: sign of the area not proved", 0) }
        let bound = pmul(&pscale(&a2, &qi(25 * sa as i64)), &pmul(&det, &det)); // 50 * area * det^2
        // thresholds: for each i, forward from y_i and backward from y_{i+3}, a witness point of T_i
        let pos: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &row.cor[j], ed[j])).collect();
        for i in 0..4 {
            let (s0, s1) = (i, (i + 3) % 4);
            for (dir, from) in [("f", s0), ("b", s1)] {
                // candidates: the vertices strictly inside T_i, and the opposite corner (dir f) / y_i's neighbour pair
                let mut ok = None;
                let (ka_, kb_) = (qkey(&pos[s0], &pos[s0], n), qkey(&pos[s0], &pos[s1], n));
                let mut cands: Vec<(String, PP)> = Vec::new();
                for w in 0..n { let kw = qkey(&pos[s0], &(w, Q::zero()), n); if kw > ka_ && kw < kb_ { cands.push((format!("vertex {w}"), (pmul(&vp[w].0, &det), pmul(&vp[w].1, &det)))) } }
                let opp = if dir == "f" { (i + 2) % 4 } else { (i + 1) % 4 };
                cands.push((format!("corner {opp} (diagonal)"), ys[opp].clone()));
                cands.sort_by(|x, y| { let f = |c: &PP| { let p = at(c); qd2(&p, &row.cor[from]) }; f(&y.1).cmp(&f(&x.1)) });
                for (name, c) in &cands {
                    let df = ppsub(c, &ys[from]);
                    let ineq = psub(&pscale(&ppdot(&df, &df), &qi(157)), &bound);
                    if psign(&ineq, ka, kb) == 1 { ok = Some(name.clone()); break }
                }
                match ok { Some(nm) => rep += &format!("  T_{i} {dir}: |{nm} - y_{from}|^2 > 50 area / 157 > rho^2: PROVED\n"), None => return (rep + &format!("FAILED: threshold T_{i} direction {dir} not proved"), 0) }
            }
        }
        return (rep + "PROVED: the square is rho-large in both directions on the whole interval", sigma);
    }
    ("FAILED: could not match the square with the linear system".into(), 0)
}

fn parse_q(s: &str) -> Q { exact::parse_q(s).expect("rational") }

/// A count known exactly ("5") or only as an interval ("4..6": some squares undecided).
fn cnt(lo: usize, hi: usize) -> String { if lo == hi { lo.to_string() } else { format!("{lo}..{hi}") } }
fn cnt_parse(s: &str) -> (usize, usize) {
    match s.split_once("..") { Some((a, b)) => (a.parse().unwrap_or(0), b.parse().unwrap_or(usize::MAX)), None => { let x = s.parse().unwrap_or(0); (x, x) } }
}

const SCAN_COLS: &str = "k\tsquares\tcyclic\tfamilies\trho_lo\trho_hi\teps\tphi_f_lo\tphi_f_hi\tphi_b_lo\tphi_b_hi\tcarrier_f\tcarrier_b\tnLarge_f\tnLarge_b\thubL_f\thubL_b\tbigL_f\tbigL_b\thub_f\thub_b\tbigroom_f\tbigroom_b\totherroom_f\totherroom_b\tcert_f\tcert_b\tdev_a";

fn scan_line(k: &Q, e: &Ev, big: usize) -> String {
    let enc = e.enc.as_ref().expect("scan needs the enclosure of rho");
    let (rlo, rhi) = (exact::sqrt_down(&enc.lo2), exact::sqrt_up(&enc.hi2));
    let rho = exact::f(&rlo); // for the rounded display columns only
    let best = |f: &dyn Fn(&Row) -> bool, t: &dyn Fn(&Row) -> f64| e.rows.iter().filter(|r| f(r)).map(|r| t(r) / rho).fold(f64::NAN, |a, b| if a.is_nan() || b > a { b } else { a });
    let hub = |r: &Row| r.class().0 != 'R';
    let rb = |r: &Row| r.class() == ('R', big as u8);
    let ro = |r: &Row| r.class().0 == 'R' && r.class().1 != big as u8;
    let all = |_: &Row| true;
    // PROVED enclosure of phi = max theta / rho: [max theta / rho_hi, max theta / rho_lo], rounded outward
    let phi = |t: &dyn Fn(&Row) -> &Q| -> (String, String) {
        match e.rows.iter().map(|r| t(r)).max() {
            None => ("NaN".into(), "NaN".into()),
            Some(m) => (dec(&exact::sqrt_down(&(m / &enc.hi2)), 4, false), if enc.lo2.is_zero() { "inf".into() } else { dec(&exact::sqrt_up(&(m / &enc.lo2)), 4, true) }),
        }
    };
    let carrier = |t: &dyn Fn(&Row) -> &Q| e.rows.iter().max_by(|a, b| t(a).cmp(t(b))).map(|r| format!("{}{}:{:.3}", r.class().0, if r.class().0 != 'H' { r.class().1.to_string() } else { String::new() }, r.side / rho)).unwrap_or_default();
    // EXACT counts of rho-large squares: lower = proved large, upper = proved large or undecided
    let count = |f: &dyn Fn(&Row) -> bool, t: &dyn Fn(&Row) -> &Q| cnt(e.rows.iter().filter(|r| f(r) && enc.st(t(r)) == 1).count(), e.rows.iter().filter(|r| f(r) && enc.st(t(r)) >= 0).count());
    let (tf, tb): (&dyn Fn(&Row) -> &Q, &dyn Fn(&Row) -> &Q) = (&|r| &r.tf2, &|r| &r.tb2);
    // EXACT: rho^2 <= area / pi < area * 50 / 157, so theta^2 * 157 >= 50 * area proves theta >= rho
    let cert = |t: &dyn Fn(&Row) -> &Q| e.rows.iter().map(|r| t(r).clone()).max().map(|m| { let q = &m * qi(157) / (qi(50) * &e.area); format!("{}{}", if q >= Q::one() { "Y" } else { "N" }, dec(&exact::sqrt_down(&q), 4, false)) }).unwrap_or("N0".into());
    let dev = e.rows.iter().map(|r| ((r.tf - r.cen2).abs().max((r.tb - r.cen2).abs())) / (r.side / 2f64.sqrt())).fold(0.0, f64::max);
    let (pf, pb) = (phi(tf), phi(tb));
    format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.4}\t{:.4}\t{:.4}\t{:.4}\t{:.4}\t{:.4}\t{}\t{}\t{:.4}",
        dec(k, 4, false), e.nsq, e.rows.len(), e.fam, dec(&rlo, 4, false), dec(&rhi, 4, true), enc.eps, pf.0, pf.1, pb.0, pb.1, carrier(tf), carrier(tb),
        count(&all, tf), count(&all, tb), count(&hub, tf), count(&hub, tb), count(&rb, tf), count(&rb, tb),
        best(&hub, &|r| r.tf), best(&hub, &|r| r.tb), best(&rb, &|r| r.tf), best(&rb, &|r| r.tb), best(&ro, &|r| r.tf), best(&ro, &|r| r.tb), cert(tf), cert(tb), dev)
}

// ---------------------------------------------------------------- validation (printed by every run)
/// The coefficient sign test against polynomials whose sign on the interval is known.
fn validate_psign() -> (usize, usize, Vec<String>) {
    let q = |s: &str| parse_q(s);
    let lin: Po = vec![qi(-3), qi(1)];            // k - 3, root 3
    let par: Po = vec![qi(5), qi(0), qi(-1)];     // 5 - k^2, roots +-sqrt 5
    let two: Po = vec![qi(2), qi(-3), qi(1)];     // (k - 1)(k - 2)
    let cases: Vec<(&str, &Po, &str, Option<&str>, i32, &str)> = vec![
        ("k-3", &lin, "4", None, 1, "positive on [4, inf)"),
        ("k-3", &lin, "0", Some("2"), -1, "negative on [0, 2]"),
        ("k-3", &lin, "2", Some("4"), 0, "root inside"),
        ("k-3", &lin, "3", Some("5"), 0, "root at the left end"),
        ("k-3", &lin, "1", Some("3"), 0, "root at the right end"),
        ("k-3", &lin, "3", None, 0, "root at the end of [3, inf)"),
        ("k-3", &lin, "0", None, 0, "root inside [0, inf)"),
        ("5-k^2", &par, "0", Some("2"), 1, "positive on [0, 2]"),
        ("5-k^2", &par, "3", None, -1, "negative on [3, inf)"),
        ("5-k^2", &par, "2", Some("3"), 0, "root inside"),
        ("(k-1)(k-2)", &two, "3", None, 1, "positive on [3, inf)"),
        ("(k-1)(k-2)", &two, "5/4", Some("7/4"), -1, "negative between the roots"),
        ("(k-1)(k-2)", &two, "0", Some("3"), 0, "two roots inside, equal end signs"),
        ("(k-1)(k-2)", &two, "0", Some("1/2"), 1, "positive on [0, 1/2]"),
    ];
    let (mut ok, mut out) = (0, Vec::new());
    for (name, p, a, b, want, why) in &cases {
        let got = psign(p, &q(a), b.map(|s| q(s)).as_ref());
        if got == *want { ok += 1 }
        out.push(format!("VALIDATION psign  {name} on [{a}, {}: expected {want:+} ({why}), got {got:+}: {}", b.map(|s| format!("{s}]")).unwrap_or("inf)".into()), if got == *want { "ok" } else { "WRONG" }));
    }
    (ok, cases.len(), out)
}
/// Validation of the prove mode: the sign test on known cases, and two negative controls (ranges
/// of k past the simple range of P(40), where no proof exists) that must end in GAP.
fn validate_prove() -> bool {
    let (ok, n, lines) = validate_psign();
    for l in &lines { println!("{l}") }
    println!("VALIDATION psign  {ok} of {n} correct (0 = not proved is the expected answer whenever the interval contains a root)");
    let mut good = ok == n;
    for (room, ka, kb) in [(2usize, "11/5", "3"), (1usize, "13/4", "4")] {
        let (lines, done, failed) = prove_range("P", &qi(40), room, parse_q(ka), Some(parse_q(kb)), 'A', false);
        let gap = failed > 0;
        let why = lines.iter().find(|l| l.contains("NOT PROVED")).cloned().unwrap_or_default();
        println!("VALIDATION negative control  P(40) room {room} on [{ka}, {kb}] (the polygon stops being simple): pieces proved {done}, not proved {failed}: {}  (first: {})",
            if gap { "GAP, as it must: ok" } else { "PROVED: WRONG" }, why.trim());
        good &= gap;
    }
    println!("VALIDATION {}", if good { "passed" } else { "FAILED: nothing below is claimed" });
    good
}
/// Validation of the scans: the enclosure of the inradius on polygons with a known inradius, the
/// three-state decision, and the counts at a polygon checked independently by `rlarge check`.
fn validate_scan(eps0: &Q) -> (bool, Vec<String>) {
    let mut out = Vec::new();
    let mut good = true;
    let pt = |x: i64, y: i64| -> Pt { (qi(x), qi(y)) };
    for (name, v) in [("square of side 2", vec![pt(0, 0), pt(2, 0), pt(2, 2), pt(0, 2)]), ("rectangle 6 x 2", vec![pt(0, 0), pt(6, 0), pt(6, 2), pt(0, 2)]), ("triangle 3-4-5", vec![pt(0, 0), pt(4, 0), pt(0, 3)])] {
        let area = { let a2 = exact::area2(&v); (if a2 < Q::zero() { -a2 } else { a2 }) / qi(2) };
        let enc = enclose(&v, &area, &[], eps0);
        let one = Q::one();
        let (big, small, eq) = (enc.st(&qi(4)), enc.st(&parse_q("1/4")), enc.st(&one));
        let ok = enc.lo2 <= one && one <= enc.hi2 && enc.eps != "area" && big == 1 && small == -1 && eq >= 0;
        good &= ok;
        out.push(format!("VALIDATION rho  {name} (rho = 1 exactly): enclosure [{}, {}], eps {}; theta = 2: {big:+}, theta = 1/2: {small:+}, theta = 1: {eq:+} (never -1): {}",
            dec(&exact::sqrt_down(&enc.lo2), 6, false), dec(&exact::sqrt_up(&enc.hi2), 6, true), enc.eps, if ok { "ok" } else { "WRONG" }));
    }
    // H(135), room 0, k = 88/25: rlarge check (independent program) gives 13 cyclic squares, 8 rho-large
    // forward, 8 backward, rho in [1412.384593142, 1412.384734381] (results/handover/rlarge_check_minima.txt)
    let (v, room) = build("H", &qi(135), 0, &parse_q("88/25"));
    match eval(&v, &room, Some(eps0)) {
        Some(e) => {
            let enc = e.enc.as_ref().expect("enclosure");
            let nf = cnt(e.rows.iter().filter(|r| enc.st(&r.tf2) == 1).count(), e.rows.iter().filter(|r| enc.st(&r.tf2) >= 0).count());
            let nb = cnt(e.rows.iter().filter(|r| enc.st(&r.tb2) == 1).count(), e.rows.iter().filter(|r| enc.st(&r.tb2) >= 0).count());
            let (a, b) = (parse_q("1412384593142/1000000000"), parse_q("1412384734381/1000000000"));
            let meet = enc.lo2 <= &b * &b && enc.hi2 >= &a * &a;
            let ok = e.rows.len() == 13 && nf == "8" && nb == "8" && meet;
            good &= ok;
            out.push(format!("VALIDATION counts  H(135) room 0, k = 88/25: cyclic {} (rlarge check: 13), rho-large forward {nf} (8), backward {nb} (8), enclosure of rho meets that of rlarge check: {meet}: {}", e.rows.len(), if ok { "ok" } else { "WRONG" }));
        }
        None => { good = false; out.push("VALIDATION counts  H(135) room 0, k = 88/25: not simple: WRONG".into()) }
    }
    out.push(format!("VALIDATION {}", if good { "passed" } else { "FAILED: nothing below is claimed" }));
    (good, out)
}

/// Adaptive subdivision: a piece that is not proved is halved (the unbounded piece [a, inf) into
/// [a, 2a], [2a, inf)); after depth 14 it is reported NOT PROVED.  Returns (lines, proved, not proved).
fn prove_range(fam: &str, m: &Q, big: usize, ka: Q, kb: Option<Q>, cls: char, verbose: bool) -> (Vec<String>, usize, usize) {
    let mut todo: Vec<(Q, Option<Q>, u32)> = vec![(ka, kb, 0)];
    let (mut lines, mut done, mut failed) = (Vec::new(), 0, 0);
    while let Some((x, y, dep)) = todo.pop() {
        let r = prove(fam, m, big, &x, y.as_ref(), cls);
        let ys = y.as_ref().map(|q| format!("{:.6}", exact::f(q))).unwrap_or("inf".into());
        if r.ends_with("whole interval") { done += 1; lines.push(format!("[{:.6}, {}] PROVED  {}", exact::f(&x), ys, r.lines().next().unwrap_or(""))); if verbose { lines.push(r) } }
        else if dep >= 14 { failed += 1; lines.push(format!("[{:.6}, {}] NOT PROVED: {}", exact::f(&x), ys, r.lines().last().unwrap_or(""))) }
        else { let mid = match &y { Some(y) => (&x + y) / qi(2), None => &x * qi(2) }; todo.push((mid.clone(), y, dep + 1)); todo.push((x, Some(mid), dep + 1)); }
    }
    (lines, done, failed)
}

/// Tables from the scan files of a directory (`scan_<FAMILY>_room<R>.tsv`).
fn summary(dir: &str, what: &str) {
    let mut files: Vec<String> = std::fs::read_dir(dir).expect("directory").filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|f| f.starts_with("scan_") && f.ends_with(".tsv")).collect();
    files.sort();
    if what == "phi" {
        println!("# phi(k) per family. EXACT: squares, thresholds, counts. PROVED: rho in [rho_lo, rho_hi] (exact witness and covering), so phi in [phi_lo, phi_hi] and the counts of rho-large squares (\"a..b\" = undecided squares). cert_f = EXACT lower bound theta/sqrt(50 area/157)");
        println!("# family\troom\tk\trho_lo\trho_hi\tphi_f_lo\tphi_f_hi\tphi_b_lo\tphi_b_hi\tcarrier_f(class:side/rho_lo, rounded)\tnLarge_f\tnLarge_b\thubL_f\tbigL_f\tcert_f");
    } else {
        println!("# events on the grid k = 1, 1.01, ... EXACT: squares, thresholds, counts. \"rho-large\" is decided by exact comparison with a PROVED enclosure of rho; a value [a, b] means some square was undecided in between.");
        println!("# k_born: first grid k with a rho-large big-room square (>= 3 corners on its walls); k_die: last grid k with a rho-large non-room square; _f forward, _b backward. ratio = k_die_f / k_born_f, rounded to 2 decimals.");
        println!("# min phi: PROVED enclosure [min over the grid of phi_lo, min over the grid of phi_hi] of the smallest phi on the grid. dev = max |theta - e2(centre)| / (s/sqrt2), rounded (a quotient of square roots of exact rationals).");
        println!("family\troom\tgrid points\tundecided grid points\tkmax\tk_born_f\tk_born_b\tk_die_f\tk_die_b\tratio\tmin_phi_f\tat_k\tmin_phi_b\tat_k\tcarrier_f at min\tmin_exact_bound (N rows)\tsquare-count changes (odd)\tdev");
    }
    for file in &files {
        let (famname, roomname) = match file.trim_start_matches("scan_").trim_end_matches(".tsv").split_once("_room") { Some(x) => x, None => continue };
        let text = std::fs::read_to_string(format!("{dir}/{file}")).expect("scan file");
        let head: Vec<&str> = match text.lines().find(|l| l.starts_with("# k\t")) { Some(h) => h[2..].split('\t').collect(), None => { println!("{famname}\t{roomname}\tNO HEADER"); continue } };
        let col = |name: &str| head.iter().position(|h| *h == name).unwrap_or_else(|| panic!("column {name}"));
        let rows: Vec<Vec<&str>> = text.lines().filter(|l| !l.starts_with('#') && !l.contains("NOT SIMPLE")).map(|l| l.split('\t').collect()).collect();
        if rows.is_empty() { continue }
        if what == "phi" {
            for r in &rows {
                println!("{famname}\t{roomname}\t{}", ["k", "rho_lo", "rho_hi", "phi_f_lo", "phi_f_hi", "phi_b_lo", "phi_b_hi", "carrier_f", "nLarge_f", "nLarge_b", "hubL_f", "bigL_f", "cert_f"].iter().map(|c| r[col(c)]).collect::<Vec<_>>().join("\t"));
            }
            continue;
        }
        let kmax = rows[rows.len() - 1][0];
        let range = |lo: Option<&str>, hi: Option<&str>| -> String {
            let s = |x: Option<&str>| x.map(|k| if k == kmax { format!("{k} (end of range)") } else { k.to_string() }).unwrap_or("none".into());
            if lo == hi { s(lo) } else { format!("[{}, {}]", s(lo), s(hi)) }
        };
        // k_born: [first k where a large big-room square is possible, first k where one is proved]
        let born = |c: &str| -> (Option<&str>, Option<&str>) { let i = col(c);
            (rows.iter().find(|r| cnt_parse(r[i]).1 >= 1).map(|r| r[0]), rows.iter().find(|r| cnt_parse(r[i]).0 >= 1).map(|r| r[0])) };
        // k_die: [last k where a large non-room square is proved, last k where one is possible]
        let die = |c: &str| -> (Option<&str>, Option<&str>) { let i = col(c);
            (rows.iter().rev().find(|r| cnt_parse(r[i]).0 >= 1).map(|r| r[0]), rows.iter().rev().find(|r| cnt_parse(r[i]).1 >= 1).map(|r| r[0])) };
        let (bf, bb, df, db) = (born("bigL_f"), born("bigL_b"), die("hubL_f"), die("hubL_b"));
        let num = |x: Option<&str>| x.and_then(|s| s.parse::<f64>().ok());
        let ratio = match (num(bf.0), num(bf.1), num(df.0), num(df.1)) {
            (Some(b0), Some(b1), Some(d0), Some(d1)) => if b0 == b1 && d0 == d1 { format!("{:.2}", d0 / b0) } else { format!("[{:.2}, {:.2}]", d0 / b1, d1 / b0) },
            _ => "none".into(),
        };
        let minphi = |lo: &str, hi: &str| -> (String, String, usize) {
            let (il, ih) = (col(lo), col(hi));
            let key = |r: &Vec<&str>, i: usize| r[i].parse::<f64>().unwrap_or(f64::INFINITY);
            let a = (0..rows.len()).min_by(|&x, &y| key(&rows[x], il).partial_cmp(&key(&rows[y], il)).unwrap()).unwrap_or(0);
            let b = (0..rows.len()).min_by(|&x, &y| key(&rows[x], ih).partial_cmp(&key(&rows[y], ih)).unwrap()).unwrap_or(0);
            (format!("[{}, {}]", rows[a][il], rows[b][ih]), if a == b { rows[a][0].to_string() } else { format!("{} / {}", rows[a][0], rows[b][0]) }, a)
        };
        let (pf, pb) = (minphi("phi_f_lo", "phi_f_hi"), minphi("phi_b_lo", "phi_b_hi"));
        let und = rows.iter().filter(|r| ["nLarge_f", "nLarge_b"].iter().any(|c| r[col(c)].contains(".."))).count();
        let (ic, isq, idv) = (col("cert_f"), col("squares"), col("dev_a"));
        let certmin = rows.iter().flat_map(|r| [r[ic], r[col("cert_b")]]).map(|s| s[1..].to_string()).min_by(|a, b| a.parse::<f64>().unwrap_or(0.0).partial_cmp(&b.parse::<f64>().unwrap_or(0.0)).unwrap()).unwrap_or_default();
        let ncert = rows.iter().filter(|r| r[ic].starts_with('N') || r[col("cert_b")].starts_with('N')).count();
        let ch: Vec<i64> = rows.windows(2).map(|w| w[1][isq].parse::<i64>().unwrap_or(0) - w[0][isq].parse::<i64>().unwrap_or(0)).filter(|d| *d != 0).collect();
        let dev = rows.iter().map(|r| r[idv].parse::<f64>().unwrap_or(0.0)).fold(0.0, f64::max);
        println!("{famname}\t{roomname}\t{}\t{und}\t{kmax}\t{}\t{}\t{}\t{}\t{ratio}\t{}\t{}\t{}\t{}\t{}\t{certmin} ({ncert})\t{} ({})\t{dev:.4}",
            rows.len(), range(bf.0, bf.1), range(bb.0, bb.1), range(df.0, df.1), range(db.0, db.1), pf.0, pf.1, pb.0, pb.1, rows[pf.2][col("carrier_f")],
            ch.len(), ch.iter().filter(|d| *d % 2 != 0).count());
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let usage = "handover scan FAM M BIG KLO KHI STEP [threads [EPS0]] | detail FAM M BIG K | poly FAM M BIG K | prove FAM M BIG KA KB|inf R|H|A [v] | summary DIR events|phi | validate";
    if a.get(1).map(|s| s.as_str()) == Some("summary") && a.len() >= 4 { summary(&a[2], &a[3]); return }
    if a.get(1).map(|s| s.as_str()) == Some("validate") {
        let p = validate_prove();
        let (s, lines) = validate_scan(&parse_q("1/1000"));
        for l in lines { println!("{l}") }
        println!("{}", if p && s { "ALL VALIDATION PASSED" } else { "VALIDATION FAILED" });
        return;
    }
    if a.len() < 6 { eprintln!("{usage}"); return }
    let (fam, m, big) = (a[2].as_str(), parse_q(&a[3]), a[4].parse::<usize>().unwrap());
    match a[1].as_str() {
        "poly" => { let (v, _) = build(fam, &m, big, &parse_q(&a[5])); println!("{}", enc(&v)) }
        "detail" => {
            let k = parse_q(&a[5]);
            let (v, room) = build(fam, &m, big, &k);
            match eval(&v, &room, Some(&parse_q("1/1000"))) {
                None => println!("not simple"),
                Some(e) => {
                    let en = e.enc.as_ref().expect("enclosure");
                    println!("family {fam} m {} big room {big} k {}  vertices {}  squares {}  cyclic {}  sliding families {}  rho in [{}, {}] (PROVED), rho(FP) {:.6} at ({:.3}, {:.3})",
                        exact::f(&m), exact::f(&k), v.len(), e.nsq, e.rows.len(), e.fam, dec(&exact::sqrt_down(&en.lo2), 6, false), dec(&exact::sqrt_up(&en.hi2), 6, true), e.rho, e.c0.x, e.c0.y);
                    println!("  (ratios below: exact lengths divided by the floating-point rho and rounded; LARGE / small / UNDECIDED: exact comparison with the proved enclosure)");
                    let word = |s: i32| match s { 1 => "LARGE", -1 => "small", _ => "UNDECIDED" };
                    for r in &e.rows {
                        let (c, rm) = r.class();
                        println!("  {}{} side/rho {:.4}  theta_f/rho {:.4} ({})  theta_b/rho {:.4} ({})  gap extents/rho [{:.3} {:.3} {:.3} {:.3}]  second largest {:.4} (from centre {:.4})  sides {:?} rooms {:?}  |centre - c0|/rho {:.3}",
                            c, if c != 'H' { rm.to_string() } else { String::new() }, r.side / e.rho, r.tf / e.rho, word(en.st(&r.tf2)), r.tb / e.rho, word(en.st(&r.tb2)),
                            r.ext[0] / e.rho, r.ext[1] / e.rho, r.ext[2] / e.rho, r.ext[3] / e.rho, r.sec / e.rho, r.cen2 / e.rho, r.edges, r.rooms, (r.centre - e.c0).length() / e.rho);
                    }
                }
            }
        }
        "prove" => {
            let ka = parse_q(&a[5]);
            let kb = a.get(6).filter(|s| s.as_str() != "inf").map(|s| parse_q(s));
            let cls = a.get(7).map(|s| s.chars().next().unwrap()).unwrap_or('R');
            if !validate_prove() { println!("GAP (validation failed)"); return }
            println!("family {fam} m {} big room {big}, k in [{}, {}], class {cls}", exact::f(&m), a[5], a.get(6).map(|s| s.as_str()).unwrap_or("inf"));
            let (lines, done, failed) = prove_range(fam, &m, big, ka, kb, cls, a.get(8).is_some());
            for l in lines { println!("{l}") }
            println!("pieces proved {done}, not proved {failed}: {}", if failed == 0 { "PROVED on the whole range: a rho-large square (both directions) for every k" } else { "GAP" });
        }
        "scan" => {
            let (klo, khi, step) = (parse_q(&a[5]), parse_q(&a[6]), parse_q(&a[7]));
            let threads = a.get(8).and_then(|s| s.parse().ok()).unwrap_or(8usize);
            let eps0 = a.get(9).map(|s| parse_q(s)).unwrap_or_else(|| parse_q("1/1000"));
            let (good, vlines) = validate_scan(&eps0);
            for l in &vlines { println!("# {l}") }
            if !good { return }
            let mut ks = Vec::new();
            let mut k = klo.clone();
            while k <= khi { ks.push(k.clone()); k = &k + &step; }
            let out: Mutex<Vec<(usize, String)>> = Mutex::new(Vec::new());
            let next = AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= ks.len() { break }
                        let (v, room) = build(fam, &m, big, &ks[i]);
                        let line = match eval(&v, &room, Some(&eps0)) { Some(e) => scan_line(&ks[i], &e, big), None => format!("{}\tNOT SIMPLE", dec(&ks[i], 4, false)) };
                        out.lock().unwrap().push((i, line));
                    });
                }
            });
            let mut o = out.into_inner().unwrap();
            o.sort();
            println!("# family {fam} m {} big room {big}. EXACT: squares, thresholds, simplicity, counts. PROVED: rho_lo <= rho <= rho_hi (exact::enclose_rho: exact witness point and exact covering; relative width eps, first {eps0}, refined by 1/20 up to {} times while a threshold lies inside the enclosure).", exact::f(&m), LADDER - 1);
            println!("# rho-large is decided by exact comparison: theta^2 >= rho_hi^2 large, theta^2 < rho_lo^2 not large, otherwise UNDECIDED; counts nLarge (all cyclic squares), hubL (non-room squares), bigL (room squares of the grown room) are exact, written a..b when squares are undecided.");
            println!("# phi_lo, phi_hi: PROVED enclosure of max theta / rho, rounded outward. hub, bigroom, otherroom (largest theta / rho_lo in the class), carrier side/rho_lo and dev_a are exact quantities rounded for display; decide nothing from them.");
            println!("# {SCAN_COLS}");
            for (_, l) in o { println!("{l}") }
        }
        _ => eprintln!("{usage}"),
    }
}
