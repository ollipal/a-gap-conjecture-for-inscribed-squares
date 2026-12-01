//! areabal: the AREA BALANCE on the free-corner curve (drafts/area-balance.md), exact.
//!
//! IDENTITY.  lambda = (x dy - y dx)/2.  A square is X = (z, w), corners p_k = z + i^k w.  For every path of
//! squares  sum_k (-1)^k p_k^* lambda = 0  (and  sum_k (-1)^k p_k^*(y dx) = 2 d(w_x w_y), Tao's form).
//! A^(p) = integral of lambda along P (counter-clockwise) from vertex 0 to p, defined modulo Area(P).
//! For a square with all four corners on P and a marked corner y (corners y, y+, y*, y- counter-clockwise):
//!     T(Q, y) = A^(y) - A^(y+) + A^(y*) - A^(y-)   (mod Area).
//! LOBE IDENTITY: a three-wall path from (Q_a, y_a) to (Q_b, y_b), free corner trace gamma, closed by the arc of P
//! from y_b forward (counter-clockwise) to y_a: signed area L of that closed curve satisfies
//!     L = T(Q_a, y_a) - T(Q_b, y_b) + M Area,  M an integer.          (T = 0 at a vertex end)
//!
//! LEVELS.  Everything is rational arithmetic.  The path follower is copied from tracegap.rs (not edited there);
//! added: the direction (outward / inward), the lifts of the wall corners to the universal cover of P.
//! rho is a PROVED enclosure (exact::enclose_rho, eps 1e-3 or AREABAL_EPS).  Decimals are renderings of exact numbers.
//!
//!   areabal validate | run | poly POLY NAME
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

type X4 = [Q; 4];
fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn half() -> Q { Q::new(1.into(), 2.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
fn on_seg(p: &Pt, a: &Pt, b: &Pt) -> bool {
    let (d, w) = (sub(b, a), sub(p, a));
    if !cross(&d, &w).is_zero() { return false }
    let t = dot(&w, &d);
    !t.is_negative() && t <= dot(&d, &d)
}
fn corner(x: &X4, k: usize) -> Pt {
    let (zx, zy, wx, wy) = (&x[0], &x[1], &x[2], &x[3]);
    match k % 4 { 0 => (zx + wx, zy + wy), 1 => (zx - wy, zy + wx), 2 => (zx - wx, zy - wy), _ => (zx + wy, zy - wx) }
}
fn at(x0: &X4, k: &X4, u: &Q) -> X4 { [&x0[0] + u * &k[0], &x0[1] + u * &k[1], &x0[2] + u * &k[2], &x0[3] + u * &k[3]] }
fn side2(x: &X4) -> Q { qi(2) * (&x[2] * &x[2] + &x[3] * &x[3]) }
fn from_corners(c: &[Pt; 4], idx: usize, lab: usize) -> Option<X4> {
    let z = ((&c[0].0 + &c[2].0) / qi(2), (&c[0].1 + &c[2].1) / qi(2));
    let k0 = (idx + 4 - lab % 4) % 4;
    let w = sub(&c[k0], &z);
    let x = [z.0, z.1, w.0, w.1];
    if (0..4).all(|m| corner(&x, m) == c[(k0 + m) % 4]) { Some(x) } else { None }
}
fn det3(m: &[[Q; 3]; 3]) -> Q {
    &m[0][0] * (&m[1][1] * &m[2][2] - &m[1][2] * &m[2][1]) - &m[0][1] * (&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0]) + &m[0][2] * (&m[1][0] * &m[2][1] - &m[1][1] * &m[2][0])
}
fn kernel(v: &[Pt], edges: &[usize; 4], free: usize) -> Option<X4> {
    let n = v.len();
    let mut rows: Vec<[Q; 4]> = Vec::new();
    for k in 0..4 {
        if k == free { continue }
        let d = sub(&v[(edges[k] + 1) % n], &v[edges[k]]);
        let mut row = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        for m in 0..4 {
            let mut e = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
            e[m] = Q::one();
            row[m] = cross(&d, &corner(&e, k));
        }
        rows.push(row);
    }
    let mut ker = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
    for i in 0..4 {
        let cols: Vec<usize> = (0..4).filter(|&c| c != i).collect();
        let m = [0, 1, 2].map(|r| [rows[r][cols[0]].clone(), rows[r][cols[1]].clone(), rows[r][cols[2]].clone()]);
        let d = det3(&m);
        ker[i] = if i % 2 == 0 { d } else { -d };
    }
    if ker.iter().all(Zero::is_zero) { None } else { Some(ker) }
}
fn neg(k: &X4) -> X4 { [-&k[0], -&k[1], -&k[2], -&k[3]] }
fn param(v: &[Pt], c: &Pt, e: usize) -> Q {
    let d = sub(&v[(e + 1) % v.len()], &v[e]);
    dot(&sub(c, &v[e]), &d) / dot(&d, &d)
}
fn ray_hit(p: &Pt, d: &Pt, a: &Pt, b: &Pt) -> Option<Q> {
    if d.0.is_zero() && d.1.is_zero() { return None }
    let ed = sub(b, a);
    let den = cross(d, &ed);
    let ap = sub(a, p);
    if !den.is_zero() {
        let u = cross(&ap, &ed) / &den;
        let t = cross(&ap, d) / &den;
        if u.is_positive() && !t.is_negative() && t <= Q::one() { Some(u) } else { None }
    } else if cross(&ap, d).is_zero() {
        let dd = dot(d, d);
        let (ua, ub) = (dot(&ap, d) / &dd, dot(&sub(b, p), d) / &dd);
        let (lo, hi) = if ua <= ub { (ua, ub) } else { (ub, ua) };
        if lo.is_positive() { Some(lo) } else if hi.is_positive() { Some(Q::zero()) } else { None }
    } else { None }
}

#[derive(Clone, Debug, PartialEq)]
enum End { Return, ZeroSide, Loop, EndAtVertex, Degenerate, TwoVertex, DegenerateStart, Unbounded, Cap, Overlap }
impl End {
    fn name(&self) -> &'static str {
        match self { End::Return => "RETURN", End::ZeroSide => "ZERO-SIDE", End::Loop => "LOOP", End::EndAtVertex => "END-AT-VERTEX", End::Degenerate => "DEGENERATE",
            End::TwoVertex => "TWO-VERTEX", End::DegenerateStart => "DEGENERATE-START", End::Unbounded => "UNBOUNDED", End::Cap => "PIECE-CAP", End::Overlap => "TRACE-ALONG-WALL" }
    }
}
#[derive(Clone)]
struct Piece { edges: [usize; 4], x0: X4, k: X4, u_end: Q }
struct Path { free: usize, pieces: Vec<Piece>, end: End, note: String, trace: Vec<Pt>, ret_edge: Option<usize>, lift0: [i64; 4], lift: [i64; 4], smin2: Q, smax2: Q }
const CAP: usize = 5000;

/// tracegap's follower, with a direction (outward: the free corner leaves P; inward: it enters P) and the lifts.
fn follow(v: &[Pt], start: &X4, edges0: &[usize; 4], free: usize, outward: bool) -> Path {
    let n = v.len();
    let y = corner(start, free);
    let l0 = [edges0[0] as i64, edges0[1] as i64, edges0[2] as i64, edges0[3] as i64];
    let mut path = Path { free, pieces: vec![], end: End::Cap, note: String::new(), trace: vec![y.clone()], ret_edge: None, lift0: l0, lift: l0, smin2: side2(start), smax2: side2(start) };
    for k in 0..4 {
        let t = param(v, &corner(start, k), edges0[k]);
        if !on_seg(&corner(start, k), &v[edges0[k]], &v[(edges0[k] + 1) % n]) { path.end = End::DegenerateStart; path.note = format!("corner {k} is not on its edge"); return path }
        if t.is_zero() || t.is_one() { path.end = End::DegenerateStart; path.note = format!("corner {k} is at a vertex"); return path }
    }
    let Some(mut k) = kernel(v, edges0, free) else { path.end = End::Degenerate; path.note = "rank < 3 at the start".into(); return path };
    let ei = edges0[free];
    let de = sub(&v[(ei + 1) % n], &v[ei]);
    let nout = (de.1.clone(), -&de.0);
    let s = dot(&corner(&k, free), &nout);
    if s.is_zero() { path.end = End::DegenerateStart; path.note = "the free corner does not leave its side transversally".into(); return path }
    if s.is_negative() == outward { k = neg(&k) }
    advance(v, path, Some((start, edges0)), start.clone(), k, *edges0)
}
/// The loop of the follower from the square x0 in the direction k with the wall corners on `edges`.
fn advance(v: &[Pt], mut path: Path, origin: Option<(&X4, &[usize; 4])>, mut x0: X4, mut k: X4, mut edges: [usize; 4]) -> Path {
    let n = v.len();
    let free = path.free;
    loop {
        if path.pieces.len() >= CAP { path.end = End::Cap; return path }
        let first = path.pieces.is_empty();
        let mut best: Option<Q> = None;
        let upd = |u: &Q, best: &mut Option<Q>| { if best.as_ref().map_or(true, |b| u < b) { *best = Some(u.clone()) } };
        let mut vert: Vec<(usize, Q, bool)> = Vec::new();
        for j in 0..4 {
            if j == free { continue }
            let dd = sub(&v[(edges[j] + 1) % n], &v[edges[j]]);
            let l2 = dot(&dd, &dd);
            let t0 = dot(&sub(&corner(&x0, j), &v[edges[j]]), &dd) / &l2;
            let t1 = dot(&corner(&k, j), &dd) / &l2;
            if t1.is_positive() { let u = (Q::one() - &t0) / &t1; upd(&u, &mut best); vert.push((j, u, true)) }
            else if t1.is_negative() { let u = &t0 / (-&t1); upd(&u, &mut best); vert.push((j, u, false)) }
        }
        let (p, dv) = (corner(&x0, free), corner(&k, free));
        let mut hit: Option<(Q, usize)> = None;
        for e in 0..n {
            if let Some(u) = ray_hit(&p, &dv, &v[e], &v[(e + 1) % n]) {
                if u.is_zero() { path.end = End::Overlap; path.note = format!("the free corner runs along edge {e}"); return path }
                if hit.as_ref().map_or(true, |h| u < h.0) { hit = Some((u, e)) }
            }
        }
        if let Some((u, _)) = &hit { upd(u, &mut best) }
        let (w0, wk) = ((x0[2].clone(), x0[3].clone()), (k[2].clone(), k[3].clone()));
        let wkk = dot(&wk, &wk);
        let mut zero: Option<Q> = None;
        if !wkk.is_zero() && cross(&w0, &wk).is_zero() {
            let u = -dot(&w0, &wk) / &wkk;
            if u.is_positive() { upd(&u, &mut best); zero = Some(u) }
        }
        let mut lp: Option<Q> = None;
        if let (false, Some((start, edges0))) = (first, origin) { if edges == *edges0 {
            if let Some(m) = (0..4).find(|&m| !k[m].is_zero()) {
                let u = (&start[m] - &x0[m]) / &k[m];
                if u.is_positive() && at(&x0, &k, &u) == *start { upd(&u, &mut best); lp = Some(u) }
            }
        } }
        let Some(ue) = best else { path.end = End::Unbounded; path.note = "no event on this piece".into(); return path };
        let xe = at(&x0, &k, &ue);
        let um = if wkk.is_zero() { Q::zero() } else { let us = -dot(&w0, &wk) / &wkk; if us.is_negative() { Q::zero() } else if us > ue { ue.clone() } else { us } };
        let m2 = side2(&at(&x0, &k, &um));
        if m2 < path.smin2 { path.smin2 = m2 }
        let e2 = side2(&xe);
        if e2 > path.smax2 { path.smax2 = e2 }
        path.trace.push(corner(&xe, free));
        let hits: Vec<&(usize, Q, bool)> = vert.iter().filter(|h| h.1 == ue).collect();
        let piece = Piece { edges, x0: x0.clone(), k: k.clone(), u_end: ue.clone() };
        if zero.as_ref() == Some(&ue) { path.pieces.push(piece); path.end = End::ZeroSide; path.smin2 = Q::zero(); return path }
        if let Some((u, e)) = &hit { if *u == ue { path.pieces.push(piece); path.end = End::Return; path.ret_edge = Some(*e); return path } }
        if lp.as_ref() == Some(&ue) { path.pieces.push(piece); path.end = End::Loop; return path }
        if hits.len() >= 2 { path.pieces.push(piece); path.end = End::TwoVertex; return path }
        let (j, _, at_end) = hits[0].clone();
        let enew = if at_end { (edges[j] + 1) % n } else { (edges[j] + n - 1) % n };
        path.pieces.push(piece);
        edges[j] = enew;
        path.lift[j] += if at_end { 1 } else { -1 };
        let Some(kn) = kernel(v, &edges, free) else { path.end = End::Degenerate; path.note = format!("rank < 3 for edges {edges:?}"); return path };
        let dn = sub(&v[(enew + 1) % n], &v[enew]);
        let sp = dot(&corner(&kn, j), &dn);
        if sp.is_zero() { path.end = End::EndAtVertex; path.note = format!("corner {j} has speed 0 along the new side {enew}"); return path }
        k = if sp.is_positive() == at_end { kn } else { neg(&kn) };
        x0 = xe;
    }
}

/// Independent exact test: the polyline meets P only at its first and last point and runs strictly outside
/// (want_inside = false) or strictly inside (true).
fn trace_side(v: &[Pt], tr: &[Pt], want_inside: bool) -> bool {
    let n = v.len();
    let m = tr.len();
    for s in 0..m.saturating_sub(1) {
        let (a, b) = (&tr[s], &tr[s + 1]);
        if a == b { continue }
        let mid = ((&a.0 + &b.0) / qi(2), (&a.1 + &b.1) / qi(2));
        let good = |q: &Pt| !exact::bd2(v, q).is_zero() && exact::inside(v, q) == want_inside;
        if !good(&mid) { return false }
        let a_ok = s == 0;
        let b_ok = s + 2 == m;
        if !a_ok && !good(a) { return false }
        if !b_ok && !good(b) { return false }
        for e in 0..n {
            let (c, d) = (&v[e], &v[(e + 1) % n]);
            let ab = sub(b, a);
            let cd = sub(d, c);
            let den = cross(&ab, &cd);
            if den.is_zero() {
                if cross(&sub(c, a), &ab).is_zero() {
                    let l2 = dot(&ab, &ab);
                    let (tc, td) = (dot(&sub(c, a), &ab) / &l2, dot(&sub(d, a), &ab) / &l2);
                    let (lo, hi) = if tc <= td { (tc, td) } else { (td, tc) };
                    let (lo, hi) = (lo.max(Q::zero()), hi.min(Q::one()));
                    if lo < hi { return false }
                    if lo == hi && !((lo.is_zero() && a_ok) || (lo.is_one() && b_ok)) { return false }
                }
                continue;
            }
            let t = cross(&sub(c, a), &cd) / &den;
            let r = cross(&sub(c, a), &ab) / &den;
            if t.is_negative() || t > Q::one() || r.is_negative() || r > Q::one() { continue }
            if !((t.is_zero() && a_ok) || (t.is_one() && b_ok)) { return false }
        }
    }
    true
}

// ------------------------------------------------------------------ the potential
/// The polygon with its area and the prefix sums of lambda along its sides.
struct Pot { v: Vec<Pt>, area: Q, pre: Vec<Q> }
impl Pot {
    fn new(v: Vec<Pt>) -> Pot {
        let n = v.len();
        let mut pre = vec![Q::zero(); n + 1];
        for j in 0..n { pre[j + 1] = &pre[j] + half() * cross(&v[j], &v[(j + 1) % n]) }
        let area = pre[n].clone();
        Pot { v, area, pre }
    }
    /// A^ at the point p of edge e (base lift).
    fn a(&self, e: usize, p: &Pt) -> Q { &self.pre[e] + half() * cross(&self.v[e], p) }
    /// A^ at the point p of the lifted edge l.
    fn a_lift(&self, l: i64, p: &Pt) -> Q {
        let n = self.v.len() as i64;
        qi(l.div_euclid(n)) * &self.area + self.a(l.rem_euclid(n) as usize, p)
    }
    /// The edge e and parameter t in [0, 1) of a point of P (independent of any bookkeeping).
    fn locate(&self, p: &Pt) -> Option<(usize, Q)> {
        let n = self.v.len();
        (0..n).find_map(|e| { if !on_seg(p, &self.v[e], &self.v[(e + 1) % n]) { return None } let t = param(&self.v, p, e); if t.is_one() { None } else { Some((e, t)) } })
    }
    fn a_pt(&self, p: &Pt) -> Option<Q> { self.locate(p).map(|(e, _)| self.a(e, p)) }
    fn modarea(&self, x: &Q) -> Q { x - (x / &self.area).floor() * &self.area }
    /// T(Q, y) for the square X with marked corner label i, modulo Area, in [0, Area).
    fn t(&self, x: &X4, i: usize) -> Option<Q> {
        let mut s = Q::zero();
        for j in 0..4 { let a = self.a_pt(&corner(x, (i + j) % 4))?; if j % 2 == 0 { s += a } else { s -= a } }
        Some(self.modarea(&s))
    }
}
fn shoelace(p: &[Pt]) -> Q { half() * exact::area2(p) }
/// integral of lambda along the straight segment p -> q.
fn seg_lambda(p: &Pt, q: &Pt) -> Q { half() * cross(p, q) }
/// integral of y dx along the straight segment p -> q.
fn seg_ydx(p: &Pt, q: &Pt) -> Q { half() * (&p.1 + &q.1) * (&q.0 - &p.0) }
fn dec(x: &Q) -> String { format!("{:+.9}", exact::f(x)) }
fn pt(p: &Pt) -> String { format!("({:.6},{:.6})", exact::f(&p.0), exact::f(&p.1)) }
fn short(x: &Q) -> String { if x.numer().bits() + x.denom().bits() < 120 { x.to_string() } else { format!("{:.12}~", exact::f(x)) } }

struct Lobe { hold: bool, wall_ok: bool, piece_ok: bool, l_fwd: Q, m: Q, t0: Q, t1: Q, simple: bool, side_ok: bool, ell: Option<Q>, windings: [i64; 4], class: String, same_shift: Option<usize> }

/// The exact checks on one traced path that ends on P (RETURN or ZERO-SIDE).
fn lobe(pot: &Pot, sq: &exact::Squares, k: usize, p: &Path, start: &X4, outward: bool) -> Option<Lobe> {
    let v = &pot.v;
    let n = v.len();
    let i = p.free;
    if !(p.end == End::Return || p.end == End::ZeroSide) { return None }
    let last = p.pieces.last()?;
    let xe = at(&last.x0, &last.k, &last.u_end);
    // (1) corner integrals piece by piece, and the alternating sum on every piece
    let mut ints = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
    let mut piece_ok = true;
    for pc in &p.pieces {
        let x1 = at(&pc.x0, &pc.k, &pc.u_end);
        let mut alt = Q::zero();
        let mut alt_t = Q::zero();
        for j in 0..4 {
            let (a, b) = (corner(&pc.x0, j), corner(&x1, j));
            let s = seg_lambda(&a, &b);
            let ty = seg_ydx(&a, &b);
            if j % 2 == 0 { alt += &s; alt_t += ty } else { alt -= &s; alt_t -= ty }
            ints[j] += s;
        }
        // Tao's form: sum (-1)^k int y dx = 2 [w_x w_y]
        let tao = qi(2) * (&x1[2] * &x1[3] - &pc.x0[2] * &pc.x0[3]);
        piece_ok &= alt.is_zero() && alt_t == tao;
    }
    // (2) wall corners: integral = A^ difference on the lifts (checks the lifts)
    let mut wall_ok = true;
    let mut windings = [0i64; 4];
    for j in 0..4 {
        if j == i { continue }
        let d = pot.a_lift(p.lift[j], &corner(&xe, j)) - pot.a_lift(p.lift0[j], &corner(start, j));
        wall_ok &= d == ints[j];
        // net winding relative to the base lift of the located end point
        let base = pot.a_pt(&corner(&xe, j))? - pot.a_pt(&corner(start, j))?;
        let w = (&ints[j] - base) / &pot.area;
        if !w.is_integer() { wall_ok = false } else { windings[j] = exact::f(&w) as i64 }
    }
    // (3) the lobe: trace + forward arc of P from the end point g to y; shoelace of the closed polygon
    let y = corner(start, i);
    let g = corner(&xe, i);
    let (eg, tg) = pot.locate(&g)?;
    let (ey, ty) = pot.locate(&y)?;
    let mut poly: Vec<Pt> = Vec::new();
    for q in &p.trace { if poly.last() != Some(q) { poly.push(q.clone()) } }
    if !(eg == ey && tg <= ty) {
        let mut e = eg;
        loop { e = (e + 1) % n; if v[e] != g && v[e] != y { poly.push(v[e].clone()) } if e == ey { break } }
    }
    let l_fwd = shoelace(&poly);
    let simple = poly.len() >= 3 && exact::is_simple(&poly);
    // (4) T at both ends, from located points only
    let t0 = pot.t(start, i)?;
    let t1 = if p.end == End::ZeroSide { Q::zero() } else { pot.t(&xe, i)? };
    let m = (&l_fwd - &t0 + &t1) / &pot.area;
    let hold = m.is_integer();
    let side_ok = trace_side(v, &p.trace, !outward);
    // signed area of the region R1 between the trace and P (not containing P for an outside trace), in the trace direction
    let ell = if simple && side_ok {
        if outward { Some(if l_fwd.is_negative() { l_fwd.clone() } else { &l_fwd - &pot.area }) } else { Some(l_fwd.clone()) }
    } else { None };
    let mut class = if p.end == End::ZeroSide { format!("vertex end at {}", pt(&g)) } else { "NOT A LISTED SQUARE".to_string() };
    let mut same_shift = None;
    if p.end == End::Return {
        for (mm, q) in sq.squares.iter().enumerate() {
            for c in 0..4 { if (0..4).all(|a| corner(&xe, (i + a) % 4) == q.corners[(c + a) % 4]) {
                class = if mm == k { same_shift = Some((c + 4 - i) % 4); format!("Q relabelled, arrives at corner {c}") } else { format!("square #{mm} corner {c}") };
            } }
        }
    }
    Some(Lobe { hold, wall_ok, piece_ok, l_fwd, m, t0, t1, simple, side_ok, ell, windings, class, same_shift })
}

// ------------------------------------------------------------------ rho-large code (copied from tracegap / roombreak)
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(d2(&v[w], from)) }
    }
    m
}
/// Cyclic order of the corners along P: Some(true) counter-clockwise order, Some(false) reversed, None crossed.
fn cyc(v: &[Pt], s: &exact::Square) -> Option<bool> {
    let n = v.len();
    let p: Vec<(usize, Q)> = (0..4).map(|j| { let t = param(v, &s.corners[j], s.edges[j]); if t.is_one() { ((s.edges[j] + 1) % n, Q::zero()) } else { (s.edges[j], t) } }).collect();
    let mut order = vec![1usize, 2, 3];
    order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
    if order == [1, 2, 3] { Some(true) } else if order == [3, 2, 1] { Some(false) } else { None }
}
fn thetas(v: &[Pt], s: &exact::Square) -> Option<(Q, Q)> {
    let n = v.len();
    let p: Vec<(usize, Q)> = (0..4).map(|j| { let t = param(v, &s.corners[j], s.edges[j]); if t.is_one() { ((s.edges[j] + 1) % n, Q::zero()) } else { (s.edges[j], t) } }).collect();
    let y: [usize; 4] = match cyc(v, s)? { true => [0, 1, 2, 3], false => [0, 3, 2, 1] };
    let (mut f, mut b): (Option<Q>, Option<Q>) = (None, None);
    for i in 0..4 {
        let (a, bb) = (y[i], y[(i + 3) % 4]);
        let rf = qarc(v, &p[a], &p[bb], &s.corners[a]).max(s.side2.clone());
        let rb = qarc(v, &p[a], &p[bb], &s.corners[bb]).max(s.side2.clone());
        f = Some(match f { Some(x) => x.min(rf), None => rf });
        b = Some(match b { Some(x) => x.min(rb), None => rb });
    }
    Some((f?, b?))
}

fn crate_dir() -> String { concat!(env!("CARGO_MANIFEST_DIR"), "/..").to_string() }
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    Ok(ccw(exact::parse_poly(&text)?))
}
/// A polygon of results/action/polygons.txt by its name (read only).
fn named(name: &str) -> Result<Vec<Pt>, String> {
    let text = std::fs::read_to_string(format!("{}/results/action/polygons.txt", crate_dir())).map_err(|e| e.to_string())?;
    for l in text.lines() { if let Some((a, b)) = l.split_once('|') { if a == name { return Ok(ccw(exact::parse_poly(b)?)) } } }
    Err(format!("polygon {name} not found"))
}
const PENT2: &str = "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5";
const HEPT1: &str = "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1";

fn validate() -> Result<bool, String> {
    let mut ok = true;
    let q = |s: &str| exact::parse_q(s);
    // (V1) the two differential identities on arbitrary straight paths of squares (algebra check of seg_lambda, seg_ydx, corner)
    {
        let xs: [[&str; 4]; 4] = [["1/3", "-2", "5/7", "1/2"], ["4", "1/9", "-3/2", "2"], ["-7/5", "3", "1/4", "-6"], ["0", "0", "1", "0"]];
        let mut t = true;
        for a in 0..4 { for b in 0..4 { if a == b { continue }
            let xa: X4 = [q(xs[a][0])?, q(xs[a][1])?, q(xs[a][2])?, q(xs[a][3])?];
            let xb: X4 = [q(xs[b][0])?, q(xs[b][1])?, q(xs[b][2])?, q(xs[b][3])?];
            let (mut s1, mut s2) = (Q::zero(), Q::zero());
            for j in 0..4 { let (l, yd) = (seg_lambda(&corner(&xa, j), &corner(&xb, j)), seg_ydx(&corner(&xa, j), &corner(&xb, j))); if j % 2 == 0 { s1 += l; s2 += yd } else { s1 -= l; s2 -= yd } }
            t &= s1.is_zero() && s2 == qi(2) * (&xb[2] * &xb[3] - &xa[2] * &xa[3]);
        } }
        println!("VALIDATION (V1) (12 straight paths of squares between 4 rational squares: sum (-1)^k int lambda = 0 and sum (-1)^k int y dx = 2 [w_x w_y], exactly): {}", if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // (V2) closed form: triangle (0,0),(6,0),(2,3), Area 9, square of side 2 on the base, free corner (10/3,2), outward.
    // Piece 0 is the homothety from (0,0): every corner moves on a ray through the origin, so all four integrals of lambda are 0.
    // Piece 1: square of side 3-3s, corners (2+4s,0), (5+s,0), (5+s,3-3s) free, (2+4s,3-3s), s in [0,1]:
    //   integrals of lambda: 0, 0, -9, -9.  Trace (10/3,2) -> (5,3) -> (6,0); lobe = that triangle, clockwise: L = -3.
    // Caps of the square (4/3,0),(10/3,0),(10/3,2),(4/3,2): 0, 8/3, 1, 4/3; T(Q, (10/3,2)) = -(0 + 1) - 2 = -3 = 6 (mod 9).
    // Identity: L = T(start) - T(end) + M Area = 6 - 0 - 9, M = -1.
    {
        let pot = Pot::new(ccw(exact::parse_poly("0,0;6,0;2,3")?));
        let sq = exact::inscribed_squares(&pot.v);
        let k = sq.squares.iter().position(|s| s.side2 == qi(4)).ok_or("triangle: no square of side 2")?;
        let s = &sq.squares[k];
        let y = (Q::new(10.into(), 3.into()), qi(2));
        let i = (0..4).find(|&j| s.corners[j] == y).ok_or("triangle: no corner (10/3,2)")?;
        let x = from_corners(&s.corners, i, i).ok_or("labelling")?;
        let p = follow(&pot.v, &x, &s.edges, i, true);
        let lb = lobe(&pot, &sq, k, &p, &x, true).ok_or("triangle: no lobe")?;
        let mut ints: Vec<Vec<Q>> = Vec::new();
        for pc in &p.pieces { let x1 = at(&pc.x0, &pc.k, &pc.u_end); ints.push((0..4).map(|j| seg_lambda(&corner(&pc.x0, (i + j) % 4), &corner(&x1, (i + j) % 4))).collect()) }
        // order: free, next, opposite, previous (counter-clockwise from the free corner): next = (4/3,2)-corner on the wall, i.e. -9 on piece 1
        let t = pot.area == qi(9) && p.pieces.len() == 2 && p.end == End::ZeroSide && p.trace == vec![y.clone(), (qi(5), qi(3)), (qi(6), qi(0))]
            && ints[0].iter().all(Zero::is_zero) && ints[1] == vec![qi(-9), qi(-9), qi(0), qi(0)]
            && lb.l_fwd == qi(-3) && lb.t0 == qi(6) && lb.t1.is_zero() && lb.m == qi(-1) && lb.hold && lb.wall_ok && lb.piece_ok && lb.simple && lb.side_ok && lb.ell == Some(qi(-3));
        println!("VALIDATION (V2) (triangle (0,0),(6,0),(2,3), homothety family in closed form: Area 9; piece 0 integrals 0,0,0,0; piece 1 integrals -9,-9,0,0 (free, next, opposite, previous); trace (10/3,2)->(5,3)->(6,0); L = -3; T(start) = 6 = -3 mod 9; T(end) = 0; M = -1): got Area {}, pieces {}, piece integrals {:?} / {:?}, L {}, T0 {}, T1 {}, M {} -> {}",
            pot.area, p.pieces.len(), ints.first().map(|a| a.iter().map(|x| x.to_string()).collect::<Vec<_>>()), ints.get(1).map(|a| a.iter().map(|x| x.to_string()).collect::<Vec<_>>()), lb.l_fwd, lb.t0, lb.t1, lb.m, if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // (V3) the tracer reproduces tracegap's table on pent2: 1 square, the four outward paths have 6, 6, 7, 7 pieces, all RETURN to Q relabelled, outside.
    {
        let pot = Pot::new(ccw(exact::parse_poly(PENT2)?));
        let sq = exact::inscribed_squares(&pot.v);
        let mut t = sq.squares.len() == 1 && sq.families.is_empty();
        let mut got = Vec::new();
        if t { for i in 0..4 {
            let s = &sq.squares[0];
            let x = from_corners(&s.corners, i, i).ok_or("labelling")?;
            let p = follow(&pot.v, &x, &s.edges, i, true);
            let lb = lobe(&pot, &sq, 0, &p, &x, true);
            got.push(p.pieces.len());
            t &= p.end == End::Return && lb.as_ref().map_or(false, |l| l.side_ok && l.same_shift.is_some());
        } }
        t &= got == vec![6, 6, 7, 7];
        println!("VALIDATION (V3) (pent2 as in results/tracegap/run.txt: 1 square; outward paths of 6, 6, 7, 7 pieces, RETURN to Q relabelled, trace outside): got pieces {got:?} -> {}", if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // (V4) ends of the curve of triples (route3-freecorner.md 1.2 with the referee's count): per vertex and per quarter turn J,
    // 2 ends for 45 < beta < 90, 6 for beta < 45, none for beta > 90.  C_{-J} is C_J with y1, y3 exchanged, so as sets of squares
    // with a marked free corner the two quarter turns give the same ends: 2, 6, 0 per vertex.
    // Triangle (0,0),(6,0),(2,3): beta = 56.3, 36.9, 86.8 degrees: 2, 6, 2.
    {
        let v = ccw(exact::parse_poly("0,0;6,0;2,3")?);
        let c: Vec<usize> = (0..3).map(|a| vertex_ends(&v, a).len()).collect();
        let t = c == vec![2, 6, 2];
        println!("VALIDATION (V4) (vertex ends of the curve of triples at the triangle (0,0),(6,0),(2,3), angles 56.3, 36.9, 86.8 degrees: expected 2, 6, 2 squares-with-a-free-corner rays): got {c:?} -> {}", if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

#[derive(Default)]
struct Tally { paths: usize, ended: usize, hold: usize, fail: usize, undecided: usize, out_ret: usize, out_ret_outside: usize }

fn run_poly(name: &str, v: Vec<Pt>, tally: &mut Tally, et: &mut EndTally) -> Result<(), String> {
    if !exact::is_simple(&v) { return Err(format!("{name}: not simple")) }
    let pot = Pot::new(v);
    let v = &pot.v;
    let n = v.len();
    let sq = exact::inscribed_squares(v);
    let eps = exact::parse_q(&std::env::var("AREABAL_EPS").unwrap_or_else(|_| "1/1000".into()))?;
    let lo2 = exact::enclose_rho(v, &eps, 40_000_000)?;
    let oe = Q::one() + &eps;
    let hi2 = &lo2 * &oe * &oe;
    let st = |x2: &Q| if x2 >= &hi2 { "yes" } else if x2 < &lo2 { "no" } else { "undecided" };
    println!("POLYGON {name}: {n} vertices, Area = {} = {:.6}, {} inscribed squares, {} sliding families{}, rho in [{:.6}, {:.6}] (PROVED enclosure), Area/rho^2 = {:.4}",
        short(&pot.area), exact::f(&pot.area), sq.squares.len(), sq.families.len(), if sq.families.is_empty() { "" } else { " (LIST OF SQUARES NOT PROVED COMPLETE)" }, exact::f(&lo2).sqrt(), exact::f(&hi2).sqrt(), exact::f(&pot.area) / exact::f(&lo2));
    // ---- the table of T
    println!(" TAU\tpolygon\tsquare\tside/rho\torder\ttheta_f>=rho\ttheta_b>=rho\tside>=rho/sqrt2\tT(Q,corner 0)/Area\tdist(T, Area Z)/Area\tdist(2T, Area Z)/Area\tcaps S01,S12,S23,S30 / Area (cyclic only)\tT exact");
    for (k, s) in sq.squares.iter().enumerate() {
        let Some(x) = from_corners(&s.corners, 0, 0) else { println!(" TAU\t{name}\t{k}\tERROR labelling"); continue };
        let Some(t) = pot.t(&x, 0) else { println!(" TAU\t{name}\t{k}\tundecided (corner not located)"); continue };
        let u = &t / &pot.area;
        let dist = |u: &Q| { let fr = u - u.floor(); let o = Q::one() - &fr; if fr < o { fr } else { o } };
        let c = cyc(v, s);
        let th = thetas(v, s);
        let (tf, tb) = match &th { Some((f, b)) => (st(f), st(b)), None => ("-", "-") };
        // caps for a cyclic square: arc from corner j to the next corner along P (forward if order is ccw, else the arcs between consecutive corners in reverse)
        let caps = if let Some(fwd) = c {
            let mut out = Vec::new();
            for j in 0..4 {
                let (a, b) = if fwd { (&s.corners[j], &s.corners[(j + 1) % 4]) } else { (&s.corners[(j + 1) % 4], &s.corners[j]) };
                let (aa, ab) = (pot.a_pt(a), pot.a_pt(b));
                if let (Some(aa), Some(ab)) = (aa, ab) { let cap = pot.modarea(&(ab - aa - half() * cross(a, b))); out.push(format!("{:.6}", exact::f(&(&cap / &pot.area)))) }
            }
            out.join(",")
        } else { "-".into() };
        println!(" TAU\t{name}\t{k}\t{:.6}\t{}\t{tf}\t{tb}\t{}\t{:.9}\t{:.9}\t{:.9}\t{caps}\t{}", (exact::f(&s.side2) / exact::f(&lo2)).sqrt(), match c { Some(true) => "cyclic", Some(false) => "cyclic reversed", None => "crossed" },
            st(&(qi(2) * &s.side2)), exact::f(&u), exact::f(&dist(&u)), exact::f(&dist(&(qi(2) * &u))), short(&t));
    }
    // ---- the paths
    println!(" PATH\tpolygon\tsquare\tcorner\tdirection\tpieces\tend\tclass\ttrace strictly on its side\tlobe polygon simple\tL_fwd/Area\tT(start)/Area\tT(end)/Area\tM\tidentity L = T(start) - T(end) + M Area\tpiecewise sums 0 and Tao form\twall integrals = A^ on lifts\twall windings\tR1 signed/Area\tR1 signed/rho^2\tside/rho min..max on path");
    for (k, s) in sq.squares.iter().enumerate() {
        let mut sum_ell = Q::zero();
        let mut sum_abs = Q::zero();
        let mut all4 = true;
        for i in 0..4 {
            for outward in [true, false] {
                let dir = if outward { "out" } else { "in" };
                let t = param(v, &s.corners[i], s.edges[i]);
                if t.is_zero() || t.is_one() { println!(" PATH\t{name}\t{k}\t{i}\t{dir}\t-\tSKIPPED (corner at a vertex)"); if outward { all4 = false } continue }
                let Some(x) = from_corners(&s.corners, i, i) else { println!(" PATH\t{name}\t{k}\t{i}\t{dir}\t-\tERROR labelling"); continue };
                let p = follow(v, &x, &s.edges, i, outward);
                tally.paths += 1;
                let sr = format!("{:.4}..{:.4}", (exact::f(&p.smin2) / exact::f(&lo2)).sqrt(), (exact::f(&p.smax2) / exact::f(&lo2)).sqrt());
                match lobe(&pot, &sq, k, &p, &x, outward) {
                    None => { tally.undecided += 1; if outward { all4 = false } println!(" PATH\t{name}\t{k}\t{i}\t{dir}\t{}\t{}\t{}\t-\t-\t-\t-\t-\t-\tundecided (path does not end on P)\t\t\t\t\t\t{sr}", p.pieces.len(), p.end.name(), p.note) }
                    Some(lb) => {
                        tally.ended += 1;
                        let good = lb.hold && lb.piece_ok && lb.wall_ok;
                        if good { tally.hold += 1 } else { tally.fail += 1 }
                        if outward && p.end == End::Return { tally.out_ret += 1; if lb.side_ok { tally.out_ret_outside += 1 } }
                        let w: Vec<String> = (0..4).map(|j| if j == i { "free".into() } else { lb.windings[j].to_string() }).collect();
                        let (ea, er) = match &lb.ell { Some(e) => (format!("{:+.9}", exact::f(&(e / &pot.area))), format!("{:+.6}", exact::f(e) / exact::f(&lo2))), None => ("-".into(), "-".into()) };
                        if outward { match &lb.ell { Some(e) if p.end == End::Return => { sum_ell += e; sum_abs += e.abs() } _ => all4 = false } }
                        println!(" PATH\t{name}\t{k}\t{i}\t{dir}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{}\t{}\t{}\t{}\t{}\t{ea}\t{er}\t{sr}", p.pieces.len(), p.end.name(), lb.class, if lb.side_ok { "yes" } else { "no" }, if lb.simple { "yes" } else { "no" },
                            dec(&(&lb.l_fwd / &pot.area)), exact::f(&(&lb.t0 / &pot.area)), exact::f(&(&lb.t1 / &pot.area)), lb.m, if lb.hold { "HOLDS (exact)" } else { "FAILS" }, if lb.piece_ok { "ok" } else { "FAIL" }, if lb.wall_ok { "ok" } else { "FAIL" }, w.join(","));
                    }
                }
            }
        }
        if all4 {
            let (a, b) = (&sum_ell / &pot.area, &sum_abs / &pot.area);
            println!(" FOUR\t{name}\tsquare {k}: the four outward lobes: sum of signed R1 areas / Area = {} ({:.9}; integer: {}); sum of |R1| / Area = {:.9} (integer: {}); sum of |R1| / rho^2 = {:.4}", short(&a), exact::f(&a), a.is_integer(), exact::f(&b), b.is_integer(), exact::f(&sum_abs) / exact::f(&lo2));
        }
    }
    run_ends(name, &pot, &sq, &lo2, et);
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; }
        Some("run") => {
            if !validate()? { return Err("validation failed".into()) }
            let mut t = Tally::default();
            let mut et = EndTally::default();
            run_poly("triangle", ccw(exact::parse_poly("0,0;6,0;2,3")?), &mut t, &mut et)?;
            run_poly("pent2", ccw(exact::parse_poly(PENT2)?), &mut t, &mut et)?;
            run_poly("hept1", ccw(exact::parse_poly(HEPT1)?), &mut t, &mut et)?;
            run_poly("nonarrow_26b", load(&format!("{}/results/gap/nonarrow_26b.poly", crate_dir()))?, &mut t, &mut et)?;
            run_poly("nonarrow_25", load(&format!("{}/results/gap/nonarrow_25.poly", crate_dir()))?, &mut t, &mut et)?;
            for nm in ["three rooms P(40)", "H(135)"] { match named(nm) { Ok(v) => if let Err(e) = run_poly(nm, v, &mut t, &mut et) { println!("POLYGON {nm}: ERROR {e}") }, Err(e) => println!("POLYGON {nm}: ERROR {e}") } }
            println!("SUMMARY: paths traced {} (every square, every corner in an open side, outward and inward); ended on P (RETURN or ZERO-SIDE) {}; identity holds exactly on {}, fails on {}; undecided (path ends otherwise) {}", t.paths, t.ended, t.hold, t.fail, t.undecided);
            println!("SUMMARY: vertex ends traced {}: to a marked square {}, to a vertex end with no square on the way {} (each such arc is counted from both ends), other {}; identity holds exactly on {}, fails on {}", et.ends, et.to_square, et.to_vertex, et.other, et.hold, et.fail);
            println!("SUMMARY: square-free end-to-end traces: strictly inside P {} (of which the closed lobe polygon is simple: {}), strictly outside P {}, meeting or crossing P at a vertex or otherwise {}", et.free_in, et.free_simple_in, et.free_out, et.free_mixed);
            println!("SUMMARY: outward paths ending RETURN {}, of which trace strictly outside P (exact) {}", t.out_ret, t.out_ret_outside);
        }
        Some("poly") if args.len() >= 3 => {
            if !validate()? { return Err("validation failed".into()) }
            let mut t = Tally::default();
            let mut et = EndTally::default();
            run_poly(&args[2], load(&args[1])?, &mut t, &mut et)?;
            println!("SUMMARY: paths {}; ended on P {}; identity holds exactly on {}, fails on {}; undecided {}", t.paths, t.ended, t.hold, t.fail, t.undecided);
        }
        _ => println!("usage: areabal validate | run | poly POLY NAME"),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}

// ------------------------------------------------------------------ vertex ends of the curve of triples
/// The ends at vertex a: rays X = (V, 0) + u K, u > 0, of squares with corner 0 free and corners 1, 2, 3 on the two
/// sides at V (not all on one side), moving onto the sides.  Exact.  Returns (edges, K).
fn vertex_ends(v: &[Pt], a: usize) -> Vec<([usize; 4], X4)> {
    let n = v.len();
    let (eb, ea) = ((a + n - 1) % n, a);
    let mut out = Vec::new();
    for mask in 1..7u32 {
        let mut edges = [ea; 4];
        for j in 1..4 { edges[j] = if mask >> (j - 1) & 1 == 1 { ea } else { eb } }
        let Some(k0) = kernel(v, &edges, 0) else { continue };
        for k in [k0.clone(), neg(&k0)] {
            if k[2].is_zero() && k[3].is_zero() { continue }
            let ok = (1..4).all(|j| {
                let dd = sub(&v[(edges[j] + 1) % n], &v[edges[j]]);
                let t1 = dot(&corner(&k, j), &dd);
                if edges[j] == ea { t1.is_positive() } else { t1.is_negative() }
            });
            if ok { out.push((edges, k)) }
        }
    }
    out
}
fn follow_end(v: &[Pt], a: usize, edges: &[usize; 4], k: &X4) -> (X4, Path) {
    let x0: X4 = [v[a].0.clone(), v[a].1.clone(), Q::zero(), Q::zero()];
    let l0 = [edges[0] as i64, edges[1] as i64, edges[2] as i64, edges[3] as i64];
    let path = Path { free: 0, pieces: vec![], end: End::Cap, note: String::new(), trace: vec![v[a].clone()], ret_edge: None, lift0: l0, lift: l0, smin2: Q::zero(), smax2: Q::zero() };
    let p = advance(v, path, None, x0.clone(), k.clone(), *edges);
    (x0, p)
}
#[derive(Default)]
struct EndTally { ends: usize, to_square: usize, to_vertex: usize, other: usize, hold: usize, fail: usize, free_in: usize, free_out: usize, free_mixed: usize, free_simple_in: usize }
fn run_ends(name: &str, pot: &Pot, sq: &exact::Squares, lo2: &Q, et: &mut EndTally) {
    let v = &pot.v;
    let n = v.len();
    println!(" END\tpolygon\tvertex\twall edges of corners 1,2,3\tpieces\tend\tclass\ttrace side (exact)\tlobe polygon simple\tL_fwd/Area\tT(end)/Area\tM\tidentity L = 0 - T(end) + M Area\tpiecewise\twall lifts\tmax side/rho");
    let mut per_vertex = Vec::new();
    for a in 0..n {
        let ends = vertex_ends(v, a);
        per_vertex.push(ends.len());
        for (edges, k) in &ends {
            et.ends += 1;
            let (x0, p) = follow_end(v, a, edges, k);
            let first_mid = p.trace.get(1).map(|q| ((&q.0 + &v[a].0) / qi(2), (&q.1 + &v[a].1) / qi(2)));
            let starts_in = first_mid.as_ref().map_or(false, |m| exact::inside(v, m));
            let side = if trace_side(v, &p.trace, true) { "inside" } else if trace_side(v, &p.trace, false) { "outside" } else if starts_in { "starts inside, then meets or crosses P" } else { "starts outside or along P, then meets or crosses P" };
            let sr = format!("{:.4}", (exact::f(&p.smax2) / exact::f(lo2)).sqrt());
            match lobe(pot, sq, usize::MAX, &p, &x0, !starts_in) {
                None => { et.other += 1; println!(" END\t{name}\t{a}\t{},{},{}\t{}\t{}\t{}\t{side}\t-\t-\t-\t-\tundecided (path does not end on P)\t\t\t{sr}", edges[1], edges[2], edges[3], p.pieces.len(), p.end.name(), p.note) }
                Some(lb) => {
                    let good = lb.hold && lb.piece_ok && lb.wall_ok;
                    if good { et.hold += 1 } else { et.fail += 1 }
                    if p.end == End::ZeroSide {
                        et.to_vertex += 1;
                        match side { "inside" => { et.free_in += 1; if lb.simple { et.free_simple_in += 1 } } "outside" => et.free_out += 1, _ => et.free_mixed += 1 }
                    } else { et.to_square += 1 }
                    if p.end == End::ZeroSide && p.trace.len() <= 8 { println!(" LOOP\t{name}\tvertex {a}, walls {},{},{}: trace {}", edges[1], edges[2], edges[3], p.trace.iter().map(pt).collect::<Vec<_>>().join(" -> ")) }
                    println!(" END\t{name}\t{a}\t{},{},{}\t{}\t{}\t{}\t{side}\t{}\t{}\t{:.9}\t{}\t{}\t{}\t{}\t{sr}", edges[1], edges[2], edges[3], p.pieces.len(), p.end.name(), lb.class, if lb.simple { "yes" } else { "no" },
                        dec(&(&lb.l_fwd / &pot.area)), exact::f(&(&lb.t1 / &pot.area)), lb.m, if lb.hold { "HOLDS (exact)" } else { "FAILS" }, if lb.piece_ok { "ok" } else { "FAIL" }, if lb.wall_ok { "ok" } else { "FAIL" });
                }
            }
        }
    }
    println!(" ENDS\t{name}\tends per vertex (rays of squares with a marked free corner; the same for each quarter turn): {per_vertex:?}, total {}", per_vertex.iter().sum::<usize>());
}
