//! tracegap: the three-wall family of an inscribed square, followed exactly, and the statement
//! (GAP-trace) of drafts/takeover.md decided for given rooms.
//!
//! OBJECT.  Room M (simple polygon, counter-clockwise), inscribed square Q with corners
//! y_0..y_3 (counter-clockwise) on sides sigma_0..sigma_3, a corner index i with y_i in the open
//! side sigma_i.  A square is X = (z, w) in Q^4, corners c_k = z + i^k w.  Keep the corners
//! k != i on M, let corner i be free, and leave Q so that corner i moves out of M through y_i.
//! On a PIECE the three corners lie on three fixed sides; the squares with those corners on the
//! three lines are X0 + u K (K = kernel of the 3 x 4 system, exact 3 x 3 minors), everything is
//! affine in u, side^2 = 2 |w|^2 is a quadratic in u.  A piece ends when
//!   VERTEX      one of the three corners reaches a vertex of M (it passes to the adjacent side;
//!               the sign of the new K is chosen so that the corner moves onto the new side;
//!               if its speed along the new side is 0: END-AT-VERTEX);
//!   RETURN      the free corner meets the boundary of M (stop);
//!   ZERO-SIDE   w = 0 (the path ends in a point-square; the free corner converges to M);
//!   LOOP        the path is back at its start;
//!   DEGENERATE  the three-lines system has rank < 3 (the exceptional case of the three-lines lemma);
//!   TWO-VERTEX  two of the three corners reach vertices at the same parameter (not general position).
//!
//! LEVELS.  Everything is rational arithmetic (num-rational): the pieces, the events, the minimum
//! of side^2 on each piece (attained at a rational u), the trace of the free corner, the test
//! "trace outside M" (independent of the event code: midpoints strictly outside, no touching or
//! crossing of an edge, no vertex of M on a trace segment).  rho is a PROVED enclosure
//! [rho_lo, rho_hi] (exact::enclose_rho, eps 1e-6 or TRACEGAP_EPS).  GAP-trace is decided by
//! exact comparison of squares: yes if 2 s_min^2 >= rho_hi^2, no if 2 s_min^2 < rho_lo^2,
//! otherwise undecided.  Printed decimals are renderings of exact numbers.
//!
//! ADDED after referee-takeover.md: the return is classified (Q relabelled / another square / vertex end);
//! general position (g1)-(g3) and "no straight vertex" are checked exactly on the path (failure: undecided);
//! for doors of width rho/10, rho/20, rho/50 centred at y (exact rational segments of the side, width <= rho/den
//! proved) t_J = the first time a wall corner is in the closed door, the minimum side on [0, min(t_J, t_M)] and
//! K = distance(free corner at t_J, return point) / door width; and the BENT CORRIDOR: an attachment that follows
//! the trace to t_J (walls: floating-point proposal, 9 decimals; jambs exact), then exact enumeration of the
//! squares of P and the rho-large thresholds as in roombreak.rs.
//!
//!   tracegap validate            the validations (a)-(d), printed
//!   tracegap run                 validation, then pent2, hept1, nonarrow_26b, nonarrow_25, then the bent corridors
//!   tracegap room POLY NAME      validation, then one room
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

type X4 = [Q; 4];
fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
/// p on the closed segment ab (exact).
fn on_seg(p: &Pt, a: &Pt, b: &Pt) -> bool {
    let (d, w) = (sub(b, a), sub(p, a));
    if !cross(&d, &w).is_zero() { return false }
    let t = dot(&w, &d);
    !t.is_negative() && t <= dot(&d, &d)
}
/// Corner k of the square X = (z, w): z + i^k w.  Linear in X, so it also gives velocities.
fn corner(x: &X4, k: usize) -> Pt {
    let (zx, zy, wx, wy) = (&x[0], &x[1], &x[2], &x[3]);
    match k % 4 { 0 => (zx + wx, zy + wy), 1 => (zx - wy, zy + wx), 2 => (zx - wx, zy - wy), _ => (zx + wy, zy - wx) }
}
fn at(x0: &X4, k: &X4, u: &Q) -> X4 { [&x0[0] + u * &k[0], &x0[1] + u * &k[1], &x0[2] + u * &k[2], &x0[3] + u * &k[3]] }
fn side2(x: &X4) -> Q { qi(2) * (&x[2] * &x[2] + &x[3] * &x[3]) }
/// The square with the given counter-clockwise corners, labelled so that corner `lab` of the result is corners[idx].
fn from_corners(c: &[Pt; 4], idx: usize, lab: usize) -> Option<X4> {
    let z = ((&c[0].0 + &c[2].0) / qi(2), (&c[0].1 + &c[2].1) / qi(2));
    // w0 = corner (idx - lab) - z
    let k0 = (idx + 4 - lab % 4) % 4;
    let w = sub(&c[k0], &z);
    let x = [z.0, z.1, w.0, w.1];
    if (0..4).all(|m| corner(&x, m) == c[(k0 + m) % 4]) { Some(x) } else { None }
}
fn det3(m: &[[Q; 3]; 3]) -> Q {
    &m[0][0] * (&m[1][1] * &m[2][2] - &m[1][2] * &m[2][1]) - &m[0][1] * (&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0]) + &m[0][2] * (&m[1][0] * &m[2][1] - &m[1][1] * &m[2][0])
}
/// Kernel of "corner k on the line of edge edges[k]" for k != free (exact).  None: rank < 3.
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
/// Parameter of the point c on edge e (0 at v[e], 1 at v[e+1]).
fn param(v: &[Pt], c: &Pt, e: usize) -> Q {
    let d = sub(&v[(e + 1) % v.len()], &v[e]);
    dot(&sub(c, &v[e]), &d) / dot(&d, &d)
}
/// Smallest u > 0 at which p + u d meets the closed segment ab.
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
struct Piece { edges: [usize; 4], x0: X4, k: X4, u_end: Q, event: String, vertex: Option<(usize, usize)>, min2: Q }
struct Path { free: usize, pieces: Vec<Piece>, end: End, note: String, smin2: Q, xmin: X4, trace: Vec<Pt>, ret_edge: Option<usize>, dj2: Option<Q>, gp: Vec<String> }

const CAP: usize = 5000;

/// Follows the three-wall family from (start, free) with corner edges `edges0`.  All exact.
fn follow(v: &[Pt], start: &X4, edges0: &[usize; 4], free: usize) -> Path {
    let n = v.len();
    let y = corner(start, free);
    let mut path = Path { free, pieces: vec![], end: End::Cap, note: String::new(), smin2: side2(start), xmin: start.clone(), trace: vec![y.clone()], ret_edge: None, dj2: None, gp: vec![] };
    // start: corners in open sides
    for k in 0..4 {
        let t = param(v, &corner(start, k), edges0[k]);
        if !on_seg(&corner(start, k), &v[edges0[k]], &v[(edges0[k] + 1) % n]) { path.end = End::DegenerateStart; path.note = format!("corner {k} is not on its edge"); return path }
        if t.is_zero() || t.is_one() { path.end = End::DegenerateStart; path.note = format!("corner {k} is at a vertex of M (not in an open side)"); return path }
    }
    let Some(mut k) = kernel(v, edges0, free) else { path.end = End::Degenerate; path.note = "three-lines system of rank < 3 at the start".into(); return path };
    let ei = edges0[free];
    let de = sub(&v[(ei + 1) % n], &v[ei]);
    let nout = (de.1.clone(), -&de.0); // outward for a counter-clockwise polygon
    let s = dot(&corner(&k, free), &nout);
    if s.is_zero() { path.end = End::DegenerateStart; path.note = "the free corner does not leave its side transversally (its line is the side line, or it does not move): Q is degenerate".into(); return path }
    if s.is_negative() { k = neg(&k) }
    let mut x0 = start.clone();
    let mut edges = *edges0;
    loop {
        if path.pieces.len() >= CAP { path.end = End::Cap; return path }
        let first = path.pieces.is_empty();
        // (g2) on this piece: each of the three corners moves
        for j in 0..4 { if j != free { let c = corner(&k, j); if c.0.is_zero() && c.1.is_zero() { path.gp.push(format!("(g2) fails: corner {j} does not move on piece {}", path.pieces.len())) } } }
        // --- events
        let mut best: Option<Q> = None;
        let mut upd = |u: &Q, best: &mut Option<Q>| { if best.as_ref().map_or(true, |b| u < b) { *best = Some(u.clone()) } };
        // corners reaching a vertex
        let mut vert: Vec<(usize, Q, bool)> = Vec::new(); // corner, u, at the end vertex (t = 1)
        for j in 0..4 {
            if j == free { continue }
            let dd = sub(&v[(edges[j] + 1) % n], &v[edges[j]]);
            let l2 = dot(&dd, &dd);
            let t0 = dot(&sub(&corner(&x0, j), &v[edges[j]]), &dd) / &l2;
            let t1 = dot(&corner(&k, j), &dd) / &l2;
            if t1.is_positive() { let u = (Q::one() - &t0) / &t1; upd(&u, &mut best); vert.push((j, u, true)) }
            else if t1.is_negative() { let u = &t0 / (-&t1); upd(&u, &mut best); vert.push((j, u, false)) }
        }
        // free corner meeting M
        let (p, dv) = (corner(&x0, free), corner(&k, free));
        let mut hit: Option<(Q, usize)> = None;
        for e in 0..n {
            if let Some(u) = ray_hit(&p, &dv, &v[e], &v[(e + 1) % n]) {
                if u.is_zero() { path.end = End::Overlap; path.note = format!("the free corner runs along edge {e}"); return path }
                if hit.as_ref().map_or(true, |h| u < h.0) { hit = Some((u, e)) }
            }
        }
        if let Some((u, _)) = &hit { upd(u, &mut best) }
        // w = 0
        let (w0, wk) = ((x0[2].clone(), x0[3].clone()), (k[2].clone(), k[3].clone()));
        let wkk = dot(&wk, &wk);
        let mut zero: Option<Q> = None;
        if !wkk.is_zero() && cross(&w0, &wk).is_zero() {
            let u = -dot(&w0, &wk) / &wkk;
            if u.is_positive() { upd(&u, &mut best); zero = Some(u) }
        }
        // back at the start
        let mut lp: Option<Q> = None;
        if !first && edges == *edges0 {
            if let Some(m) = (0..4).find(|&m| !k[m].is_zero()) {
                let u = (&start[m] - &x0[m]) / &k[m];
                if u.is_positive() && at(&x0, &k, &u) == *start { upd(&u, &mut best); lp = Some(u) }
            }
        }
        let Some(ue) = best else { path.end = End::Unbounded; path.note = "no event on this piece".into(); return path };
        let xe = at(&x0, &k, &ue);
        // --- minimum of side^2 on [0, ue]
        let um = if wkk.is_zero() { Q::zero() } else { let us = -dot(&w0, &wk) / &wkk; if us.is_negative() { Q::zero() } else if us > ue { ue.clone() } else { us } };
        let xm = at(&x0, &k, &um);
        let m2 = side2(&xm);
        if m2 < path.smin2 { path.smin2 = m2.clone(); path.xmin = xm }
        // --- delta_J^2: least squared distance of the three corners from y on [0, ue]
        for j in 0..4 {
            if j == free { continue }
            let (a, b) = (sub(&corner(&x0, j), &y), corner(&k, j));
            let bb = dot(&b, &b);
            let us = if bb.is_zero() { Q::zero() } else { let us = -dot(&a, &b) / &bb; if us.is_negative() { Q::zero() } else if us > ue { ue.clone() } else { us } };
            let q = (&a.0 + &us * &b.0, &a.1 + &us * &b.1);
            let dq = dot(&q, &q);
            if path.dj2.as_ref().map_or(true, |d| &dq < d) { path.dj2 = Some(dq) }
        }
        path.trace.push(corner(&xe, free));
        let hits: Vec<&(usize, Q, bool)> = vert.iter().filter(|h| h.1 == ue).collect();
        let mut piece = Piece { edges, x0: x0.clone(), k: k.clone(), u_end: ue.clone(), event: String::new(), vertex: None, min2: m2 };
        if zero.as_ref() == Some(&ue) {
            piece.event = "ZERO-SIDE".into(); path.pieces.push(piece); path.end = End::ZeroSide; path.smin2 = Q::zero(); path.xmin = xe; return path
        }
        if let Some((u, e)) = &hit { if *u == ue {
            piece.event = format!("RETURN on edge {e}{}", if hits.is_empty() { "" } else { " (a corner is at a vertex at the same time)" });
            path.pieces.push(piece); path.end = End::Return; path.ret_edge = Some(*e); return path
        } }
        if lp.as_ref() == Some(&ue) { piece.event = "LOOP".into(); path.pieces.push(piece); path.end = End::Loop; return path }
        if hits.len() >= 2 { path.gp.push("(g3) fails: two corners at vertices".into()); piece.event = "TWO-VERTEX".into(); path.pieces.push(piece); path.end = End::TwoVertex; return path }
        let (j, _, at_end) = hits[0].clone();
        let (vi, enew) = if at_end { ((edges[j] + 1) % n, (edges[j] + 1) % n) } else { (edges[j], (edges[j] + n - 1) % n) };
        piece.event = format!("VERTEX corner {j} at vertex {vi} ({:.6},{:.6}), edge {} -> {enew}", exact::f(&v[vi].0), exact::f(&v[vi].1), edges[j]);
        piece.vertex = Some((j, vi));
        { let (da, db) = (sub(&v[(edges[j] + 1) % n], &v[edges[j]]), sub(&v[(enew + 1) % n], &v[enew])); if cross(&da, &db).is_zero() { path.gp.push(format!("straight vertex {vi}")) } }
        path.pieces.push(piece);
        edges[j] = enew;
        let Some(kn) = kernel(v, &edges, free) else { path.gp.push("(g1) fails: rank < 3".into()); path.end = End::Degenerate; path.note = format!("three-lines system of rank < 3 for edges {edges:?} (free corner {free})"); return path };
        let dn = sub(&v[(enew + 1) % n], &v[enew]);
        let sp = dot(&corner(&kn, j), &dn);
        if sp.is_zero() { path.end = End::EndAtVertex; path.note = format!("corner {j} has speed 0 along the new side {enew}"); return path }
        // at the start vertex of enew the corner must move forward along it, at the end vertex backward
        let forward = at_end;
        k = if sp.is_positive() == forward { kn } else { neg(&kn) };
        x0 = xe;
    }
}

/// Independent exact test: the trace (polyline) meets M only at its first point and, if `ret`, its last point.
fn trace_outside(v: &[Pt], tr: &[Pt], ret: bool) -> bool {
    let n = v.len();
    let m = tr.len();
    for s in 0..m.saturating_sub(1) {
        let (a, b) = (&tr[s], &tr[s + 1]);
        if a == b { continue }
        let mid = ((&a.0 + &b.0) / qi(2), (&a.1 + &b.1) / qi(2));
        if exact::inside(v, &mid) || exact::bd2(v, &mid).is_zero() { return false }
        // shrink the segment at an allowed end, by replacing the end with the midpoint side test below
        let a_ok = s == 0;
        let b_ok = ret && s + 2 == m;
        if !a_ok && (exact::inside(v, a) || exact::bd2(v, a).is_zero()) { return false }
        if !b_ok && (exact::inside(v, b) || exact::bd2(v, b).is_zero()) { return false }
        for e in 0..n {
            let (c, d) = (&v[e], &v[(e + 1) % n]);
            // every point of contact of the closed segments must be the allowed end
            let ab = sub(b, a);
            let cd = sub(d, c);
            let den = cross(&ab, &cd);
            if den.is_zero() {
                if cross(&sub(c, a), &ab).is_zero() {
                    // collinear: overlap in more than an allowed endpoint?
                    let l2 = dot(&ab, &ab);
                    let (tc, td) = (dot(&sub(c, a), &ab) / &l2, dot(&sub(d, a), &ab) / &l2);
                    let (lo, hi) = if tc <= td { (tc, td) } else { (td, tc) };
                    let (lo, hi) = (lo.max(Q::zero()), hi.min(Q::one()));
                    if lo < hi { return false }
                    if lo == hi && !((lo.is_zero() && a_ok) || (lo.is_one() && b_ok)) { return false }
                }
                continue;
            }
            let t = cross(&sub(c, a), &cd) / &den; // along ab
            let r = cross(&sub(c, a), &ab) / &den; // along cd
            if t.is_negative() || t > Q::one() || r.is_negative() || r > Q::one() { continue }
            if !((t.is_zero() && a_ok) || (t.is_one() && b_ok)) { return false }
        }
    }
    true
}

struct Room { v: Vec<Pt>, sq: exact::Squares, lo2: Q, hi2: Q }
fn room(v: Vec<Pt>) -> Result<Room, String> {
    if !exact::is_simple(&v) { return Err("polygon is not simple".into()) }
    let sq = exact::inscribed_squares(&v);
    let eps = exact::parse_q(&std::env::var("TRACEGAP_EPS").unwrap_or_else(|_| "1/1000000".into()))?;
    let lo2 = exact::enclose_rho(&v, &eps, 40_000_000)?;
    let oe = Q::one() + &eps;
    let hi2 = &lo2 * &oe * &oe;
    Ok(Room { v, sq, lo2, hi2 })
}
/// +1 proved x2 >= c rho^2, -1 proved x2 < c rho^2, 0 undecided.
fn st(x2: &Q, r: &Room, num: i64, den: i64) -> i32 {
    let c = Q::new(num.into(), den.into());
    if x2 >= &(&c * &r.hi2) { 1 } else if x2 < &(&c * &r.lo2) { -1 } else { 0 }
}
/// Proved enclosure of sqrt(x2)/rho as decimals (rounded outward at 1e-14 relative).
fn ratio(x2: &Q, r: &Room) -> (f64, f64) {
    (exact::f(&(exact::sqrt_down(x2) / exact::sqrt_up(&r.hi2))), exact::f(&(exact::sqrt_up(x2) / exact::sqrt_down(&r.lo2))))
}
fn is_cyclic(v: &[Pt], s: &exact::Square) -> bool {
    let n = v.len();
    let pos: Vec<(usize, Q)> = (0..4).map(|j| { let t = param(v, &s.corners[j], s.edges[j]); if t.is_one() { ((s.edges[j] + 1) % n, Q::zero()) } else { (s.edges[j], t) } }).collect();
    let key = |p: &(usize, Q)| { let off = (p.0 + n - pos[0].0) % n; if off == 0 && p.1 < pos[0].1 { (n, p.1.clone()) } else { (off, p.1.clone()) } };
    let mut order = vec![1usize, 2, 3];
    order.sort_by(|&a, &b| key(&pos[a]).cmp(&key(&pos[b])));
    order == [1, 2, 3] || order == [3, 2, 1]
}
fn pt(p: &Pt) -> String { format!("({:.6},{:.6})", exact::f(&p.0), exact::f(&p.1)) }
fn sqs(x: &X4) -> String { (0..4).map(|k| pt(&corner(x, k))).collect::<Vec<_>>().join(" ") }

fn print_path(r: &Room, p: &Path) {
    for (m, pc) in p.pieces.iter().enumerate() {
        let xe = at(&pc.x0, &pc.k, &pc.u_end);
        let e: Vec<String> = (0..4).map(|k| if k == p.free { "free".into() } else { pc.edges[k].to_string() }).collect();
        let (a, b) = ratio(&side2(&xe), r);
        let (c, d) = ratio(&pc.min2, r);
        println!("    piece {m}: edges [{}]  ends: {}  side/rho at end [{a:.6},{b:.6}]  min side/rho on piece [{c:.6},{d:.6}]  free corner at end {}", e.join(","), pc.event, pt(&corner(&xe, p.free)));
    }
    if !p.note.is_empty() { println!("    note: {}", p.note) }
}
struct Row { verdict: &'static str, outside: Option<bool>, text: String }
/// Door widths as fractions of rho: rho/10, rho/20, rho/50.
const DOORS: [i64; 3] = [10, 20, 50];
/// Minimum of side^2 on the part [0, u] of a piece.
fn min_on(x0: &X4, k: &X4, u: &Q) -> Q {
    let (w0, wk) = ((x0[2].clone(), x0[3].clone()), (k[2].clone(), k[3].clone()));
    let wkk = dot(&wk, &wk);
    let um = if wkk.is_zero() { Q::zero() } else { let us = -dot(&w0, &wk) / &wkk; if us.is_negative() { Q::zero() } else if &us > u { u.clone() } else { us } };
    side2(&at(x0, k, &um))
}
/// The door on the side of y: the closed segment y -+ h d (d the edge vector), h rational with
/// 2 h |d| <= sqrt_down(rho_lo^2) / den <= rho / den (and within 1e-13 relative of it).
fn door_h(r: &Room, e: usize, den: i64) -> Q {
    let d = sub(&r.v[(e + 1) % r.v.len()], &r.v[e]);
    exact::sqrt_down(&r.lo2) / qi(2 * den) / exact::sqrt_up(&dot(&d, &d))
}
/// The shorter path [0, min(t_J, t_M)]: t_J = first time one of the three wall corners is in the closed door.
struct Short { fits: bool, tj: Option<(usize, Q, usize)>, smin2: Q, trace: Vec<Pt> }
fn shorter(v: &[Pt], p: &Path, start: &X4, ei: usize, h: &Q) -> Short {
    let n = v.len();
    let y = corner(start, p.free);
    let ty = param(v, &y, ei);
    let (lo, hi) = (&ty - h, &ty + h);
    let fits = lo.is_positive() && hi < Q::one();
    let d = sub(&v[(ei + 1) % n], &v[ei]);
    let l2 = dot(&d, &d);
    let mut s = Short { fits, tj: None, smin2: side2(start), trace: vec![y] };
    for (m, pc) in p.pieces.iter().enumerate() {
        let mut best: Option<(Q, usize)> = None;
        for j in 0..4 {
            if j == p.free || pc.edges[j] != ei { continue }
            let t0 = dot(&sub(&corner(&pc.x0, j), &v[ei]), &d) / &l2;
            let t1 = dot(&corner(&pc.k, j), &d) / &l2;
            let u = if t0 >= lo && t0 <= hi { Some(Q::zero()) } else if t0 < lo && t1.is_positive() { Some((&lo - &t0) / &t1) } else if t0 > hi && t1.is_negative() { Some((&hi - &t0) / &t1) } else { None };
            if let Some(u) = u { if u <= pc.u_end && best.as_ref().map_or(true, |b| u < b.0) { best = Some((u, j)) } }
        }
        if let Some((u, j)) = best {
            s.smin2 = s.smin2.clone().min(min_on(&pc.x0, &pc.k, &u));
            s.trace.push(corner(&at(&pc.x0, &pc.k, &u), p.free));
            s.tj = Some((m, u, j));
            return s;
        }
        s.smin2 = s.smin2.clone().min(pc.min2.clone());
        s.trace.push(corner(&at(&pc.x0, &pc.k, &pc.u_end), p.free));
    }
    s
}
/// One case: room, square k, corner i.
fn case(name: &str, r: &Room, k: usize, i: usize, verbose: bool) -> (Row, Option<Path>) {
    let s = &r.sq.squares[k];
    let n = r.v.len();
    let t = param(&r.v, &s.corners[i], s.edges[i]);
    if t.is_zero() || t.is_one() {
        return (Row { verdict: "skipped", outside: None, text: format!("ROW\t{name}\t{k}\t{i}\t-\tSKIPPED (corner at a vertex)\t-\t-\t-") }, None);
    }
    let Some(x) = from_corners(&s.corners, i, i) else { return (Row { verdict: "undecided", outside: None, text: format!("ROW\t{name}\t{k}\t{i}\t-\tERROR (corners not counter-clockwise)\t-\tundecided\t-") }, None) };
    let p = follow(&r.v, &x, &s.edges, i);
    let outside = trace_outside(&r.v, &p.trace, p.end == End::Return || p.end == End::ZeroSide || p.end == End::Loop);
    let (lo, hi) = ratio(&p.smin2, r);
    let gp_ok = p.gp.is_empty();
    let decide = |m2: &Q| -> &'static str {
        if !gp_ok { return "undecided" }
        match p.end {
            End::ZeroSide => "NO",
            End::Return => match st(&(qi(2) * m2), r, 1, 1) { 1 => "yes", -1 => "NO", _ => "undecided" },
            _ => "undecided",
        }
    };
    let verdict_full = decide(&p.smin2);
    let mut det = String::new();
    let mut class = match p.end { End::ZeroSide => "vertex end (side -> 0)".to_string(), _ => "-".to_string() };
    let mut gret: Option<Pt> = None;
    if p.end == End::Return {
        let xe = { let pc = &p.pieces[p.pieces.len() - 1]; at(&pc.x0, &pc.k, &pc.u_end) };
        let g = corner(&xe, i);
        // which inscribed square is it?
        let mut which = "not in the list of inscribed squares".to_string();
        class = "NOT A LISTED SQUARE".into();
        for (m, q) in r.sq.squares.iter().enumerate() {
            for c in 0..4 { if (0..4).all(|a| corner(&xe, (i + a) % 4) == q.corners[(c + a) % 4]) {
                which = format!("square #{m} with its corner {c} as the free corner");
                class = if m == k { format!("Q relabelled (free corner arrives at corner {c} of Q; corner {} of the path sits at y)", (2 * i + 4 - c) % 4) } else { format!("another square (#{m}, at its corner {c})") };
            } }
        }
        det = format!("returns on edge {} at {} = {which}; delta_R = {:.6}", p.ret_edge.unwrap_or(n), pt(&g), exact::f(&d2(&g, &s.corners[i])).sqrt());
        gret = Some(g);
    }
    // the shorter paths for the three door widths
    let mut dtext = String::new();
    let mut dlines: Vec<String> = Vec::new();
    let mut worst = verdict_full;
    for den in DOORS {
        let h = door_h(r, s.edges[i], den);
        let sh = shorter(&r.v, &p, &x, s.edges[i], &h);
        let (a, b) = ratio(&sh.smin2, r);
        let v = if p.end == End::ZeroSide && sh.tj.is_none() { "NO" } else if !gp_ok { "undecided" } else if matches!(p.end, End::Return | End::ZeroSide) { match st(&(qi(2) * &sh.smin2), r, 1, 1) { 1 => "yes", -1 => "NO", _ => "undecided" } } else { "undecided" };
        if !sh.fits { dtext += &format!("\tdoor does not fit in the side"); dlines.push(format!("    door rho/{den}: does not fit in the open side (y too near a vertex)")); continue }
        if v == "NO" || (v == "undecided" && worst == "yes") { worst = v }
        let dd = sub(&r.v[(s.edges[i] + 1) % n], &r.v[s.edges[i]]);
        let w2 = qi(4) * &h * &h * dot(&dd, &dd);
        match (&sh.tj, &gret) {
            (Some((m, u, j)), g) => {
                let gj = sh.trace[sh.trace.len() - 1].clone();
                let kk = g.as_ref().map_or("-".to_string(), |g| format!("{:.4}", (exact::f(&d2(&gj, g)) / exact::f(&w2)).sqrt()));
                dtext += &format!("\tt_J<t_M [{a:.6},{b:.6}] {v} K={kk}");
                dlines.push(format!("    door rho/{den}: t_J in piece {m} of {} (u/u_end = {:.6}), corner {j} enters the closed door; min side/rho on [0,t_J] in [{a:.6},{b:.6}]  GAP-trace(short): {v}; free corner at t_J {}, distance from the return point = K * door width, K = {kk}", p.pieces.len(), exact::f(&(u / &p.pieces[*m].u_end)), pt(&gj)));
            }
            (None, _) => {
                dtext += &format!("\tt_J=inf [{a:.6},{b:.6}] {v}");
                dlines.push(format!("    door rho/{den}: no wall corner enters the closed door before the end (t_J = infinity); min side/rho on the path in [{a:.6},{b:.6}]  GAP-trace(short): {v}"));
            }
        }
    }
    let gp = if gp_ok { "ok".to_string() } else { p.gp.join("; ") };
    if verbose {
        let (a, b) = ratio(&s.side2, r);
        println!("  CASE {name} square #{k} corner {i} at {} on edge {}: side/rho [{a:.6},{b:.6}]", pt(&s.corners[i]), s.edges[i]);
        print_path(r, &p);
        println!("    end {}  {det}", p.end.name());
        println!("    return class: {class}");
        println!("    general position on the path, exact ((g1) rank 3 on every piece, (g2) each of the three corners moves on every piece, (g3) one corner per vertex passage, no straight vertex passed): {gp}");
        println!("    s_min/rho in [{lo:.6},{hi:.6}]  s_min^2 = {}  minimal square {}", if p.smin2.numer().bits() < 200 { p.smin2.to_string() } else { format!("{:.12} (exact rational, long)", exact::f(&p.smin2)) }, sqs(&p.xmin));
        println!("    delta_J = {}  trace {}", p.dj2.as_ref().map_or("-".into(), |d| if d.is_zero() { "0 (exactly: one of the three corners comes to y on the path)".to_string() } else { format!("{:.6}", exact::f(d).sqrt()) }), p.trace.iter().map(pt).collect::<Vec<_>>().join(" -> "));
        for l in &dlines { println!("{l}") }
        println!("    trace outside M until the end (exact, independent test): {}   GAP-trace (whole path to t_M): {verdict_full}", if outside { "yes" } else { "no" });
    }
    let short_class = class.split(" (").next().unwrap_or("-").to_string();
    let text = format!("ROW\t{name}\t{k}\t{i}\t{}\t{}\t{short_class}\t{gp}\t[{lo:.6},{hi:.6}]\t{verdict_full}\t{}{dtext}", p.pieces.len(), p.end.name(), if outside { "yes" } else { "no" });
    (Row { verdict: worst, outside: Some(outside), text }, Some(p))
}

// ------------------------------------------------------------------ the bent corridor along the trace (referee's adversarial attachment)

/// rho-large data of the inscribed squares of P, as in roombreak.rs (theta_f, theta_b: rational squared distances).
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
/// (cyclic, theta_f^2, theta_b^2) of a square of v.
fn thetas(v: &[Pt], s: &exact::Square) -> Option<(Q, Q)> {
    let n = v.len();
    let p: Vec<(usize, Q)> = (0..4).map(|j| { let t = param(v, &s.corners[j], s.edges[j]); if t.is_one() { ((s.edges[j] + 1) % n, Q::zero()) } else { (s.edges[j], t) } }).collect();
    let mut order = vec![1usize, 2, 3];
    order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
    let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { return None };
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
fn rat(x: f64) -> Result<Q, String> { exact::parse_q(&format!("{x:.9}")) }
fn enc(p: &Pt) -> String {
    let one = |x: &Q| if x.denom().bits() > 40 { format!("{}/{}", x.numer(), x.denom()) } else { let s = format!("{:.12}", exact::f(x)); if exact::parse_q(&s).as_ref() == Ok(x) { s } else { format!("{}/{}", x.numer(), x.denom()) } };
    format!("{},{}", one(&p.0), one(&p.1))
}
/// Self-test of the rho-large code copied from roombreak: nonarrow_26b has phi = 3.622 both ways (phimin.md, roombreak validation 1).
fn validate_theta() -> Result<bool, String> {
    let r = room(load(&format!("{}/results/gap/nonarrow_26b.poly", crate_dir()))?)?;
    let (mut mf, mut mb, mut cyc) = (Q::zero(), Q::zero(), 0);
    for s in &r.sq.squares { if let Some((f, b)) = thetas(&r.v, s) { cyc += 1; mf = mf.max(f); mb = mb.max(b) } }
    let (pf, pb) = ((exact::f(&mf) / exact::f(&r.lo2)).sqrt(), (exact::f(&mb) / exact::f(&r.lo2)).sqrt());
    let t = r.sq.squares.len() == 3 && cyc == 3 && (pf - 3.622).abs() < 1e-3 && (pb - 3.622).abs() < 1e-3;
    println!("VALIDATION (e) (rho-large code: nonarrow_26b has 3 squares, 3 cyclic, phi = 3.622 forward and backward): got {} squares, {cyc} cyclic, phi {pf:.4}/{pb:.4} -> {}", r.sq.squares.len(), if t { "PASS" } else { "FAIL" });
    Ok(t)
}
/// Bent corridor along the trace of (room, square k, corner i) up to t_J for the door rho/den.
/// The construction of the corridor walls is floating point (a proposal, 9 decimals); the jambs are exact
/// points of the side of M; everything reported about P is exact.
fn corridor(name: &str, r: &Room, k: usize, i: usize, den: i64, outdir: &str) -> Result<(), String> {
    let s = &r.sq.squares[k];
    let n = r.v.len();
    let e = s.edges[i];
    let x = from_corners(&s.corners, i, i).ok_or("labelling")?;
    let p = follow(&r.v, &x, &s.edges, i);
    let h = door_h(r, e, den);
    let sh = shorter(&r.v, &p, &x, e, &h);
    let pname = format!("{name}_sq{k}_c{i}_w{den}_bent");
    println!("BENT CORRIDOR {pname}: door rho/{den} centred at y = {}, trace followed to {}", pt(&s.corners[i]), if sh.tj.is_some() { "t_J (a wall corner at a jamb)" } else { "the end of the path (no t_J)" });
    if !sh.fits || sh.tj.is_none() { println!("  not built: {}", if sh.fits { "t_J = infinity: the trace returns to M before any wall corner enters the door, Theorem G' (i) applies to every attachment" } else { "door does not fit" }); return Ok(()) }
    let dd = sub(&r.v[(e + 1) % n], &r.v[e]);
    let y = &s.corners[i];
    let jm = (&y.0 - &h * &dd.0, &y.1 - &h * &dd.1);
    let jp = (&y.0 + &h * &dd.0, &y.1 + &h * &dd.1);
    let mut tr: Vec<(f64, f64)> = Vec::new();
    for q in &sh.trace { let c = (exact::f(&q.0), exact::f(&q.1)); if tr.last().map_or(true, |l: &(f64, f64)| (l.0 - c.0).hypot(l.1 - c.1) > 1e-9) { tr.push(c) } }
    let m = tr.len();
    let door = (exact::f(&d2(&jm, &jp))).sqrt();
    let dir = |a: (f64, f64), b: (f64, f64)| { let l = (b.0 - a.0).hypot(b.1 - a.1); ((b.0 - a.0) / l, (b.1 - a.1) / l) };
    let mut hw = 0.3 * door;
    for _try in 0..8 {
        // offsets: left normal of direction t is (-t.1, t.0)
        let (mut left, mut right): (Vec<(f64, f64)>, Vec<(f64, f64)>) = (Vec::new(), Vec::new());
        for a in 1..m {
            let t0 = dir(tr[a - 1], tr[a]);
            let (off, c) = if a + 1 < m {
                let t1 = dir(tr[a], tr[a + 1]);
                let (n0, n1) = ((-t0.1, t0.0), (-t1.1, t1.0));
                let den = 1.0 + n0.0 * n1.0 + n0.1 * n1.1;
                (((n0.0 + n1.0) / den, (n0.1 + n1.1) / den), tr[a])
            } else {
                // end cap just beyond the trace point at t_J
                ((-t0.1, t0.0), (tr[a].0 + 0.5 * hw * t0.0, tr[a].1 + 0.5 * hw * t0.1))
            };
            left.push((c.0 + hw * off.0, c.1 + hw * off.1));
            right.push((c.0 - hw * off.0, c.1 - hw * off.1));
        }
        let mut pv: Vec<Pt> = Vec::new();
        let mut flag: Vec<bool> = Vec::new(); // edge starting at this vertex is a wall of M
        for a in 0..=e { pv.push(r.v[a].clone()); flag.push(true) }
        pv.push(jm.clone()); flag.push(false);
        for q in &right { pv.push((rat(q.0)?, rat(q.1)?)); flag.push(false) }
        for q in left.iter().rev() { pv.push((rat(q.0)?, rat(q.1)?)); flag.push(false) }
        pv.push(jp.clone()); flag.push(true);
        for a in e + 1..n { pv.push(r.v[a].clone()); flag.push(true) }
        if !exact::is_simple(&pv) || !exact::area2(&pv).is_positive() { println!("  corridor half-width {:.5} (door {:.5}): not simple, halving", hw, door); hw *= 0.5; continue }
        // exact: the trace up to t_J does not touch the walls of the attachment
        let np = pv.len();
        let mut swallowed = true;
        for a in 0..sh.trace.len() - 1 { for b in 0..np { if !flag[b] && sh.trace[a] != sh.trace[a + 1] && exact::segments_cross(&sh.trace[a], &sh.trace[a + 1], &pv[b], &pv[(b + 1) % np]) { swallowed = false } } }
        let text = pv.iter().map(enc).collect::<Vec<_>>().join(";");
        let back = exact::parse_poly(&text)?;
        if back != pv { return Err("polygon does not survive writing and reading".into()) }
        std::fs::create_dir_all(outdir).map_err(|e| e.to_string())?;
        std::fs::write(format!("{outdir}/{pname}.poly"), format!("{text}\n")).map_err(|e| e.to_string())?;
        let rp = room(pv.clone())?;
        println!("  P: {np} vertices, simple (exact), corridor half-width {:.6}, door width {:.6} = rho/{den}; trace [0,t_J] strictly inside the attachment (exact: no contact with its walls): {}", hw, door, if swallowed { "yes" } else { "NO" });
        println!("  rho(P) in [{:.9}, {:.9}] (PROVED), rho(P)/rho(M) = {:.7}; inscribed squares {} ; sliding families {}", exact::f(&rp.lo2).sqrt(), exact::f(&rp.hi2).sqrt(), (exact::f(&rp.lo2) / exact::f(&r.lo2)).sqrt(), rp.sq.squares.len(), rp.sq.families.len());
        let (mut nf, mut nb, mut uf, mut ub) = (0, 0, false, false);
        let (mut mf, mut mb) = (Q::zero(), Q::zero());
        let mut carrier = String::new();
        for (a, q) in rp.sq.squares.iter().enumerate() {
            let onm = |c: &Pt| (0..np).any(|b| flag[b] && on_seg(c, &pv[b], &pv[(b + 1) % np]));
            let nm = q.corners.iter().filter(|c| onm(c)).count();
            let (sa, sb) = ratio(&q.side2, &rp);
            let big = match st(&q.side2, &rp, 1, 2) { 1 => "side >= rho/sqrt2", -1 => "small", _ => "side vs rho/sqrt2 UNDECIDED" };
            match thetas(&pv, q) {
                Some((f, b)) => {
                    match st(&f, &rp, 1, 1) { 1 => nf += 1, 0 => uf = true, _ => {} }
                    match st(&b, &rp, 1, 1) { 1 => nb += 1, 0 => ub = true, _ => {} }
                    let (fa, _) = ratio(&f, &rp);
                    let (ba, _) = ratio(&b, &rp);
                    let line = format!("  square #{a}: side/rho [{sa:.6},{sb:.6}] ({big}) cyclic, theta_f/rho {fa:.6} theta_b/rho {ba:.6}, corners on walls of M: {nm} of 4; corners {}", q.corners.iter().map(|c| format!("{}{}", pt(c), if onm(c) { "M" } else { "a" })).collect::<Vec<_>>().join(" "));
                    if f > mf || carrier.is_empty() { carrier = line.clone() }
                    mf = mf.max(f); mb = mb.max(b);
                    if st(&q.side2, &rp, 1, 2) >= 0 { println!("{line}") }
                }
                None => if st(&q.side2, &rp, 1, 2) >= 0 { println!("  square #{a}: side/rho [{sa:.6},{sb:.6}] ({big}) CROSSED, corners on walls of M: {nm} of 4") },
            }
        }
        let (pf, _) = ratio(&mf, &rp);
        let (pb, _) = ratio(&mb, &rp);
        let complete = rp.sq.families.is_empty();
        let e1 = if nf > 0 && nb > 0 { "holds" } else if uf || ub || !complete { "UNDECIDED" } else { "GAP-door BROKEN" };
        println!("  rho-large cyclic squares: forward {nf}, backward {nb}; phi forward {pf:.6}, backward {pb:.6} (lower ends of proved enclosures); list complete: {complete}");
        println!("  carrier of phi: {}", carrier.trim());
        println!("BENT RESULT\t{pname}\tn={np}\tsquares={}\tfamilies={}\tphi_f={pf:.4}\tphi_b={pb:.4}\t(E') {e1}", rp.sq.squares.len(), rp.sq.families.len());
        return Ok(());
    }
    println!("BENT RESULT\t{pname}\tno simple corridor found after 8 halvings of the width");
    Ok(())
}

fn crate_dir() -> String { concat!(env!("CARGO_MANIFEST_DIR"), "/..").to_string() }
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    Ok(ccw(exact::parse_poly(&text)?))
}
const PENT2: &str = "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5";
const HEPT1: &str = "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1";

/// Is the square S (corners counter-clockwise, free corner index f) a member of the path?
/// Returns (piece, u) with S = X0 + u K, 0 <= u <= u_end, and the three corners on the closed edges of the piece.
fn member(v: &[Pt], p: &Path, c: &[Pt; 4], f: usize) -> Option<(usize, Q)> {
    let n = v.len();
    let xs = from_corners(c, f, p.free)?;
    for (m, pc) in p.pieces.iter().enumerate() {
        let Some(a) = (0..4).find(|&a| !pc.k[a].is_zero()) else { continue };
        let u = (&xs[a] - &pc.x0[a]) / &pc.k[a];
        if u.is_negative() || u > pc.u_end || at(&pc.x0, &pc.k, &u) != xs { continue }
        if (0..4).all(|j| j == p.free || on_seg(&corner(&xs, j), &v[pc.edges[j]], &v[(pc.edges[j] + 1) % n])) { return Some((m, u)) }
    }
    None
}

fn validate() -> Result<bool, String> {
    let mut ok = true;
    // ---------------- (d) closed form: triangle (0,0),(6,0),(2,3), square of side 2 on the base, free corner (10/3,2).
    // The other corners are on the base, the base and the left side y = 3x/2: the family is the homothety from (0,0),
    // square lambda * Q.  The corner (4/3,2) lambda reaches the vertex (2,3) at lambda = 3/2: side exactly 3, free corner (5,3).
    // Then that corner goes down the side from (2,3) to (6,0) = (2+4s, 3-3s); the square has side 3-3s, the base corner
    // (5+s, 0) reaches (6,0) at s = 1 where the side is 0: ZERO-SIDE at the acute vertex (6,0).  Trace (10/3,2) -> (5,3) -> (6,0).
    {
        let r = room(ccw(exact::parse_poly("0,0;6,0;2,3")?))?;
        let k = r.sq.squares.iter().position(|s| s.side2 == qi(4)).ok_or("triangle: no square of side 2")?;
        let s = &r.sq.squares[k];
        let i = (0..4).find(|&j| s.corners[j] == (Q::new(10.into(), 3.into()), qi(2))).ok_or("triangle: no corner (10/3,2)")?;
        let (_row, p) = case("triangle", &r, k, i, true);
        let p = p.ok_or("triangle: no path")?;
        let t = p.pieces.len() == 2 && p.end == End::ZeroSide && p.trace == vec![(Q::new(10.into(), 3.into()), qi(2)), (qi(5), qi(3)), (qi(6), qi(0))]
            && side2(&at(&p.pieces[0].x0, &p.pieces[0].k, &p.pieces[0].u_end)) == qi(9) && p.pieces[0].vertex.map(|x| r.v[x.1].clone()) == Some((qi(2), qi(3))) && p.smin2.is_zero();
        println!("VALIDATION (d) (triangle (0,0),(6,0),(2,3), side-2 square, free corner (10/3,2): 2 pieces, vertex (2,3) with side^2 exactly 9 and free corner exactly (5,3), then ZERO-SIDE at (6,0)): {}", if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // ---------------- (c) unit square.  Its inscribed squares are the family (t,0),(1,t),(1-t,1),(0,1-t): with three
    // corners on three sides the fourth runs ALONG the fourth side (z = (1/2,1/2), w = (wx,-1/2), corner z + w = (1/2+wx, 0)).
    // Expected: the enumerator reports sliding families; the tool reports DEGENERATE-START for every corner of the
    // member t = 1/3, and for the room square itself (corners at vertices) it reports "corner at a vertex".
    {
        let v = ccw(exact::parse_poly("0,0;1,0;1,1;0,1")?);
        let sq = exact::inscribed_squares(&v);
        let th = Q::new(1.into(), 3.into());
        let tt = Q::new(2.into(), 3.into());
        let c = [(th.clone(), qi(0)), (qi(1), th.clone()), (tt.clone(), qi(1)), (qi(0), tt.clone())];
        let mut t = !sq.families.is_empty();
        for i in 0..4 {
            let x = from_corners(&c, i, i).ok_or("unit square: labelling")?;
            let p = follow(&v, &x, &[0, 1, 2, 3], i);
            t &= p.end == End::DegenerateStart && p.pieces.is_empty();
        }
        let c2 = [(qi(0), qi(0)), (qi(1), qi(0)), (qi(1), qi(1)), (qi(0), qi(1))];
        let p2 = follow(&v, &from_corners(&c2, 0, 0).ok_or("unit square: labelling")?, &[0, 1, 2, 3], 0);
        t &= p2.end == End::DegenerateStart;
        println!("VALIDATION (c) (unit square: enumerator reports sliding families [{}]; member t = 1/3: all four corners DEGENERATE-START (the free corner runs along its own side); the room square itself: corner at a vertex): {}", sq.families.len(), if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // ---------------- (a) pent2, corner 3: the square of takeover.md with a corner at the vertex (2.15, 0)
    let pent = room(ccw(exact::parse_poly(PENT2)?))?;
    {
        let t0 = pent.sq.squares.len() == 1 && pent.sq.families.is_empty() && pent.sq.squares[0].edges == [0, 0, 2, 3];
        println!("VALIDATION (a0) (pent2: exactly 1 inscribed square, no family, corners on edges 0,0,2,3; rho in [1.0432556, 1.0432568]): got {} squares, {} families, edges {:?}, rho in [{:.7}, {:.7}] -> {}",
            pent.sq.squares.len(), pent.sq.families.len(), pent.sq.squares.first().map(|s| s.edges), exact::f(&pent.lo2).sqrt(), exact::f(&pent.hi2).sqrt(), if t0 { "PASS" } else { "FAIL" });
        ok &= t0;
        if t0 {
            let (_row, p) = case("pent2", &pent, 0, 3, true);
            let p = p.ok_or("pent2: no path")?;
            let pc = &p.pieces[0];
            let onpath = pc.vertex.map(|x| pent.v[x.1].clone()) == Some((exact::parse_q("2.15")?, qi(0)));
            let xe = at(&pc.x0, &pc.k, &pc.u_end);
            let s2 = side2(&xe);
            let fc = corner(&xe, 3);
            let dd = d2(&fc, &pent.sq.squares[0].corners[3]);
            let (a, b) = ratio(&s2, &pent);
            let lo = exact::parse_q("1.79635")?; let hi = exact::parse_q("1.79645")?;
            let side_ok = s2 >= &lo * &lo * &pent.hi2 && s2 <= &hi * &hi * &pent.lo2;
            let s_abs_ok = s2 >= exact::parse_q("1.87415")?.pow(2) && s2 <= exact::parse_q("1.87425")?.pow(2);
            let d_ok = dd >= exact::parse_q("0.3185")?.pow(2) && dd <= exact::parse_q("0.3195")?.pow(2);
            let fc_ok = (&fc.0 - exact::parse_q("2.1443")?).abs() <= exact::parse_q("0.00005")? && (&fc.1 - exact::parse_q("1.8742")?).abs() <= exact::parse_q("0.00005")?;
            println!("VALIDATION (a) (takeover.md, floating point hand values: the square with a corner at the vertex (2.15,0) is on the path of pent2 corner 3; side 1.8742 = 1.7964 rho; free corner (2.1443,1.8742), 0.319 from y):");
            println!("    on the path (first piece ends with a corner at the vertex (2.15,0)): {}", if onpath { "CONFIRMED (exact)" } else { "NOT CONFIRMED" });
            println!("    exact: side^2 = {}  side = {:.9}  side/rho in [{a:.7},{b:.7}]  free corner = ({}, {}) = {}  distance from y = {:.9}", s2, exact::f(&s2).sqrt(), fc.0, fc.1, pt(&fc), exact::f(&dd).sqrt());
            println!("    side 1.8742 (4 decimals): {}   side/rho 1.7964 (4 decimals, proved by the enclosure): {}   free corner (2.1443,1.8742) (4 decimals): {}   distance 0.319 (3 decimals): {}",
                if s_abs_ok { "CONFIRMED" } else { "CORRECTED (see exact value)" }, if side_ok { "CONFIRMED" } else { "CORRECTED (see exact value)" }, if fc_ok { "CONFIRMED" } else { "CORRECTED (see exact value)" }, if d_ok { "CONFIRMED" } else { "CORRECTED (see exact value)" });
            println!("VALIDATION (a): {}", if onpath { "PASS" } else { "FAIL" });
            ok &= onpath;
        }
    }
    // ---------------- (b) the carriers of the corridor polygons are members of the path
    for (file, cidx) in [("pent2_sq0_c3_w10_L8", 3usize), ("pent2_sq0_c3_w50_L8", 3), ("pent2_sq0_c0_w20_corridor", 0), ("pent2_sq0_c0_w10_L8", 0)] {
        let pv = load(&format!("{}/results/roombreak/pent2/{file}.poly", crate_dir()))?;
        let np = pv.len();
        let m = &pent.v;
        let is_m: Vec<bool> = pv.iter().map(|q| m.iter().any(|w| w == q)).collect();
        // the run of non-M vertices: jambs are its first and last
        let startrun = (0..np).find(|&a| !is_m[a] && is_m[(a + np - 1) % np]).ok_or("no attachment")?;
        let mut endrun = startrun;
        while !is_m[(endrun + 1) % np] { endrun = (endrun + 1) % np }
        // M' = P without the attachment vertices (jambs kept)
        let mut mp: Vec<Pt> = Vec::new();
        let mut a = (endrun + 1) % np;
        loop { mp.push(pv[a].clone()); if a == startrun { break } a = (a + 1) % np }
        mp.push(pv[endrun].clone());
        let mp = ccw(mp);
        let sp = exact::inscribed_squares(&pv);
        let lo2 = &pent.lo2;
        // carriers: cyclic, side^2 >= rho_hi^2/2 (rho(M) enclosure), exactly three corners on the walls of M' (= walls of P that are not attachment)
        let on_mp = |c: &Pt| (0..mp.len()).any(|e| on_seg(c, &mp[e], &mp[(e + 1) % mp.len()]));
        let on_m = |c: &Pt| (0..m.len()).any(|e| on_seg(c, &m[e], &m[(e + 1) % m.len()]));
        let cars: Vec<&exact::Square> = sp.squares.iter().filter(|s| is_cyclic(&pv, s) && qi(2) * &s.side2 >= pent.hi2 && s.corners.iter().filter(|c| on_mp(c)).count() == 3).collect();
        println!("VALIDATION (b) {file}: P has {} vertices, {} squares, {} families; carriers (cyclic, side >= rho/sqrt2, exactly three corners on the room walls): {}", np, sp.squares.len(), sp.families.len(), cars.len());
        let mut t = cars.len() == 1 && sp.families.is_empty();
        for s in &cars {
            let f = (0..4).find(|&j| !on_mp(&s.corners[j])).ok_or("no free corner")?;
            println!("    carrier: side/rho(M) {:.6}, corners {}, free corner index {f}", (exact::f(&s.side2) / exact::f(lo2)).sqrt(), s.corners.iter().map(pt).collect::<Vec<_>>().join(" "));
            // (b1) directly on the path of pent2 (exact only if the three corners are on exact walls of M)
            let three_on_m = (0..4).filter(|&j| j != f).all(|j| on_m(&s.corners[j]));
            let (_r, p) = case("pent2", &pent, 0, cidx, false);
            let p = p.ok_or("no path")?;
            let b1 = member(m, &p, &s.corners, f);
            match (&b1, three_on_m) {
                (Some((pcs, u)), _) => println!("    (b1) member of the path of (pent2, Q, corner {cidx}): YES, exactly: piece {pcs}, u/u_end = {:.6}", exact::f(&(u / &p.pieces[*pcs].u_end))),
                (None, false) => {
                    // residuals: how far the three corners are from the lines of M (the door wall of P is a 9-decimal rounding)
                    let res: Vec<String> = (0..4).filter(|&j| j != f).map(|j| format!("{:.3e}", exact::f(&exact::bd2(m, &s.corners[j])).sqrt())).collect();
                    println!("    (b1) directly in pent2: NOT APPLICABLE exactly: the three room corners are not all on walls of pent2 (the jambs of P are 9-decimal roundings, so the cut wall of P is not on the line of M; exact distances of the three corners from M: {}).  See (b2).", res.join(", "));
                }
                (None, true) => { println!("    (b1) member of the path of (pent2, Q, corner {cidx}): NO"); t = false }
            }
            // (b2) in the room M' of P (exact walls of P): its square, the corner on the door edge
            let rp = room(mp.clone())?;
            let nm = mp.len();
            let mut found = false;
            for (k, q) in rp.sq.squares.iter().enumerate() {
                for i in 0..4 {
                    let e = q.edges[i];
                    let door = !m.iter().any(|w| w == &mp[e]) && !m.iter().any(|w| w == &mp[(e + 1) % nm]);
                    if !door { continue }
                    let tq = param(&mp, &q.corners[i], e);
                    if tq.is_zero() || tq.is_one() { continue }
                    let Some(x) = from_corners(&q.corners, i, i) else { continue };
                    let p2 = follow(&mp, &x, &q.edges, i);
                    if let Some((pcs, u)) = member(&mp, &p2, &s.corners, f) {
                        found = true;
                        println!("    (b2) room M' of P ({} vertices, {} squares, {} families): member of the path of (M', its square #{k}, corner {i} on the door edge {e}): YES, exactly: piece {pcs} of {} (edges {:?}), u/u_end = {:.6}; path ends {}",
                            nm, rp.sq.squares.len(), rp.sq.families.len(), p2.pieces.len(), p2.pieces[pcs].edges, exact::f(&(u / &p2.pieces[pcs].u_end)), p2.end.name());
                    }
                }
            }
            if !found { println!("    (b2) member of a path of the room M' of P from a corner on the door edge: NO") }
            t &= found && (b1.is_some() || !three_on_m);
        }
        println!("VALIDATION (b) {file}: {}", if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

fn run_room(name: &str, v: Vec<Pt>, rows: &mut Vec<Row>) -> Result<(), String> {
    let r = room(v)?;
    println!("ROOM {name}: {} vertices, {} inscribed squares, {} sliding families, rho in [{:.9}, {:.9}] (PROVED enclosure)", r.v.len(), r.sq.squares.len(), r.sq.families.len(), exact::f(&r.lo2).sqrt(), exact::f(&r.hi2).sqrt());
    {
        // referee: (g1), (g2) hold for all triples if no two side lines are perpendicular or at 45 degrees (exact test)
        let n = r.v.len();
        let (mut perp, mut d45) = (0, 0);
        for a in 0..n { for b in a + 1..n {
            let (da, db) = (sub(&r.v[(a + 1) % n], &r.v[a]), sub(&r.v[(b + 1) % n], &r.v[b]));
            let (c, s) = (dot(&da, &db), cross(&da, &db));
            if c.is_zero() { perp += 1 }
            if c.abs() == s.abs() { d45 += 1 }
        } }
        println!(" side lines: pairs exactly perpendicular {perp}, pairs exactly at 45 degrees {d45} (both 0: (g1) and (g2) hold for every triple of sides, referee-takeover.md section 3)");
    }
    for k in 0..r.sq.squares.len() {
        let s = &r.sq.squares[k];
        let cyc = is_cyclic(&r.v, s);
        let big = st(&s.side2, &r, 1, 2);
        let (a, b) = ratio(&s.side2, &r);
        println!(" square #{k}: side/rho [{a:.6},{b:.6}]  cyclic {cyc}  side >= rho/sqrt2: {}  edges {:?}", match big { 1 => "yes", -1 => "no", _ => "undecided" }, s.edges);
        if !cyc || big < 0 { continue }
        for i in 0..4 {
            let (row, _) = case(name, &r, k, i, true);
            rows.push(row);
        }
    }
    Ok(())
}
fn summary(rows: &[Row]) {
    println!("TABLE\troom\tsquare\tcorner\tpieces\tending event\treturn class\tgeneral position on path\ts_min/rho to t_M (proved enclosure)\tGAP-trace to t_M\ttrace outside M\tdoor rho/10: t_J, min side/rho on [0,min(t_J,t_M)], GAP-trace(short), K\tdoor rho/20\tdoor rho/50");
    for r in rows { println!("{}", r.text) }
    let n = rows.iter().filter(|r| r.verdict != "skipped").count();
    let yes = rows.iter().filter(|r| r.verdict == "yes").count();
    let no = rows.iter().filter(|r| r.verdict == "NO").count();
    let und = rows.iter().filter(|r| r.verdict == "undecided").count();
    let out = rows.iter().filter(|r| r.outside == Some(true)).count();
    println!("SUMMARY: cases {n} (skipped {}): GAP-trace (whole path and the three shorter paths) yes {yes}, NO {no}, undecided {und}; trace outside M: {out} of {n}", rows.len() - n);
    if no > 0 { println!("GAP-trace FAILS in {no} case(s)") } else if und == 0 { println!("GAP-trace HOLDS on all {n} cases") } else { println!("GAP-trace: no failure, {und} undecided") }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; }
        Some("run") => {
            if !validate()? { return Err("validation failed".into()) }
            let mut rows = Vec::new();
            run_room("pent2", ccw(exact::parse_poly(PENT2)?), &mut rows)?;
            run_room("hept1", ccw(exact::parse_poly(HEPT1)?), &mut rows)?;
            run_room("nonarrow_26b", load(&format!("{}/results/gap/nonarrow_26b.poly", crate_dir()))?, &mut rows)?;
            run_room("nonarrow_25", load(&format!("{}/results/gap/nonarrow_25.poly", crate_dir()))?, &mut rows)?;
            summary(&rows);
            if !validate_theta()? { return Err("validation (e) failed".into()) }
            let r = room(ccw(exact::parse_poly(PENT2)?))?;
            let out = format!("{}/results/tracegap", crate_dir());
            for i in 0..4 { for den in [20, 50] { corridor("pent2", &r, 0, i, den, &out)? } }
            let r = room(ccw(exact::parse_poly(HEPT1)?))?;
            for i in 0..4 { corridor("hept1", &r, 0, i, 20, &out)? }
        }
        Some("room") if args.len() >= 3 => {
            if !validate()? { return Err("validation failed".into()) }
            let mut rows = Vec::new();
            run_room(&args[2], load(&args[1])?, &mut rows)?;
            summary(&rows);
        }
        _ => println!("usage: tracegap validate | run | room POLY NAME"),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
