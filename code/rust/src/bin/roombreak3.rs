//! roombreak3: round three of the attack on (GAP-door), on the one-square rooms broken1, broken2,
//! broken3 (results/onesq), whose only inscribed square is SMALL (1.09 to 1.33 rho) and does not
//! contain the incentre.
//!
//!   (GAP-door)  M a simple polygon with g(M) = rho(M); a door (open segment of a side, width
//!   <= rho/10) and an arc alpha joining the jambs, with the inside of M inside P = walls + alpha
//!   and rho(P) = rho(M).  Claim: P has a rho(P)-large cyclic inscribed square.
//!
//!   roombreak3 validate
//!   roombreak3 doors ROOM NAME OUTDIR        doors at the four corners of each cyclic square of side >= rho/sqrt2
//!   roombreak3 trace ROOM NAME               the three-wall family (as tracegap) for every corner
//!   roombreak3 search ROOM OUTPREFIX SECS CHAINS START.poly [START.poly ...]   nearly greedy search on the attachment
//!   roombreak3 check ROOM P.poly             one polygon (with its "e bi" line), eps 1e-7, every square listed
//!   roombreak3 search2 OUTPREFIX SECS CHECKPOINT_SECS JOBFILE   run 2: lines "tag ROOM START.poly f|b|max|min seed";
//!                                            floating-point objective between exact checkpoints (section "run 2")
//!
//! LEVELS.  Floating point only PROPOSES: the attachment vertices (9 decimals, read back as
//! rationals), the mutations and the prefilter of the search.  The jambs are EXACT points of the
//! side of M (rational parameters), so the walls of P other than alpha are exactly walls of M.
//! Everything REPORTED is exact: simplicity; "the inside of M lies inside P" (see `in_class`);
//! "the door contains the corner" (rational parameters, open interval); door width <= rho/den
//! (rational, against the lower end of the enclosure); the complete list of inscribed squares
//! (doorways::exact; a sliding family makes the row UNDECIDED-complete); cyclic order; the
//! thresholds theta_f, theta_b (rational squared distances); rho by a PROVED enclosure
//! [rho_lo, rho_hi]; "side >= rho/sqrt2" and "rho-large" in three states (PROVED uses rho_hi,
//! DISPROVED uses rho_lo, else UNDECIDED); phi as a PROVED LOWER BOUND (sqrt_down(max theta^2) /
//! sqrt_up(rho_hi^2), printed rounded down); corners on walls of M (rational).  "rho(P) = rho(M)"
//! is NOT proved for any row: reported is whether the two proved enclosures overlap; if they do
//! not, rho(P) > rho(M) is PROVED and the row is outside the class (its verdict is still exact,
//! with P's own rho).
//!
//! The code of tracegap.rs (the exact follower of the three-wall family, the door and t_J, the
//! bent corridor) and of roombreak2.rs (report, thresholds, the g = rho certificate, the corridor
//! builder) is COPIED below, because a referee is reading those files; changes are marked.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

// ================================================================ copied from tracegap.rs (unchanged apart from: validate -> tg_validate)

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

fn tg_validate() -> Result<bool, String> {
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


// ================================================================ copied from roombreak2.rs (unchanged apart from names: st -> rst, enc -> fenc)
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qcross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
struct SqRep { side2: Q, cyclic: bool, tf: Q, tb: Q, nm: usize, vertex_corner: bool, edges: [usize; 4], corners: [Pt; 4] }
struct Rep { n: usize, simple: bool, nsq: usize, fam: usize, lo2: Q, hi2: Q, sq: Vec<SqRep> }

/// Exact report (as roombreak::report; `nm` = number of corners on walls of M).
fn report(v: &[Pt], mwall: &[bool], eps: &Q) -> Result<Rep, String> {
    let n = v.len();
    if !exact::is_simple(v) { return Ok(Rep { n, simple: false, nsq: 0, fam: 0, lo2: Q::zero(), hi2: Q::zero(), sq: vec![] }) }
    let res = exact::inscribed_squares(v);
    let lo2 = exact::enclose_rho(v, eps, 40_000_000)?;
    let one_eps = Q::one() + eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    let mut out = Vec::new();
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: Option<[usize; 4]> = if order == [1, 2, 3] { Some([0, 1, 2, 3]) } else if order == [3, 2, 1] { Some([0, 3, 2, 1]) } else { None };
        let (mut tf, mut tb) = (Q::zero(), Q::zero());
        if let Some(y) = y {
            let (mut f, mut b): (Option<Q>, Option<Q>) = (None, None);
            for i in 0..4 {
                let (a, bb) = (y[i], y[(i + 3) % 4]);
                let rf = qarc(v, &p[a], &p[bb], &s.corners[a]).max(s.side2.clone());
                let rb = qarc(v, &p[a], &p[bb], &s.corners[bb]).max(s.side2.clone());
                f = Some(match f { Some(x) => x.min(rf), None => rf });
                b = Some(match b { Some(x) => x.min(rb), None => rb });
            }
            tf = f.unwrap_or_else(Q::zero);
            tb = b.unwrap_or_else(Q::zero);
        }
        let nm = s.corners.iter().filter(|c| (0..n).any(|e| mwall[e] && on_seg(c, &v[e], &v[(e + 1) % n]))).count();
        let vertex_corner = p.iter().any(|q| q.1.is_zero());
        out.push(SqRep { side2: s.side2.clone(), cyclic: y.is_some(), tf, tb, nm, vertex_corner, edges: s.edges, corners: s.corners.clone() });
    }
    Ok(Rep { n, simple: true, nsq: res.squares.len(), fam: res.families.len(), lo2, hi2, sq: out })
}
/// +1 proved x2 >= c * rho^2, -1 proved x2 < c * rho^2, 0 undecided (c = num/den).
fn rst(x2: &Q, r: &Rep, num: i64, den: i64) -> i32 {
    let c = Q::new(num.into(), den.into());
    if x2 >= &(&c * &r.hi2) { 1 } else if x2 < &(&c * &r.lo2) { -1 } else { 0 }
}
struct Verdict { ncyc: usize, nbig: usize, nbig_m: usize, nbig_und: usize, nf: usize, nb: usize, phi_f: f64, phi_b: f64, e1: &'static str, smax_cyc: f64, smax_any: f64, carrier_nm: usize, carrier_side: f64 }
fn verdict(r: &Rep) -> Verdict {
    let rho = exact::f(&r.lo2).sqrt();
    let (mut ncyc, mut nbig_m, mut nbig, mut nbig_und, mut nf, mut nb) = (0, 0, 0, 0, 0, 0);
    let (mut mf, mut mb, mut smax) = (Q::zero(), Q::zero(), Q::zero());
    let (mut und_f, mut und_b) = (false, false);
    let (mut carrier_nm, mut carrier_side, mut best) = (0usize, 0.0, Q::zero());
    for s in r.sq.iter().filter(|s| s.cyclic) {
        ncyc += 1;
        smax = smax.max(s.side2.clone());
        match rst(&s.side2, r, 1, 2) { 1 => { nbig += 1; if s.nm == 4 { nbig_m += 1 } } 0 => nbig_und += 1, _ => {} }
        match rst(&s.tf, r, 1, 1) { 1 => nf += 1, 0 => und_f = true, _ => {} }
        match rst(&s.tb, r, 1, 1) { 1 => nb += 1, 0 => und_b = true, _ => {} }
        let m = s.tf.clone().min(s.tb.clone());
        if m > best { best = m; carrier_nm = s.nm; carrier_side = exact::f(&s.side2).sqrt() / rho; }
        mf = mf.max(s.tf.clone());
        mb = mb.max(s.tb.clone());
    }
    let complete = r.fam == 0;
    let e1 = if nf > 0 && nb > 0 { "holds" } else if und_f || und_b || !complete { "UNDECIDED" } else { "FAILS" };
    let smax_any = r.sq.iter().map(|s| exact::f(&s.side2)).fold(0.0, f64::max).sqrt() / rho;
    Verdict { ncyc, nbig, nbig_m, nbig_und, nf, nb, phi_f: exact::f(&mf).sqrt() / rho, phi_b: exact::f(&mb).sqrt() / rho, e1, smax_cyc: exact::f(&smax).sqrt() / rho, smax_any, carrier_nm, carrier_side }
}
/// Exact: velocities of the four corners along the one-parameter family of squares whose
/// corners k != j stay on the LINES of their edges.  None if that family is not a line.
fn trace_exact(v: &[Pt], edges: [usize; 4], j: usize) -> Option<[Pt; 4]> {
    let n = v.len();
    let mut rows: Vec<[Q; 4]> = Vec::new();
    for k in 0..4 {
        if k == j { continue }
        let (a, b) = (&v[edges[k]], &v[(edges[k] + 1) % n]);
        let (nx, ny) = (-(&b.1 - &a.1), &b.0 - &a.0);
        let rt = (ny.clone(), -nx.clone());
        let av = match k { 0 => (Q::zero(), Q::zero()), 1 => (nx.clone(), ny.clone()), 2 => (&nx + &rt.0, &ny + &rt.1), _ => rt };
        rows.push([nx, ny, av.0, av.1]);
    }
    let det3 = |c: [usize; 3]| -> Q {
        let m = |r: usize, k: usize| &rows[r][c[k]];
        m(0, 0) * (m(1, 1) * m(2, 2) - m(1, 2) * m(2, 1)) - m(0, 1) * (m(1, 0) * m(2, 2) - m(1, 2) * m(2, 0)) + m(0, 2) * (m(1, 0) * m(2, 1) - m(1, 1) * m(2, 0))
    };
    let mut ker: Vec<Q> = Vec::new();
    for i in 0..4 {
        let cols: Vec<usize> = (0..4).filter(|&c| c != i).collect();
        let d = det3([cols[0], cols[1], cols[2]]);
        ker.push(if i % 2 == 0 { d } else { -d });
    }
    if ker.iter().all(Zero::is_zero) { return None }
    let (dp, dv) = ((ker[0].clone(), ker[1].clone()), (ker[2].clone(), ker[3].clone()));
    let rdv = (-dv.1.clone(), dv.0.clone());
    Some([dp.clone(), (&dp.0 + &dv.0, &dp.1 + &dv.1), (&dp.0 + &dv.0 + &rdv.0, &dp.1 + &dv.1 + &rdv.1), (&dp.0 + &rdv.0, &dp.1 + &rdv.1)])
}
/// Exact (sin^2 of the angle between L and the wall of corner j, kappa_j^2 = max_k |v_k|^2 / |v_j|^2).
fn nondeg(v: &[Pt], edges: [usize; 4], j: usize) -> Option<(Q, Q)> {
    let n = v.len();
    let vel = trace_exact(v, edges, j)?;
    let u = qsub(&v[(edges[j] + 1) % n], &v[edges[j]]);
    let vv = qdot(&vel[j], &vel[j]);
    if vv.is_zero() { return None }
    let c = qcross(&vel[j], &u);
    let sin2 = &c * &c / (&vv * qdot(&u, &u));
    let mut k2 = Q::zero();
    for k in 0..4 { if k != j { k2 = k2.max(qdot(&vel[k], &vel[k]) / &vv) } }
    Some((sin2, k2))
}
// ---------------------------------------------------------------- g = rho certificate (copied unchanged from sqrt2n.rs)
mod cert {
    use doorways::exact::{Pt, Q};
    use num_traits::{Signed, Zero, One};
    fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
    fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
    fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
    fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
    fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + (&b.0 - &a.0) * t, &a.1 + (&b.1 - &a.1) * t) }
    fn pseg(p: &Pt, a: &Pt, b: &Pt) -> Q {
        let d = sub(b, a);
        let dd = dot(&d, &d);
        if dd.is_zero() { return d2(p, a); }
        let mut t = dot(&sub(p, a), &d) / dd;
        if t.is_negative() { t = Q::zero(); }
        if t > Q::one() { t = Q::one(); }
        d2(p, &lerp(a, b, &t))
    }
    fn proper_cross(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
        let o = |p: &Pt, q: &Pt, r: &Pt| cross(&sub(q, p), &sub(r, p));
        let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
        ((d1.is_positive() && d2.is_negative()) || (d1.is_negative() && d2.is_positive()))
            && ((d3.is_positive() && d4.is_negative()) || (d3.is_negative() && d4.is_positive()))
    }
    fn segseg(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
        if proper_cross(a, b, c, d) { return Q::zero(); }
        pseg(a, c, d).min(pseg(b, c, d)).min(pseg(c, a, b)).min(pseg(d, a, b))
    }
    #[derive(Clone, Copy, PartialEq)]
    enum St { In, Out, Unk }
    fn count(v: &[Pt], e: usize, a0: &Pt, a1: &Pt, lo2: &Q, hi2: &Q) -> Option<usize> {
        let n = v.len();
        let st: Vec<St> = (0..n)
            .map(|i| {
                let mx = d2(a0, &v[i]).max(d2(a1, &v[i]));
                let mn = pseg(&v[i], a0, a1);
                if &mx < lo2 { St::In } else if &mn > hi2 { St::Out } else { St::Unk }
            })
            .collect();
        let increasing = |i: usize, j: usize| -> bool {
            let d = sub(&v[j], &v[i]);
            dot(&sub(&v[i], a0), &d).is_positive() && dot(&sub(&v[i], a1), &d).is_positive()
        };
        let (_p_own, q_own) = (e, (e + 1) % n);
        let mut total = 0usize;
        let order: Vec<usize> = (0..n).map(|k| (q_own + k) % n).collect();
        let mut seq: Vec<(St, Option<usize>)> = Vec::with_capacity(n + 2);
        seq.push((St::In, None));
        for &i in &order { seq.push((st[i], Some(i))); }
        seq.push((St::In, None));
        let m = seq.len();
        let mut k = 0;
        while k + 1 < m {
            let (s0, i0) = seq[k];
            let (s1, i1) = seq[k + 1];
            match (s0, s1) {
                (St::In, St::In) => {}
                (St::In, St::Out) | (St::Out, St::In) => total += 1,
                (St::Out, St::Out) => {
                    let (i, j) = (i0?, i1?);
                    if &segseg(a0, a1, &v[i], &v[j]) <= hi2 { return None; }
                }
                (_, St::Unk) => {
                    if k + 2 >= m { return None; }
                    let (s2, i2) = seq[k + 2];
                    let mid = i1?;
                    let ok = match (s0, s2) {
                        (St::In, St::Out) => match i2 { Some(j) => increasing(mid, j), None => false },
                        (St::Out, St::In) => match i0 { Some(i) => increasing(mid, i), None => false },
                        _ => false,
                    };
                    if !ok { return None; }
                    total += 1;
                    k += 2;
                    continue;
                }
                (St::Unk, _) => return None,
            }
            k += 1;
        }
        Some(total)
    }
    pub fn certify(v: &[Pt], r_lo: &Q, r_hi: &Q, max_depth: usize) -> Result<(usize, usize), String> {
        let n = v.len();
        let (lo2, hi2) = (r_lo * r_lo, r_hi * r_hi);
        let two = Q::from_integer(2.into());
        let mut pieces = 0usize;
        let mut deepest = 0usize;
        for e in 0..n {
            let (p, q) = (v[e].clone(), v[(e + 1) % n].clone());
            let mut stack: Vec<(Q, Q, usize)> = vec![(Q::zero(), Q::one(), 0)];
            while let Some((t0, t1, depth)) = stack.pop() {
                let (a0, a1) = (lerp(&p, &q, &t0), lerp(&p, &q, &t1));
                match count(v, e, &a0, &a1, &lo2, &hi2) {
                    Some(2) => { pieces += 1; deepest = deepest.max(depth); }
                    Some(c) => return Err(format!("side {e}, parameter [{:.9}, {:.9}]: the circles meet the polygon in {c} points, not 2", doorways::exact::f(&t0), doorways::exact::f(&t1))),
                    None => {
                        if depth >= max_depth { return Err(format!("side {e}, parameter [{:.12}, {:.12}]: undecided at depth {depth}", doorways::exact::f(&t0), doorways::exact::f(&t1))); }
                        let tm = (&t0 + &t1) / &two;
                        stack.push((t0, tm.clone(), depth + 1));
                        stack.push((tm, t1, depth + 1));
                    }
                }
            }
        }
        Ok((pieces, deepest))
    }
}
/// g = rho PROVED for the enclosure of the report (true), or not proved (false).
fn g_equals_rho(v: &[Pt], r: &Rep, depth: usize) -> Result<(usize, usize), String> {
    let r_lo = exact::sqrt_down(&r.lo2);
    let r_hi = exact::sqrt_up(&r.hi2);
    cert::certify(v, &r_lo, &r_hi, depth)
}
type V2 = (f64, f64);
fn fl(v: &[Pt]) -> Vec<V2> { v.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect() }
fn fenc(v: &[V2], dec: usize) -> String { v.iter().map(|p| format!("{:.*},{:.*}", dec, p.0, dec, p.1)).collect::<Vec<_>>().join(";") }
fn add(q: V2, d: V2, s: f64) -> V2 { (q.0 + d.0 * s, q.1 + d.1 * s) }
fn rotd(d: V2, deg: f64) -> V2 { let a = deg.to_radians(); (d.0 * a.cos() - d.1 * a.sin(), d.0 * a.sin() + d.1 * a.cos()) }
fn unit(d: V2) -> V2 { let l = (d.0 * d.0 + d.1 * d.1).sqrt(); (d.0 / l, d.1 / l) }

// ================================================================ new code (roombreak3)

/// Rendering, rounded DOWN, of the proved lower bound sqrt_down(x2) / sqrt_up(hi2) of sqrt(x2)/rho.
fn lo_ratio(x2: &Q, hi2: &Q) -> f64 {
    let x = exact::f(&(exact::sqrt_down(x2) / exact::sqrt_up(hi2)));
    ((x * 1e5).floor() - 1.0).max(0.0) / 1e5
}
/// One direction: +1 a rho-large square is PROVED, -1 PROVED that there is none (complete list, every comparison decided), 0 undecided.
fn dir_state(nlarge: usize, nund: usize, fam: usize) -> i32 { if nlarge > 0 { 1 } else if nund > 0 || fam > 0 { 0 } else { -1 } }
fn verdict_text(sf: i32, sb: i32) -> &'static str {
    match (sf, sb) { (1, 1) => "holds", (-1, -1) => "BROKEN both directions", (-1, _) => "BROKEN forward", (_, -1) => "BROKEN backward", _ => "UNDECIDED" }
}
struct Ev { n: usize, nsq: usize, fam: usize, ncyc: usize, nbig: usize, nbig_und: usize, nbig_m4: usize, nf: usize, nb: usize, uf: usize, ub: usize, mf: Q, mb: Q, phi_f: f64, phi_b: f64, car_nm: usize, car_side: f64, car_edges: [usize; 4], lo2: Q, hi2: Q, verdict: &'static str, rep: Rep }
/// Exact evaluation of a simple polygon v; flag[b] = the edge starting at vertex b is a wall of M.
fn evaluate(v: &[Pt], flag: &[bool], eps: &Q) -> Result<Ev, String> {
    let r = report(v, flag, eps)?;
    if !r.simple { return Err("not simple".into()) }
    let (mut ncyc, mut nbig, mut nbig_und, mut nbig_m4, mut nf, mut nb, mut uf, mut ub) = (0, 0, 0, 0, 0, 0, 0, 0);
    let (mut mf, mut mb, mut best) = (Q::zero(), Q::zero(), Q::zero());
    let (mut car_nm, mut car_side, mut car_edges) = (0usize, 0.0f64, [0usize; 4]);
    let mut first = true;
    for s in r.sq.iter().filter(|s| s.cyclic) {
        ncyc += 1;
        match rst(&s.side2, &r, 1, 2) { 1 => { nbig += 1; if s.nm == 4 { nbig_m4 += 1 } } 0 => nbig_und += 1, _ => {} }
        match rst(&s.tf, &r, 1, 1) { 1 => nf += 1, 0 => uf += 1, _ => {} }
        match rst(&s.tb, &r, 1, 1) { 1 => nb += 1, 0 => ub += 1, _ => {} }
        let m = s.tf.clone().min(s.tb.clone());
        if first || m > best { best = m; car_nm = s.nm; car_side = lo_ratio(&s.side2, &r.hi2); car_edges = s.edges; first = false }
        mf = mf.max(s.tf.clone());
        mb = mb.max(s.tb.clone());
    }
    let verdict = verdict_text(dir_state(nf, uf, r.fam), dir_state(nb, ub, r.fam));
    Ok(Ev { n: r.n, nsq: r.nsq, fam: r.fam, ncyc, nbig, nbig_und, nbig_m4, nf, nb, uf, ub, phi_f: lo_ratio(&mf, &r.hi2), phi_b: lo_ratio(&mb, &r.hi2), mf, mb, car_nm, car_side, car_edges, lo2: r.lo2.clone(), hi2: r.hi2.clone(), verdict, rep: r })
}

/// A rational point strictly inside M (exact test), as deep as a 60 x 60 grid finds.
fn inner_point(m: &[Pt]) -> Result<Pt, String> {
    let f = fl(m);
    let (mut x0, mut x1, mut y0, mut y1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY);
    for p in &f { x0 = x0.min(p.0); x1 = x1.max(p.0); y0 = y0.min(p.1); y1 = y1.max(p.1) }
    let mut best: Option<(Q, Pt)> = None;
    for i in 1..60 { for j in 1..60 {
        let c = (rat(x0 + (x1 - x0) * i as f64 / 60.0)?, rat(y0 + (y1 - y0) * j as f64 / 60.0)?);
        if exact::inside(m, &c) { let d = exact::bd2(m, &c); if best.as_ref().map_or(true, |b| d > b.0) { best = Some((d, c)) } }
    } }
    best.map(|b| b.1).ok_or_else(|| "no inner point".into())
}
/// EXACT membership test.  P = M[0..=e], a, alpha (at least one vertex), b, M[e+1..]; bi = index of b.
/// Checked: (1) P is simple and counter-clockwise; (2) the vertices of P outside e+1..=bi are those of M, and
/// a, b are points of the open side e of M with a before b; (3) every vertex of alpha is strictly outside M
/// (not inside, not on the boundary), the first and last edges of alpha are not on the line of the door, and no
/// other edge of alpha touches the closed door; (4) the inner point c of M is strictly inside P.
/// By (1) alpha does not touch the walls, by (3) its open part does not touch the door, so it does not meet the
/// boundary of M and lies in the open outside of M (one vertex does).  Then no point of P is in the open inside
/// of M, which is connected and contains c, a point inside P by (4): the inside of M lies inside P.  (Without
/// (4) the arc could run round M: the wrap-round attachment of referee-room-square.md.)
fn in_class(m: &[Pt], p: &[Pt], e: usize, bi: usize, c_in: &Pt) -> Result<(), String> {
    let (n, np) = (m.len(), p.len());
    if bi < e + 3 || bi >= np || np != n + (bi - e) { return Err("structure".into()) }
    if !exact::is_simple(p) { return Err("not simple".into()) }
    if !exact::area2(p).is_positive() { return Err("not counter-clockwise".into()) }
    if (0..=e).any(|k| p[k] != m[k]) || (e + 1..n).any(|k| p[bi + k - e] != m[k]) { return Err("walls are not those of M".into()) }
    let (a, b) = (&p[e + 1], &p[bi]);
    let (ta, tb) = (param(m, a, e), param(m, b, e));
    if !on_seg(a, &m[e], &m[(e + 1) % n]) || !on_seg(b, &m[e], &m[(e + 1) % n]) || !ta.is_positive() || ta >= tb || tb >= Q::one() { return Err("jambs not on the open side in order".into()) }
    for k in e + 2..bi { if exact::inside(m, &p[k]) || exact::bd2(m, &p[k]).is_zero() { return Err("a vertex of alpha is in closed M".into()) } }
    let ab = sub(b, a);
    if cross(&ab, &sub(&p[e + 2], a)).is_zero() || cross(&ab, &sub(&p[bi - 1], a)).is_zero() { return Err("alpha leaves along the door line".into()) }
    for k in e + 2..bi - 1 { if exact::segments_cross(&p[k], &p[k + 1], a, b) { return Err("alpha touches the door".into()) } }
    if !exact::inside(p, c_in) { return Err("the inside of M is not inside P (wrap-round)".into()) }
    Ok(())
}

#[derive(Clone)]
struct Door { e: usize, ta: Q, tb: Q, a: Pt, b: Pt, has: bool }
/// Door on side e of M: jambs at rational parameters (12 decimals), centred at the corner y where it fits,
/// otherwise shifted so that it stays in the open side and still contains y.  EXACT: 0 < ta < tb < 1,
/// width^2 * den^2 <= rho_lo^2, and has = (ta < t_y < tb).  None if the side is too short.
fn make_door(m: &[Pt], e: usize, y: &Pt, den: i64, lo2: &Q) -> Option<Door> {
    let n = m.len();
    let d = sub(&m[(e + 1) % n], &m[e]);
    let t = param(m, y, e);
    let tf = exact::f(&t);
    let len = exact::f(&dot(&d, &d)).sqrt();
    let h = 0.999 * exact::f(lo2).sqrt() / (2.0 * den as f64 * len);
    let (mut a, mut b) = (tf - h, tf + h);
    if a <= 0.0 { a = tf / 2.0; b = a + 2.0 * h }
    if b >= 1.0 { b = (1.0 + tf) / 2.0; a = b - 2.0 * h }
    if a <= 0.0 { return None }
    let (ta, tb) = (exact::parse_q(&format!("{a:.12}")).ok()?, exact::parse_q(&format!("{b:.12}")).ok()?);
    if !ta.is_positive() || ta >= tb || tb >= Q::one() { return None }
    let w = &tb - &ta;
    if &w * &w * dot(&d, &d) * qi(den * den) > *lo2 { return None }
    let pa = (&m[e].0 + &ta * &d.0, &m[e].1 + &ta * &d.1);
    let pb = (&m[e].0 + &tb * &d.0, &m[e].1 + &tb * &d.1);
    let has = ta < t && t < tb;
    Some(Door { e, ta, tb, a: pa, b: pb, has })
}
/// The corridor builder of roombreak2 (`attach2`), with the jambs a, b given (floating-point proposal of the
/// vertices of alpha only): centre line from the door midpoint along segs[0], segs[1], ..., walls parallel to
/// it and mitred, width (door) * sin(angle to the wall); dead end, or a skewed chamber of side `chamber`.
fn attach3(a: V2, b: V2, segs: &[(V2, f64)], chamber: Option<f64>) -> Option<Vec<V2>> {
    let w = (b.0 - a.0).hypot(b.1 - a.1);
    if segs.is_empty() || w <= 0.0 { return None }
    let u = ((b.0 - a.0) / w, (b.1 - a.1) / w);
    let nrm = (u.1, -u.0);
    let d1 = unit(segs[0].0);
    let s1 = d1.0 * nrm.0 + d1.1 * nrm.1;
    if s1 < 0.002 { return None }
    let h = w * s1;
    let m = segs.len();
    let left = |d: V2| (-d.1, d.0);
    let mut c = add(a, u, w / 2.0);
    let (mut wa, mut wb): (Vec<V2>, Vec<V2>) = (Vec::new(), Vec::new());
    for i in 0..m {
        let d = unit(segs[i].0);
        c = add(c, d, segs[i].1);
        let ni = left(d);
        if i + 1 < m {
            let nn = left(unit(segs[i + 1].0));
            let den = 1.0 + ni.0 * nn.0 + ni.1 * nn.1;
            if den < 0.05 { return None }
            let mt = ((ni.0 + nn.0) / den, (ni.1 + nn.1) / den);
            wa.push(add(c, mt, -h / 2.0));
            wb.push(add(c, mt, h / 2.0));
        } else {
            let (am, bm) = (add(c, ni, -h / 2.0), add(c, ni, h / 2.0));
            match chamber {
                None => { wa.push(am); wb.push(add(bm, d, segs[i].1 * 0.013)); }
                Some(size) => {
                    let cc = (size - h) / 2.0;
                    wa.push(am);
                    wa.push(add(add(am, ni, -cc), d, 0.06 * size));
                    wa.push(add(add(am, ni, -1.09 * cc), d, size));
                    wa.push(add(add(bm, ni, 0.87 * cc), d, 1.11 * size));
                    wa.push(add(add(add(bm, d, segs[i].1 * 0.004), ni, cc), d, -0.03 * size));
                    wb.push(add(bm, d, segs[i].1 * 0.004));
                }
            }
        }
    }
    let mut att: Vec<V2> = wa;
    att.extend(wb.into_iter().rev());
    Some(att)
}
/// Corridor of half-width hw around the polyline tr (tr[0] = the corner y in the door), closed half a
/// half-width beyond its last point (as tracegap::corridor).  Vertices of alpha from a to b.
fn trace_att(tr: &[V2], hw: f64) -> Option<Vec<V2>> {
    let m = tr.len();
    if m < 2 { return None }
    let dir = |a: V2, b: V2| { let l = (b.0 - a.0).hypot(b.1 - a.1); ((b.0 - a.0) / l, (b.1 - a.1) / l) };
    let (mut left, mut right): (Vec<V2>, Vec<V2>) = (Vec::new(), Vec::new());
    for a in 1..m {
        let t0 = dir(tr[a - 1], tr[a]);
        let (off, c) = if a + 1 < m {
            let t1 = dir(tr[a], tr[a + 1]);
            let (n0, n1) = ((-t0.1, t0.0), (-t1.1, t1.0));
            let den = 1.0 + n0.0 * n1.0 + n0.1 * n1.1;
            if den < 0.02 { return None }
            (((n0.0 + n1.0) / den, (n0.1 + n1.1) / den), tr[a])
        } else {
            ((-t0.1, t0.0), (tr[a].0 + 0.5 * hw * t0.0, tr[a].1 + 0.5 * hw * t0.1))
        };
        left.push((c.0 + hw * off.0, c.1 + hw * off.1));
        right.push((c.0 - hw * off.0, c.1 - hw * off.1));
    }
    let mut att = right;
    att.extend(left.into_iter().rev());
    Some(att)
}
/// tracegap::shorter with the door given by its parameter interval [lo, hi] on side ei (not necessarily centred).
fn shorter2(v: &[Pt], p: &Path, start: &X4, ei: usize, lo: &Q, hi: &Q) -> Short {
    let n = v.len();
    let y = corner(start, p.free);
    let d = sub(&v[(ei + 1) % n], &v[ei]);
    let l2 = dot(&d, &d);
    let mut s = Short { fits: true, tj: None, smin2: side2(start), trace: vec![y] };
    for (m, pc) in p.pieces.iter().enumerate() {
        let mut best: Option<(Q, usize)> = None;
        for j in 0..4 {
            if j == p.free || pc.edges[j] != ei { continue }
            let t0 = dot(&sub(&corner(&pc.x0, j), &v[ei]), &d) / &l2;
            let t1 = dot(&corner(&pc.k, j), &d) / &l2;
            let u = if &t0 >= lo && &t0 <= hi { Some(Q::zero()) } else if &t0 < lo && t1.is_positive() { Some((lo - &t0) / &t1) } else if &t0 > hi && t1.is_negative() { Some((hi - &t0) / &t1) } else { None };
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
/// P = M with the exact door and the proposed vertices of alpha (9 decimals, read as rationals).
fn assemble(m: &[Pt], d: &Door, att: &[V2]) -> Result<(Vec<Pt>, Vec<bool>, usize), String> {
    let mut pv: Vec<Pt> = Vec::new();
    let mut flag: Vec<bool> = Vec::new();
    for q in m.iter().take(d.e + 1) { pv.push(q.clone()); flag.push(true) }
    pv.push(d.a.clone()); flag.push(false);
    for q in att { pv.push((rat(q.0)?, rat(q.1)?)); flag.push(false) }
    let bi = pv.len();
    pv.push(d.b.clone()); flag.push(true);
    for q in m.iter().skip(d.e + 1) { pv.push(q.clone()); flag.push(true) }
    Ok((pv, flag, bi))
}
fn flags_by_index(np: usize, e: usize, bi: usize) -> Vec<bool> { (0..np).map(|k| k <= e || k >= bi).collect() }
fn poly_text(pv: &[Pt]) -> String { pv.iter().map(enc).collect::<Vec<_>>().join(";") }
/// A polygon file of this program: line 1 the polygon, line 2 "e bi".
fn load_p(path: &str) -> Result<(Vec<Pt>, usize, usize), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut l = text.lines();
    let pv = exact::parse_poly(l.next().ok_or("empty file")?)?;
    let idx: Vec<usize> = l.next().ok_or("no index line")?.split_whitespace().filter_map(|s| s.parse().ok()).collect();
    if idx.len() != 2 { return Err("index line".into()) }
    Ok((pv, idx[0], idx[1]))
}
const ROW_HEAD: &str = "ROW\tname\tn\tsquares\tfamilies\tcyclic\tcyc_big\tcyc_big_undecided\tcyc_big_4onM\tlarge_f\tlarge_b\tlarge_f_undecided\tlarge_b_undecided\tphi_f (proved lower bound)\tphi_b (proved lower bound)\tcarrier_side/rho\tcarrier_corners_on_M\trho_P/rho_M\tdoor/rho\tdoor_has_corner\tclass\tP has a rho(P)-large cyclic square";
fn row(name: &str, ev: &Ev, rm_lo2: &Q, rm_hi2: &Q, door2: &Q, has: bool) -> String {
    let class = if ev.lo2 > *rm_hi2 { "OUTSIDE (rho(P) > rho(M) proved)" } else { "in class" };
    format!("ROW\t{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.5}\t{:.5}\t{:.5}\t{}\t{:.7}\t{:.5}\t{}\t{}\t{}",
        ev.n, ev.nsq, ev.fam, ev.ncyc, ev.nbig, ev.nbig_und, ev.nbig_m4, ev.nf, ev.nb, ev.uf, ev.ub, ev.phi_f, ev.phi_b, ev.car_side, ev.car_nm,
        (exact::f(&ev.lo2) / exact::f(rm_lo2)).sqrt(), (exact::f(door2) / exact::f(&ev.lo2)).sqrt(), has, class, ev.verdict)
}

fn validate() -> Result<bool, String> {
    let mut ok = true;
    let cd = crate_dir();
    // 1, 2. two filed rows of roombreak2 (results/roombreak2/doors_*.txt), re-evaluated from the filed polygons with eps 1e-4.
    //       (filed phi and carrier side are exact numbers / rho_lo; the same rendering is used for the comparison.)
    let e4 = Q::new(1.into(), 10_000.into());
    for (room, file, want) in [
        ("r13a", "r13a_sq0_c3_w20_tan2p", (17usize, 3usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 2.10719f64, 2.04396f64, 1.42515f64, 4usize)),
        ("r7a", "r7a_sq0_c3_w20_L3", (11, 9, 0, 5, 1, 0, 1, 1, 2.06437, 2.06437, 1.44139, 3)),
    ] {
        let m = load(&format!("{cd}/results/roombreak2/{room}.poly"))?;
        let p = exact::parse_poly(std::fs::read_to_string(format!("{cd}/results/roombreak2/{room}/{file}.poly")).map_err(|e| e.to_string())?.lines().next().unwrap_or(""))?;
        let e = (0..m.len()).find(|&k| p[k] != m[k]).ok_or("no door")? - 1;
        let bi = p.len() - (m.len() - e - 1) - 1;
        let ev = evaluate(&p, &flags_by_index(p.len(), e, bi), &e4)?;
        let rl = exact::f(&ev.lo2).sqrt();
        let (pf, pb) = (exact::f(&ev.mf).sqrt() / rl, exact::f(&ev.mb).sqrt() / rl);
        let cs = ev.rep.sq.iter().filter(|s| s.cyclic).map(|s| (s.tf.clone().min(s.tb.clone()), exact::f(&s.side2).sqrt() / rl)).max_by(|a, b| a.0.cmp(&b.0)).map_or(0.0, |x| x.1);
        let got = (ev.n, ev.nsq, ev.fam, ev.ncyc, ev.nbig, ev.nbig_m4, ev.nf, ev.nb);
        let t = got == (want.0, want.1, want.2, want.3, want.4, want.5, want.6, want.7) && (pf - want.8).abs() < 2e-5 && (pb - want.9).abs() < 2e-5 && (cs - want.10).abs() < 2e-5 && ev.car_nm == want.11 && ev.verdict == "holds"
            && ev.phi_f <= pf && ev.phi_b <= pb && pf - ev.phi_f < 1e-3;
        println!("VALIDATION roombreak2 row {file} (filed: n {} squares {} families {} cyclic {} big {} big-4-on-M {} large {}/{} phi {:.5}/{:.5} carrier {:.5} with {} corners on M, holds): got n {} squares {} families {} cyclic {} big {} big-4-on-M {} large {}/{} phi {pf:.5}/{pb:.5} carrier {cs:.5} with {} corners on M, {}; proved lower bounds of phi {:.5}/{:.5} -> {}",
            want.0, want.1, want.2, want.3, want.4, want.5, want.6, want.7, want.8, want.9, want.10, want.11, got.0, got.1, got.2, got.3, got.4, got.5, got.6, got.7, ev.car_nm, ev.verdict, ev.phi_f, ev.phi_b, if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // 3. the filed square lists of broken1-3 (results/onesq/broken_table.txt): 1 square, no family, cyclic, edges, side/rho, g = rho.
    let e7 = Q::new(1.into(), 10_000_000.into());
    for (name, edges, side, rho) in [("broken1", [3usize, 8, 17, 21], 1.087440695f64, 1.242149148f64), ("broken2", [7, 12, 15, 19], 1.328629370, 1.212784313), ("broken3", [2, 8, 14, 18], 1.207676320, 1.249279207)] {
        let m = load(&format!("{cd}/results/onesq/{name}.poly"))?;
        let ev = evaluate(&m, &vec![true; m.len()], &e7)?;
        let rl = exact::f(&ev.lo2).sqrt();
        let s = ev.rep.sq.first().map_or(0.0, |s| exact::f(&s.side2).sqrt() / rl);
        let g = g_equals_rho(&m, &ev.rep, 40);
        let below = ev.rep.sq.first().map_or(0, |s| rst(&s.side2, &ev.rep, 2, 1));
        let t = ev.nsq == 1 && ev.fam == 0 && ev.ncyc == 1 && ev.rep.sq[0].edges == edges && (s - side).abs() < 2e-9 && (rl - rho).abs() < 2e-9 && g.is_ok() && below == -1 && ev.nbig == 1;
        println!("VALIDATION {name} (filed: 1 square, 0 families, cyclic, edges {edges:?}, side/rho {side:.9}, rho_lo {rho:.9}, side^2 < 2 rho^2 proved, g = rho proved): got {} square(s), {} families, {} cyclic, edges {:?}, side/rho {s:.9}, rho_lo {rl:.9}, side^2 < 2 rho^2 {}, side >= rho/sqrt2 proved {}, g = rho {} -> {}",
            ev.nsq, ev.fam, ev.ncyc, ev.rep.sq.first().map(|s| s.edges), if below == -1 { "PROVED" } else { "not proved" }, ev.nbig == 1, match &g { Ok((p, _)) => format!("PROVED ({p} pieces)"), Err(e) => format!("NOT PROVED ({e})") }, if t { "PASS" } else { "FAIL" });
        ok &= t;
    }
    // 4. the class test and the door, on the triangle (0,0),(6,0),(2,3) (square of side 2 on the base, corner (4/3,0)).
    let m = ccw(exact::parse_poly("0,0;6,0;2,3")?);
    let lo2 = exact::enclose_rho(&m, &e4, 1_000_000)?;
    let c = inner_point(&m)?;
    let y = (Q::new(4.into(), 3.into()), Q::zero());
    let d = make_door(&m, 0, &y, 10, &lo2).ok_or("door")?;
    let w2 = d2(&d.a, &d.b);
    let wr = (exact::f(&w2) / exact::f(&lo2)).sqrt();
    let t_door = d.has && &w2 * qi(100) <= lo2 && wr > 0.0998 && d.a.1.is_zero() && d.b.1.is_zero();
    let dfar = make_door(&m, 0, &(qi(3), Q::zero()), 10, &lo2).ok_or("door")?;
    let a = (exact::f(&d.a.0), exact::f(&d.a.1));
    let b = (exact::f(&d.b.0), exact::f(&d.b.1));
    let good = assemble(&m, &d, &attach3(a, b, &[((0.0, -1.0), 0.05)], Some(0.5)).ok_or("attach")?)?;
    let inward = assemble(&m, &d, &[(4.0 / 3.0, 0.3)])?;
    let wrap = assemble(&m, &d, &[(-1.0, -1.0), (2.0, 5.0), (8.0, -1.0)])?;
    let along = assemble(&m, &d, &[(1.0, 0.0), (1.0, -0.5), (1.6, -0.5)])?;
    let res = [in_class(&m, &good.0, 0, good.2, &c), in_class(&m, &inward.0, 0, inward.2, &c), in_class(&m, &wrap.0, 0, wrap.2, &c), in_class(&m, &along.0, 0, along.2, &c)];
    let t4 = t_door && !dfar.has == false && res[0].is_ok() && res[1].is_err() && res[2].is_err() && !exact::inside(&wrap.0, &c) && exact::inside(&good.0, &c) && res[3].is_err();
    let dfar_has = make_door(&m, 0, &y, 10, &lo2).map_or(false, |dd| { let t3 = param(&m, &(qi(3), Q::zero()), 0); dd.ta < t3 && t3 < dd.tb });
    println!("VALIDATION class test (triangle; door rho/10 at the corner (4/3,0): contains the corner, width/rho {wr:.5} <= 1/10 exactly, jambs on the base; the same door does not contain (3,0): {}): chamber outside: {}; pocket turned into M: {}; arc running round M: {} (and the inner point of M is inside P: chamber true, round M false, exact); arc leaving along the wall: {} -> {}",
        !dfar_has, res[0].as_ref().map_or_else(|e| format!("REJECTED ({e})"), |_| "accepted".into()), res[1].as_ref().map_or_else(|e| format!("rejected ({e})"), |_| "ACCEPTED".into()), res[2].as_ref().map_or_else(|e| format!("rejected ({e})"), |_| "ACCEPTED".into()), res[3].as_ref().map_or_else(|e| format!("rejected ({e})"), |_| "ACCEPTED".into()), if t4 && !dfar_has { "PASS" } else { "FAIL" });
    ok &= t4 && !dfar_has;
    // 5. the three states and the verdict; nonarrow_26b: phi 3.622 both ways (phimin.md), all three squares large.
    let m = load(&format!("{cd}/results/gap/nonarrow_26b.poly"))?;
    let ev = evaluate(&m, &vec![true; m.len()], &Q::new(1.into(), 1_000_000.into()))?;
    let t5 = ev.nsq == 3 && ev.nf == 3 && ev.nb == 3 && (ev.phi_f - 3.622).abs() < 1e-3 && (ev.phi_b - 3.622).abs() < 1e-3 && ev.verdict == "holds"
        && verdict_text(dir_state(0, 0, 0), dir_state(2, 0, 0)) == "BROKEN forward" && verdict_text(dir_state(1, 0, 0), dir_state(0, 0, 0)) == "BROKEN backward" && verdict_text(dir_state(0, 0, 0), dir_state(0, 0, 0)) == "BROKEN both directions"
        && verdict_text(dir_state(0, 1, 0), dir_state(1, 0, 0)) == "UNDECIDED" && verdict_text(dir_state(0, 0, 1), dir_state(0, 0, 1)) == "UNDECIDED" && verdict_text(dir_state(1, 0, 1), dir_state(1, 3, 0)) == "holds";
    println!("VALIDATION verdict (nonarrow_26b: 3 squares, large 3/3, phi 3.622/3.622, holds; the verdict table: none large and list complete -> BROKEN, an undecided comparison or a sliding family -> UNDECIDED): got {} squares, large {}/{}, phi lower bounds {:.4}/{:.4}, {} -> {}", ev.nsq, ev.nf, ev.nb, ev.phi_f, ev.phi_b, ev.verdict, if t5 { "PASS" } else { "FAIL" });
    ok &= t5;
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

#[derive(Clone)]
enum Kind { Corr(Vec<(V2, f64)>, Option<f64>), Pocket(u8), Trace(Vec<V2>, Vec<Pt>, bool) }
struct Job { name: String, door: Door, kind: Kind }
fn doors(arg: &str, name: &str, outdir: &str) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let eps = exact::parse_q(&std::env::var("RB3_EPS").unwrap_or_else(|_| "1/100000".into()))?;
    let m = load(arg)?;
    let n = m.len();
    let evm = evaluate(&m, &vec![true; n], &eps)?;
    let rm = &evm.rep;
    let rho = exact::f(&rm.lo2).sqrt();
    let g = g_equals_rho(&m, rm, 40);
    println!("ROOM {name}: {n} vertices, {} squares, {} families, {} cyclic, {} cyclic of side >= rho/sqrt2, rho in [{:.9}, {:.9}] (eps {eps}), phi {:.5}/{:.5}, g = rho {}", evm.nsq, evm.fam, evm.ncyc, evm.nbig, rho, exact::f(&rm.hi2).sqrt(), evm.phi_f, evm.phi_b, if g.is_ok() { "PROVED" } else { "NOT PROVED" });
    let c_in = inner_point(&m)?;
    let mf = fl(&m);
    std::fs::create_dir_all(outdir).map_err(|e| e.to_string())?;
    let mut jobs: Vec<Job> = Vec::new();
    for (k, s) in rm.sq.iter().enumerate() {
        if !s.cyclic || rst(&s.side2, rm, 1, 2) < 0 { continue }
        for j in 0..4 {
            let e = s.edges[j];
            let ty = param(&m, &s.corners[j], e);
            if !ty.is_positive() || ty >= Q::one() { println!("CORNER sq{k} c{j}: at a vertex, skipped"); continue }
            let (a0, b0) = (mf[e], mf[(e + 1) % n]);
            let u = unit((b0.0 - a0.0, b0.1 - a0.1));
            let nrm = (u.1, -u.0);
            let ld = trace_exact(&m, s.edges, j).map(|vel| (exact::f(&vel[j].0), exact::f(&vel[j].1))).filter(|d| d.0.hypot(d.1) > 0.0).map(unit)
                .map(|d| if d.0 * nrm.0 + d.1 * nrm.1 < 0.0 { (-d.0, -d.1) } else { d });
            let ang = ld.map_or(f64::NAN, |d| (d.0 * nrm.0 + d.1 * nrm.1).asin().to_degrees());
            let sin2 = nondeg(&m, s.edges, j).map(|x| x.0);
            println!("CORNER sq{k} c{j} on side {e} at parameter {:.6} ({:.6},{:.6}); angle between L and the wall {:.3} deg (sin^2 = {} exact)", exact::f(&ty), exact::f(&s.corners[j].0), exact::f(&s.corners[j].1), ang, sin2.map_or("-".into(), |x| format!("{:.6e}", exact::f(&x))));
            let x = from_corners(&s.corners, j, j);
            let path = x.as_ref().map(|x| follow(&m, x, &s.edges, j));
            for den in [10i64, 20, 50] {
                let Some(door) = make_door(&m, e, &s.corners[j], den, &rm.lo2) else { println!("SKIP\t{name}_sq{k}_c{j}_w{den}_*\tthe door does not fit in the side"); continue };
                let mut add_job = |kname: &str, kind: Kind| jobs.push(Job { name: format!("{name}_sq{k}_c{j}_w{den}_{kname}"), door: door.clone(), kind });
                add_job("pocket", Kind::Pocket(0));
                add_job("pocket2", Kind::Pocket(1));
                add_job("chamber", Kind::Corr(vec![(nrm, 0.05 * rho)], Some(0.5 * rho)));
                add_job("bigch1.7", Kind::Corr(vec![(nrm, 0.15 * rho)], Some(1.7 * rho)));
                add_job("bigch1.9", Kind::Corr(vec![(nrm, 0.15 * rho)], Some(1.9 * rho)));
                add_job("N3", Kind::Corr(vec![(nrm, 3.0 * rho)], None));
                add_job("N1ch", Kind::Corr(vec![(nrm, rho)], Some(0.4 * rho)));
                for (sg, sn) in [(1.0, "p"), (-1.0, "m")] {
                    for th in [1.0f64, 2.0, 5.0, 10.0, 30.0, 60.0] {
                        let d = (sg * th.to_radians().cos() * u.0 + th.to_radians().sin() * nrm.0, sg * th.to_radians().cos() * u.1 + th.to_radians().sin() * nrm.1);
                        add_job(&format!("tan{th}{sn}"), Kind::Corr(vec![(d, 3.0 * rho)], None));
                        if th == 5.0 || th == 30.0 { add_job(&format!("tan{th}{sn}ch"), Kind::Corr(vec![(d, 2.0 * rho)], Some(0.4 * rho))); }
                    }
                }
                if let Some(l) = ld {
                    add_job("L3", Kind::Corr(vec![(l, 3.0 * rho)], None));
                    add_job("L1ch", Kind::Corr(vec![(l, rho)], Some(0.4 * rho)));
                    add_job("L4ch", Kind::Corr(vec![(l, 4.0 * rho)], Some(0.4 * rho)));
                    add_job("L1big", Kind::Corr(vec![(l, rho)], Some(1.7 * rho)));
                    add_job("bent2a", Kind::Corr(vec![(l, 0.5 * rho), (rotd(l, 65.0), 2.0 * rho)], None));
                    add_job("bent2b", Kind::Corr(vec![(l, 0.5 * rho), (rotd(l, -65.0), 2.0 * rho)], None));
                    add_job("bent3", Kind::Corr(vec![(l, 0.4 * rho), (rotd(l, 60.0), 0.8 * rho), (rotd(l, -30.0), 2.0 * rho)], None));
                    add_job("bent3ch", Kind::Corr(vec![(l, 0.4 * rho), (rotd(l, -60.0), 0.8 * rho), (rotd(l, 30.0), 2.0 * rho)], Some(0.4 * rho)));
                }
                add_job("bentN", Kind::Corr(vec![(nrm, 0.3 * rho), (rotd(nrm, 80.0), 1.5 * rho), (rotd(nrm, 10.0), rho)], None));
                add_job("bentNb", Kind::Corr(vec![(nrm, 0.3 * rho), (rotd(nrm, -80.0), 1.5 * rho), (rotd(nrm, -10.0), rho)], None));
                for th in [15.0f64, 45.0, 75.0, 105.0, 120.0, 135.0, 150.0, 165.0] {
                    let d = (th.to_radians().cos() * u.0 + th.to_radians().sin() * nrm.0, th.to_radians().cos() * u.1 + th.to_radians().sin() * nrm.1);
                    add_job(&format!("fan{th}"), Kind::Corr(vec![(d, 3.0 * rho)], None));
                    add_job(&format!("fan{th}ch"), Kind::Corr(vec![(d, rho)], Some(0.4 * rho)));
                }
                // the bent corridor along the three-wall trace, up to t_J (first time a wall corner is in the closed door)
                if let (Some(x), Some(p)) = (&x, &path) {
                    let sh = shorter2(&m, p, x, e, &door.ta, &door.tb);
                    let mut tr = sh.trace.clone();
                    let to_tj = sh.tj.is_some();
                    if !to_tj && tr.len() > 2 { tr.pop(); }
                    let mut trf: Vec<V2> = Vec::new();
                    for q in &tr { let c = (exact::f(&q.0), exact::f(&q.1)); if trf.last().map_or(true, |l: &V2| (l.0 - c.0).hypot(l.1 - c.1) > 1e-9) { trf.push(c) } }
                    println!("TRACE sq{k} c{j} w{den}: path of {} pieces ends {}; {}; corridor polyline of {} points", p.pieces.len(), p.end.name(), match &sh.tj { Some((mm, _, jj)) => format!("t_J in piece {mm} (corner {jj} enters the closed door)"), None => "t_J = infinity (no wall corner enters the door): corridor to the last point but one of the trace".into() }, trf.len());
                    // exact: the first segment of the trace polyline that touches or crosses an earlier, non-adjacent one
                    let mut cross_at: Option<usize> = None;
                    'o: for x in 2..tr.len().saturating_sub(1) { for y in 0..x - 1 { if tr[x] != tr[x + 1] && tr[y] != tr[y + 1] && exact::segments_cross(&tr[x], &tr[x + 1], &tr[y], &tr[y + 1]) { cross_at = Some(x); break 'o } } }
                    println!("TRACE sq{k} c{j} w{den}: the trace polyline ({} segments) {}", tr.len() - 1, cross_at.map_or("does not cross itself (exact)".to_string(), |x| format!("crosses itself: segment {x} meets an earlier one (exact); no simple corridor can follow it beyond that segment")));
                    if to_tj || p.end == End::Return { add_job(if to_tj { "trace" } else { "traceT" }, Kind::Trace(trf, tr, to_tj)); }
                }
            }
        }
    }
    println!("{ROW_HEAD}");
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let threads: usize = std::env::var("RB3_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(15);
    let broken = Arc::new(AtomicUsize::new(0));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (jobs, next, m, eps, rm_hi2, rm_lo2, outdir, c_in, broken) = (Arc::clone(&jobs), Arc::clone(&next), m.clone(), eps.clone(), rm.hi2.clone(), rm.lo2.clone(), outdir.to_string(), c_in.clone(), Arc::clone(&broken));
        hs.push(std::thread::spawn(move || loop {
            let i = next.fetch_add(1, Ordering::SeqCst);
            if i >= jobs.len() { break }
            let jb = &jobs[i];
            let d = &jb.door;
            let (a, b) = ((exact::f(&d.a.0), exact::f(&d.a.1)), (exact::f(&d.b.0), exact::f(&d.b.1)));
            let w = (b.0 - a.0).hypot(b.1 - a.1);
            let u = ((b.0 - a.0) / w, (b.1 - a.1) / w);
            let nrm = (u.1, -u.0);
            let mut line = format!("SKIP\t{}\tno simple attachment in five tries", jb.name);
            let mut sc = 1.0f64;
            let tcap: usize = std::env::var("RB3_TRACECAP").ok().and_then(|s| s.parse().ok()).unwrap_or(40);
            let mut tlen = match &jb.kind { Kind::Trace(trf, _, _) => trf.len().min(tcap), _ => 0 };
            let mut used = 0usize;
            for _try in 0..400 {
                if !matches!(jb.kind, Kind::Trace(..)) && _try >= 10 { break }
                let att = match &jb.kind {
                    Kind::Corr(segs, ch) => { let ch2 = ch.map(|c| c * sc); if ch2.is_some_and(|c| c < 1.5 * w) { break } let sg: Vec<(V2, f64)> = segs.iter().map(|s| (s.0, s.1 * sc)).collect(); attach3(a, b, &sg, ch2) }
                    Kind::Pocket(0) => Some(vec![add(add(a, u, w / 2.0), nrm, 0.8 * w * sc)]),
                    Kind::Pocket(_) => Some(vec![add(add(a, u, -0.3 * w * sc), nrm, 1.5 * w * sc), add(add(b, u, 0.4 * w * sc), nrm, 1.7 * w * sc)]),
                    Kind::Trace(trf, _, _) => { if tlen < 2 { break } used = tlen; trace_att(&trf[..tlen], 0.3 * w * sc) }
                };
                let Some(att) = att else { if matches!(jb.kind, Kind::Trace(..)) { tlen -= 1; sc = 1.0; continue } line = format!("SKIP\t{}\tthe builder refuses (direction under 0.115 degrees to the wall, or a fold)", jb.name); break };
                let Ok((pv, flag, bi)) = assemble(&m, d, &att) else { break };
                match in_class(&m, &pv, d.e, bi, &c_in) {
                    Ok(()) => {}
                    Err(e) => { line = format!("SKIP\t{}\tlast try: {e}", jb.name); sc *= 0.5; if matches!(jb.kind, Kind::Trace(..)) && sc < 0.1 { tlen -= 1; sc = 1.0 } continue }
                }
                let ev = match evaluate(&pv, &flag, &eps) { Ok(ev) => ev, Err(e) => { line = format!("SKIP\t{}\t{e}", jb.name); break } };
                let nm = format!("{}{}{}", jb.name, if sc < 1.0 { format!("_x{sc}") } else { String::new() }, if used > 0 { format!("_seg{}", used - 1) } else { String::new() });
                line = row(&nm, &ev, &rm_lo2, &rm_hi2, &d2(&d.a, &d.b), d.has);
                if let Kind::Trace(_, tr, to_tj) = &jb.kind {
                    let np = pv.len();
                    let mut sw = true;
                    for x in 0..used - 1 { for y in 0..np { if !flag[y] && tr[x] != tr[x + 1] && exact::segments_cross(&tr[x], &tr[x + 1], &pv[y], &pv[(y + 1) % np]) { sw = false } } }
                    line += &format!("\tcorridor along the first {} of the {} trace segments {}; that part strictly inside the attachment (exact): {}", used - 1, tr.len() - 1, if *to_tj { "to t_J" } else { "to the last point but one (t_J = infinity)" }, if sw { "yes" } else { "NO" });
                }
                let text = poly_text(&pv);
                let _ = std::fs::write(format!("{outdir}/{}.poly", jb.name), format!("{text}\n{} {bi}\n", d.e));
                if ev.verdict.starts_with("BROKEN") {
                    broken.fetch_add(1, Ordering::SeqCst);
                    println!("ALERT GAP-door {} for {nm} (class: {}): {text}", ev.verdict, if ev.lo2 > rm_hi2 { "OUTSIDE, rho(P) > rho(M) proved" } else { "in class" });
                    let _ = std::fs::write(format!("{outdir}/BROKEN_{}.poly", jb.name), format!("{text}\n{} {bi}\n", d.e));
                }
                break;
            }
            println!("{line}");
        }));
    }
    for h in hs { let _ = h.join(); }
    println!("DONE {} jobs; rows with a BROKEN verdict: {}", jobs.len(), broken.load(Ordering::SeqCst));
    Ok(())
}

fn trace_mode(arg: &str, name: &str) -> Result<(), String> {
    if !tg_validate()? { return Err("tracegap validation failed".into()) }
    if !validate_theta()? { return Err("validation (e) failed".into()) }
    let mut rows = Vec::new();
    run_room(name, load(arg)?, &mut rows)?;
    summary(&rows);
    Ok(())
}

fn check(room_arg: &str, pfile: &str) -> Result<(), String> {
    let eps = exact::parse_q(&std::env::var("RB3_EPS").unwrap_or_else(|_| "1/10000000".into()))?;
    let m = load(room_arg)?;
    let evm = evaluate(&m, &vec![true; m.len()], &eps)?;
    let (pv, e, bi) = load_p(pfile)?;
    let c_in = inner_point(&m)?;
    println!("CHECK {pfile}: {} vertices; eps {eps}", pv.len());
    println!("  polygon {}", poly_text(&pv));
    println!("  simple (exact): {}", exact::is_simple(&pv));
    println!("  class test (walls of M, jambs on the open side, alpha strictly outside M, inside of M inside P; exact): {}", in_class(&m, &pv, e, bi, &c_in).map_or_else(|e| format!("FAILS: {e}"), |_| "passes".into()));
    let flag = flags_by_index(pv.len(), e, bi);
    let ev = evaluate(&pv, &flag, &eps)?;
    let door2 = d2(&pv[e + 1], &pv[bi]);
    println!("  rho(M) in [{:.9}, {:.9}]  rho(P) in [{:.9}, {:.9}]  -> {}", exact::f(&evm.lo2).sqrt(), exact::f(&evm.hi2).sqrt(), exact::f(&ev.lo2).sqrt(), exact::f(&ev.hi2).sqrt(), if ev.lo2 > evm.hi2 { "rho(P) > rho(M) PROVED: outside the class" } else { "the enclosures overlap (rho(P) = rho(M) not excluded, not proved)" });
    println!("  door width/rho {:.6}; width <= rho/10 (exact): {}", (exact::f(&door2) / exact::f(&ev.lo2)).sqrt(), &door2 * qi(100) <= ev.lo2);
    for s in &evm.rep.sq { for j in 0..4 { let t = param(&m, &s.corners[j], s.edges[j]); if s.edges[j] == e { println!("  corner {j} of the square of M (side {:.6} rho) is on the door side at parameter {:.9}; door [{:.9}, {:.9}]; in the open door (exact): {}", lo_ratio(&s.side2, &evm.hi2), exact::f(&t), exact::f(&param(&m, &pv[e + 1], e)), exact::f(&param(&m, &pv[bi], e)), param(&m, &pv[e + 1], e) < t && t < param(&m, &pv[bi], e)) } } }
    println!("  inscribed squares {}  sliding families {} ({})", ev.nsq, ev.fam, if ev.fam == 0 { "list complete" } else { "list NOT proved complete" });
    for (k, s) in ev.rep.sq.iter().enumerate() {
        let st3 = |x: &Q| match rst(x, &ev.rep, 1, 1) { 1 => "LARGE", -1 => "small", _ => "UNDECIDED" };
        if s.cyclic { println!("  #{k} cyclic  side/rho {:.6}  theta_f/rho {:.6} ({})  theta_b/rho {:.6} ({})  corners on M {}  edges {:?}", lo_ratio(&s.side2, &ev.hi2), lo_ratio(&s.tf, &ev.hi2), st3(&s.tf), lo_ratio(&s.tb, &ev.hi2), st3(&s.tb), s.nm, s.edges) }
        else { println!("  #{k} CROSSED side/rho {:.6}  edges {:?}", lo_ratio(&s.side2, &ev.hi2), s.edges) }
    }
    for (dn, pick) in [("forward", 0usize), ("backward", 1), ("both (largest min of the two thresholds)", 2)] {
        let val = |s: &SqRep| match pick { 0 => s.tf.clone(), 1 => s.tb.clone(), _ => s.tf.clone().min(s.tb.clone()) };
        if let Some((k, s)) = ev.rep.sq.iter().enumerate().filter(|x| x.1.cyclic).max_by(|x, y| val(x.1).cmp(&val(y.1))) {
            println!("  CARRIER {dn}: #{k}  side/rho {:.6}  threshold/rho {:.6} (proved lower bound)  corners on walls of M {}  edges {:?}  corners {}", lo_ratio(&s.side2, &ev.hi2), lo_ratio(&val(s), &ev.hi2), s.nm, s.edges, s.corners.iter().map(pt).collect::<Vec<_>>().join(" "));
        }
    }
    println!("  COUNT cyclic {}; of side >= rho/sqrt2 {} (undecided {}); rho-large forward {} (undecided {}), backward {} (undecided {}); large both ways (one square) {}", ev.ncyc, ev.nbig, ev.nbig_und, ev.nf, ev.uf, ev.nb, ev.ub, ev.rep.sq.iter().filter(|s| s.cyclic && rst(&s.tf, &ev.rep, 1, 1) == 1 && rst(&s.tb, &ev.rep, 1, 1) == 1).count());
    println!("{ROW_HEAD}");
    println!("{}", row(pfile.rsplit('/').next().unwrap_or(pfile), &ev, &evm.lo2, &evm.hi2, &door2, true));
    println!("  VERDICT: P has a rho(P)-large cyclic square in both directions: {}", ev.verdict);
    Ok(())
}

// ---------------------------------------------------------------- the search on the attachment (floating point proposes)
fn fsimple(v: &[DVec2]) -> bool {
    let n = v.len();
    let o = |p: DVec2, q: DVec2, r: DVec2| (q - p).perp_dot(r - p);
    for i in 0..n { for j in i + 2..n {
        if i == 0 && j == n - 1 { continue }
        let (a, b, c, d) = (v[i], v[i + 1], v[j], v[(j + 1) % n]);
        let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
        if (d1 > 0.0) != (d2 > 0.0) && (d3 > 0.0) != (d4 > 0.0) { return false }
    } }
    true
}
/// Floating-point guess of min(max theta_f, max theta_b) over cyclic squares (not divided by rho).
fn fp_phi(v: &[DVec2]) -> f64 {
    let n = v.len();
    let (mut mf, mut mb) = (0.0f64, 0.0f64);
    for s in &fp::squares(v) {
        let pos: Vec<f64> = (0..4).map(|j| { let e = s.e[j]; let d = v[(e + 1) % n] - v[e]; e as f64 + ((s.c[j] - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0) }).collect();
        let k: Vec<f64> = (1..4).map(|i| (pos[i] - pos[0]).rem_euclid(n as f64)).collect();
        let y = if k[0] < k[1] && k[1] < k[2] { [0, 1, 2, 3] } else if k[0] > k[1] && k[1] > k[2] { [0, 3, 2, 1] } else { continue };
        let (mut f, mut b) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, bb) = (y[i], y[(i + 3) % 4]);
            let span = (pos[bb] - pos[a]).rem_euclid(n as f64);
            let (mut rf, mut rb) = (s.side, s.side);
            for w in 0..n {
                let kw = (w as f64 - pos[a]).rem_euclid(n as f64);
                if kw > 0.0 && kw < span { rf = rf.max((v[w] - s.c[a]).length()); rb = rb.max((v[w] - s.c[bb]).length()) }
            }
            f = f.min(rf); b = b.min(rb);
        }
        mf = mf.max(f); mb = mb.max(b);
    }
    mf.min(mb)
}
struct SEv { key: Q, ev: Ev }
/// EXACT qualification in the search: class test; no sliding family; every large/small comparison decided;
/// rho(P)_lo <= rho(M)_hi (so rho(P) <= (1 + eps) rho(M)_hi).  key = min(max theta_f^2, max theta_b^2) / rho_hi(P)^2.
fn search_eval(m: &[Pt], pv: &[Pt], e: usize, bi: usize, c_in: &Pt, eps: &Q, rm_hi2: &Q) -> Result<SEv, String> {
    in_class(m, pv, e, bi, c_in)?;
    let ev = evaluate(pv, &flags_by_index(pv.len(), e, bi), eps)?;
    if ev.fam > 0 { return Err("sliding family".into()) }
    if ev.uf > 0 || ev.ub > 0 { return Err("undecided comparison".into()) }
    if ev.lo2 > *rm_hi2 { return Err("rho(P) > rho(M)".into()) }
    let key = ev.mf.clone().min(ev.mb.clone()) / &ev.hi2;
    Ok(SEv { key, ev })
}
fn chain(id: usize, tag: &str, m: &[Pt], start: &(Vec<Pt>, usize, usize), c_in: &Pt, rm_hi2: &Q, secs: f64, seed: u64, outprefix: &str, log: &Mutex<Vec<String>>) {
    let eps = Q::new(1.into(), 10_000.into());
    let (pv0, e, bi0) = (start.0.clone(), start.1, start.2);
    let n = m.len();
    let mut cur = match search_eval(m, &pv0, e, bi0, c_in, &eps, rm_hi2) { Ok(c) => c, Err(er) => { println!("chain {id} ({tag}): start rejected ({er})"); return } };
    let (a, b) = (pv0[e + 1].clone(), pv0[bi0].clone());
    let mfp: Vec<DVec2> = m.iter().map(|p| DVec2::new(exact::f(&p.0), exact::f(&p.1))).collect();
    let (af, bf) = (DVec2::new(exact::f(&a.0), exact::f(&a.1)), DVec2::new(exact::f(&b.0), exact::f(&b.1)));
    let mut att: Vec<DVec2> = pv0[e + 2..bi0].iter().map(|p| DVec2::new(exact::f(&p.0), exact::f(&p.1))).collect();
    let rho = exact::f(rm_hi2).sqrt();
    let cap = att.len().max(10);
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let t0 = std::time::Instant::now();
    let (mut it, mut nex, mut nacc) = (0u64, 0u64, 0u64);
    let ph = |c: &SEv| exact::f(&c.key).sqrt();
    println!("chain {id} ({tag}) start: {} vertices of alpha, phi (lower bound) {:.5}/{:.5}, key {:.6}", att.len(), cur.ev.phi_f, cur.ev.phi_b, ph(&cur));
    let build = |att: &[DVec2]| -> Vec<DVec2> { let mut v: Vec<DVec2> = mfp[..=e].to_vec(); v.push(af); v.extend_from_slice(att); v.push(bf); v.extend_from_slice(&mfp[e + 1..]); v };
    let mut last_pv = pv0.clone();
    let mut best_key = cur.key.clone();
    let _ = std::fs::write(format!("{outprefix}_best_chain{id}.poly"), format!("{}\n{e} {bi0}\n", poly_text(&last_pv)));
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let mut w = att.clone();
        let k = w.len();
        let x = rng.f();
        let mut structural = false;
        if (x < 0.08 || k < 4) && k < cap.max(4) && k < 10 {
            // insert a vertex near an edge of alpha (the edges from a and to b included)
            let i = (rng.f() * (k + 1) as f64) as usize % (k + 1);
            let p0 = if i == 0 { af } else { w[i - 1] };
            let p1 = if i == k { bf } else { w[i] };
            let t = 0.2 + 0.6 * rng.f();
            w.insert(i, p0 + (p1 - p0) * t + DVec2::new(rng.gauss(), rng.gauss()) * 0.02 * rho);
            structural = true;
        } else if x < 0.13 && k > 4 {
            let i = (rng.f() * k as f64) as usize % k;
            w.remove(i);
            structural = true;
        } else {
            let scale = [0.3, 0.1, 0.03, 0.01, 0.003, 0.001][(rng.f() * 6.0) as usize % 6] * rho;
            let kk = 1 + (rng.f() * 2.0) as usize;
            for _ in 0..kk { let i = (rng.f() * k as f64) as usize % k; w[i] += DVec2::new(rng.gauss(), rng.gauss()) * scale; }
        }
        for p in w.iter_mut() { *p = DVec2::new((p.x * 1e6).round() / 1e6, (p.y * 1e6).round() / 1e6) }
        let vf = build(&w);
        if !fsimple(&vf) { continue }
        let fk = fp_phi(&vf) / rho;
        let ck = ph(&cur);
        // RUN-2 FIX: no move may raise the key (the 0.1 per cent allowance of structural moves is gone); the
        // floating-point prefilter lets a structural move through if it keeps the key within 1e-9
        if !(fk < ck * (1.0 - 1e-9) || (structural && fk < ck * (1.0 + 1e-9))) { continue }
        nex += 1;
        let mut pv: Vec<Pt> = m[..=e].to_vec();
        pv.push(a.clone());
        let mut bad = false;
        for p in &w { match (exact::parse_q(&format!("{:.6}", p.x)), exact::parse_q(&format!("{:.6}", p.y))) { (Ok(xx), Ok(yy)) => pv.push((xx, yy)), _ => bad = true } }
        if bad { continue }
        let bi = pv.len();
        pv.push(b.clone());
        pv.extend_from_slice(&m[e + 1..n]);
        let Ok(c) = search_eval(m, &pv, e, bi, c_in, &eps, rm_hi2) else { continue };
        if !rule_accepts(&c.key, &cur.key, structural, false) { continue }
        nacc += 1;
        cur = c;
        att = w;
        last_pv = pv;
        // RUN-2 FIX: the lowest polygon of the chain is saved separately, at once
        if cur.key < best_key { best_key = cur.key.clone(); let _ = std::fs::write(format!("{outprefix}_best_chain{id}.poly"), format!("{}\n{e} {}\n", poly_text(&last_pv), e + 1 + att.len() + 1)); }
        if cur.ev.verdict.starts_with("BROKEN") {
            let text = poly_text(&last_pv);
            println!("ALERT chain {id} ({tag}): GAP-door {} (search eps 1e-4; to be rechecked): {text}", cur.ev.verdict);
            let _ = std::fs::write(format!("{outprefix}_BROKEN_chain{id}.poly"), format!("{text}\n{e} {}\n", e + 1 + att.len() + 1));
            break;
        }
        if nacc % 10 == 0 { println!("TRAJ chain {id} ({tag}) t {:.0} it {it} exact {nex} acc {nacc} alpha {} key {:.6} phi {:.5}/{:.5} cyclic {} large {}/{}", t0.elapsed().as_secs_f64(), att.len(), ph(&cur), cur.ev.phi_f, cur.ev.phi_b, cur.ev.ncyc, cur.ev.nf, cur.ev.nb); }
    }
    let text = poly_text(&last_pv);
    let bi = e + 1 + att.len() + 1;
    let _ = std::fs::write(format!("{outprefix}_chain{id}.poly"), format!("{text}\n{e} {bi}\n"));
    let line = format!("END\tchain {id}\t{tag}\talpha {}\tn {}\tkey {:.6}\tphi_f {:.5}\tphi_b {:.5}\tcyclic {}\tlarge {}/{}\t{}\tit {it} exact {nex} acc {nacc} lowest key {:.6}\t{text}", att.len(), last_pv.len(), ph(&cur), cur.ev.phi_f, cur.ev.phi_b, cur.ev.ncyc, cur.ev.nf, cur.ev.nb, cur.ev.verdict, exact::f(&best_key).sqrt());
    println!("{line}");
    if let Ok(mut l) = log.lock() { l.push(line) }
}
struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn gauss(&mut self) -> f64 { let (a, b) = (self.f().max(1e-12), self.f()); (-2.0 * a.ln()).sqrt() * (2.0 * std::f64::consts::PI * b).cos() }
}
fn search(room_arg: &str, outprefix: &str, secs: f64, chains: usize, starts: &[String]) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let m = load(room_arg)?;
    let evm = evaluate(&m, &vec![true; m.len()], &Q::new(1.into(), 10_000_000.into()))?;
    let c_in = inner_point(&m)?;
    println!("SEARCH room {room_arg}: rho(M) in [{:.9}, {:.9}]; {} chains per start, {secs} s; constraints exact (class test, no sliding family, decided, rho(P)_lo <= rho(M)_hi with eps 1e-4)", exact::f(&evm.lo2).sqrt(), exact::f(&evm.hi2).sqrt(), chains);
    let log = Arc::new(Mutex::new(Vec::new()));
    let mut hs = Vec::new();
    let mut id = 0;
    for s in starts {
        let st = load_p(s)?;
        let tag = s.rsplit('/').next().unwrap_or(s).trim_end_matches(".poly").to_string();
        for c in 0..chains {
            let (m, st, c_in, hi2, log, tag, outprefix) = (m.clone(), (st.0.clone(), st.1, st.2), c_in.clone(), evm.hi2.clone(), Arc::clone(&log), tag.clone(), outprefix.to_string());
            let myid = id;
            hs.push(std::thread::spawn(move || chain(myid, &tag, &m, &st, &c_in, &hi2, secs, 7000 + 13 * myid as u64 + c as u64, &outprefix, &log)));
            id += 1;
        }
    }
    for h in hs { let _ = h.join(); }
    let l = log.lock().map_err(|e| e.to_string())?;
    std::fs::write(format!("{outprefix}_end.txt"), l.join("\n") + "\n").map_err(|e| e.to_string())?;
    Ok(())
}


// ================================================================ run 2 (search2): the starved search, redone
//
// LEVELS of search2.  The OBJECTIVE between two checkpoints is floating point (`fp_detail`, the squares of
// fp::squares).  The CONSTRAINTS are exact at every accepted move: the class test `in_class` (simple, alpha
// strictly outside M, inside of M inside P) and "rho(P) > rho(M) is not proved by the exact witness" (a cheap
// exact lower bound of rho(P)).  At every CHECKPOINT the polygon is evaluated exactly (complete list of squares,
// no sliding family, every comparison decided, rho(P)_lo <= rho(M)_hi with eps 1e-4, exact thresholds); if the
// exact thresholds differ from the floating-point ones by more than 1e-6 (relative), or the polygon does not
// qualify, the chain goes back to its last good checkpoint.  Only exactly evaluated polygons are saved or
// reported.  The lowest exact polygon of each chain is saved separately at once.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Obj { F, B, Max, Min }
impl Obj {
    fn parse(s: &str) -> Result<Obj, String> { match s { "f" => Ok(Obj::F), "b" => Ok(Obj::B), "max" => Ok(Obj::Max), "min" => Ok(Obj::Min), _ => Err(format!("objective {s}")) } }
    fn name(self) -> &'static str { match self { Obj::F => "f", Obj::B => "b", Obj::Max => "max", Obj::Min => "min" } }
    fn fkey(self, mf: f64, mb: f64) -> f64 { match self { Obj::F => mf, Obj::B => mb, Obj::Max => mf.max(mb), Obj::Min => mf.min(mb) } }
    fn qkey(self, mf: &Q, mb: &Q) -> Q { match self { Obj::F => mf.clone(), Obj::B => mb.clone(), Obj::Max => mf.clone().max(mb.clone()), Obj::Min => mf.clone().min(mb.clone()) } }
}
/// The acceptance rule of both searches (the fix of run 2): a move is accepted only if the key does not rise;
/// a non-structural move must lower it strictly, unless `neutral` (search2 only: a plateau step).
fn rule_accepts<T: PartialOrd>(new: &T, cur: &T, structural: bool, neutral: bool) -> bool { new < cur || ((structural || neutral) && new <= cur) }

/// One cyclic square in floating point, with the arc that decides each threshold: base corner and the far
/// vertex of P (None: the side decides).
struct FSq { c: [DVec2; 4], e: [usize; 4], side: f64, tf: f64, tb: f64, fbase: usize, fw: Option<usize>, bbase: usize, bw: Option<usize> }
struct FDet { sq: Vec<FSq>, mf: f64, mb: f64 }
/// Floating-point thresholds of all cyclic squares (same definition as `report`; a PROPOSAL only).
fn fp_detail(v: &[DVec2]) -> FDet {
    let n = v.len();
    let mut out = FDet { sq: Vec::new(), mf: 0.0, mb: 0.0 };
    for s in &fp::squares(v) {
        let pos: Vec<f64> = (0..4).map(|j| { let e = s.e[j]; let d = v[(e + 1) % n] - v[e]; e as f64 + ((s.c[j] - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0) }).collect();
        let k: Vec<f64> = (1..4).map(|i| (pos[i] - pos[0]).rem_euclid(n as f64)).collect();
        let y = if k[0] < k[1] && k[1] < k[2] { [0, 1, 2, 3] } else if k[0] > k[1] && k[1] > k[2] { [0, 3, 2, 1] } else { continue };
        let (mut f, mut b) = (f64::INFINITY, f64::INFINITY);
        let (mut fbase, mut fw, mut bbase, mut bw) = (0usize, None, 0usize, None);
        for i in 0..4 {
            let (a, bb) = (y[i], y[(i + 3) % 4]);
            let span = (pos[bb] - pos[a]).rem_euclid(n as f64);
            let (mut rf, mut rb) = (s.side, s.side);
            let (mut wf, mut wb): (Option<usize>, Option<usize>) = (None, None);
            for w in 0..n {
                let kw = (w as f64 - pos[a]).rem_euclid(n as f64);
                if kw > 0.0 && kw < span {
                    let (df, db) = ((v[w] - s.c[a]).length(), (v[w] - s.c[bb]).length());
                    if df > rf { rf = df; wf = Some(w) }
                    if db > rb { rb = db; wb = Some(w) }
                }
            }
            if rf < f { f = rf; fbase = a; fw = wf }
            if rb < b { b = rb; bbase = bb; bw = wb }
        }
        out.mf = out.mf.max(f); out.mb = out.mb.max(b);
        out.sq.push(FSq { c: s.c, e: s.e, side: s.side, tf: f, tb: b, fbase, fw, bbase, bw });
    }
    out
}
fn finside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]); if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c } }
    c
}
fn fnearest(p: DVec2, a: DVec2, b: DVec2) -> DVec2 { let d = b - a; let t = if d.length_squared() > 0.0 { ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0) } else { 0.0 }; a + d * t }
/// Floating-point guess of the deepest point of P near the attachment (the box of alpha grown by rho): a
/// 24 x 24 grid and a pattern search.  A PROPOSAL: the caller measures its depth exactly.
fn fp_deep(v: &[DVec2], att: &[DVec2], rho: f64) -> Option<DVec2> {
    let n = v.len();
    let depth = |p: DVec2| -> f64 { if !finside(v, p) { return -1.0 } let mut d = f64::INFINITY; for i in 0..n { d = d.min((fnearest(p, v[i], v[(i + 1) % n]) - p).length()) } d };
    let (mut lo, mut hi) = (*att.first()?, *att.first()?);
    for p in att { lo = lo.min(*p); hi = hi.max(*p) }
    lo -= DVec2::splat(rho); hi += DVec2::splat(rho);
    let (mut best, mut bp) = (-1.0f64, lo);
    for i in 0..=24 { for j in 0..=24 { let p = lo + (hi - lo) * DVec2::new(i as f64 / 24.0, j as f64 / 24.0); let d = depth(p); if d > best { best = d; bp = p } } }
    if best < 0.0 { return None }
    let mut step = (hi - lo).max_element() / 24.0;
    while step > 1e-7 * rho {
        let mut moved = false;
        for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] { let p = bp + DVec2::new(dx, dy) * step; let d = depth(p); if d > best { best = d; bp = p; moved = true } }
        if !moved { step *= 0.5 }
    }
    Some(bp)
}
fn dv(p: &Pt) -> DVec2 { DVec2::new(exact::f(&p.0), exact::f(&p.1)) }

/// The three-wall trace of the room square's corner that lies in the open door [ta, tb] of side e, up to t_J
/// (exact, as in `doors`), rendered in floating point and subdivided.  Used only to aim proposals.
fn trace_points(m: &[Pt], evm: &Ev, e: usize, ta: &Q, tb: &Q) -> Vec<DVec2> {
    let mut out = Vec::new();
    for s in evm.rep.sq.iter().filter(|s| s.cyclic) {
        for j in 0..4 {
            if s.edges[j] != e { continue }
            let t = param(m, &s.corners[j], e);
            if !(ta < &t && &t < tb) { continue }
            let Some(x) = from_corners(&s.corners, j, j) else { continue };
            let p = follow(m, &x, &s.edges, j);
            let sh = shorter2(m, &p, &x, e, ta, tb);
            let tr: Vec<DVec2> = sh.trace.iter().map(dv).collect();
            for w in tr.windows(2) { for q in 0..6 { out.push(w[0] + (w[1] - w[0]) * (q as f64 / 6.0)) } }
            if let Some(l) = tr.last() { out.push(*l) }
        }
    }
    out
}

struct S2Job { tag: String, room: String, start: String, obj: Obj, seed: u64 }
struct Good { att: Vec<DVec2>, pv: Vec<Pt>, key: Q, ev: Ev }
fn s2_build_q(m: &[Pt], e: usize, a: &Pt, b: &Pt, w: &[DVec2]) -> Option<(Vec<Pt>, usize)> {
    let mut pv: Vec<Pt> = m[..=e].to_vec();
    pv.push(a.clone());
    for p in w { match (exact::parse_q(&format!("{:.6}", p.x)), exact::parse_q(&format!("{:.6}", p.y))) { (Ok(xx), Ok(yy)) => pv.push((xx, yy)), _ => return None } }
    let bi = pv.len();
    pv.push(b.clone());
    pv.extend_from_slice(&m[e + 1..]);
    Some((pv, bi))
}
/// Exact evaluation at a checkpoint: qualification and key (objective / rho_hi(P)^2).
fn s2_exact(m: &[Pt], pv: &[Pt], e: usize, bi: usize, c_in: &Pt, eps: &Q, rm_hi2: &Q, obj: Obj) -> Result<(Q, Ev), String> {
    in_class(m, pv, e, bi, c_in)?;
    let ev = evaluate(pv, &flags_by_index(pv.len(), e, bi), eps)?;
    if ev.fam > 0 { return Err("sliding family".into()) }
    if ev.uf > 0 || ev.ub > 0 { return Err("undecided comparison".into()) }
    if ev.lo2 > *rm_hi2 { return Err("rho(P) > rho(M) proved".into()) }
    let key = obj.qkey(&ev.mf, &ev.mb) / &ev.hi2;
    Ok((key, ev))
}
fn s2_chain(id: usize, job: &S2Job, m: &[Pt], evm: &Ev, c_in: &Pt, secs: f64, ck_secs: f64, outprefix: &str, log: &Mutex<Vec<String>>, stop: &AtomicUsize) {
    let eps = Q::new(1.into(), 10_000.into());
    let eps_w = Q::new(1.into(), 20.into());
    let rm_hi2 = &evm.hi2;
    let tag = format!("{}[{}]", job.tag, job.obj.name());
    let (pv0, e, bi0) = match load_p(&job.start) { Ok(x) => x, Err(er) => { println!("chain {id} ({tag}): {er}"); return } };
    let n = m.len();
    let (a, b) = (pv0[e + 1].clone(), pv0[bi0].clone());
    let mfp: Vec<DVec2> = m.iter().map(dv).collect();
    let (af, bf) = (dv(&a), dv(&b));
    let rho = exact::f(rm_hi2).sqrt();
    let obj = job.obj;
    let build = |att: &[DVec2]| -> Vec<DVec2> { let mut v: Vec<DVec2> = mfp[..=e].to_vec(); v.push(af); v.extend_from_slice(att); v.push(bf); v.extend_from_slice(&mfp[e + 1..]); v };
    let round6 = |w: &mut Vec<DVec2>| for p in w.iter_mut() { *p = DVec2::new((p.x * 1e6).round() / 1e6, (p.y * 1e6).round() / 1e6) };
    let mut att: Vec<DVec2> = pv0[e + 2..bi0].iter().map(dv).collect();
    round6(&mut att);
    let mut rng = Rng(job.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    const KMAX: usize = 14;
    const KMIN: usize = 4;
    let neutral_p: f64 = std::env::var("RB3_NEUTRAL").ok().and_then(|s| s.parse().ok()).unwrap_or(0.1);
    // starts with more than 14 vertices of alpha: greedy deletion (floating-point key, exact class test)
    let k_start = att.len();
    while att.len() > KMAX {
        let mut cands: Vec<(f64, usize)> = Vec::new();
        for i in 0..att.len() { let mut w = att.clone(); w.remove(i); let vf = build(&w); if fsimple(&vf) { let d = fp_detail(&vf); cands.push((obj.fkey(d.mf, d.mb), i)) } }
        cands.sort_by(|x, y| x.0.total_cmp(&y.0));
        let mut done = false;
        for (_, i) in cands { let mut w = att.clone(); w.remove(i); if let Some((pv, bi)) = s2_build_q(m, e, &a, &b, &w) { if in_class(m, &pv, e, bi, c_in).is_ok() { att = w; done = true; break } } }
        if !done { println!("chain {id} ({tag}): cannot reduce alpha below {} vertices", att.len()); return }
    }
    let Some((pv, bi)) = s2_build_q(m, e, &a, &b, &att) else { return };
    let (key0, ev0) = match s2_exact(m, &pv, e, bi, c_in, &eps, rm_hi2, obj) { Ok(x) => x, Err(er) => { println!("chain {id} ({tag}): start rejected ({er})"); return } };
    let trace = trace_points(m, evm, e, &param(m, &a, e), &param(m, &b, e));
    let ph = |k: &Q| lo_ratio_key(k);
    println!("chain {id} ({tag}) start: alpha {} vertices (file: {k_start}), phi (lower bounds) {:.5}/{:.5}, key {:.5}, cyclic {}, large {}/{}, trace points {}", att.len(), ev0.phi_f, ev0.phi_b, ph(&key0), ev0.ncyc, ev0.nf, ev0.nb, trace.len());
    let mut good = Good { att: att.clone(), pv: pv.clone(), key: key0.clone(), ev: ev0 };
    let mut best_key = key0;
    let mut best_text = format!("{}\n{e} {bi}\n", poly_text(&pv));
    let s2_line = |k: usize, n: usize, key: &Q, ev: &Ev| format!("alpha {k} n {n} key {:.5} phi_f {:.5} phi_b {:.5} cyclic {} large {}/{} carrier side {:.5} on M {} {}", lo_ratio_key(key), ev.phi_f, ev.phi_b, ev.ncyc, ev.nf, ev.nb, ev.car_side, ev.car_nm, ev.verdict);
    let mut best_line = s2_line(att.len(), pv.len(), &best_key, &good.ev);
    let _ = std::fs::write(format!("{outprefix}_{}_{}_c{id}_best.poly", job.tag, obj.name()), &best_text);
    let mut det = fp_detail(&build(&att));
    let mut fk = obj.fkey(det.mf, det.mb);
    let mut cur_pv = pv;
    let t0 = std::time::Instant::now();
    let mut t_ck = 0.0f64;
    let (mut it, mut nfp, mut nacc, mut nck, mut nrev, mut ncnt, mut changed) = (0u64, 0u64, 0u64, 1u64, 0u64, 0u64, false);
    let mut moves_acc = [0u64; 7];
    let mut nrho = 0u64;
    let mut broken = false;
    loop {
        let t = t0.elapsed().as_secs_f64();
        let over = t >= secs || stop.load(Ordering::SeqCst) > 0;
        if changed && (over || t - t_ck >= ck_secs || fk < rho) {
            // CHECKPOINT: exact evaluation of the current polygon
            nck += 1;
            t_ck = t0.elapsed().as_secs_f64();
            let bi = e + 1 + att.len() + 1;
            let res = s2_exact(m, &cur_pv, e, bi, c_in, &eps, rm_hi2, obj);
            let agree = |ev: &Ev| { let (xf, xb) = (exact::f(&ev.mf).sqrt(), exact::f(&ev.mb).sqrt()); (xf - det.mf).abs() <= 1e-6 * xf && (xb - det.mb).abs() <= 1e-6 * xb };
            match res {
                Ok((key, ev)) if agree(&ev) => {
                    if ev.ncyc != det.sq.len() { ncnt += 1 }
                    let line = s2_line(att.len(), cur_pv.len(), &key, &ev);
                    println!("CKPT chain {id} ({tag}) t {:.0} proposals {it} fp {nfp} accepted {nacc} exact {nck} reverts {nrev} | {line}", t_ck);
                    if ev.verdict.starts_with("BROKEN") {
                        let text = poly_text(&cur_pv);
                        println!("ALERT chain {id} ({tag}): GAP-door {} (search eps 1e-4; to be rechecked): {text}", ev.verdict);
                        let _ = std::fs::write(format!("{outprefix}_BROKEN_{}_{}_c{id}.poly", job.tag, obj.name()), format!("{text}\n{e} {bi}\n"));
                        stop.fetch_add(1, Ordering::SeqCst);
                        broken = true;
                    }
                    if key < best_key {
                        best_key = key.clone(); best_text = format!("{}\n{e} {bi}\n", poly_text(&cur_pv)); best_line = line.clone();
                        let _ = std::fs::write(format!("{outprefix}_{}_{}_c{id}_best.poly", job.tag, obj.name()), &best_text);
                    }
                    good = Good { att: att.clone(), pv: cur_pv.clone(), key, ev };
                }
                other => {
                    nrev += 1;
                    let why = match &other { Ok((_, ev)) => format!("floating-point thresholds {:.9}/{:.9} against exact {:.9}/{:.9}", det.mf, det.mb, exact::f(&ev.mf).sqrt(), exact::f(&ev.mb).sqrt()), Err(er) => er.clone() };
                    println!("REVERT chain {id} ({tag}) t {:.0}: {why}; back to the last good checkpoint", t_ck);
                    att = good.att.clone(); cur_pv = good.pv.clone();
                    det = fp_detail(&build(&att)); fk = obj.fkey(det.mf, det.mb);
                }
            }
            changed = false;
        }
        if over || broken { break }
        it += 1;
        let mut w = att.clone();
        let k = w.len();
        let x = rng.f();
        let mut structural = false;
        // the carrier in the direction of the objective (sometimes the runner-up)
        let use_f = match obj { Obj::F => true, Obj::B => false, Obj::Max => det.mf >= det.mb, Obj::Min => det.mf <= det.mb };
        let mut ord: Vec<usize> = (0..det.sq.len()).collect();
        ord.sort_by(|&p, &q| { let (tp, tq) = if use_f { (det.sq[p].tf, det.sq[q].tf) } else { (det.sq[p].tb, det.sq[q].tb) }; tq.total_cmp(&tp) });
        let car = if ord.len() > 1 && rng.f() < 0.2 { Some(&det.sq[ord[1]]) } else { ord.first().map(|&i| &det.sq[i]) };
        let is_alpha_v = |wv: usize| wv >= e + 2 && wv < e + 2 + k;
        let is_alpha_e = |ed: usize| ed >= e + 1 && ed <= e + 1 + k;
        let scale = [0.3, 0.1, 0.03, 0.01, 0.003, 0.001][(rng.f() * 6.0) as usize % 6] * rho;
        let mut kind = 6usize;
        let mut done = false;
        if (x < 0.06 || k < KMIN) && k < KMAX {
            let i = (rng.f() * (k + 1) as f64) as usize % (k + 1);
            let p0 = if i == 0 { af } else { w[i - 1] };
            let p1 = if i == k { bf } else { w[i] };
            let t = 0.2 + 0.6 * rng.f();
            w.insert(i, p0 + (p1 - p0) * t + DVec2::new(rng.gauss(), rng.gauss()) * 0.02 * rho);
            structural = true; kind = 0; done = true;
        } else if x < 0.10 && k > KMIN {
            let i = (rng.f() * k as f64) as usize % k;
            w.remove(i);
            structural = true; kind = 1; done = true;
        } else if x < 0.30 {
            // PULL: shorten the critical arc of the carrier: its far vertex, if a vertex of alpha, moves towards the base corner
            if let Some(s) = car {
                let (base, far) = if use_f { (s.c[s.fbase], s.fw) } else { (s.c[s.bbase], s.bw) };
                if let Some(wv) = far { if is_alpha_v(wv) { let i = wv - (e + 2); let tt = 0.3 * rng.f() * rng.f(); w[i] = w[i] + (base - w[i]) * tt + DVec2::new(rng.gauss(), rng.gauss()) * 0.002 * rho; kind = 2; done = true } }
            }
        } else if x < 0.42 {
            // CUT: a new vertex of alpha at a corner of the carrier that lies on alpha, pushed in or out
            if let Some(s) = car {
                let on: Vec<usize> = (0..4).filter(|&j| is_alpha_e(s.e[j])).collect();
                if !on.is_empty() {
                    let j = on[(rng.f() * on.len() as f64) as usize % on.len()];
                    let i = s.e[j] - (e + 1);
                    let p0 = if i == 0 { af } else { w[i - 1] };
                    let p1 = if i == k { bf } else { w[i] };
                    let d = (p1 - p0).normalize_or_zero();
                    let nn = DVec2::new(-d.y, d.x);
                    let q = s.c[j] + d * rng.gauss() * 0.3 * scale + nn * rng.gauss() * scale;
                    if k < KMAX { w.insert(i, q); structural = true } else { let i2 = if i == 0 { 0 } else if i == k { k - 1 } else if (w[i - 1] - s.c[j]).length() < (w[i] - s.c[j]).length() { i - 1 } else { i }; w[i2] = q }
                    kind = 3; done = true;
                }
            }
        } else if x < 0.52 {
            // SHIFT: the edge of alpha that carries a corner of the carrier moves along its normal
            if let Some(s) = car {
                let on: Vec<usize> = (0..4).filter(|&j| is_alpha_e(s.e[j])).collect();
                if !on.is_empty() {
                    let j = on[(rng.f() * on.len() as f64) as usize % on.len()];
                    let i = s.e[j] - (e + 1);
                    let p0 = if i == 0 { af } else { w[i - 1] };
                    let p1 = if i == k { bf } else { w[i] };
                    let d = (p1 - p0).normalize_or_zero();
                    let nn = DVec2::new(-d.y, d.x) * rng.gauss() * scale;
                    if i > 0 { w[i - 1] += nn }
                    if i < k { w[i] += nn }
                    kind = 4; done = true;
                }
            }
        } else if x < 0.60 && !trace.is_empty() {
            // SWALLOW: a point of the three-wall trace that is not inside P is taken in
            let vf = build(&w);
            let outp: Vec<DVec2> = trace.iter().copied().filter(|p| !finside(&vf, *p)).collect();
            if !outp.is_empty() {
                let tp = outp[(rng.f() * outp.len() as f64) as usize % outp.len()];
                let (mut bd, mut bi2, mut bq) = (f64::INFINITY, 0usize, tp);
                for i in 0..=k { let p0 = if i == 0 { af } else { w[i - 1] }; let p1 = if i == k { bf } else { w[i] }; let q = fnearest(tp, p0, p1); let dd = (q - tp).length(); if dd < bd { bd = dd; bi2 = i; bq = q } }
                let dir = (tp - bq).normalize_or_zero();
                let q = tp + dir * (0.02 + 0.2 * rng.f()) * rho + DVec2::new(rng.gauss(), rng.gauss()) * 0.01 * rho;
                if k < KMAX { w.insert(bi2, q); structural = true } else { let i2 = if bi2 == 0 { 0 } else if bi2 == k { k - 1 } else if (w[bi2 - 1] - tp).length() < (w[bi2] - tp).length() { bi2 - 1 } else { bi2 }; w[i2] = q }
                kind = 5; done = true;
            }
        }
        if !done {
            let kk = 1 + (rng.f() * 2.0) as usize;
            for _ in 0..kk { let i = (rng.f() * k as f64) as usize % k; w[i] += DVec2::new(rng.gauss(), rng.gauss()) * scale; }
            kind = 6;
        }
        round6(&mut w);
        if w == att { continue }
        let vf = build(&w);
        if !fsimple(&vf) { continue }
        nfp += 1;
        let nd = fp_detail(&vf);
        let nk = obj.fkey(nd.mf, nd.mb);
        let qz = |x: f64| (x / rho * 1e11).round() as i64;
        if !rule_accepts(&qz(nk), &qz(fk), structural, rng.f() < neutral_p) { continue }
        // exact constraints of every accepted move
        let Some((pv, bi)) = s2_build_q(m, e, &a, &b, &w) else { continue };
        if in_class(m, &pv, e, bi, c_in).is_err() { continue }
        // exact witness: a rational point strictly inside P that is deeper than rho(M)_hi proves rho(P) > rho(M)
        if let Some(g) = fp_deep(&vf, &w, rho) { if let (Ok(gx), Ok(gy)) = (rat(g.x), rat(g.y)) { let gp = (gx, gy); if exact::inside(&pv, &gp) && exact::bd2(&pv, &gp) > *rm_hi2 { nrho += 1; continue } } }
        nacc += 1; moves_acc[kind] += 1;
        att = w; det = nd; fk = nk; cur_pv = pv; changed = true;
    }
    let _ = std::fs::write(format!("{outprefix}_{}_{}_c{id}_end.poly", job.tag, obj.name()), format!("{}\n{e} {}\n", poly_text(&good.pv), e + 1 + good.att.len() + 1));
    let line = format!("END\tchain {id}\t{}\tobjective {}\tLOWEST: key {:.5} {}\tLAST GOOD: alpha {} key {:.5} phi_f {:.5} phi_b {:.5} cyclic {} large {}/{} {}\tproposals {it} fp-evaluations {nfp} accepted (exact constraints) {nacc} exact evaluations {nck} reverts {nrev} cyclic-count mismatches {ncnt} rejected by the exact rho witness {nrho}\taccepted by move [insert, delete, pull, cut, shift, swallow, random] {:?}\tLOWEST polygon: {}",
        job.tag, obj.name(), ph(&best_key), best_line, good.att.len(), ph(&good.key), good.ev.phi_f, good.ev.phi_b, good.ev.ncyc, good.ev.nf, good.ev.nb, good.ev.verdict, moves_acc, best_text.lines().next().unwrap_or(""));
    println!("{line}");
    if let Ok(mut l) = log.lock() { l.push(line) }
}
/// Rendering, rounded down, of sqrt of a key (objective^2 / rho_hi^2): a proved lower bound of objective / rho.
fn lo_ratio_key(k: &Q) -> f64 { let x = exact::f(&exact::sqrt_down(k)); ((x * 1e5).floor() - 1.0).max(0.0) / 1e5 }

/// Validation of the run-2 tools: (a) two filed rows of roombreak3 reproduce; (b) the floating-point thresholds
/// agree with the exact ones on filed polygons; (c) the acceptance rule.
fn validate2() -> Result<bool, String> {
    let mut ok = true;
    let cd = crate_dir();
    let e4 = Q::new(1.into(), 10_000.into());
    let e5 = Q::new(1.into(), 100_000.into());
    // (a1) the lowest row of the door table (doors_broken3.txt, eps 1e-5)
    let m3 = load(&format!("{cd}/results/onesq/broken3.poly"))?;
    let evm3 = evaluate(&m3, &vec![true; m3.len()], &e5)?;
    let (pv, e, bi) = load_p(&format!("{cd}/results/roombreak3/broken3/broken3_sq0_c3_w20_trace.poly"))?;
    let ev = evaluate(&pv, &flags_by_index(pv.len(), e, bi), &e5)?;
    let got = row("broken3_sq0_c3_w20_trace_x0.125_seg10", &ev, &evm3.lo2, &evm3.hi2, &d2(&pv[e + 1], &pv[bi]), true);
    let filed = std::fs::read_to_string(format!("{cd}/results/roombreak3/doors_broken3.txt")).map_err(|e| e.to_string())?;
    let fl_ = filed.lines().find(|l| l.starts_with("ROW\tbroken3_sq0_c3_w20_trace_")).unwrap_or("");
    let t = !got.is_empty() && fl_.starts_with(&got);
    println!("VALIDATION2 filed row broken3_sq0_c3_w20_trace (doors_broken3.txt): recomputed row [{}] is the filed row character for character: {} -> {}", got.replace('\t', " "), t, if t { "PASS" } else { "FAIL" });
    ok &= t;
    let d3 = fp_detail(&pv.iter().map(dv).collect::<Vec<_>>());
    let (xf, xb) = (exact::f(&ev.mf).sqrt(), exact::f(&ev.mb).sqrt());
    let t = (xf - d3.mf).abs() <= 1e-6 * xf && (xb - d3.mb).abs() <= 1e-6 * xb && d3.sq.len() == ev.ncyc;
    println!("VALIDATION2 floating-point thresholds on that polygon: max theta_f {:.9} max theta_b {:.9}, {} cyclic squares; exact {:.9} {:.9}, {} cyclic -> {}", d3.mf, d3.mb, d3.sq.len(), xf, xb, ev.ncyc, if t { "PASS" } else { "FAIL" });
    ok &= t;
    // (a2) the lowest end polygon of the first search (search/a2_end.txt chain 2, eps 1e-4)
    let m2 = load(&format!("{cd}/results/onesq/broken2.poly"))?;
    let evm2 = evaluate(&m2, &vec![true; m2.len()], &Q::new(1.into(), 10_000_000.into()))?;
    let c2 = inner_point(&m2)?;
    let (pv, e, bi) = load_p(&format!("{cd}/results/roombreak3/search/a2_chain2.poly"))?;
    let sev = search_eval(&m2, &pv, e, bi, &c2, &e4, &evm2.hi2)?;
    let got = format!("alpha {}\tn {}\tkey {:.6}\tphi_f {:.5}\tphi_b {:.5}\tcyclic {}\tlarge {}/{}\t{}", bi - e - 2, pv.len(), exact::f(&sev.key).sqrt(), sev.ev.phi_f, sev.ev.phi_b, sev.ev.ncyc, sev.ev.nf, sev.ev.nb, sev.ev.verdict);
    let filed = std::fs::read_to_string(format!("{cd}/results/roombreak3/search/a2_end.txt")).map_err(|e| e.to_string())?;
    let t = filed.lines().any(|l| l.starts_with("END\tchain 2\t") && l.contains(&got));
    println!("VALIDATION2 filed end line of search a2 chain 2 (lowest of round three): recomputed [{}] is in the filed line: {} -> {}", got.replace('\t', " "), t, if t { "PASS" } else { "FAIL" });
    ok &= t;
    let d2_ = fp_detail(&pv.iter().map(dv).collect::<Vec<_>>());
    let (xf, xb) = (exact::f(&sev.ev.mf).sqrt(), exact::f(&sev.ev.mb).sqrt());
    let t = (xf - d2_.mf).abs() <= 1e-6 * xf && (xb - d2_.mb).abs() <= 1e-6 * xb && d2_.sq.len() == sev.ev.ncyc;
    println!("VALIDATION2 floating-point thresholds on that polygon: max theta_f {:.9} max theta_b {:.9}, {} cyclic squares; exact {:.9} {:.9}, {} cyclic -> {}", d2_.mf, d2_.mb, d2_.sq.len(), xf, xb, sev.ev.ncyc, if t { "PASS" } else { "FAIL" });
    ok &= t;
    // the key of the min objective is the key of the first search; the objectives f, b, max
    let t = Obj::Min.qkey(&sev.ev.mf, &sev.ev.mb) / &sev.ev.hi2 == sev.key && Obj::F.qkey(&qi(2), &qi(3)) == qi(2) && Obj::B.qkey(&qi(2), &qi(3)) == qi(3) && Obj::Max.qkey(&qi(2), &qi(3)) == qi(3) && Obj::Max.fkey(2.0, 3.0) == 3.0 && Obj::Min.fkey(2.0, 3.0) == 2.0;
    // (c) the rule: no move that raises the key; equality only for a structural (or neutral) move
    let r = rule_accepts(&qi(1), &qi(2), false, false) && !rule_accepts(&qi(2), &qi(2), false, false) && rule_accepts(&qi(2), &qi(2), true, false) && !rule_accepts(&Q::new(2001.into(), 1000.into()), &qi(2), true, false) && !rule_accepts(&Q::new(2001.into(), 1000.into()), &qi(2), false, true) && rule_accepts(&qi(2), &qi(2), false, true);
    println!("VALIDATION2 objectives (f, b, max, min; min = the key of the first search) and the acceptance rule (lower: accepted; equal: only a structural or plateau move; higher by 0.05 per cent: rejected, structural or not) -> {}", if t && r { "PASS" } else { "FAIL" });
    ok &= t && r;
    println!("VALIDATION2 {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}
fn search2(outprefix: &str, secs: f64, ck_secs: f64, jobfile: &str) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    if !validate2()? { return Err("validation2 failed".into()) }
    let text = std::fs::read_to_string(jobfile).map_err(|e| format!("{jobfile}: {e}"))?;
    let mut jobs = Vec::new();
    for l in text.lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        if f.len() < 5 || f[0].starts_with('#') { continue }
        jobs.push(S2Job { tag: f[0].into(), room: f[1].into(), start: f[2].into(), obj: Obj::parse(f[3])?, seed: f[4].parse().map_err(|_| "seed")? });
    }
    let mut rooms: std::collections::BTreeMap<String, Arc<(Vec<Pt>, Ev, Pt)>> = std::collections::BTreeMap::new();
    for j in &jobs {
        if rooms.contains_key(&j.room) { continue }
        let m = load(&j.room)?;
        let evm = evaluate(&m, &vec![true; m.len()], &Q::new(1.into(), 10_000_000.into()))?;
        let c_in = inner_point(&m)?;
        println!("SEARCH2 room {}: {} vertices, {} squares, {} cyclic, rho(M) in [{:.9}, {:.9}], phi of the closed room {:.5}/{:.5}", j.room, m.len(), evm.nsq, evm.ncyc, exact::f(&evm.lo2).sqrt(), exact::f(&evm.hi2).sqrt(), evm.phi_f, evm.phi_b);
        rooms.insert(j.room.clone(), Arc::new((m, evm, c_in)));
    }
    println!("SEARCH2 {} chains, {secs} s, checkpoint every {ck_secs} s; objective floating point between checkpoints; exact at every accepted move: class test, rho(P) > rho(M) not proved by the witness; exact at every checkpoint: complete square list, no sliding family, decided comparisons, rho(P)_lo <= rho(M)_hi (eps 1e-4), thresholds (agreement 1e-6 with the floating point, else revert)", jobs.len());
    let log = Arc::new(Mutex::new(Vec::new()));
    let stop = Arc::new(AtomicUsize::new(0));
    let mut hs = Vec::new();
    for (id, j) in jobs.into_iter().enumerate() {
        let (r, log, stop, outprefix) = (Arc::clone(&rooms[&j.room]), Arc::clone(&log), Arc::clone(&stop), outprefix.to_string());
        hs.push(std::thread::spawn(move || s2_chain(id, &j, &r.0, &r.1, &r.2, secs, ck_secs, &outprefix, &log, &stop)));
    }
    for h in hs { let _ = h.join(); }
    let l = log.lock().map_err(|e| e.to_string())?;
    std::fs::write(format!("{outprefix}_end.txt"), l.join("\n") + "\n").map_err(|e| e.to_string())?;
    println!("SEARCH2 DONE; chains stopped by a BROKEN verdict: {}", stop.load(Ordering::SeqCst));
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; validate2()?; }
        Some("search2") if args.len() >= 5 => search2(&args[1], args[2].parse().map_err(|_| "secs")?, args[3].parse().map_err(|_| "checkpoint secs")?, &args[4])?,
        Some("doors") if args.len() >= 4 => doors(&args[1], &args[2], &args[3])?,
        Some("trace") if args.len() >= 3 => trace_mode(&args[1], &args[2])?,
        Some("check") if args.len() >= 3 => check(&args[1], &args[2])?,
        Some("search") if args.len() >= 6 => search(&args[1], &args[2], args[3].parse().map_err(|_| "secs")?, args[4].parse().map_err(|_| "chains")?, &args[5..])?,
        _ => println!("usage: roombreak3 validate | doors ROOM NAME OUTDIR | trace ROOM NAME | check ROOM P.poly | search ROOM OUTPREFIX SECS CHAINS START.poly ..."),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
