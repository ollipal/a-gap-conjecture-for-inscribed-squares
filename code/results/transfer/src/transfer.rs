//! transfer: the three-corner family of the fixed part of a polygon with one door, for the note
//! drafts/moonshot-transfer-continuation.md (2026-12-02).  New, unreviewed.  All decisions exact
//! (BigRational); decimals are printed renderings only.
//!
//! Setting.  K a simple polygon, d the index of one of its sides [a, b] = [K[d], K[d+1]] (the
//! "door"), H a polygonal arc from a to b (the "pocket"), J = K with the door replaced by H.
//! The fixed part F = K minus the open door.  T = the set of triples (p, q, r) of points of F
//! with r - q = R(p - q), R the quarter turn (three corners of a square, q the middle one); the
//! fourth corner is c = p + r - q.  For three sides (e1, e2, e3) of F the triples form a segment
//! (two linear equations in three parameters; rank 2 is checked, rank < 2 is reported and makes
//! the run UNDECIDED).  The segments are glued at their end configurations (a corner at a
//! vertex).  Along a segment c moves on a line and the squared side is a quadratic polynomial.
//!
//! Computed:
//!  * N_door = number of transversal crossings of c with the open door; N_H = the same with H;
//!    E_R = number of odd-degree nodes of T whose c is strictly inside R, the polygon bounded
//!    by H and the door (if the door crosses its own pocket: the points of odd parity about H u door).  LAW: N_H = N_door + E_R mod 2.
//!  * cross-check with the independent enumeration doorways::exact::inscribed_squares:
//!    N_door = number of squares of K with exactly one corner in the open door;
//!    N_H = number of squares of J with exactly one corner on H minus {a, b}; sides compared.
//!  * for each door crossing: the excursion of T into R (followed until the next crossing of the
//!    door or H, or an end of T), its terminal event, the least and the terminal side.
//!  * phi = least side over all triples with c in the closure of R; eps_R = greatest distance
//!    from a or b to a corner of R.
//! Anything non-transversal (crossing at an end of a segment or at a vertex of H or of the door,
//! parallel overlap, node of degree > 2 with positive side, a corner resting on a vertex along a
//! segment) is counted and reported; if the count is not 0 the summary says UNDECIDED.
//!
//!   transfer --validate
//!   transfer --k FILE --door D|auto:N --pocket "x,y;x,y;.." | --jref FILE  [--out FILE] [--name N] [--list] [--corners]
//!   transfer --k FILE --door D --region "x,y;.."   (R = any polygon: phi(F, R) and the ends inside R only)
//!   transfer --k FILE --door D --region-pocket "x,y;.."   (R = polygon a, points, b; J is not formed: excursions inside R only)
//! With --jref the pocket is read off the polygon J: the corners of J between a and b.
//! "auto:N" = the N-th side of K (N = 0, 1, ..) whose midpoint is not on J (needs --jref).
use doorways::exact::{area2, bd2, f, inscribed_squares, inside, is_simple, parse_poly, parse_q, seg_d2, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{Signed, Zero, One};
use std::collections::HashMap;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn add(a: &Pt, b: &Pt) -> Pt { (&a.0 + &b.0, &a.1 + &b.1) }
fn mul(a: &Pt, t: &Q) -> Pt { (&a.0 * t, &a.1 * t) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn det(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn rot(a: &Pt) -> Pt { (-a.1.clone(), a.0.clone()) }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn zero(a: &Pt) -> bool { a.0.is_zero() && a.1.is_zero() }
fn fmt_poly(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }
fn show(p: &Pt) -> String { format!("({:.6}, {:.6})", f(&p.0), f(&p.1)) }

#[derive(Clone, Debug)]
struct Piece { e: [usize; 3], t0: [Q; 3], w: [Q; 3], l0: Q, l1: Q, c0: Pt, cw: Pt, s: [Q; 3], n0: usize, n1: usize }
impl Piece {
    fn c(&self, l: &Q) -> Pt { add(&self.c0, &mul(&self.cw, l)) }
    fn side2(&self, l: &Q) -> Q { &self.s[0] + &self.s[1] * l + &self.s[2] * l * l }
    /// least value of side2 on [x, y] (any order)
    fn min_side2(&self, x: &Q, y: &Q) -> Q {
        let (lo, hi) = if x <= y { (x, y) } else { (y, x) };
        let mut m = self.side2(lo).min(self.side2(hi));
        if self.s[2].is_positive() { let v = -&self.s[1] / (q(2) * &self.s[2]); if &v > lo && &v < hi { m = m.min(self.side2(&v)); } }
        m
    }
    fn pts(&self, edges: &[(Pt, Pt)], l: &Q) -> [Pt; 3] {
        let g = |k: usize| { let (a, b) = &edges[self.e[k]]; add(a, &mul(&sub(b, a), &(&self.t0[k] + l * &self.w[k]))) };
        [g(0), g(1), g(2)]
    }
}

#[derive(Default, Debug, Clone)]
struct Flags { rank_family: usize, resting: usize, point_piece: usize, bad_cross: usize, big_node: usize, end_on_bd: usize }
impl Flags { fn total(&self) -> usize { self.rank_family + self.resting + self.point_piece + self.bad_cross + self.big_node + self.end_on_bd } }

/// The segment of triples on three sides, if any.
fn piece(edges: &[(Pt, Pt)], e: [usize; 3], fl: &mut Flags) -> Option<Piece> {
    let (a1, a2, a3) = (&edges[e[0]].0, &edges[e[1]].0, &edges[e[2]].0);
    let u: Vec<Pt> = e.iter().map(|&k| sub(&edges[k].1, &edges[k].0)).collect();
    let ru1 = rot(&u[0]);
    let c1 = (-ru1.0.clone(), -ru1.1.clone());
    let c2 = sub(&rot(&u[1]), &u[1]);
    let c3 = u[2].clone();
    let k0 = sub(&sub(a3, a2), &rot(&sub(a1, a2)));
    let mk0 = (-k0.0.clone(), -k0.1.clone());
    let w = [det(&c2, &c3), det(&c3, &c1), det(&c1, &c2)];
    if w.iter().all(|x| x.is_zero()) {
        // rank 1 (c3 != 0): consistent iff k0 parallel to c3
        if det(&k0, &c3).is_zero() { fl.rank_family += 1; }
        return None;
    }
    let cols = [c1, c2, c3];
    let mut t0 = [Q::zero(), Q::zero(), Q::zero()];
    // pair (i, j) with det != 0: w[k] = det(c_i, c_j) for (k; i, j) cyclic
    let k = (0..3).find(|&k| !w[k].is_zero()).unwrap();
    let (i, j) = ((k + 1) % 3, (k + 2) % 3);
    let dd = det(&cols[i], &cols[j]);
    t0[i] = det(&mk0, &cols[j]) / &dd;
    t0[j] = det(&cols[i], &mk0) / &dd;
    let (mut lo, mut hi): (Option<Q>, Option<Q>) = (None, None);
    let mut rest = false;
    for m in 0..3 {
        if w[m].is_zero() {
            if t0[m].is_negative() || t0[m] > Q::one() { return None; }
            if t0[m].is_zero() || t0[m].is_one() { rest = true; }
        } else {
            let (x, y) = (-&t0[m] / &w[m], (Q::one() - &t0[m]) / &w[m]);
            let (x, y) = if x <= y { (x, y) } else { (y, x) };
            lo = Some(match lo { None => x, Some(z) => z.max(x) });
            hi = Some(match hi { None => y, Some(z) => z.min(y) });
        }
    }
    let (l0, l1) = (lo.unwrap(), hi.unwrap());
    if l0 > l1 { return None; }
    let p0 = add(a1, &mul(&u[0], &t0[0]));
    let q0 = add(a2, &mul(&u[1], &t0[1]));
    let r0 = add(a3, &mul(&u[2], &t0[2]));
    let dp = sub(&mul(&u[0], &w[0]), &mul(&u[1], &w[1]));
    let dq = sub(&p0, &q0);
    let s = [dot(&dq, &dq), q(2) * dot(&dq, &dp), dot(&dp, &dp)];
    let c0 = sub(&add(&p0, &r0), &q0);
    let cw = sub(&add(&mul(&u[0], &w[0]), &mul(&u[2], &w[2])), &mul(&u[1], &w[1]));
    let pc = Piece { e, t0, w, l0, l1, c0, cw, s, n0: 0, n1: 0 };
    if pc.s.iter().all(|x| x.is_zero()) { return None; } // p = q = r along the piece
    if pc.l0 == pc.l1 {
        if pc.side2(&pc.l0).is_positive() { fl.point_piece += 1; }
        return None;
    }
    if rest { fl.resting += 1; }
    Some(pc)
}

struct Family { edges: Vec<(Pt, Pt)>, pieces: Vec<Piece>, nodes: Vec<Vec<(usize, u8)>>, node_c: Vec<Pt>, node_s2: Vec<Q>, fl: Flags }

fn family(edges: Vec<(Pt, Pt)>) -> Family {
    let n = edges.len();
    let mut fl = Flags::default();
    let mut pieces = vec![];
    for i in 0..n { for j in 0..n { for k in 0..n {
        if i == j && j == k { continue; }
        if let Some(p) = piece(&edges, [i, j, k], &mut fl) { pieces.push(p); }
    } } }
    let mut map: HashMap<String, usize> = HashMap::new();
    let mut nodes: Vec<Vec<(usize, u8)>> = vec![];
    let (mut node_c, mut node_s2) = (vec![], vec![]);
    for idx in 0..pieces.len() {
        for end in 0..2u8 {
            let l = if end == 0 { pieces[idx].l0.clone() } else { pieces[idx].l1.clone() };
            let key = format!("{:?}", pieces[idx].pts(&edges, &l));
            let id = *map.entry(key).or_insert_with(|| { nodes.push(vec![]); node_c.push(pieces[idx].c(&l)); node_s2.push(pieces[idx].side2(&l)); nodes.len() - 1 });
            nodes[id].push((idx, end));
            if end == 0 { pieces[idx].n0 = id } else { pieces[idx].n1 = id }
        }
    }
    for (id, nd) in nodes.iter().enumerate() { if nd.len() > 2 && node_s2[id].is_positive() { fl.big_node += 1; } }
    Family { edges, pieces, nodes, node_c, node_s2, fl }
}

#[derive(Clone, Debug, PartialEq)]
enum Kind { Door, H(usize) }
#[derive(Clone, Debug)]
struct Ev { lam: Q, kind: Kind }

/// Crossings of the fourth-corner segment of a piece with the segment [g, h]; None = no crossing.
/// A crossing at an end of the piece or at an end of [g, h], or an overlap, is flagged.
fn cross_seg(pc: &Piece, g: &Pt, h: &Pt, fl: &mut Flags) -> Option<Q> {
    let gh = sub(h, g);
    let dd = det(&pc.cw, &gh);
    let gc = sub(g, &pc.c0);
    if dd.is_zero() {
        // parallel (or the piece's c is a point)
        if zero(&pc.cw) { if seg_d2(&pc.c0, g, h).is_zero() { fl.bad_cross += 1; } return None; }
        if det(&gc, &pc.cw).is_zero() {
            // collinear: overlap?
            let (x, y) = (pc.c(&pc.l0), pc.c(&pc.l1));
            if seg_d2(&x, g, h).is_zero() || seg_d2(&y, g, h).is_zero() || seg_d2(g, &x, &y).is_zero() { fl.bad_cross += 1; }
        }
        return None;
    }
    let lam = det(&gc, &gh) / &dd;
    let mu = det(&gc, &pc.cw) / &dd;
    if lam < pc.l0 || lam > pc.l1 || mu.is_negative() || mu > Q::one() { return None; }
    if lam == pc.l0 || lam == pc.l1 || mu.is_zero() || mu.is_one() { fl.bad_cross += 1; return None; }
    Some(lam)
}

struct Setup { k: Vec<Pt>, d: usize, a: Pt, b: Pt, h: Vec<Pt>, j: Vec<Pt>, r: Vec<Pt>, region: bool }
fn setup(k: &[Pt], d: usize, pocket: &[Pt]) -> Setup {
    let n = k.len();
    let (a, b) = (k[d].clone(), k[(d + 1) % n].clone());
    let mut h = vec![a.clone()]; h.extend(pocket.iter().cloned()); h.push(b.clone());
    let mut j: Vec<Pt> = vec![];
    for i in 0..n { j.push(k[i].clone()); if i == d { j.extend(pocket.iter().cloned()); } }
    let r = h.clone();
    Setup { k: k.to_vec(), d, a, b, h, j, r, region: false }
}

#[derive(Clone, Debug)]
struct Exc { start_s2: Q, start_c: Pt, term: String, term_s2: Q, min_s2: Q, steps: usize }
struct Report { paths: Vec<String>,
    n_door: usize, n_h: usize, e_r: usize, law: bool, flags: Flags, door_s2: Vec<Q>, h_s2: Vec<Q>,
    exc: Vec<Exc>, phi2: Option<Q>, eps2: Q, pieces: usize, nodes: usize, ends_r: Vec<(Pt, Q)>,
    kq_door1: Vec<Q>, kq_all: Vec<(Q, usize)>, jq_h1: Vec<Q>, jq_all: Vec<(Q, usize)>, k_fam: usize, j_fam: usize,
}

fn analyse(su: &Setup) -> Result<Report, String> {
    let n = su.k.len();
    if !is_simple(&su.k) { return Err("K is not simple".into()); }
    if !su.region && !is_simple(&su.j) { return Err("J is not simple".into()); }
    if su.r.len() < 3 { return Err("empty pocket".into()); }
    // If the chord crosses its own pocket, R is not a Jordan domain; "inside R" then means: odd winding parity about the
    // closed polygon H u door (the even-odd rule of exact::inside), and the law is the same mod 2 intersection count.
    if !is_simple(&su.r) { println!("NOTE the door crosses its own pocket: R is the set of points of odd parity about the closed polygon pocket u door"); }
    let edges: Vec<(Pt, Pt)> = (0..n).filter(|&i| i != su.d).map(|i| (su.k[i].clone(), su.k[(i + 1) % n].clone())).collect();
    let mut fam = family(edges);
    let mut fl = fam.fl.clone();
    // events
    let mut evs: Vec<Vec<Ev>> = vec![vec![]; fam.pieces.len()];
    let (mut door_s2, mut h_s2) = (vec![], vec![]);
    for (i, pc) in fam.pieces.iter().enumerate() {
        if let Some(l) = cross_seg(pc, &su.a, &su.b, &mut fl) { door_s2.push(pc.side2(&l)); evs[i].push(Ev { lam: l, kind: Kind::Door }); }
        for m in 0..su.h.len() - 1 {
            if let Some(l) = cross_seg(pc, &su.h[m], &su.h[m + 1], &mut fl) { h_s2.push(pc.side2(&l)); evs[i].push(Ev { lam: l, kind: Kind::H(m) }); }
        }
        evs[i].sort_by(|x, y| x.lam.cmp(&y.lam));
        for w in evs[i].windows(2) { if w[0].lam == w[1].lam { fl.bad_cross += 1; } }
    }
    // ends in R
    let mut ends_r = vec![];
    for (id, nd) in fam.nodes.iter().enumerate() {
        if nd.len() % 2 == 1 {
            let c = &fam.node_c[id];
            if inside(&su.r, c) { ends_r.push((c.clone(), fam.node_s2[id].clone())); }
            else if bd2(&su.r, c).is_zero() { fl.end_on_bd += 1; }
        }
    }
    // phi: least side with c in cl R; and the excursions
    let mut phi2: Option<Q> = None;
    for (i, pc) in fam.pieces.iter().enumerate() {
        let mut br = vec![pc.l0.clone()]; br.extend(evs[i].iter().map(|e| e.lam.clone())); br.push(pc.l1.clone());
        for w in br.windows(2) {
            if w[0] == w[1] { continue; }
            let mid = (&w[0] + &w[1]) / q(2);
            if inside(&su.r, &pc.c(&mid)) { let m = pc.min_side2(&w[0], &w[1]); phi2 = Some(match phi2 { None => m, Some(z) => z.min(m) }); }
        }
    }
    let mut exc = vec![];
    for i in 0..fam.pieces.len() {
        for (ei, ev) in evs[i].iter().enumerate() {
            if ev.kind != Kind::Door { continue; }
            let pc = &fam.pieces[i];
            // the two directions; the one that enters R
            let up_next = if ei + 1 < evs[i].len() { evs[i][ei + 1].lam.clone() } else { pc.l1.clone() };
            let dn_next = if ei > 0 { evs[i][ei - 1].lam.clone() } else { pc.l0.clone() };
            let up_in = inside(&su.r, &pc.c(&((&ev.lam + &up_next) / q(2))));
            let dn_in = inside(&su.r, &pc.c(&((&ev.lam + &dn_next) / q(2))));
            if up_in == dn_in { fl.bad_cross += 1; continue; }
            let mut dir_up = up_in;
            let (mut cur_p, mut cur_l) = (i, ev.lam.clone());
            let mut min_s2 = pc.side2(&ev.lam);
            let mut steps = 0;
            let (term, term_s2) = loop {
                steps += 1;
                if steps > 100000 { break ("LOOP?".to_string(), Q::zero()); }
                let p = &fam.pieces[cur_p];
                let nxt = if dir_up { evs[cur_p].iter().find(|e| e.lam > cur_l) } else { evs[cur_p].iter().rev().find(|e| e.lam < cur_l) };
                if let Some(e) = nxt {
                    min_s2 = min_s2.min(p.min_side2(&cur_l, &e.lam));
                    let s2 = p.side2(&e.lam);
                    break (match e.kind { Kind::Door => "DOOR (another square of K with a corner in the door)".to_string(), Kind::H(m) => format!("POCKET side {m} (a square of J), fourth corner {}", show(&p.c(&e.lam))) }, s2);
                }
                let (endl, node) = if dir_up { (p.l1.clone(), p.n1) } else { (p.l0.clone(), p.n0) };
                min_s2 = min_s2.min(p.min_side2(&cur_l, &endl));
                let nd = &fam.nodes[node];
                if nd.len() != 2 { break (format!("END of the family (node of degree {}), fourth corner {}", nd.len(), show(&fam.node_c[node])), fam.node_s2[node].clone()); }
                let me: (usize, u8) = (cur_p, if dir_up { 1 } else { 0 });
                let other = if nd[0] == me { nd[1] } else { nd[0] };
                cur_p = other.0;
                if other.1 == 0 { cur_l = fam.pieces[cur_p].l0.clone(); dir_up = true; } else { cur_l = fam.pieces[cur_p].l1.clone(); dir_up = false; }
            };
            exc.push(Exc { start_s2: pc.side2(&ev.lam), start_c: pc.c(&ev.lam), term, term_s2, min_s2, steps });
        }
    }
    let eps2 = su.r.iter().map(|x| d2(x, &su.a).max(d2(x, &su.b))).max().unwrap();
    // independent enumeration
    let on_open_door = |c: &Pt| seg_d2(c, &su.a, &su.b).is_zero() && c != &su.a && c != &su.b;
    let on_open_h = |c: &Pt| c != &su.a && c != &su.b && (0..su.h.len() - 1).any(|m| seg_d2(c, &su.h[m], &su.h[m + 1]).is_zero());
    let ks = inscribed_squares(&su.k);
    let js = inscribed_squares(&su.j);
    let mut kq_all: Vec<(Q, usize)> = ks.squares.iter().map(|s| (s.side2.clone(), s.corners.iter().filter(|c| on_open_door(c)).count())).collect();
    let mut jq_all: Vec<(Q, usize)> = js.squares.iter().map(|s| (s.side2.clone(), s.corners.iter().filter(|c| on_open_h(c)).count())).collect();
    kq_all.sort(); kq_all.dedup(); jq_all.sort(); jq_all.dedup();
    let mut kq_door1: Vec<Q> = ks.squares.iter().filter(|s| s.corners.iter().filter(|c| on_open_door(c)).count() == 1).map(|s| s.side2.clone()).collect();
    let mut jq_h1: Vec<Q> = js.squares.iter().filter(|s| s.corners.iter().filter(|c| on_open_h(c)).count() == 1).map(|s| s.side2.clone()).collect();
    kq_door1.sort(); jq_h1.sort(); door_s2.sort(); h_s2.sort();
    let (n_door, n_h, e_r) = (door_s2.len(), h_s2.len(), ends_r.len());
    fam.fl = fl.clone();
    // the whole component through each door crossing (both directions, events ignored): for design and for the note
    let mut paths = vec![];
    for i in 0..fam.pieces.len() { for ev in evs[i].iter().filter(|e| e.kind == Kind::Door) {
        for up0 in [true, false] {
            let (mut cur_p, mut dir_up) = (i, up0);
            let mut line = format!("PATH from door square side {} dir {}: {}", sd(&fam.pieces[i].side2(&ev.lam)), if up0 { "+" } else { "-" }, show(&fam.pieces[i].c(&ev.lam)));
            let mut steps = 0;
            loop {
                steps += 1; if steps > 2000 { line += " ...LOOP?"; break; }
                let p = &fam.pieces[cur_p];
                let (endl, node) = if dir_up { (p.l1.clone(), p.n1) } else { (p.l0.clone(), p.n0) };
                line += &format!(" -> {} s {:.4} e{:?}", show(&p.c(&endl)), f(&p.side2(&endl)).sqrt(), p.e);
                let nd = &fam.nodes[node];
                if nd.len() != 2 { line += &format!(" END(deg {})", nd.len()); break; }
                let me: (usize, u8) = (cur_p, if dir_up { 1 } else { 0 });
                let other = if nd[0] == me { nd[1] } else { nd[0] };
                cur_p = other.0; dir_up = other.1 == 0;
                if cur_p == i { line += " CLOSED"; break; }
            }
            paths.push(line);
        }
    } }
    Ok(Report { paths, n_door, n_h, e_r, law: (n_h + n_door + e_r) % 2 == 0, flags: fl, door_s2, h_s2, exc, phi2, eps2, pieces: fam.pieces.len(), nodes: fam.nodes.len(), ends_r,
        kq_door1, kq_all, jq_h1, jq_all, k_fam: ks.families.len(), j_fam: js.families.len() })
}

/// A list of points "x,y;x,y;.." (any number).
fn pts(text: &str) -> Vec<Pt> {
    text.split(';').filter(|s| !s.trim().is_empty()).map(|s| { let (x, y) = s.split_once(',').expect("x,y"); (parse_q(x).expect("number"), parse_q(y).expect("number")) }).collect()
}
fn sd(x: &Q) -> String { format!("{:.9}", f(x).sqrt()) }

fn print_report(name: &str, su: &Setup, r: &Report, list: bool) {
    println!("== {name}: K n {}, door side {} from {} to {} (length {}), pocket corners {}, J n {}", su.k.len(), su.d, show(&su.a), show(&su.b), sd(&d2(&su.a, &su.b)), su.h.len() - 2, su.j.len());
    println!("three-corner family of the fixed part: {} segments, {} nodes; non-transversal events {} {:?}", r.pieces, r.nodes, r.flags.total(), r.flags);
    println!("N_door {} (sides {:?}); N_H {} (sides {:?}); E_R {} (ends inside R: {:?})", r.n_door, r.door_s2.iter().map(sd).collect::<Vec<_>>(), r.n_h, r.h_s2.iter().map(sd).collect::<Vec<_>>(), r.e_r, r.ends_r.iter().map(|(c, s)| format!("{} side {}", show(c), sd(s))).collect::<Vec<_>>());
    println!("LAW N_H = N_door + E_R mod 2: {}", if r.law { "holds" } else { "FAILS" });
    println!("cross-check (independent enumeration): squares of K with exactly one corner in the open door {} (families {}), match {}; squares of J with exactly one corner on the pocket {} (families {}), match {}",
        r.kq_door1.len(), r.k_fam, r.kq_door1 == r.door_s2, r.jq_h1.len(), r.j_fam, r.jq_h1 == r.h_s2);
    let sk = r.kq_all.iter().map(|x| x.0.clone()).max();
    let sj = r.jq_all.iter().map(|x| x.0.clone()).max();
    let sk_off = r.kq_all.iter().filter(|x| x.1 == 0).map(|x| x.0.clone()).max();
    println!("squares: K {} (largest {}; largest with no corner in the door {}); J {} (largest {}); by number of corners on the pocket: 0: {}, 1: {}, 2+: {}",
        r.kq_all.len(), sk.as_ref().map(sd).unwrap_or("-".into()), sk_off.as_ref().map(sd).unwrap_or("-".into()), r.jq_all.len(), sj.as_ref().map(sd).unwrap_or("-".into()),
        r.jq_all.iter().filter(|x| x.1 == 0).count(), r.jq_all.iter().filter(|x| x.1 == 1).count(), r.jq_all.iter().filter(|x| x.1 >= 2).count());
    println!("phi(F, R) = least side of a triple with fourth corner in R: {}; eps_R = reach of R from the door ends: {}", r.phi2.as_ref().map(sd).unwrap_or("none".into()), sd(&r.eps2));
    for e in &r.exc {
        println!("EXCURSION from the door square of side {} (side^2 = {}) at {}: ends at {}; terminal side {} (ratio {:.6}); least side on the way {} (ratio {:.6}); {} segments",
            sd(&e.start_s2), e.start_s2, show(&e.start_c), e.term, sd(&e.term_s2), (f(&e.term_s2) / f(&e.start_s2)).sqrt(), sd(&e.min_s2), (f(&e.min_s2) / f(&e.start_s2)).sqrt(), e.steps);
    }
    if list { for p in &r.paths { println!("{p}"); } }
    if list {
        println!("squares of K (side, corners in the open door): {:?}", r.kq_all.iter().rev().map(|x| format!("{} [{}]", sd(&x.0), x.1)).collect::<Vec<_>>());
        println!("squares of J (side, corners on the pocket): {:?}", r.jq_all.iter().rev().map(|x| format!("{} [{}]", sd(&x.0), x.1)).collect::<Vec<_>>());
    }
    let ok = r.flags.total() == 0 && r.k_fam == 0 && r.j_fam == 0;
    println!("SUMMARY {name}: {} ; S(K) {} S(J) {} ; N_door {} N_H {} E_R {} law {} ; cross-check {}", if ok { "DECIDED (transversal, complete lists)" } else { "UNDECIDED (non-transversal events or sliding families: see above)" },
        sk.as_ref().map(sd).unwrap_or("-".into()), sj.as_ref().map(sd).unwrap_or("-".into()), r.n_door, r.n_h, r.e_r, r.law, r.kq_door1 == r.door_s2 && r.jq_h1 == r.h_s2);
}

/// The corners of J strictly between a and b (a, b points of J, in the order of J).
fn pocket_from(j: &[Pt], a: &Pt, b: &Pt) -> Result<Vec<Pt>, String> {
    let n = j.len();
    let ia = (0..n).find(|&i| seg_d2(a, &j[i], &j[(i + 1) % n]).is_zero() && a != &j[(i + 1) % n]).ok_or("a is not on J")?;
    let ib = (0..n).find(|&i| seg_d2(b, &j[i], &j[(i + 1) % n]).is_zero() && b != &j[i]).ok_or("b is not on J")?;
    let mut out = vec![];
    let mut i = (ia + 1) % n;
    let mut guard = 0;
    loop { if &j[i] != a && &j[i] != b { out.push(j[i].clone()); } if i == ib { break; } i = (i + 1) % n; guard += 1; if guard > n { return Err("pocket walk failed".into()); } }
    if ia == ib { out.clear(); }
    Ok(out)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let mut ch = Checks::new("transfer");
    ch.library();
    // (1) one segment by hand: the triangle (0,0), (10,0), (2,3); p on the base, q on the side (2,3)-(10,0),
    //     r on the side (0,0)-(2,3).  Hand computation (note, section 2): with q = (x1, 15/4 - 3 x1/8),
    //     p = (75/8 - 23 x1/16, 0), c = (45/8 - 17 x1/16, 39 x1/16 - 75/8); at x1 = 4: c = (11/8, 3/8), side^2 = 333/64;
    //     c is on the base at x1 = 50/13: c = (20/13, 0), side^2 = 900/169.
    let tri = poly("0,0;10,0;2,3");
    let ed: Vec<(Pt, Pt)> = (0..3).map(|i| (tri[i].clone(), tri[(i + 1) % 3].clone())).collect();
    let mut fl = Flags::default();
    let pc = piece(&ed, [2, 1, 0], &mut fl); // p on the left side, q on the right side, r on the base (r - q = R(p - q))
    let ok = if let Some(pc) = &pc {
        // find lambda with q.x = 4
        let lam = if pc.w[1].is_zero() { None } else { let t = rat(3, 4); Some((t - &pc.t0[1]) / &pc.w[1]) }; // q = (10,0)+t(-8,3): x = 4 at t = 3/4
        match lam { Some(l) => { let c = pc.c(&l); (format!("c = ({}, {}), side^2 = {}", c.0, c.1, pc.side2(&l)), c == (rat(11, 8), rat(3, 8)) && pc.side2(&l) == rat(333, 64) && l >= pc.l0 && l <= pc.l1) } None => ("no lambda".into(), false) }
    } else { ("no piece".into(), false) };
    ch.case("one segment: triangle (0,0),(10,0),(2,3), p left side, q right side, r base, at q.x = 4 (hand: c = (11/8, 3/8), side^2 = 333/64)", "c = (11/8, 3/8), side^2 = 333/64", &ok.0, ok.1);
    // (2) NEGATIVE: three sides on concurrent lines at angles 0, 45, 90 degrees (x axis, diagonal, y axis): the fourth corner
    //     does not move (homothety about the origin): the crossing test must flag a door through the origin, not count it.
    let fan: Vec<(Pt, Pt)> = vec![((q(1), q(0)), (q(3), q(0))), ((q(1), q(1)), (q(3), q(3))), ((q(0), q(1)), (q(0), q(3)))];
    let mut fl2 = Flags::default();
    let pf = piece(&fan, [2, 1, 0], &mut fl2);
    let got = format!("segment {}, rank-1 family flagged {}", if pf.is_some() { "some" } else { "none" }, fl2.rank_family);
    ch.case("NEGATIVE exact fan (p on the y axis, q on the diagonal, r on the x axis: every p, r has its apex q on the diagonal, a two-parameter family): no segment, reported as a rank-1 family", "segment none, rank-1 family flagged 1", &got, got == "segment none, rank-1 family flagged 1");
    // (2b) three concurrent lines in general directions: the family is the homothety about the common point, so the fourth
    //      corner moves on a line through that point: c(l0) and c(l1) are collinear with the origin, and side^2 / |c|^2 is constant.
    let con: Vec<(Pt, Pt)> = vec![((q(-40), q(0)), (rat(-1, 10), q(0))), ((rat(1, 100), rat(1, 100)), (q(8), q(8))), ((rat(1, 10), q(-1)), (q(2), q(-20)))]; // hand: p = (-20t, 0), q = (t, t), r = (2t, -20t)
    let mut ok2 = false; let mut got2 = "no segment in either order".to_string();
    for e in [[0usize, 1, 2], [2, 1, 0]] { if let Some(p) = piece(&con, e, &mut fl2) { let (x, y) = (p.c(&p.l0), p.c(&p.l1)); let rr = (p.side2(&p.l0) * dot(&y, &y), p.side2(&p.l1) * dot(&x, &x)); ok2 = det(&x, &y).is_zero() && rr.0 == rr.1 && !zero(&p.cw); got2 = format!("collinear with the origin {}, ratio constant {}", det(&x, &y).is_zero(), rr.0 == rr.1); } }
    ch.case("three concurrent lines (y = 0, y = x, y = -10 x): the segment is a homothety about the origin", "collinear with the origin true, ratio constant true", &got2, ok2);
    // (3) NEGATIVE: p, q, r on three parallel sides (no right isosceles family of rank 2 fails? rank is 2 here; the segment
    //     exists only if the strips fit); three sides of one line: no piece.
    let col: Vec<(Pt, Pt)> = vec![((q(0), q(0)), (q(1), q(0))), ((q(2), q(0)), (q(3), q(0))), ((q(4), q(0)), (q(5), q(0)))];
    let mut fl3 = Flags::default();
    let pcol = piece(&col, [0, 1, 2], &mut fl3);
    ch.case("NEGATIVE three collinear sides: no segment of triples", "none", if pcol.is_none() { "none" } else { "some" }, pcol.is_none());
    // (4) the whole pipeline on Proposition 4.2(a) of the core note: triangle with the room behind the door [3/2, 8/5] on the base.
    //     Known independently: the triangle has exactly one inscribed square, side 30/13, with the corner (20/13, 0) in the door
    //     (elementary: side = b h/(b + h) = 30/13 on the base 10 with height 3); so N_door = 1 with side^2 = 900/169.
    let kk = poly("0,0;3/2,0;8/5,0;10,0;2,3");
    let room = poly("3/2,-1/20;11/10,-1/20;11/10,-9/10;2,-9/10;2,-1/20;8/5,-1/20");
    let su = setup(&kk, 1, &room);
    match analyse(&su) {
        Ok(r) => {
            ch.case("pipeline, triangle with the room of 4.2(a): N_door = 1 with side^2 = 900/169", "1, [900/169]", &format!("{}, {:?}", r.n_door, r.door_s2.iter().map(|x| x.to_string()).collect::<Vec<_>>()), r.n_door == 1 && r.door_s2 == vec![rat(900, 169)]);
            ch.case("pipeline, the same: the crossings of the pocket agree with the squares of J found by inscribed_squares (independent method), and the law holds", "match true, law true, flags 0", &format!("match {}, law {}, flags {}", r.jq_h1 == r.h_s2, r.law, r.flags.total()), r.jq_h1 == r.h_s2 && r.law && r.flags.total() == 0 && r.n_h >= 1);
        }
        Err(e) => ch.case("pipeline, triangle with the room", "runs", &e, false),
    }
    // (5) NEGATIVE: a door where the triangle has no square: [5, 51/10] on the base: N_door = 0.
    let kk2 = poly("0,0;5,0;51/10,0;10,0;2,3");
    let su2 = setup(&kk2, 1, &pts("5,-1/2;51/10,-1/2"));
    match analyse(&su2) { Ok(r) => ch.case("NEGATIVE door [5, 51/10] of the triangle: no square of the triangle has a corner there", "N_door 0", &format!("N_door {}", r.n_door), r.n_door == 0 && r.law), Err(e) => ch.case("NEGATIVE door", "runs", &e, false) }
    // (6) NEGATIVE: a pocket that crosses the fixed part is refused.
    let su3 = setup(&kk, 1, &pts("3/2,1;5,7;8/5,1"));
    ch.case("NEGATIVE pocket through the opposite side: refused", "Err", if analyse(&su3).is_err() { "Err" } else { "Ok" }, analyse(&su3).is_err());
    // (7) pocket_from: the room is read back from J.
    let jj = su.j.clone();
    let pk = pocket_from(&jj, &su.a, &su.b).unwrap_or_default();
    ch.case("pocket_from recovers the 6 corners of the room from J", "6, equal", &format!("{}, {}", pk.len(), if pk == room { "equal" } else { "different" }), pk == room);
    ch.finish();
    if args.iter().any(|a| a == "--validate") { return; }

    let kpath = get("--k").expect("--k FILE");
    let k = parse_poly(std::fs::read_to_string(&kpath).expect("read").lines().next().unwrap()).expect("parse");
    let name = get("--name").unwrap_or(kpath.clone());
    let jref = get("--jref").map(|p| parse_poly(std::fs::read_to_string(&p).expect("read").lines().next().unwrap()).expect("parse"));
    let n = k.len();
    let dspec = get("--door").expect("--door");
    let d: usize = if let Some(x) = dspec.strip_prefix("auto:") {
        let j = jref.as_ref().expect("auto needs --jref");
        let doors: Vec<usize> = (0..n).filter(|&i| { let m = ((&k[i].0 + &k[(i + 1) % n].0) / q(2), (&k[i].1 + &k[(i + 1) % n].1) / q(2)); bd2(j, &m).is_positive() }).collect();
        println!("sides of K not on J (doors): {:?}", doors);
        doors[x.parse::<usize>().unwrap()]
    } else { dspec.parse().unwrap() };
    if let Some(rg) = get("--region") {
        // region mode: R is any polygon (it need not be a pocket); only phi(F, R), the ends in R and eps are meaningful.
        let r = pts(&rg);
        let mut h = r.clone(); h.push(r[0].clone());
        let su = Setup { k: k.clone(), d, a: k[d].clone(), b: k[(d + 1) % n].clone(), h, j: k.clone(), r, region: true };
        match analyse(&su) {
            Ok(r) => println!("REGION {name}: door side {d}; R simple {}; non-transversal events {} {:?}; phi(F, R) = {} (phi^2 = {}); ends of the family inside R: {} {:?}; eps_R {}; door squares {:?}",
                is_simple(&su.r), r.flags.total(), r.flags, r.phi2.as_ref().map(sd).unwrap_or("none".into()), r.phi2.as_ref().map(|x| format!("{:.6}", f(x))).unwrap_or("-".into()), r.e_r, r.ends_r.iter().map(|(c, s)| format!("{} side {}", show(c), sd(s))).collect::<Vec<_>>(), sd(&r.eps2), r.door_s2.iter().map(sd).collect::<Vec<_>>()),
            Err(e) => println!("REGION {name}: REFUSED: {e}"),
        }
        return;
    }
    if let Some(rg) = get("--region-pocket") {
        // R = the polygon a, points.., b (it may contain parts of the fixed part: J is not formed).  Meaningful output:
        // the excursions (path of each door square into R until it leaves R, returns to the door, or ends), phi, ends in R.
        let mut su = setup(&k, d, &pts(&rg));
        su.region = true; su.j = su.k.clone();
        match analyse(&su) {
            Ok(r) => {
                println!("REGION-POCKET {name}: door side {d}; R simple {}; non-transversal events {} {:?}; phi(F, R) = {}; ends of the family inside R: {}; eps_R {}", is_simple(&su.r), r.flags.total(), r.flags, r.phi2.as_ref().map(sd).unwrap_or("none".into()), r.e_r, sd(&r.eps2));
                for e in &r.exc { println!("REGION-EXCURSION from the door square of side {} at {}: ends at {} [in region mode POCKET side m = leaves R through side m of its boundary]; terminal side {}; least side on the way {} (least side^2 = {}; ratio {:.6}); {} segments", sd(&e.start_s2), show(&e.start_c), e.term, sd(&e.term_s2), sd(&e.min_s2), e.min_s2, (f(&e.min_s2) / f(&e.start_s2)).sqrt(), e.steps); }
            }
            Err(e) => println!("REGION-POCKET {name}: REFUSED: {e}"),
        }
        return;
    }
    let pocket: Vec<Pt> = if let Some(p) = get("--pocket") { pts(&p) } else { pocket_from(jref.as_ref().expect("--pocket or --jref"), &k[d], &k[(d + 1) % n]).expect("pocket") };
    let su = setup(&k, d, &pocket);
    println!("area2 K {:.6}, area2 J {:.6}", f(&area2(&su.k)), f(&area2(&su.j)));
    match analyse(&su) {
        Ok(r) => print_report(&name, &su, &r, args.iter().any(|a| a == "--list")),
        Err(e) => println!("SUMMARY {name}: REFUSED: {e}"),
    }
    if args.iter().any(|a| a == "--corners") {
        for (nm, pl) in [("K", &su.k), ("J", &su.j)] { for s in &inscribed_squares(pl).squares { println!("SQUARE of {nm} side {} sides-of-polygon {:?} corners {}", sd(&s.side2), s.edges, s.corners.iter().map(show).collect::<Vec<_>>().join(" ")); } }
    }
    if let Some(o) = get("--out") { std::fs::write(o, fmt_poly(&su.j) + "\n").ok(); }
}
