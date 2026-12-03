//! ringnice: simpler curves for the optimality of Matschke's annulus constant (paper E).
//!
//! The certification part is the method of `ringarc` (small-inscribed-squares/ringarc/src/main.rs),
//! generalised in one way only: the curve is read from a spec file instead of being built in.
//! Everything that decides anything is in rational arithmetic (num-rational), exactly as in
//! ringarc; the floating-point part (`float`, `search`) only proposes curves and is labelled so.
//!
//! Spec file (one item per line, '#' comments; numbers are rationals "a/b" or decimals):
//!   R1 <q>                 largest outer radius treated directly
//!   DELTA <q>              R1 - DELTA < 1 + sqrt2 < R1 is checked
//!   v <x> <y>              a vertex
//!   inner <ta> <tb> [flip] an arc of the unit circle, counterclockwise from d(ta) to d(tb),
//!   outer <ta> <tb> [flip] the same on the circle of radius R; d(t) = (1-t^2, 2t)/(1+t^2),
//!                          negated when 'flip' is given (so arcs through 180 degrees are allowed)
//! Consecutive items are joined by a straight segment, the last to the first, except where an
//! item ends exactly where the next begins (two arcs in a row).
//!
//!   ringnice validate          reproduce the paper's certificate for J_R and the selftest; validations 4-6
//!                              test flip, two arcs in a row and re-splitting (unit circle: must fail;
//!                              nice9 rotated by flip: identical counts; nice9 re-split: still proved)
//!   ringnice exact FILE        certify the curve of FILE (exact)
//!   ringnice float FILE        floating-point estimate of the largest inscribed square (unconfirmed)
//!   ringnice search FAMILY     floating-point search in a family (unconfirmed)
//!   ringnice tikz FILE         TikZ drawing (display only)
//!   ringnice dopt T iters seed / dsnap T target dens / export T
//!                              design templates (see the section "design templates"): floating-point
//!                              optimisation and snapping to round values; export writes an exact spec
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

type Q = BigRational;
type P = (Q, Q);

fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn dec(s: &str) -> Q {
    if let Some((a, b)) = s.split_once('/') {
        return Q::new(a.trim().parse().unwrap(), b.trim().parse().unwrap());
    }
    let neg = s.starts_with('-');
    let s = s.trim_start_matches('-');
    let (a, b) = s.split_once('.').unwrap_or((s, ""));
    let num: BigInt = format!("{a}{b}").parse().unwrap();
    let den = BigInt::from(10).pow(b.len() as u32);
    let v = Q::new(num, den);
    if neg { -v } else { v }
}
fn f(x: &Q) -> f64 { x.to_f64().unwrap() }
fn dot(a: &P, b: &P) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &P, b: &P) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn sub(a: &P, b: &P) -> P { (&a.0 - &b.0, &a.1 - &b.1) }
fn norm2(a: &P) -> Q { dot(a, a) }
fn dist2(a: &P, b: &P) -> Q { norm2(&sub(a, b)) }
fn sqrt_up(x: &Q) -> Q {
    assert!(!x.is_negative());
    let k = 60u32;
    let scale = BigInt::one() << (2 * k);
    let n = x.numer() * &scale;
    let d = x.denom();
    let mut m = &n / d;
    if &m * d != n { m += 1 }
    let mut s = m.sqrt();
    if &s * &s < m { s += 1 }
    Q::new(s, BigInt::one() << k)
}

// ---------------------------------------------------------------- the curve (exact)

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Line, Inner, Outer }

#[derive(Clone, Debug)]
struct Piece { kind: Kind, a: P, b: P, rho: Q, ta: Q, tb: Q, flip: bool, moves: bool }

fn circle_point(rho: &Q, t: &Q, flip: bool) -> P {
    let t2 = t * t;
    let d = Q::one() + &t2;
    let p = (rho * (Q::one() - &t2) / &d, rho * q(2) * t / &d);
    if flip { (-p.0, -p.1) } else { p }
}
fn line(a: P, b: P) -> Piece { Piece { kind: Kind::Line, a, b, rho: Q::zero(), ta: Q::zero(), tb: Q::zero(), flip: false, moves: false } }
fn arc(kind: Kind, rho: &Q, ta: Q, tb: Q, flip: bool) -> Piece {
    Piece { kind, a: circle_point(rho, &ta, flip), b: circle_point(rho, &tb, flip), rho: rho.clone(), ta, tb, flip, moves: kind == Kind::Outer }
}

#[derive(Clone, Debug)]
enum Item { V(P), A(Kind, Q, Q, bool) }

struct Spec { r1: Q, delta: Q, items: Vec<Item> }

fn read_spec(path: &str) -> Spec { parse_spec(&std::fs::read_to_string(path).expect("spec file")) }
fn parse_spec(text: &str) -> Spec {
    let mut sp = Spec { r1: dec("2.4142136"), delta: dec("0.00000004"), items: vec![] };
    for l in text.lines() {
        let l = l.split('#').next().unwrap().trim();
        if l.is_empty() { continue }
        let w: Vec<&str> = l.split_whitespace().collect();
        match w[0] {
            "R1" => sp.r1 = dec(w[1]),
            "DELTA" => sp.delta = dec(w[1]),
            "v" => sp.items.push(Item::V((dec(w[1]), dec(w[2])))),
            "inner" | "outer" => sp.items.push(Item::A(if w[0] == "inner" { Kind::Inner } else { Kind::Outer }, dec(w[1]), dec(w[2]), w.get(3) == Some(&"flip"))),
            _ => panic!("bad line {l}"),
        }
    }
    sp
}

fn build(items: &[Item], big_r: &Q) -> Vec<Piece> {
    let one = Q::one();
    let mut seq: Vec<Piece> = vec![]; // arcs and vertex markers (a == b for vertices)
    for it in items {
        match it {
            Item::V(p) => { let mut x = line(p.clone(), p.clone()); x.kind = Kind::Line; seq.push(x) }
            Item::A(k, ta, tb, fl) => seq.push(arc(*k, if *k == Kind::Inner { &one } else { big_r }, ta.clone(), tb.clone(), *fl)),
        }
    }
    let n = seq.len();
    let mut out = vec![];
    for i in 0..n {
        let cur = &seq[i];
        if cur.kind != Kind::Line { out.push(cur.clone()) }
        let nx = &seq[(i + 1) % n];
        if cur.b != nx.a { out.push(line(cur.b.clone(), nx.a.clone())) }
    }
    let m = out.len();
    for k in 0..m {
        if out[k].kind == Kind::Outer {
            if out[(k + m - 1) % m].kind == Kind::Line { out[(k + m - 1) % m].moves = true }
            if out[(k + 1) % m].kind == Kind::Line { out[(k + 1) % m].moves = true }
        }
    }
    out
}

fn farther(x: &P, p: &Piece, m: &Q) -> bool {
    let m2 = m * m;
    match p.kind {
        Kind::Line => {
            let d = sub(&p.b, &p.a);
            let l2 = norm2(&d);
            let w = sub(x, &p.a);
            let t = dot(&w, &d);
            let d2 = if !t.is_positive() { norm2(&w) } else if t >= l2 { dist2(x, &p.b) } else { cross(&d, &w).pow(2) / l2 };
            d2 > m2
        }
        _ => {
            if !cross(&p.a, x).is_negative() && !cross(x, &p.b).is_negative() {
                let n2 = norm2(x);
                n2 > (&p.rho + m).pow(2) || (p.rho > *m && n2 < (&p.rho - m).pow(2))
            } else {
                dist2(x, &p.a) > m2 && dist2(x, &p.b) > m2
            }
        }
    }
}

fn enclose(p: &Piece, u0: &Q, u1: &Q) -> (P, Q) {
    let um = (u0 + u1) / q(2);
    match p.kind {
        Kind::Line => {
            let d = sub(&p.b, &p.a);
            let c = (&p.a.0 + &um * &d.0, &p.a.1 + &um * &d.1);
            let half = (u1 - u0) / q(2);
            (c, sqrt_up(&(&half * &half * norm2(&d))))
        }
        _ => {
            let t = |u: &Q| &p.ta + u * (&p.tb - &p.ta);
            let c = circle_point(&p.rho, &t(&um), p.flip);
            let r2 = dist2(&c, &circle_point(&p.rho, &t(u0), p.flip)).max(dist2(&c, &circle_point(&p.rho, &t(u1), p.flip)));
            (c, sqrt_up(&r2))
        }
    }
}

#[derive(Default, Debug, Clone)]
struct Count { cells: u64, side: u64, distance: u64, lemma: u64, open: u64, deepest: u32 }

struct Ctx<'a> { c: &'a [Piece], delta: Q, two: Q, lemma: bool, max_depth: u32 }

impl Ctx<'_> {
    fn excluded(&self, x: &P, rad: &Q) -> (bool, bool, bool) {
        let mut far = [true, true, true];
        for p in self.c {
            let k = match p.kind { Kind::Line => 0, Kind::Inner => 1, Kind::Outer => 2 };
            if !far[k] { continue }
            let m = if p.moves { rad + &self.delta } else { rad.clone() };
            if !farther(x, p, &m) { far[k] = false }
        }
        (far[0], far[1], far[2])
    }
    fn cover(&self, i: usize, j: usize, u: (&Q, &Q), w: (&Q, &Q), depth: u32, n: &mut Count) {
        n.cells += 1;
        n.deepest = n.deepest.max(depth);
        let (c0, mut r0) = enclose(&self.c[i], u.0, u.1);
        let (c1, mut r1) = enclose(&self.c[j], w.0, w.1);
        if self.c[i].moves { r0 += &self.delta }
        if self.c[j].moves { r1 += &self.delta }
        let v = sub(&c1, &c0);
        let reach = sqrt_up(&norm2(&v)) + &r0 + &r1;
        if &reach * &reach < self.two { n.side += 1; return }
        let p2 = (&c1.0 - &v.1, &c1.1 + &v.0);
        let p3 = (&c0.0 - &v.1, &c0.1 + &v.0);
        let rad2 = q(2) * &r1 + &r0;
        let rad3 = q(2) * &r0 + &r1;
        let e2 = self.excluded(&p2, &rad2);
        if e2.0 && e2.1 && e2.2 { n.distance += 1; return }
        let e3 = self.excluded(&p3, &rad3);
        if e3.0 && e3.1 && e3.2 { n.distance += 1; return }
        let on_inner = [self.c[i].kind == Kind::Inner, self.c[j].kind == Kind::Inner, e2.0 && e2.2, e3.0 && e3.2];
        let on_outer = [self.c[i].kind == Kind::Outer, self.c[j].kind == Kind::Outer, e2.0 && e2.1, e3.0 && e3.1];
        for k in 0..4 {
            if !self.lemma { break }
            if on_inner[k] && on_inner[(k + 1) % 4] && (on_outer[(k + 2) % 4] || on_outer[(k + 3) % 4]) { n.lemma += 1; return }
        }
        if depth >= self.max_depth { n.open += 1; return }
        if r0 >= r1 {
            let m = (u.0 + u.1) / q(2);
            self.cover(i, j, (u.0, &m), w, depth + 1, n);
            self.cover(i, j, (&m, u.1), w, depth + 1, n);
        } else {
            let m = (w.0 + w.1) / q(2);
            self.cover(i, j, u, (w.0, &m), depth + 1, n);
            self.cover(i, j, u, (&m, w.1), depth + 1, n);
        }
    }
    fn apart(&self, i: usize, j: usize, u: (&Q, &Q), w: (&Q, &Q), depth: u32) -> bool {
        let (c0, mut r0) = enclose(&self.c[i], u.0, u.1);
        let (c1, mut r1) = enclose(&self.c[j], w.0, w.1);
        if self.c[i].moves { r0 += &self.delta }
        if self.c[j].moves { r1 += &self.delta }
        let s = &r0 + &r1;
        if dist2(&c0, &c1) > &s * &s { return true }
        if depth >= 40 { return false }
        if r0 >= r1 {
            let m = (u.0 + u.1) / q(2);
            self.apart(i, j, (u.0, &m), w, depth + 1) && self.apart(i, j, (&m, u.1), w, depth + 1)
        } else {
            let m = (w.0 + w.1) / q(2);
            self.apart(i, j, u, (w.0, &m), depth + 1) && self.apart(i, j, u, (&m, w.1), depth + 1)
        }
    }
}

fn check(ok: bool, text: &str, failed: &mut bool) {
    println!("  {}  {text}", if ok { "ok  " } else { "FAIL" });
    if !ok { *failed = true }
}

fn seg_dist2_origin(p: &Piece) -> Q {
    let d = sub(&p.b, &p.a);
    let t = -dot(&p.a, &d);
    let l2 = norm2(&d);
    if !t.is_positive() { norm2(&p.a) } else if t >= l2 { norm2(&p.b) } else { cross(&p.a, &d).pow(2) / l2 }
}

/// The exact certificate, as in ringarc. Returns (proved, counts).
fn certify(items: &[Item], r1: &Q, delta: &Q, verbose: bool) -> (bool, Count) { certify_depth(items, r1, delta, verbose, 60) }
fn certify_depth(items: &[Item], r1: &Q, delta: &Q, verbose: bool, max_depth: u32) -> (bool, Count) {
    let c = build(items, r1);
    let n = c.len();
    let (zero, one, two) = (Q::zero(), Q::one(), q(2));
    let mut failed = false;
    println!("The curve: {n} pieces ({} segments, {} inner arcs, {} outer arcs)", c.iter().filter(|p| p.kind == Kind::Line).count(), c.iter().filter(|p| p.kind == Kind::Inner).count(), c.iter().filter(|p| p.kind == Kind::Outer).count());
    println!("R1 = {}, DELTA = {}", r1, delta);
    let lo = r1 - delta - &one;
    check((r1 - &one).pow(2) > two && lo.is_positive() && lo.pow(2) < two, "1 + sqrt2 lies strictly between R1 - DELTA and R1", &mut failed);
    check((0..n).all(|k| c[k].b == c[(k + 1) % n].a), "consecutive pieces share an endpoint", &mut failed);
    check(c.iter().filter(|p| p.kind != Kind::Line).all(|p| cross(&p.a, &p.b).is_positive() && dot(&p.a, &p.b).is_positive() && p.ta < p.tb), "each arc runs counterclockwise through less than a quarter turn", &mut failed);
    check(c.iter().filter(|p| p.kind == Kind::Line).all(|p| p.a != p.b), "no segment is degenerate", &mut failed);
    check(c.iter().filter(|p| p.kind == Kind::Line).all(|p| seg_dist2_origin(p) >= one), "every segment stays at distance >= 1 from the origin", &mut failed);
    let clear = (&one + delta).pow(2);
    check(c.iter().filter(|p| p.kind == Kind::Line && p.moves).all(|p| seg_dist2_origin(p) > clear), "the segments that depend on R stay at distance > 1 + DELTA from the origin", &mut failed);
    let inside = |x: &P| { let s = norm2(x); s < q(3) || (&s - q(3)).pow(2) < q(8) };
    check((0..n).all(|k| c[k].kind == Kind::Outer || c[(k + 1) % n].kind == Kind::Outer || inside(&c[k].b)), "every corner that is not the end of an outer arc is at distance < 1 + sqrt2 from the origin", &mut failed);
    let ctx = Ctx { c: &c, delta: delta.clone(), two: two.clone(), lemma: true, max_depth };
    let mut neighbours_ok = true;
    for k in 0..n {
        let (p, r) = (&c[k], &c[(k + 1) % n]);
        neighbours_ok &= match (p.kind, r.kind) {
            (Kind::Line, Kind::Line) => { let (d, e) = (sub(&p.b, &p.a), sub(&r.b, &r.a)); !cross(&d, &e).is_zero() || dot(&d, &e).is_positive() }
            (Kind::Line, Kind::Inner) => dot(&p.a, &p.b) >= one,
            (Kind::Inner, Kind::Line) => dot(&r.b, &r.a) >= one,
            (Kind::Line, Kind::Outer) => inside(&p.a),
            (Kind::Outer, Kind::Line) => inside(&r.b),
            // two arcs of the same circle in a row, each counterclockwise and under a quarter turn
            (Kind::Inner, Kind::Inner) | (Kind::Outer, Kind::Outer) => true,
            _ => false,
        };
    }
    check(neighbours_ok, "neighbouring pieces meet only in their common endpoint (for every R)", &mut failed);
    let mut apart_ok = true;
    for i in 0..n { for j in (i + 2)..n { if i == 0 && j == n - 1 { continue } apart_ok &= ctx.apart(i, j, (&zero, &one), (&zero, &one), 0); } }
    check(apart_ok, "pieces that are not neighbours are disjoint (for every R)", &mut failed);
    // winding: total of signed crossings of the ray along (0,1)
    let mut crossings = 0i32;
    let mut generic = true;
    for p in &c {
        let (sa, sb) = (p.a.0.signum(), p.b.0.signum());
        if sa.is_zero() || sb.is_zero() { generic = false }
        if sa != sb {
            let y = match p.kind {
                Kind::Line => &p.a.1 + (&p.b.1 - &p.a.1) * (-&p.a.0) / (&p.b.0 - &p.a.0),
                _ => if (&p.a.1 + &p.b.1).is_positive() { p.rho.clone() } else { -p.rho.clone() },
            };
            if y.is_positive() { crossings += 1; if p.moves { generic = false } }
        }
    }
    check(generic && crossings == 1, "the ray from the origin along (0, 1) crosses the curve exactly once, in a piece that does not depend on R", &mut failed);
    let mut total = Count::default();
    for i in 0..n { for j in 0..n { ctx.cover(i, j, (&zero, &one), (&zero, &one), 0, &mut total); } }
    println!("Covering of J x J by cells (P0 in the first factor, P1 in the second):");
    println!("  cells examined {}", total.cells);
    println!("  closed by SIDE {}, by DISTANCE {}, by the LEMMA {}", total.side, total.distance, total.lemma);
    println!("  deepest subdivision {}", total.deepest);
    check(total.open == 0, &format!("cells left open: {}", total.open), &mut failed);
    if failed { println!("\nNOT PROVED") } else if verbose {
        println!("\nPROVED: for every R with 1 + sqrt2 < R <= {}, the curve J_R lies in the annulus 1 <= |x| <= R,", r1);
        println!("winds once around the origin, and has no inscribed square of side >= sqrt2.");
    }
    (!failed, total)
}

// ---------------------------------------------------------------- the paper's J_R as a spec

const BASE: &str = "129876,209262;119143,235474;112653,247917;107200,257831;91865,281570;75987,319866;-103980,400448;-180713,354766;-347189,303128;-450000,163075;-372733,63817;-216117,-65488;-174092,-82426;-164562,-85476;-156622,-87837;-144803,-91065;-113728,-98810;-38642,-108089;-26049,-117989;-193004,-128991;-234050,-100235;-131696,-378906;100119,-361827;120775,-377249;174814,-359484;185539,-353512;209628,-338523;420405,-94725;444165,-34911;447162,-25601;450000,-15553;174001,96308;145992,65318;140833,104425;148882,138171";
const ARCS: [(usize, usize, bool, i64, i64); 4] = [
    (0, 3, true, 145422859, 316182530),
    (12, 15, true, -1585919146, -1340000832),
    (24, 26, false, -640355271, -589052050),
    (28, 30, false, -167945170, -148309687),
];
fn paper_items() -> Vec<Item> {
    let (cx, cy, unit) = (dec("-93693.99766"), dec("137562.73891"), dec("233986.245687"));
    let base: Vec<P> = BASE.split(';').map(|p| { let (x, y) = p.split_once(',').unwrap(); ((q(x.parse().unwrap()) - &cx) / &unit, (q(y.parse().unwrap()) - &cy) / &unit) }).collect();
    let grid = Q::new(BigInt::one(), BigInt::one() << 30);
    let mut items = vec![];
    let mut i = 0;
    while i < base.len() {
        if let Some(&(_, last, inner, ka, kb)) = ARCS.iter().find(|c| c.0 == i) {
            items.push(Item::A(if inner { Kind::Inner } else { Kind::Outer }, q(ka) * &grid, q(kb) * &grid, false));
            i = last + 1;
        } else { items.push(Item::V(base[i].clone())); i += 1 }
    }
    items
}

// ---------------------------------------------------------------- floating point (proposes only)

#[derive(Clone, Copy, Debug)]
struct FP { kind: Kind, a: (f64, f64), b: (f64, f64), rho: f64, th0: f64, th1: f64 }

fn fcurve_from_exact(c: &[Piece]) -> Vec<FP> {
    c.iter().map(|p| {
        let a = (f(&p.a.0), f(&p.a.1));
        let b = (f(&p.b.0), f(&p.b.1));
        let th0 = a.1.atan2(a.0);
        let mut th1 = b.1.atan2(b.0);
        if th1 < th0 { th1 += std::f64::consts::TAU }
        FP { kind: p.kind, a, b, rho: f(&p.rho), th0, th1 }
    }).collect()
}

fn fpoint(p: &FP, u: f64) -> (f64, f64) {
    match p.kind {
        Kind::Line => (p.a.0 + u * (p.b.0 - p.a.0), p.a.1 + u * (p.b.1 - p.a.1)),
        _ => { let t = p.th0 + u * (p.th1 - p.th0); (p.rho * t.cos(), p.rho * t.sin()) }
    }
}
fn fenclose(p: &FP, u0: f64, u1: f64) -> ((f64, f64), f64) {
    let c = fpoint(p, 0.5 * (u0 + u1));
    let e = fpoint(p, u0);
    (c, ((c.0 - e.0).hypot(c.1 - e.1)) * 1.0000001)
}
fn fdist(x: (f64, f64), p: &FP) -> f64 {
    match p.kind {
        Kind::Line => {
            let d = (p.b.0 - p.a.0, p.b.1 - p.a.1);
            let w = (x.0 - p.a.0, x.1 - p.a.1);
            let l2 = d.0 * d.0 + d.1 * d.1;
            let t = ((w.0 * d.0 + w.1 * d.1) / l2).clamp(0.0, 1.0);
            (w.0 - t * d.0).hypot(w.1 - t * d.1)
        }
        _ => {
            let mut th = x.1.atan2(x.0);
            while th < p.th0 { th += std::f64::consts::TAU }
            if th <= p.th1 { (x.0.hypot(x.1) - p.rho).abs() } else {
                (x.0 - p.a.0).hypot(x.1 - p.a.1).min((x.0 - p.b.0).hypot(x.1 - p.b.1))
            }
        }
    }
}

/// Floating point, unconfirmed: an estimate (from above, up to rounding and the leaf size) of the
/// largest side of an inscribed square that is not excluded by DISTANCE or the LEMMA.
/// Returns (estimate, witness (P0, P1)).
struct FCtx<'a> { c: &'a [FP], leaf: f64, best: f64, wit: ((f64, f64), (f64, f64)), cells: u64, cap: u64 }
impl FCtx<'_> {
    fn excluded(&self, x: (f64, f64), rad: f64) -> [bool; 3] {
        let mut far = [true; 3];
        for p in self.c {
            let k = match p.kind { Kind::Line => 0, Kind::Inner => 1, Kind::Outer => 2 };
            if far[k] && fdist(x, p) <= rad { far[k] = false }
        }
        far
    }
    fn cover(&mut self, i: usize, j: usize, u: (f64, f64), w: (f64, f64)) {
        self.cells += 1;
        if self.cells > self.cap { self.best = f64::INFINITY; return }
        let (c0, r0) = fenclose(&self.c[i], u.0, u.1);
        let (c1, r1) = fenclose(&self.c[j], w.0, w.1);
        let v = (c1.0 - c0.0, c1.1 - c0.1);
        let reach = v.0.hypot(v.1) + r0 + r1;
        if reach <= self.best { return }
        let p2 = (c1.0 - v.1, c1.1 + v.0);
        let p3 = (c0.0 - v.1, c0.1 + v.0);
        let e2 = self.excluded(p2, 2.0 * r1 + r0);
        if e2.iter().all(|&b| b) { return }
        let e3 = self.excluded(p3, 2.0 * r0 + r1);
        if e3.iter().all(|&b| b) { return }
        let on_inner = [self.c[i].kind == Kind::Inner, self.c[j].kind == Kind::Inner, e2[0] && e2[2], e3[0] && e3[2]];
        let on_outer = [self.c[i].kind == Kind::Outer, self.c[j].kind == Kind::Outer, e2[0] && e2[1], e3[0] && e3[1]];
        for k in 0..4 { if on_inner[k] && on_inner[(k + 1) % 4] && (on_outer[(k + 2) % 4] || on_outer[(k + 3) % 4]) { return } }
        if r0.max(r1) < self.leaf { self.best = self.best.max(v.0.hypot(v.1)); if v.0.hypot(v.1) >= self.best { self.wit = (c0, c1) } return }
        if r0 >= r1 { let m = 0.5 * (u.0 + u.1); self.cover(i, j, (u.0, m), w); self.cover(i, j, (m, u.1), w) }
        else { let m = 0.5 * (w.0 + w.1); self.cover(i, j, u, (w.0, m)); self.cover(i, j, u, (m, w.1)) }
    }
}
fn festimate(c: &[FP], leaf: f64, cap: u64) -> (f64, ((f64, f64), (f64, f64)), u64) {
    let mut cx = FCtx { c, leaf, best: 1.0, wit: ((0.0, 0.0), (0.0, 0.0)), cells: 0, cap };
    let n = c.len();
    // big pairs first so that `best` rises early and prunes
    let mut pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (0..n).map(move |j| (i, j))).collect();
    let mid = |p: &FP| fpoint(p, 0.5);
    pairs.sort_by(|&(a, b), &(x, y)| { let d = |i: usize, j: usize| { let (p, r) = (mid(&c[i]), mid(&c[j])); (p.0 - r.0).hypot(p.1 - r.1) }; d(y, x).partial_cmp(&d(b, a)).unwrap() });
    for (i, j) in pairs { cx.cover(i, j, (0.0, 1.0), (0.0, 1.0)); if cx.best.is_infinite() { break } }
    (cx.best, cx.wit, cx.cells)
}

// ---------------------------------------------------------------- families (floating point)

/// A curve given by angles (degrees) and radii, as float pieces. Items: ('v', angle, radius) or
/// ('i'/'o', angle0, angle1). Built like the exact spec. Outer radius R.
fn fbuild(items: &[(char, f64, f64)], big_r: f64) -> Vec<FP> {
    let rad = |d: f64| d.to_radians();
    let mut seq: Vec<FP> = vec![];
    for &(k, x, y) in items {
        match k {
            'v' => { let p = (y * rad(x).cos(), y * rad(x).sin()); seq.push(FP { kind: Kind::Line, a: p, b: p, rho: 0.0, th0: 0.0, th1: 0.0 }) }
            'p' => { seq.push(FP { kind: Kind::Line, a: (x, y), b: (x, y), rho: 0.0, th0: 0.0, th1: 0.0 }) }
            _ => {
                let rho = if k == 'i' { 1.0 } else { big_r };
                let (t0, mut t1) = (rad(x), rad(y));
                if t1 < t0 { t1 += std::f64::consts::TAU }
                // split into pieces under 80 degrees
                let m = ((t1 - t0) / rad(80.0)).ceil().max(1.0) as usize;
                for s in 0..m {
                    let a0 = t0 + (t1 - t0) * s as f64 / m as f64;
                    let a1 = t0 + (t1 - t0) * (s + 1) as f64 / m as f64;
                    seq.push(FP { kind: if k == 'i' { Kind::Inner } else { Kind::Outer }, a: (rho * a0.cos(), rho * a0.sin()), b: (rho * a1.cos(), rho * a1.sin()), rho, th0: a0, th1: a1 });
                }
            }
        }
    }
    let n = seq.len();
    let mut out = vec![];
    for i in 0..n {
        let cur = seq[i];
        if cur.kind != Kind::Line { out.push(cur) }
        let nx = seq[(i + 1) % n];
        let d = (cur.b.0 - nx.a.0).hypot(cur.b.1 - nx.a.1);
        if d > 1e-12 { out.push(FP { kind: Kind::Line, a: cur.b, b: nx.a, rho: 0.0, th0: 0.0, th1: 0.0 }) }
    }
    out
}

/// Float sanity of a candidate (search filter only, final candidates are checked exactly):
/// segments at distance >= 1 from the origin, pieces pairwise disjoint except neighbours,
/// winding number 1 about the origin.
fn fpoly(p: &FP) -> Vec<(f64, f64)> {
    if p.kind == Kind::Line { vec![p.a, p.b] } else { (0..=8).map(|k| fpoint(p, k as f64 / 8.0)).collect() }
}
fn segx(a: (f64, f64), b: (f64, f64), c: (f64, f64), d: (f64, f64)) -> bool {
    let o = |p: (f64, f64), q: (f64, f64), r: (f64, f64)| (q.0 - p.0) * (r.1 - p.1) - (q.1 - p.1) * (r.0 - p.0);
    let (d1, d2, d3, d4) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
    d1 * d2 <= 0.0 && d3 * d4 <= 0.0
}
fn fvalid(c: &[FP]) -> bool {
    let mut turn = 0.0;
    for p in c {
        if p.kind == Kind::Line {
            let d = (p.b.0 - p.a.0, p.b.1 - p.a.1);
            let l2 = d.0 * d.0 + d.1 * d.1;
            if l2 < 1e-12 { return false }
            let t = (-(p.a.0 * d.0 + p.a.1 * d.1) / l2).clamp(0.0, 1.0);
            if (p.a.0 + t * d.0).hypot(p.a.1 + t * d.1) < 1.0 - 1e-9 { return false }
            if p.a.0.hypot(p.a.1) > 2.4142 && p.b.0.hypot(p.b.1) > 2.4142 { return false }
            turn += (p.a.0 * p.b.1 - p.a.1 * p.b.0).atan2(p.a.0 * p.b.0 + p.a.1 * p.b.1);
        } else { turn += p.th1 - p.th0 }
    }
    if (turn - std::f64::consts::TAU).abs() > 1e-6 { return false }
    let n = c.len();
    let polys: Vec<_> = c.iter().map(fpoly).collect();
    for i in 0..n {
        for j in (i + 1)..n {
            let adj = j == i + 1 || (i == 0 && j == n - 1);
            for (ka, sa) in polys[i].windows(2).enumerate() {
                for (kb, sb) in polys[j].windows(2).enumerate() {
                    if adj {
                        // skip the shared end
                        let la = polys[i].len() - 2; let lb = polys[j].len() - 2;
                        if j == i + 1 && ka == la && kb == 0 { continue }
                        if i == 0 && j == n - 1 && ka == 0 && kb == lb { continue }
                    }
                    if segx(sa[0], sa[1], sb[0], sb[1]) { return false }
                }
            }
        }
    }
    true
}

fn family(name: &str, x: &[f64]) -> Vec<(char, f64, f64)> {
    if let Some(t) = name.strip_prefix("sym:") {
        // mirror-symmetric about the x-axis: outer arc [-c, c], half items (angles in (0,180)),
        // an axis vertex at 180 degrees with radius rb, then the mirror image of the half items
        let toks: Vec<&str> = t.split('_').collect();
        let c = x[0];
        let half: Vec<(char, f64, f64)> = toks.iter().enumerate().map(|(k, tk)| (tk.chars().next().unwrap(), x[1 + 2 * k], x[2 + 2 * k])).collect();
        let rb = x[1 + 2 * toks.len()];
        let mut out = vec![('o', -c, c)];
        out.extend(half.iter().cloned());
        out.push(('v', 180.0, rb));
        for &(k, a, b) in half.iter().rev() { if k == 'v' { out.push(('v', -a, b)) } else { out.push((k, -b, -a)) } }
        return out;
    }
    if name.contains('_') {
        // template, e.g. "i_v_v_i_v_o_v": arcs take (angle0, angle1), vertices (angle, radius)
        return name.split('_').enumerate().map(|(k, t)| (t.chars().next().unwrap(), x[2 * k], x[2 * k + 1])).collect();
    }
    match name {
        // (a) one inner arc [x0, x1], one outer arc [x2, x3], two straight sides
        "a" => vec![('i', x[0], x[1]), ('o', x[2], x[3])],
        // (b) the same with a kink (angle, radius) in each side
        "b" => vec![('i', x[0], x[1]), ('v', x[4], x[5]), ('o', x[2], x[3]), ('v', x[6], x[7])],
        // (b2) one kink, only on the side from the outer arc back to the inner arc
        "b2" => vec![('i', x[0], x[1]), ('o', x[2], x[3]), ('v', x[4], x[5])],
        // (b3) one kink, on the side from the inner arc to the outer arc
        "b3" => vec![('i', x[0], x[1]), ('v', x[4], x[5]), ('o', x[2], x[3])],
        // (b4) two kinks on the side from outer back to inner
        "b4" => vec![('i', x[0], x[1]), ('o', x[2], x[3]), ('v', x[4], x[5]), ('v', x[6], x[7])],
        _ => panic!("family"),
    }
}
fn fam_dim(name: &str) -> usize { if let Some(t) = name.strip_prefix("sym:") { return 2 + 2 * t.split('_').count() } if name.contains('_') { return 2 * name.split('_').count() } match name { "a" => 4, "b" | "b4" => 8, "b2" | "b3" => 6, _ => 0 } }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn gauss(&mut self) -> f64 { let (a, b) = (self.next().max(1e-300), self.next()); (-2.0 * a.ln()).sqrt() * (std::f64::consts::TAU * b).cos() }
}

fn score(name: &str, x: &[f64], big_r: f64, leaf: f64) -> f64 {
    let c = fbuild(&family(name, x), big_r);
    if !fvalid(&c) { return 9.0 }
    festimate(&c, leaf, 3_000_000).0
}

fn search(name: &str, seed: u64, starts: &[Vec<f64>], iters: usize) {
    let big_r = 1.0 + 2f64.sqrt() + 1e-6;
    let mut rng = Rng(seed | 1);
    let dim = fam_dim(name);
    let mut global = (9.0, vec![]);
    for (si, st) in starts.iter().enumerate() {
        let mut x = st.clone();
        let mut s = score(name, &x, big_r, 2e-3);
        let mut step = 6.0;
        for it in 0..iters {
            let mut y = x.clone();
            for k in 0..dim {
                let sc = if let Some(t) = name.strip_prefix("sym:") { let toks: Vec<&str> = t.split('_').collect(); if k == 0 { 1.0 } else if k == 1 + 2 * toks.len() { 0.03 } else if (k - 1) % 2 == 1 && toks[(k - 1) / 2] == "v" { 0.03 } else { 1.0 } } else if name.contains('_') { if k % 2 == 1 && name.split('_').nth(k / 2) == Some("v") { 0.03 } else { 1.0 } } else if name != "a" && k >= 4 && k % 2 == 1 { 0.03 } else { 1.0 }; // radii move less
                if rng.next() < 0.5 { y[k] += step * sc * rng.gauss() }
            }
            let sy = score(name, &y, big_r, 2e-3);
            if sy < s { x = y; s = sy }
            if it % 60 == 59 { step = (step * 0.7).max(0.05) }
        }
        let fine = score(name, &x, big_r, 2e-4);
        println!("family {name} start {si}: estimate of largest side {fine:.5} (sqrt2 = 1.41421) at x = {:?}  [floating point, unconfirmed]", x.iter().map(|v| (v * 1000.0).round() / 1000.0).collect::<Vec<_>>());
        if fine < global.0 { global = (fine, x) }
    }
    println!("family {name} best: {:.5} at {:?}  [floating point, unconfirmed]", global.0, global.1);
}

// ---------------------------------------------------------------- simplification (floating point)

fn score_items(items: &[(char, f64, f64)], big_r: f64, leaf: f64) -> f64 {
    let c = fbuild(items, big_r);
    if !fvalid(&c) { return 9.0 }
    festimate(&c, leaf, 2_000_000).0
}

/// J_R as polar items (from the curve itself, floating point).
fn paper_polar() -> Vec<(char, f64, f64)> {
    let c = build(&paper_items(), &dec("2.4142136"));
    let fc = fcurve_from_exact(&c);
    let mut out = vec![];
    for (k, p) in fc.iter().enumerate() {
        match p.kind {
            Kind::Line => {
                // the start of a segment is a vertex unless the previous piece is an arc
                let prev = &fc[(k + fc.len() - 1) % fc.len()];
                if prev.kind == Kind::Line { out.push(('v', p.a.1.atan2(p.a.0).to_degrees().rem_euclid(360.0), p.a.0.hypot(p.a.1))) }
            }
            _ => out.push((if p.kind == Kind::Inner { 'i' } else { 'o' }, p.th0.to_degrees().rem_euclid(360.0), p.th1.to_degrees().rem_euclid(360.0))),
        }
    }
    out
}

fn local(items: &[(char, f64, f64)], iters: usize, rng: &mut Rng, big_r: f64, step0: f64) -> (Vec<(char, f64, f64)>, f64) {
    let mut x = items.to_vec();
    let mut s = score_items(&x, big_r, 2e-4);
    let mut step = step0;
    for it in 0..iters {
        let mut y = x.clone();
        let k = (rng.next() * y.len() as f64) as usize;
        let k = k.min(y.len() - 1);
        let (t, a, b) = y[k];
        if t == 'v' { y[k] = (t, a + step * rng.gauss(), (b + 0.02 * step * rng.gauss()).max(1.0)) } else { y[k] = (t, a + step * rng.gauss(), b + step * rng.gauss()) }
        let sy = score_items(&y, big_r, 2e-4);
        if sy <= s { x = y; s = sy }
        if it % 100 == 99 { step = (step * 0.8).max(0.05) }
    }
    (x, s)
}

fn parse_items(t: &str) -> Vec<(char, f64, f64)> {
    t.split_whitespace().map(|w| {
        let k = w.chars().next().unwrap();
        let inner = &w[2..w.len() - 1];
        let (a, b) = inner.split_once(',').unwrap();
        (k, a.parse().unwrap(), b.parse().unwrap())
    }).collect()
}

fn simplify(start: Vec<(char, f64, f64)>, keep_arcs: bool, seed: u64, iters: usize, target: f64) {
    let big_r = 1.0 + 2f64.sqrt() + 1e-6;
    let mut rng = Rng(seed | 1);
    let mut cur = start;
    let show = |v: &[(char, f64, f64)]| v.iter().map(|(t, a, b)| format!("{t}({a:.3},{b:.4})")).collect::<Vec<_>>().join(" ");
    if std::env::var("PRE").is_ok() { let (z, sc) = local(&cur, 3 * iters, &mut rng, big_r, 2.0); println!("pre-optimised: {:.5}\n  {}", sc, show(&z)); cur = z; }
    println!("start: {} items, estimate {:.5} [floating point, unconfirmed]", cur.len(), score_items(&cur, big_r, 2e-4));
    loop {
        let mut best: Option<(Vec<(char, f64, f64)>, f64)> = None;
        for k in 0..cur.len() {
            if cur[k].0 != 'v' && (keep_arcs || cur.iter().filter(|z| z.0 == cur[k].0).count() == 1) { continue }
            let mut y = cur.clone();
            y.remove(k);
            let (z, s) = local(&y, iters / 5, &mut rng, big_r, 1.0);
            if best.as_ref().map_or(true, |b| s < b.1) { best = Some((z, s)) }
        }
        if let Some((z, s)) = best.take() { let (z2, s2) = local(&z, iters, &mut rng, big_r, 0.5); best = Some(if s2 <= s { (z2, s2) } else { (z, s) }) }
        match best {
            Some((z, s)) if s < target => {
                let fine = score_items(&z, big_r, 5e-5);
                let n = fbuild(&z, big_r).len();
                println!("{} items, {} pieces: estimate {:.5} (fine {:.5})  [floating point, unconfirmed]\n  {}", z.len(), n, s, fine, show(&z));
                cur = z;
            }
            _ => { println!("no further removal keeps the estimate below {target}"); break }
        }
    }
}


// ---------------------------------------------------------------- validation of flip / split / arcs in a row

/// nice9, the certified 10-piece curve (code/results/ringnice/nice9.spec), embedded for validation.
const NICE9: &str = "R1 2.4142136\nDELTA 0.00000004\ninner 11/100 7/10\ninner 7/10 203/100\nv -13/20 26/25\nv -179/100 -11/25\ninner -279/100 -3/5\nv -51/100 -111/50\nouter -69/100 -1/5\nv 59/50 -1/2\n";

/// Cover counts only (no other checks), for comparing two descriptions of congruent curves.
fn cover_all(c: &[Piece], delta: &Q, max_depth: u32) -> Count {
    let ctx = Ctx { c, delta: delta.clone(), two: q(2), lemma: true, max_depth };
    let mut t = Count::default();
    let (z, o) = (Q::zero(), Q::one());
    for i in 0..c.len() { for j in 0..c.len() { ctx.cover(i, j, (&z, &o), (&z, &o), 0, &mut t); } }
    t
}
fn on_curve(x: &P, c: &[Piece]) -> bool {
    c.iter().any(|p| match p.kind {
        Kind::Line => cross(&sub(&p.b, &p.a), &sub(x, &p.a)).is_zero() && !dot(&sub(x, &p.a), &sub(x, &p.b)).is_positive(),
        _ => norm2(x) == &p.rho * &p.rho && !cross(&p.a, x).is_negative() && !cross(x, &p.b).is_negative(),
    })
}
fn rotate_half(items: &[Item]) -> Vec<Item> {
    items.iter().map(|it| match it { Item::V(p) => Item::V((-p.0.clone(), -p.1.clone())), Item::A(k, a, b, fl) => Item::A(*k, a.clone(), b.clone(), !fl) }).collect()
}
fn same(a: &Count, b: &Count) -> bool { a.cells == b.cells && a.side == b.side && a.distance == b.distance && a.lemma == b.lemma && a.open == b.open }

/// Validations 4-6: the code paths used by nice9 and the rounder curves but not by the paper's J_R.
fn validate_more() -> bool {
    let nice = parse_spec(NICE9);
    let (r1, delta) = (nice.r1.clone(), nice.delta.clone());
    let it = |s: &str| parse_spec(s).items;
    // 4: the unit circle as six arcs, two of them flipped, every one followed by an arc
    println!("VALIDATION 4: the unit circle given as 6 arcs (2 flipped, all in a row) contains the square (1,0),(0,1),(-1,0),(0,-1)");
    println!("  of side sqrt2; the certifier must leave cells open and report NOT PROVED (expected)");
    let circle = it("inner -1/2 0\ninner 0 1/2\ninner 1/2 2\ninner -1/2 0 flip\ninner 0 1/2 flip\ninner -2 -1/2\n");
    let cc = build(&circle, &r1);
    let sq: Vec<P> = vec![(q(1), q(0)), (q(0), q(1)), (q(-1), q(0)), (q(0), q(-1))];
    let witness = cc.len() == 6 && cc.iter().all(|p| p.kind == Kind::Inner) && sq.iter().all(|x| on_curve(x, &cc)) && (0..4).all(|k| dist2(&sq[k], &sq[(k + 1) % 4]) == q(2));
    println!("  exact witness: the four corners lie on the curve, consecutive distances^2 = 2: {witness}");
    let (ok4, n4) = certify_depth(&circle, &r1, &delta, false, 14);
    let fe = festimate(&fcurve_from_exact(&cc), 2e-4, 50_000_000).0;
    println!("  float estimate of the largest side {fe:.6} (sqrt2 = 1.414214)  [floating point]");
    let v4 = witness && !ok4 && n4.open > 0 && (fe - 2f64.sqrt()).abs() < 1e-3;
    println!("VALIDATION 4 {}", if v4 { "PASSED (not certified, cells open, square found)" } else { "FAILED" });
    // 5: flip. nice9 rotated by 180 degrees (vertices negated, every arc flipped) must give identical cover counts;
    // and an arc of nice9 rewritten flipped (-d(t) = d(-1/t)) has the same end points and the curve still certifies.
    println!("VALIDATION 5: flip. (a) nice9 rotated by 180 degrees via 'flip' must have identical cover counts;");
    println!("  (b) nice9 with its first arc written flipped (t -> -1/t) must have the same points and still be PROVED");
    let cn = build(&nice.items, &r1);
    let rot = rotate_half(&nice.items);
    let cr = build(&rot, &r1);
    let pts_ok = cn.len() == cr.len() && cn.iter().zip(&cr).all(|(p, r)| p.a == (-r.a.0.clone(), -r.a.1.clone()) && p.b == (-r.b.0.clone(), -r.b.1.clone()) && p.kind == r.kind && p.moves == r.moves);
    let (na, nb) = (cover_all(&cn, &delta, 60), cover_all(&cr, &delta, 60));
    println!("  (a) pieces negated exactly: {pts_ok}; counts {:?} / {:?}", (na.cells, na.side, na.distance, na.lemma, na.open), (nb.cells, nb.side, nb.distance, nb.lemma, nb.open));
    let alt = NICE9.replace("inner 11/100 7/10", "inner -100/11 -10/7 flip");
    let ca = build(&parse_spec(&alt).items, &r1);
    let same_pts = ca.len() == cn.len() && ca.iter().zip(&cn).all(|(x, y)| x.a == y.a && x.b == y.b);
    let (ok5b, _) = certify(&parse_spec(&alt).items, &r1, &delta, false);
    let v5 = pts_ok && same(&na, &nb) && na.open == 0 && same_pts && ok5b;
    println!("  (b) same end points: {same_pts}, proved: {ok5b}");
    println!("VALIDATION 5 {}", if v5 { "PASSED" } else { "FAILED" });
    // 6: splitting arcs differently (all three arcs) must not change the verdict, for nice9 (proved) and the circle (not)
    println!("VALIDATION 6: splitting arcs at other points must not change the verdict");
    let split = "R1 2.4142136\nDELTA 0.00000004\ninner 11/100 3/4\ninner 3/4 203/100\nv -13/20 26/25\nv -179/100 -11/25\ninner -279/100 -3/4\ninner -3/4 -3/5\nv -51/100 -111/50\nouter -69/100 -1/2\nouter -1/2 -1/5\nv 59/50 -1/2\n";
    let (ok6a, n6) = certify(&it(split), &r1, &delta, false);
    println!("  nice9 split differently (13 pieces): proved {ok6a}, cells {}", n6.cells);
    let circle2 = it("inner -1/3 1/3\ninner 1/3 3/2\ninner -2/3 0 flip\ninner 0 2/3 flip\ninner -3/2 -1/3\n");
    let (ok6b, n6b) = certify_depth(&circle2, &r1, &delta, false, 14);
    println!("  circle split differently: proved {ok6b}, open {}", n6b.open);
    let v6 = ok6a && !ok6b && n6b.open > 0;
    println!("VALIDATION 6 {}", if v6 { "PASSED" } else { "FAILED" });
    v4 && v5 && v6
}


// ---------------------------------------------------------------- design templates (floating point proposes)
//
// A template is a spec whose numbers may be free variables: a field is a rational, `name=init`
// (declares a variable), `name` or `-name` (reuses one, so values can be shared). Two more items:
//   tend S     a vertex at the end of the previous arc + S * (unit counterclockwise tangent there)
//   tstart S   a vertex at the start of the next arc - S * (unit tangent there)
// so the segment joining it to the arc is tangent to the circle. On the unit circle the tangent
// at d(t) is (-2t, 1-t^2)/(1+t^2): rational, so a template with rational values is a spec.
// Only `export` writes a spec, and only when no variable is left (all values snapped).

#[derive(Clone, Debug)]
enum Fld { Lit(Q), Var(usize, bool) }
#[derive(Clone, Debug)]
enum TItem { V(Fld, Fld), A(Kind, Fld, Fld, bool), TEnd(Fld), TStart(Fld), TCorner }
struct Tmpl { r1: Q, delta: Q, items: Vec<TItem>, names: Vec<String>, init: Vec<f64> }

fn parse_tmpl(text: &str) -> Tmpl {
    let mut t = Tmpl { r1: dec("2.4142136"), delta: dec("0.00000004"), items: vec![], names: vec![], init: vec![] };
    let mut fld = |w: &str, t: &mut Tmpl| -> Fld {
        if let Some((n, v)) = w.split_once('=') { t.names.push(n.to_string()); t.init.push(v.parse().unwrap()); return Fld::Var(t.names.len() - 1, false) }
        let (neg, n) = if let Some(n) = w.strip_prefix('-') { (true, n) } else { (false, w) };
        if let Some(k) = t.names.iter().position(|x| x == n) { return Fld::Var(k, neg) }
        Fld::Lit(dec(w))
    };
    for l in text.lines() {
        let l = l.split('#').next().unwrap().trim();
        if l.is_empty() { continue }
        let w: Vec<&str> = l.split_whitespace().collect();
        match w[0] {
            "R1" => t.r1 = dec(w[1]),
            "DELTA" => t.delta = dec(w[1]),
            "v" => { let a = fld(w[1], &mut t); let b = fld(w[2], &mut t); t.items.push(TItem::V(a, b)) }
            "inner" | "outer" => { let a = fld(w[1], &mut t); let b = fld(w[2], &mut t); t.items.push(TItem::A(if w[0] == "inner" { Kind::Inner } else { Kind::Outer }, a, b, w.get(3) == Some(&"flip"))) }
            "tend" => { let a = fld(w[1], &mut t); t.items.push(TItem::TEnd(a)) }
            "tstart" => { let a = fld(w[1], &mut t); t.items.push(TItem::TStart(a)) }
            "tcorner" => t.items.push(TItem::TCorner),
            _ => panic!("bad line {l}"),
        }
    }
    t
}
fn fq(x: f64) -> Q { Q::from_float(x).unwrap() }
fn fval(f: &Fld, x: &[f64]) -> Q { match f { Fld::Lit(v) => v.clone(), Fld::Var(k, neg) => if *neg { -fq(x[*k]) } else { fq(x[*k]) } } }
/// unit counterclockwise tangent of the arc item at parameter t (radius rho)
fn tangent(t: &Q, flip: bool) -> P {
    let d = Q::one() + t * t;
    let v = (-(q(2) * t) / &d, (Q::one() - t * t) / &d);
    if flip { (-v.0, -v.1) } else { v }
}
fn instantiate(t: &Tmpl, x: &[f64], big_r: &Q) -> Vec<Item> {
    let n = t.items.len();
    let arcinfo = |it: &TItem| -> Option<(Kind, Q, Q, bool)> { if let TItem::A(k, a, b, fl) = it { Some((*k, fval(a, x), fval(b, x), *fl)) } else { None } };
    let mut out = vec![];
    for (i, it) in t.items.iter().enumerate() {
        match it {
            TItem::V(a, b) => out.push(Item::V((fval(a, x), fval(b, x)))),
            TItem::A(..) => { let (k, a, b, fl) = arcinfo(it).unwrap(); out.push(Item::A(k, a, b, fl)) }
            TItem::TEnd(s) => {
                let (k, _, tb, fl) = arcinfo(&t.items[(i + n - 1) % n]).expect("tend after an arc");
                let rho = if k == Kind::Inner { Q::one() } else { big_r.clone() };
                let (p, d, s) = (circle_point(&rho, &tb, fl), tangent(&tb, fl), fval(s, x));
                out.push(Item::V((&p.0 + &s * &d.0, &p.1 + &s * &d.1)))
            }
            TItem::TStart(s) => {
                let (k, ta, _, fl) = arcinfo(&t.items[(i + 1) % n]).expect("tstart before an arc");
                let rho = if k == Kind::Inner { Q::one() } else { big_r.clone() };
                let (p, d, s) = (circle_point(&rho, &ta, fl), tangent(&ta, fl), fval(s, x));
                out.push(Item::V((&p.0 - &s * &d.0, &p.1 - &s * &d.1)))
            }
            TItem::TCorner => {
                // intersection of the tangent lines at the end of the previous arc and the start of the next
                let (k1, _, tb, f1) = arcinfo(&t.items[(i + n - 1) % n]).expect("tcorner after an arc");
                let (k2, ta, _, f2) = arcinfo(&t.items[(i + 1) % n]).expect("tcorner before an arc");
                assert!(k1 == Kind::Inner && k2 == Kind::Inner);
                let (p, r) = (circle_point(&Q::one(), &tb, f1), circle_point(&Q::one(), &ta, f2));
                // p.x X + p.y Y = 1, r.x X + r.y Y = 1
                let det = cross(&p, &r);
                if det.is_zero() { out.push(Item::V(p)); continue }
                out.push(Item::V(((&r.1 - &p.1) / &det, (&p.0 - &r.0) / &det)))
            }
        }
    }
    out
}
/// Float checks of the conditions the exact certificate imposes (filter only).
fn fvalid_spec(c: &[Piece], delta: f64) -> bool {
    let n = c.len();
    for (k, p) in c.iter().enumerate() {
        if p.kind != Kind::Line {
            let (a, b) = ((f(&p.a.0), f(&p.a.1)), (f(&p.b.0), f(&p.b.1)));
            if !(a.0 * b.1 - a.1 * b.0 > 1e-9 && a.0 * b.0 + a.1 * b.1 > 1e-9 && p.ta < p.tb) { return false }
        } else {
            let d = f(&seg_dist2_origin(p)).sqrt();
            if d < 1.0 - 1e-12 || (p.moves && d <= 1.0 + delta + 1e-9) { return false }
        }
        let nx = &c[(k + 1) % n];
        if p.kind != Kind::Outer && nx.kind != Kind::Outer && f(&p.b.0).hypot(f(&p.b.1)) > 2.41421 { return false }
    }
    fvalid(&fcurve_from_exact(c))
}
fn tscore(t: &Tmpl, x: &[f64], leaf: f64) -> f64 {
    let items = instantiate(t, x, &t.r1);
    let c = build(&items, &t.r1);
    if !fvalid_spec(&c, f(&t.delta)) { return 9.0 }
    festimate(&fcurve_from_exact(&c), leaf, 3_000_000).0
}
fn topt(t: &Tmpl, x0: &[f64], iters: usize, rng: &mut Rng, step0: f64) -> (Vec<f64>, f64) {
    let mut x = x0.to_vec();
    let mut s = tscore(t, &x, 2e-4);
    if x.is_empty() { return (x, s) }
    let mut step = step0;
    for it in 0..iters {
        let mut y = x.clone();
        let k = ((rng.next() * y.len() as f64) as usize).min(y.len() - 1);
        y[k] += step * rng.gauss();
        if rng.next() < 0.3 { let k2 = ((rng.next() * y.len() as f64) as usize).min(y.len() - 1); y[k2] += step * rng.gauss() }
        let sy = tscore(t, &y, 2e-4);
        if sy <= s { x = y; s = sy }
        if it % 200 == 199 { step = (step * 0.7).max(0.002) }
    }
    (x, s)
}
fn show_tmpl(t: &Tmpl, x: &[f64]) -> String {
    let fs = |f: &Fld| match f { Fld::Lit(v) => v.to_string(), Fld::Var(k, neg) => format!("{}{}={:.4}", if *neg { "-" } else { "" }, t.names[*k], x[*k]) };
    let mut seen = vec![false; x.len()];
    let mut fs2 = |f: &Fld| -> String { match f { Fld::Var(k, neg) => { if seen[*k] { format!("{}{}", if *neg { "-" } else { "" }, t.names[*k]) } else { seen[*k] = true; if *neg { format!("-{}", t.names[*k]) } else { fs(f) } } } _ => fs(f) } };
    let mut out = format!("R1 {}\nDELTA {}\n", t.r1, t.delta);
    for it in &t.items {
        let l = match it {
            TItem::V(a, b) => format!("v {} {}", fs2(a), fs2(b)),
            TItem::A(k, a, b, fl) => format!("{} {} {}{}", if *k == Kind::Inner { "inner" } else { "outer" }, fs2(a), fs2(b), if *fl { " flip" } else { "" }),
            TItem::TEnd(s) => format!("tend {}", fs2(s)),
            TItem::TStart(s) => format!("tstart {}", fs2(s)),
            TItem::TCorner => "tcorner".to_string(),
        };
        out += &l; out.push('\n');
    }
    out
}
/// Nice rationals near v: denominators from `dens`, ordered by denominator, then by distance.
fn nice_near(v: f64, dens: &[i64], radius: f64) -> Vec<Q> {
    let mut c: Vec<(i64, f64, Q)> = vec![];
    for &d in dens {
        let lo = ((v - radius) * d as f64).ceil() as i64;
        let hi = ((v + radius) * d as f64).floor() as i64;
        for n in lo..=hi { let qv = Q::new(BigInt::from(n), BigInt::from(d)); if *qv.denom() == BigInt::from(d) || d == 1 { c.push((d, (n as f64 / d as f64 - v).abs(), qv)) } }
    }
    c.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.partial_cmp(&b.1).unwrap()));
    c.into_iter().map(|z| z.2).collect()
}

// ---------------------------------------------------------------- main

fn tikz(c: &[Piece]) {
    let fc = fcurve_from_exact(c);
    let lim = 1.0 + 2f64.sqrt();
    println!("\\begin{{tikzpicture}}[x=2.1cm,y=2.1cm,line join=round,line cap=round]");
    println!("\\draw[black!35, line width=0.4pt] (0,0) circle (1);");
    println!("\\draw[black!35, line width=0.4pt, dashed] (0,0) circle ({lim:.4});");
    println!("\\fill[black!60] (0,0) circle (0.8pt);");
    if let Ok(th) = std::env::var("SQUARE") {
        // the square of the lemma: P0 at angle th, P1 at th + 225 degrees, the other two at radius 1 + sqrt2
        let th: f64 = th.parse::<f64>().unwrap().to_radians();
        let p0 = (th.cos(), th.sin());
        let p1 = ((th + 1.25 * std::f64::consts::PI).cos(), (th + 1.25 * std::f64::consts::PI).sin());
        let v = (p1.0 - p0.0, p1.1 - p0.1);
        let (p2, p3) = ((p1.0 - v.1, p1.1 + v.0), (p0.0 - v.1, p0.1 + v.0));
        println!("\\draw[sqC, dashed, line width=0.7pt] ({:.4},{:.4}) -- ({:.4},{:.4}) -- ({:.4},{:.4}) -- ({:.4},{:.4}) -- cycle;", p0.0, p0.1, p1.0, p1.1, p2.0, p2.1, p3.0, p3.1);
    }
    for p in &fc {
        match p.kind {
            Kind::Line => println!("\\draw[black, line width=0.6pt] ({:.4},{:.4}) -- ({:.4},{:.4});", p.a.0, p.a.1, p.b.0, p.b.1),
            _ => println!("\\draw[{}, line width=2.2pt] ({:.4},{:.4}) arc ({:.3}:{:.3}:{:.5});", if p.kind == Kind::Inner { "inC" } else { "outC" }, p.a.0, p.a.1, p.th0.to_degrees(), p.th1.to_degrees(), p.rho),
        }
    }
    println!("\\end{{tikzpicture}}");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("validate");
    match cmd {
        "validate" => {
            println!("VALIDATION 1: the paper's curve J_R, read as a spec; must reproduce ringarc's proof.txt");
            println!("  (expected: 29 pieces, 39661 cells, SIDE 537, DISTANCE 19269, LEMMA 445, 0 open)");
            let (ok, n) = certify(&paper_items(), &dec("2.4142136"), &dec("0.00000004"), false);
            let rep = ok && n.cells == 39661 && n.side == 537 && n.distance == 19269 && n.lemma == 445 && n.open == 0;
            println!("VALIDATION 1 {}", if rep { "PASSED (counts identical to the paper)" } else { "FAILED" });
            println!("VALIDATION 2: the same curve at R = 2.41 < 1 + sqrt2 without the lemma must leave cells open (Matschke)");
            let c = build(&paper_items(), &dec("2.41"));
            let ctx = Ctx { c: &c, delta: Q::zero(), two: q(2), lemma: false, max_depth: 16 };
            let mut t = Count::default();
            let (z, o) = (Q::zero(), Q::one());
            for i in 0..c.len() { for j in 0..c.len() { ctx.cover(i, j, (&z, &o), (&z, &o), 0, &mut t); } }
            println!("  cells {}, left open {}", t.cells, t.open);
            let v2 = t.open > 0;
            println!("VALIDATION 2 {}", if v2 { "PASSED" } else { "FAILED" });
            println!("VALIDATION 3: float estimator on J_R (R just above 1+sqrt2) must report < sqrt2, and on the unit circle split in 4 arcs ~ sqrt2");
            let fc = fcurve_from_exact(&build(&paper_items(), &dec("2.4142136")));
            let (e, _, cells) = festimate(&fc, 2e-4, 50_000_000);
            println!("  J_R: estimate {e:.6}, cells {cells}  [floating point]");
            let circ = fbuild(&[('i', 0.0, 359.999999)], 2.5);
            let (e2, _, _) = festimate(&circ, 2e-4, 50_000_000);
            println!("  unit circle: estimate {e2:.6} (inscribed squares of side sqrt2 = 1.414214)  [floating point]");
            let v3 = e < 2f64.sqrt() && (e2 - 2f64.sqrt()).abs() < 1e-3;
            println!("VALIDATION 3 {}", if v3 { "PASSED" } else { "FAILED" });
            let v456 = validate_more();
            std::process::exit(if rep && v2 && v3 && v456 { 0 } else { 1 });
        }
        "exact" => {
            let sp = read_spec(&args[2]);
            let (ok, _) = certify(&sp.items, &sp.r1, &sp.delta, true);
            std::process::exit(if ok { 0 } else { 1 });
        }
        "float" => {
            let sp = read_spec(&args[2]);
            let r: Q = args.get(3).map(|s| dec(s)).unwrap_or(sp.r1.clone());
            let fc = fcurve_from_exact(&build(&sp.items, &r));
            let (e, w, cells) = festimate(&fc, 1e-4, 100_000_000);
            println!("largest side estimate {e:.6} at P0=({:.4},{:.4}) P1=({:.4},{:.4}), cells {cells}  [floating point, unconfirmed]", w.0.0, w.0.1, w.1.0, w.1.1);
        }
        "fsearch" => {
            // ringnice fsearch FAMILY seed iters x1,x2,...;x1,...
            let name = &args[2];
            let seed: u64 = args[3].parse().unwrap();
            let iters: usize = args[4].parse().unwrap();
            let starts: Vec<Vec<f64>> = if let Some(k) = args[5].strip_prefix("random:") {
                let mut g = Rng(seed * 7919 + 13);
                let dim = fam_dim(name);
                (0..k.parse::<usize>().unwrap()).map(|_| (0..dim).map(|d| if name != "a" && d >= 4 && d % 2 == 1 { 1.1 + 1.2 * g.next() } else { 360.0 * g.next() }).collect()).collect()
            } else { args[5].split(';').map(|s| s.split(',').map(|v| v.parse().unwrap()).collect()).collect() };
            search(name, seed, &starts, iters);
        }
        "feval" => {
            let name = &args[2];
            let x: Vec<f64> = args[3].split(',').map(|v| v.parse().unwrap()).collect();
            let big_r = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(1.0 + 2f64.sqrt() + 1e-6);
            let c = fbuild(&family(name, &x), big_r);
            println!("valid {}", fvalid(&c));
            let (e, w, cells) = festimate(&c, 2e-4, 100_000_000);
            println!("estimate {e:.6} at P0=({:.4},{:.4}) P1=({:.4},{:.4}), cells {cells}  [floating point, unconfirmed]", w.0.0, w.0.1, w.1.0, w.1.1);
        }
        "fpaper" => {
            let fc = fcurve_from_exact(&build(&paper_items(), &dec("2.4142136")));
            let (e, w, cells) = festimate(&fc, 2e-4, 50_000_000);
            println!("fvalid(J_R) = {} (must be true)", fvalid(&fc));
            println!("J_R: estimate {e:.6} at P0=({:.4},{:.4}) P1=({:.4},{:.4}), cells {cells}  [floating point]", w.0.0, w.0.1, w.1.0, w.1.1);
            let circ = fbuild(&[('i', 0.0, 359.999999)], 2.5);
            let (e2, _, _) = festimate(&circ, 2e-4, 50_000_000);
            println!("unit circle: estimate {e2:.6}  [floating point]");
        }
        "simplify" => {
            let seed: u64 = args[2].parse().unwrap();
            let iters: usize = args[3].parse().unwrap();
            let target: f64 = args[4].parse().unwrap();
            let keep = args.get(5).map_or(true, |s| s != "arcs");
            let start = match std::env::var("FROM") { Ok(t) => parse_items(&std::fs::read_to_string(&t).unwrap()), Err(_) => paper_polar() };
            simplify(start, keep, seed, iters, target);
        }
        "fitems" => {
            let it = parse_items(&std::fs::read_to_string(&args[2]).unwrap());
            let big_r = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(1.0 + 2f64.sqrt() + 1e-6);
            let c = fbuild(&it, big_r);
            println!("pieces {}, valid {}", c.len(), fvalid(&c));
            let (e, w, cells) = festimate(&c, 5e-5, 200_000_000);
            println!("estimate {e:.6} at P0=({:.4},{:.4}) P1=({:.4},{:.4}), cells {cells}  [floating point, unconfirmed]", w.0.0, w.0.1, w.1.0, w.1.1);
        }
        "tospec" => {
            // floating point items -> rational spec; DEN is the denominator used for rounding
            let it = parse_items(&std::fs::read_to_string(&args[2]).unwrap());
            let den: i64 = args.get(3).map_or(1000, |s| s.parse().unwrap());
            let rq = |v: f64| { let n = (v * den as f64).round() as i64; let g = num_integer::gcd(n, den); if den / g == 1 { format!("{}", n / g) } else { format!("{}/{}", n / g, den / g) } };
            println!("R1 2.4142136\nDELTA 0.00000004");
            for (k, a, b) in it {
                if k == 'v' { let t = a.to_radians(); println!("v {} {}", rq(b * t.cos()), rq(b * t.sin())) } else {
                    let (a0, mut a1) = (a.rem_euclid(360.0), b.rem_euclid(360.0));
                    if a1 < a0 { a1 += 360.0 }
                    let m = ((a1 - a0) / 80.0).ceil().max(1.0) as usize;
                    let ends: Vec<f64> = (0..=m).map(|s| a0 + (a1 - a0) * s as f64 / m as f64).collect();
                    let contains180 = a0 < 180.0 && a1 > 180.0 || a0 < 540.0 && a1 > 540.0;
                    let flip = contains180;
                    let sh = if flip { 180.0 } else { 0.0 };
                    let norm = |x: f64| { let mut y = (x - sh).rem_euclid(360.0); if y > 180.0 { y -= 360.0 } y };
                    let ts: Vec<String> = ends.iter().map(|&x| rq((norm(x) / 2.0).to_radians().tan())).collect();
                    for w in ts.windows(2) {
                        println!("{} {} {}{}", if k == 'i' { "inner" } else { "outer" }, w[0], w[1], if flip { " flip" } else { "" });
                    }
                }
            }
        }
        "dopt" => {
            // ringnice dopt TEMPLATE iters seed [restarts]: optimise the free variables (floating point)
            let t = parse_tmpl(&std::fs::read_to_string(&args[2]).unwrap());
            let iters: usize = args[3].parse().unwrap();
            let mut rng = Rng(args[4].parse::<u64>().unwrap() | 1);
            let x0 = t.init.clone();
            println!("start estimate {:.5}  [floating point, unconfirmed]", tscore(&t, &x0, 2e-4));
            let (x, _) = topt(&t, &x0, iters, &mut rng, 0.05);
            let (x, s) = topt(&t, &x, iters / 2, &mut rng, 0.01);
            println!("estimate {:.5}, fine {:.5}  [floating point, unconfirmed]", s, tscore(&t, &x, 5e-5));
            print!("{}", show_tmpl(&t, &x));
        }
        "dsnap" => {
            // ringnice dsnap TEMPLATE target dens(comma) [iters]: greedy snapping of the variables, in order,
            // to the roundest value whose re-optimised estimate stays below target (floating point)
            let mut t = parse_tmpl(&std::fs::read_to_string(&args[2]).unwrap());
            let target: f64 = args[3].parse().unwrap();
            let dens: Vec<i64> = args[4].split(',').map(|v| v.parse().unwrap()).collect();
            let iters: usize = args.get(5).map_or(300, |v| v.parse().unwrap());
            let mut rng = Rng(7);
            let mut x = t.init.clone();
            let mut free: Vec<bool> = vec![true; x.len()];
            println!("start estimate {:.5}  [floating point, unconfirmed]", tscore(&t, &x, 2e-4));
            for k in 0..x.len() {
                let mut done = false;
                for cand in nice_near(x[k], &dens, 0.15f64.max(x[k].abs() * 0.08)).into_iter().take(12) {
                    let mut y = x.clone(); y[k] = f(&cand);
                    // re-optimise the other free variables, holding the snapped ones
                    let idx: Vec<usize> = (0..x.len()).filter(|&j| free[j] && j != k).collect();
                    let mut best = (y.clone(), tscore(&t, &y, 2e-4));
                    let mut step = 0.02;
                    for it in 0..iters {
                        if idx.is_empty() { break }
                        let mut z = best.0.clone();
                        let j = idx[((rng.next() * idx.len() as f64) as usize).min(idx.len() - 1)];
                        z[j] += step * rng.gauss();
                        let sz = tscore(&t, &z, 2e-4);
                        if sz <= best.1 { best = (z, sz) }
                        if it % 100 == 99 { step = (step * 0.7f64).max(0.002) }
                    }
                    if best.1 < target {
                        println!("  {} := {}  (estimate {:.5})", t.names[k], cand, best.1);
                        x = best.0; x[k] = f(&cand); free[k] = false; done = true;
                        // record the snapped value as a literal
                        for it in t.items.iter_mut() {
                            let fix = |fl: &mut Fld| if let Fld::Var(j, neg) = fl { if *j == k { *fl = Fld::Lit(if *neg { -cand.clone() } else { cand.clone() }) } };
                            match it { TItem::V(a, b) | TItem::A(_, a, b, _) => { fix(a); fix(b) } TItem::TEnd(s) | TItem::TStart(s) => fix(s), TItem::TCorner => {} }
                        }
                        break;
                    }
                }
                if !done { println!("  {} left free at {:.4}", t.names[k], x[k]) }
            }
            println!("estimate {:.5}, fine {:.5}  [floating point, unconfirmed]", tscore(&t, &x, 2e-4), tscore(&t, &x, 5e-5));
            print!("{}", show_tmpl(&t, &x));
        }
        "export" => {
            // a template without variables -> spec (exact)
            let t = parse_tmpl(&std::fs::read_to_string(&args[2]).unwrap());
            assert!(t.names.is_empty(), "variables left: {:?}", t.names);
            println!("R1 {}\nDELTA {}", t.r1, t.delta);
            for it in instantiate(&t, &[], &t.r1) {
                match it { Item::V(p) => println!("v {} {}", p.0, p.1), Item::A(k, a, b, fl) => println!("{} {} {}{}", if k == Kind::Inner { "inner" } else { "outer" }, a, b, if fl { " flip" } else { "" }) }
            }
        }
        "tikz" => { let sp = read_spec(&args[2]); tikz(&build(&sp.items, &sp.r1)) }
        _ => println!("usage: see the header"),
    }
}
