//! Annuli around the three-room families P(m) (data/rooms13.txt) and H(m) (data/hub16.txt).
//!
//!   annuli [--ring31 PATH]        (run from the directory code/)
//!
//! Everything is exact.  Polynomials in m have rational coefficients; "f keeps one sign on
//! [m0, infinity)" is decided by f(m0) != 0 and a Sturm count of the roots in (m0, infinity)
//! (the routine of hubproof); at a single value of m the sign is that of the rational f(m).
//! Numbers in Q(sqrt3) are pairs of rationals, signs decided exactly (compare a^2 with 3 b^2).
//!
//! Part 1 (finite m).  For a family F, a centre c(m) = (-3m, -3m) (the lower left room) and
//!   (a) a square annulus: inner half-side r(m) = 3m - k, outer half-side R(m), both affine;
//!   (b) a circular annulus: inner radius r(m) = 3m - k, outer radius^2 R2(m) a quadratic,
//! it proves for every real m >= m0 (and at the listed single values of m):
//!   1. every side of F(m) is disjoint from the closed inner square (disc);
//!   2. the winding number of F(m) about c(m) is +1 (exact ray casting);
//!   3. every vertex is in the closed outer square (disc); R (R2) is the largest of the
//!      vertex functions, so it is the least such affine (quadratic) function.
//! k is the least integer >= 0 for which item 1 passes (searched, then proved).
//!
//! Part 2 (the limit shape).  Gamma = the closed polygon of the limit vertices (x, y) (the hub
//! collapsed to the origin).  For a closed room Q (a convex polygon) the program checks that no
//! side of Gamma meets the interior of Q (both ends weakly outside one side-line of Q), that
//! Gamma winds once around a rational point of Q, that the inner body T (square, disc,
//! triangle) lies in Q, and computes the least lambda with Gamma inside lambda*T (homothety
//! about the centre of T); and K^2 = max over the vertices of dx^2 + dy^2, so that every vertex
//! of F(m)/m is within K/m of the corresponding vertex of Gamma.
//!
//! Part 3 (cross-check of another computation).  With --ring31 PATH: the 31-gon of the annulus
//! note, about the centre (-25534433/10, 8917955): number of inscribed squares, r^2, R^2, the
//! largest side^2, compared with the rational numbers of B. Matschke's note of 27 November 2026.

use doorways::exact::{bd2, enclose_rho, inscribed_squares, parse_poly, sqrt_down, sqrt_up, Pt};
use doorways::selfcheck::Checks;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

type Q = BigRational;
type P = Vec<Q>; // coefficients, low degree first

fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn qr(n: i64, d: i64) -> Q { Q::new(BigInt::from(n), BigInt::from(d)) }
fn trim(mut p: P) -> P { while p.last().map_or(false, |c| c.is_zero()) { p.pop(); } p }
fn padd(a: &P, b: &P) -> P {
    let n = a.len().max(b.len());
    trim((0..n).map(|i| a.get(i).cloned().unwrap_or_else(Q::zero) + b.get(i).cloned().unwrap_or_else(Q::zero)).collect())
}
fn pneg(a: &P) -> P { a.iter().map(|c| -c).collect() }
fn psub(a: &P, b: &P) -> P { padd(a, &pneg(b)) }
fn pmul(a: &P, b: &P) -> P {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y } }
    trim(r)
}
fn peval(a: &P, x: &Q) -> Q { a.iter().rev().fold(Q::zero(), |acc, c| acc * x + c) }
fn pdiff(a: &P) -> P { trim(a.iter().enumerate().skip(1).map(|(i, c)| c * q(i as i64)).collect()) }
fn prem(a: &P, b: &P) -> P {
    let mut r = a.clone();
    while !r.is_empty() && r.len() >= b.len() {
        let f = r.last().unwrap() / b.last().unwrap();
        let s = r.len() - b.len();
        for (i, c) in b.iter().enumerate() { let t = c * &f; r[s + i] -= t }
        r.pop();
        r = trim(r);
    }
    r
}
fn sgn(x: &Q) -> i32 { if x.is_zero() { 0 } else if x.is_positive() { 1 } else { -1 } }
fn variations(s: &[i32]) -> usize {
    let v: Vec<i32> = s.iter().cloned().filter(|x| *x != 0).collect();
    v.windows(2).filter(|w| w[0] != w[1]).count()
}
/// Some(sign) if f has no zero on [m0, infinity); None otherwise (also for f = 0).
fn sign_on_ray(f: &P, m0: &Q) -> Option<i32> {
    if f.is_empty() { return None }
    let s0 = sgn(&peval(f, m0));
    if s0 == 0 { return None }
    let mut chain = vec![f.clone(), pdiff(f)];
    while !chain.last().unwrap().is_empty() {
        let k = chain.len();
        let r = pneg(&prem(&chain[k - 2], &chain[k - 1]));
        chain.push(r);
    }
    chain.pop();
    let at0: Vec<i32> = chain.iter().map(|p| sgn(&peval(p, m0))).collect();
    let atinf: Vec<i32> = chain.iter().map(|p| sgn(p.last().unwrap())).collect();
    if variations(&at0) == variations(&atinf) { Some(s0) } else { None }
}
fn pstr(p: &P) -> String {
    if p.is_empty() { return "0".into() }
    p.iter().enumerate().rev().filter(|(_, c)| !c.is_zero()).map(|(i, c)| match i { 0 => format!("{}", c), 1 => format!("{} m", c), _ => format!("{} m^{}", c, i) }).collect::<Vec<_>>().join(" + ")
}

/// Where the signs are decided: on the ray [m0, infinity) or at one value of m.
#[derive(Clone)]
enum Dom { Ray(Q), At(Q) }
impl Dom {
    fn sign(&self, f: &P) -> Option<i32> {
        match self {
            Dom::Ray(m0) => sign_on_ray(f, m0),
            Dom::At(m) => { let s = sgn(&peval(f, m)); if s == 0 { None } else { Some(s) } }
        }
    }
    fn pos(&self, f: &P) -> bool { self.sign(f) == Some(1) }
    fn nonneg(&self, f: &P) -> bool { f.is_empty() || self.pos(f) || matches!(self, Dom::At(m) if !peval(f, m).is_negative()) }
    fn name(&self) -> String { match self { Dom::Ray(m0) => format!("every real m >= {}", m0), Dom::At(m) => format!("m = {}", m) } }
}

type V = (P, P);
fn vsub(a: &V, b: &V) -> V { (psub(&a.0, &b.0), psub(&a.1, &b.1)) }
fn cross(a: &V, b: &V) -> P { psub(&pmul(&a.0, &b.1), &pmul(&a.1, &b.0)) }
fn dot(a: &V, b: &V) -> P { padd(&pmul(&a.0, &b.0), &pmul(&a.1, &b.1)) }
fn orient(p: &V, r: &V, s: &V) -> P { cross(&vsub(r, p), &vsub(s, p)) }
fn lin(a: i64, b: i64) -> P { trim(vec![q(b), q(a)]) } // a m + b

fn read_family(path: &str) -> Vec<(i64, i64, i64, i64)> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| { println!("ERROR {path}: {e}"); std::process::exit(1) });
    text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).map(|l| {
        let t: Vec<i64> = l.split_whitespace().map(|x| x.parse().expect("integer")).collect();
        (t[0], t[1], t[2], t[3])
    }).collect()
}
fn family_polys(rows: &[(i64, i64, i64, i64)]) -> Vec<V> { rows.iter().map(|&(x, y, d, e)| (lin(x, d), lin(y, e))).collect() }

struct Rep { ok: bool, lines: Vec<String> }
impl Rep {
    fn new() -> Self { Rep { ok: true, lines: vec![] } }
    fn item(&mut self, pass: bool, s: String) { if !pass { self.ok = false } self.lines.push(format!("  [{}] {}", if pass { "PASS" } else { "FAIL" }, s)) }
    fn print(&self) { for l in &self.lines { println!("{l}") } }
}

/// Winding number of the polygon about c by exact ray casting (None if a sign is undecided).
fn winding(vs: &[V], c: &V, d: &Dom) -> Option<i64> {
    let n = vs.len();
    let mut w = 0;
    for i in 0..n {
        let (a, b) = (&vs[i], &vs[(i + 1) % n]);
        let sa = d.sign(&psub(&a.1, &c.1))?;
        let sb = d.sign(&psub(&b.1, &c.1))?;
        if sa < 0 && sb > 0 { if d.sign(&orient(a, b, c))? > 0 { w += 1 } }
        if sa > 0 && sb < 0 { if d.sign(&orient(a, b, c))? < 0 { w -= 1 } }
    }
    Some(w)
}

/// The side ab misses the closed axis-parallel square of centre c and half-side r.
fn misses_square(a: &V, b: &V, c: &V, r: &P, d: &Dom) -> bool {
    let (x0, x1) = (psub(&c.0, r), padd(&c.0, r));
    let (y0, y1) = (psub(&c.1, r), padd(&c.1, r));
    let both = |f: &dyn Fn(&V) -> P| d.pos(&f(a)) && d.pos(&f(b));
    if both(&|v: &V| psub(&v.0, &x1)) || both(&|v: &V| psub(&x0, &v.0)) || both(&|v: &V| psub(&v.1, &y1)) || both(&|v: &V| psub(&y0, &v.1)) { return true }
    let corners = [(x0.clone(), y0.clone()), (x1.clone(), y0.clone()), (x1.clone(), y1.clone()), (x0.clone(), y1.clone())];
    let s: Vec<Option<i32>> = corners.iter().map(|k| d.sign(&orient(a, b, k))).collect();
    s.iter().all(|x| *x == Some(1)) || s.iter().all(|x| *x == Some(-1))
}

/// The side ab misses the closed disc of centre c and radius r.
fn misses_disc(a: &V, b: &V, c: &V, r: &P, d: &Dom) -> bool {
    let r2 = pmul(r, r);
    let ca = vsub(a, c);
    let cb = vsub(b, c);
    if !(d.pos(&psub(&dot(&ca, &ca), &r2)) && d.pos(&psub(&dot(&cb, &cb), &r2))) { return false }
    let ab = vsub(b, a);
    let ac = vsub(c, a);
    let ba = vsub(a, b);
    let bc = vsub(c, b);
    if d.sign(&dot(&ac, &ab)) == Some(-1) || d.sign(&dot(&bc, &ba)) == Some(-1) { return true }
    let cr = cross(&ab, &ac);
    d.pos(&psub(&pmul(&cr, &cr), &pmul(&r2, &dot(&ab, &ab))))
}

/// The largest of the functions fs on the domain: one that is >= every other (None if none
/// can be shown to be).
fn dominant(fs: &[P], d: &Dom) -> Option<P> {
    fs.iter().find(|f| fs.iter().all(|g| d.nonneg(&psub(f, g)))).cloned()
}

#[derive(Clone, Copy, PartialEq)]
enum Shape { Square, Disc }

/// Item 1-3 for one annulus.  Returns the report and the outer function (R or R^2).
fn annulus(vs: &[V], c: &V, r: &P, shape: Shape, d: &Dom, outer: Option<P>) -> (Rep, P) {
    let n = vs.len();
    let mut rep = Rep::new();
    rep.item(d.pos(r), format!("inner size r(m) = {} is positive", pstr(r)));
    let bad: Vec<usize> = (0..n).filter(|&i| {
        let (a, b) = (&vs[i], &vs[(i + 1) % n]);
        !match shape { Shape::Square => misses_square(a, b, c, r, d), Shape::Disc => misses_disc(a, b, c, r, d) }
    }).collect();
    rep.item(bad.is_empty(), format!("1. every side misses the closed inner {} (sides not shown to miss it: {:?})", if shape == Shape::Square { "square" } else { "disc" }, bad));
    let w = winding(vs, c, d);
    rep.item(w == Some(1), format!("2. winding number about the centre = {}", w.map_or("undecided".into(), |x| x.to_string())));
    let fs: Vec<P> = match shape {
        Shape::Square => vs.iter().flat_map(|v| { let u = vsub(v, c); vec![u.0.clone(), pneg(&u.0), u.1.clone(), pneg(&u.1)] }).collect(),
        Shape::Disc => vs.iter().map(|v| { let u = vsub(v, c); dot(&u, &u) }).collect(),
    };
    let big = match outer { Some(o) => Some(o), None => dominant(&fs, d) };
    match big {
        Some(o) => {
            let all = fs.iter().all(|f| d.nonneg(&psub(&o, f)));
            let attained = fs.iter().any(|f| psub(&o, f).is_empty());
            rep.item(all, format!("3. every vertex in the closed outer {}: {} = {}{}", if shape == Shape::Square { "square, half-side R(m)" } else { "disc, R(m)^2" }, if shape == Shape::Square { "R(m)" } else { "R(m)^2" }, pstr(&o), if attained { " (attained at a vertex: least possible)" } else { "" }));
            (rep, o)
        }
        None => { rep.item(false, "3. no largest vertex function found".into()); (rep, vec![]) }
    }
}

// ------------------------------------------------------------------ Q(sqrt3)

#[derive(Clone, Debug, PartialEq)]
struct S3 { a: Q, b: Q } // a + b sqrt3
impl S3 {
    fn r(a: Q) -> S3 { S3 { a, b: Q::zero() } }
    fn new(a: Q, b: Q) -> S3 { S3 { a, b } }
    fn add(&self, o: &S3) -> S3 { S3::new(&self.a + &o.a, &self.b + &o.b) }
    fn sub(&self, o: &S3) -> S3 { S3::new(&self.a - &o.a, &self.b - &o.b) }
    fn mul(&self, o: &S3) -> S3 { S3::new(&self.a * &o.a + q(3) * &self.b * &o.b, &self.a * &o.b + &self.b * &o.a) }
    fn inv(&self) -> S3 { let n = &self.a * &self.a - q(3) * &self.b * &self.b; S3::new(&self.a / &n, -&self.b / &n) }
    fn div(&self, o: &S3) -> S3 { self.mul(&o.inv()) }
    fn sign(&self) -> i32 {
        let (sa, sb) = (sgn(&self.a), sgn(&self.b));
        if sa == 0 { return sb }
        if sb == 0 || sa == sb { return sa }
        // opposite signs: compare a^2 with 3 b^2
        let d = &self.a * &self.a - q(3) * &self.b * &self.b;
        if d.is_positive() { sa } else if d.is_negative() { sb } else { 0 }
    }
    fn f(&self) -> f64 { doorways::exact::f(&self.a) + doorways::exact::f(&self.b) * 3f64.sqrt() }
}
impl std::fmt::Display for S3 { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{} + ({}) sqrt3", self.a, self.b) } }

// ------------------------------------------------------------------ the limit shape

/// A convex room given counterclockwise; side-lines a.x <= b (rational).
fn halfplanes(room: &[(Q, Q)]) -> Vec<((Q, Q), Q)> {
    let n = room.len();
    (0..n).map(|i| {
        let (p, s) = (&room[i], &room[(i + 1) % n]);
        let a = (&s.1 - &p.1, &p.0 - &s.0);
        let b = &a.0 * &p.0 + &a.1 * &p.1;
        (a, b)
    }).collect()
}
/// No side of gamma meets the interior of the convex room.
fn sides_avoid_room(g: &[(Q, Q)], room: &[(Q, Q)]) -> Vec<usize> {
    let hp = halfplanes(room);
    let n = g.len();
    (0..n).filter(|&i| {
        let (p, s) = (&g[i], &g[(i + 1) % n]);
        !hp.iter().any(|(a, b)| &a.0 * &p.0 + &a.1 * &p.1 >= *b && &a.0 * &s.0 + &a.1 * &s.1 >= *b)
    }).collect()
}
fn consts(g: &[(Q, Q)]) -> Vec<V> { g.iter().map(|(x, y)| (trim(vec![x.clone()]), trim(vec![y.clone()]))).collect() }

struct Limit { k2: Q, gamma: Vec<(Q, Q)> }
fn limit_of(rows: &[(i64, i64, i64, i64)]) -> Limit {
    let k2 = rows.iter().map(|&(_, _, d, e)| q(d * d + e * e)).max().unwrap();
    Limit { k2, gamma: rows.iter().map(|&(x, y, _, _)| (q(x), q(y))).collect() }
}

fn pts(v: &[(i64, i64)]) -> Vec<(Q, Q)> { v.iter().map(|&(x, y)| (q(x), q(y))).collect() }

/// Part 2 for one family: square, disc, triangle in the limit; returns lambda values as text.
fn limit_part(name: &str, rows: &[(i64, i64, i64, i64)], rep: &mut Rep) -> (Q, Q, S3) {
    let lim = limit_of(rows);
    let g = &lim.gamma;
    let gv = consts(g);
    let one = Dom::At(q(1));
    let ksq = sqrt_up(&lim.k2);
    rep.item(true, format!("{name}: K^2 = max (dx^2 + dy^2) = {} (K < {:.6}): every vertex of {name}(m)/m is within K/m of the limit vertex", lim.k2, doorways::exact::f(&ksq)));
    // lower left room [-6,0]^2
    let ll = pts(&[(-6, -6), (0, -6), (0, 0), (-6, 0)]);
    let bad = sides_avoid_room(g, &ll);
    rep.item(bad.is_empty(), format!("{name}: no side of the limit polygon meets the open room (-6,0)^2 (sides not shown: {:?})", bad));
    let c = (trim(vec![q(-3)]), trim(vec![q(-3)]));
    let w = winding(&gv, &c, &one);
    rep.item(w == Some(1), format!("{name}: limit polygon winds {} times about (-3,-3)", w.map_or("undecided".into(), |x| x.to_string())));
    // square: T = [-6,0]^2, half-side 3
    let lsq = g.iter().map(|(x, y)| (x + q(3)).abs().max((y + q(3)).abs())).max().unwrap() / q(3);
    rep.item(lsq == q(3), format!("{name}: SQUARE: T = [-6,0]^2 (centre (-3,-3), half-side 3) is the closed room; max |v - c|_inf / 3 = {} (expected 3)", lsq));
    // disc: radius 3 about (-3,-3): the distance to every side-line of the room is >= 3
    let hp = halfplanes(&ll);
    let ok_disc = hp.iter().all(|(a, b)| { let s = b - (&a.0 * q(-3) + &a.1 * q(-3)); s >= Q::zero() && &s * &s >= q(9) * (&a.0 * &a.0 + &a.1 * &a.1) });
    let r2 = g.iter().map(|(x, y)| (x + q(3)) * (x + q(3)) + (y + q(3)) * (y + q(3))).max().unwrap();
    let ldisc2 = &r2 / q(9);
    rep.item(ok_disc && r2 == q(106), format!("{name}: DISC: the disc of radius 3 about (-3,-3) lies in the closed room; max |v - c|^2 = {} (expected 106), lambda^2 = {} (lambda = sqrt(106)/3 = {:.12})", r2, ldisc2, (106f64).sqrt() / 3.0));
    // triangle (Matschke's certificate): upper left room Q = {x<=0, 0<=y<=6, 6x-y+48>=0}
    let qroom = pts(&[(-8, 0), (0, 0), (0, 6), (-7, 6)]);
    let bad = sides_avoid_room(g, &qroom);
    rep.item(bad.is_empty(), format!("{name}: no side of the limit polygon meets the open room Q = {{x<0, 0<y<6, 6x-y+48>0}} (sides not shown: {:?})", bad));
    let c2 = (trim(vec![q(-4)]), trim(vec![q(2)]));
    let w = winding(&gv, &c2, &one);
    rep.item(w == Some(1), format!("{name}: limit polygon winds {} times about (-4,2) in Q", w.map_or("undecided".into(), |x| x.to_string())));
    let t = triangle(g, &qroom, rep, name);
    (lsq, ldisc2, t)
}

/// Matschke's triangle in the room Q, checked exactly in Q(sqrt3).  Returns lambda.
fn triangle(g: &[(Q, Q)], room: &[(Q, Q)], rep: &mut Rep, name: &str) -> S3 {
    let s = |a: i64, ad: i64, b: i64, bd: i64| S3::new(qr(a, ad), qr(b, bd));
    let n = [(s(1, 2, 3, 1), s(3, 1, -1, 2)), (s(1, 2, -3, 1), s(3, 1, 1, 2)), (s(-1, 1, 0, 1), s(-6, 1, 0, 1))];
    let dotn = |u: &(S3, S3), v: &(S3, S3)| u.0.mul(&v.0).add(&u.1.mul(&v.1));
    let mut ok = true;
    for i in 0..3 { for j in 0..3 {
        let want = if i == j { S3::r(q(37)) } else { S3::r(qr(-37, 2)) };
        ok &= dotn(&n[i], &n[j]) == want;
    } }
    rep.item(ok, format!("{name}: TRIANGLE: normals n0 = ((1+6a)/2, (6-a)/2), n1 = ((1-6a)/2, (6+a)/2), n2 = (-1,-6), a = sqrt3: n_i.n_i = 37, n_i.n_j = -37/2 (120 degrees apart)"));
    let h = S3::r(q(111)).div(&s(9, 1, 1, 2));
    let c = (s(11278, 1177, -9246, 1177), s(210, 107, 24, 107));
    let hp = halfplanes(room);
    let mut inside = true;
    for ni in &n {
        let k = h.mul(&S3::r(qr(2, 37)));
        let v = (c.0.sub(&ni.0.mul(&k)), c.1.sub(&ni.1.mul(&k)));
        for (a, b) in &hp { inside &= S3::r(b.clone()).sub(&S3::r(a.0.clone()).mul(&v.0).add(&S3::r(a.1.clone()).mul(&v.1))).sign() >= 0 }
    }
    rep.item(inside, format!("{name}: inner triangle {{n_i.(x - c) <= h}}, h = 111/(9 + a/2) = {:.12}, c = ((11278 - 9246a)/1177, (210 + 24a)/107): its vertices c - 2h n_i/37 lie in the closed room Q", h.f()));
    // lambda = max_i max_v n_i.(v - c) / h
    let mut lam: Option<S3> = None;
    for ni in &n {
        for (x, y) in g {
            let val = ni.0.mul(&S3::r(x.clone()).sub(&c.0)).add(&ni.1.mul(&S3::r(y.clone()).sub(&c.1))).div(&h);
            if lam.as_ref().map_or(true, |l| val.sub(l).sign() > 0) { lam = Some(val) }
        }
    }
    let lam = lam.unwrap();
    let star = s(6165, 1221, -296, 1221);
    rep.item(true, format!("{name}: TRIANGLE: least lambda with the limit polygon in the outer triangle {{n_i.(x - c) <= lambda h}}: {} = {:.12}; Matschke's lambda* = (6165 - 296 sqrt3)/1221: {}", lam, lam.f(), if lam == star { "EQUAL" } else if lam.sub(&star).sign() < 0 { "SMALLER" } else { "LARGER" }));
    lam
}

// ------------------------------------------------------------------ main

fn run_family(label: &str, path: &str, doms: &[Dom]) {
    let rows = read_family(path);
    let vs = family_polys(&rows);
    println!("\n==== family {label}: {path}, {} vertices", vs.len());
    let c = (lin(-3, 0), lin(-3, 0));
    let d0 = doms[0].clone();
    for shape in [Shape::Square, Shape::Disc] {
        let sname = if shape == Shape::Square { "SQUARE annulus" } else { "CIRCULAR annulus" };
        // least k with item 1 on the ray
        let k = (0..200).find(|&k| {
            let r = lin(3, -k);
            let n = vs.len();
            (0..n).all(|i| match shape { Shape::Square => misses_square(&vs[i], &vs[(i + 1) % n], &c, &r, &d0), Shape::Disc => misses_disc(&vs[i], &vs[(i + 1) % n], &c, &r, &d0) })
        });
        let Some(k) = k else { println!("  {sname}: no k <= 200 found"); continue };
        let r = lin(3, -k);
        println!("-- {sname}, centre c(m) = (-3m, -3m), inner r(m) = 3m - {k} (least integer k for {})", d0.name());
        let mut outer: Option<P> = None;
        for d in doms {
            let (rep, o) = annulus(&vs, &c, &r, shape, d, outer.clone());
            println!(" {}: {}", d.name(), if rep.ok { "ALL PASS" } else { "SOME ITEM FAILS" });
            rep.print();
            if outer.is_none() { outer = Some(o) }
        }
        if let Some(o) = outer {
            match shape {
                Shape::Square => println!("  ratio R/r = ({}) / ({}) -> {} as m -> infinity", pstr(&o), pstr(&r), &o[1] / q(3)),
                Shape::Disc => println!("  ratio (R/r)^2 = ({}) / ({})^2 -> {} as m -> infinity, R/r -> {:.12}", pstr(&o), pstr(&r), &o[2] / q(9), doorways::exact::f(&(&o[2] / q(9))).sqrt()),
            }
        }
    }
    let mut rep = Rep::new();
    let (lsq, ld2, lt) = limit_part(label, &rows, &mut rep);
    println!("-- limit shape of {label} (hub collapsed to the origin)");
    rep.print();
    println!("RESULT {label}: lambda_square = {lsq}, lambda_disc^2 = {ld2}, lambda_triangle = {lt} ({:.12}); limit part {}", lt.f(), if rep.ok { "ALL PASS" } else { "SOME ITEM FAILS" });
}

fn validation() {
    let mut c = Checks::new("annuli");
    let poly = |co: &[i64]| -> P { trim(co.iter().map(|x| q(*x)).collect()) };
    let show = |s: Option<i32>| match s { Some(1) => "sign +".to_string(), Some(-1) => "sign -".to_string(), _ => "undecided".to_string() };
    c.eq("sign on [3, inf) of (m - 1)(m - 2) (both roots below 3)", "sign +".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(3))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 1)(m - 2) (two roots on the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(0))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 4)^2 (double root on the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[16, -8, 1]), &q(0))));
    // Q(sqrt3)
    let s3 = |a: i64, b: i64| S3::new(q(a), q(b));
    c.eq("sign of 7 - 4 sqrt3 = (2 - sqrt3)^2 > 0", 1, s3(7, -4).sign());
    c.eq("NEGATIVE sign of 5 - 3 sqrt3 (25 < 27)", -1, s3(5, -3).sign());
    c.eq("(2 + sqrt3)(2 - sqrt3) = 1", "1 + (0) sqrt3".to_string(), s3(2, 1).mul(&s3(2, -1)).to_string());
    // the disc of Theorem sm:rooms: radius 2m about (3m, -4m) in P(m), m >= 171 and m = 20
    let p = family_polys(&read_family("data/rooms13.txt"));
    let cen = (lin(3, 0), lin(-4, 0));
    let n = p.len();
    let disc_ok = |r: &P, d: &Dom| (0..n).all(|i| misses_disc(&p[i], &p[(i + 1) % n], &cen, r, d)) && winding(&p, &cen, d) == Some(1);
    c.case("Theorem sm:rooms item 2: the disc of radius 2m about (3m,-4m) is inside P(m), every real m >= 171", "inside", if disc_ok(&lin(2, 0), &Dom::Ray(q(171))) { "inside" } else { "not shown" }, disc_ok(&lin(2, 0), &Dom::Ray(q(171))));
    c.case("Theorem sm:rooms item 2 at m = 20", "inside", if disc_ok(&lin(2, 0), &Dom::At(q(20))) { "inside" } else { "not shown" }, disc_ok(&lin(2, 0), &Dom::At(q(20))));
    c.case("NEGATIVE: the disc of radius 3m about (3m,-4m) is NOT inside P(m) (m >= 171)", "not shown", if disc_ok(&lin(3, 0), &Dom::Ray(q(171))) { "inside" } else { "not shown" }, !disc_ok(&lin(3, 0), &Dom::Ray(q(171))));
    // NEGATIVE: square annulus of P with outer half-side 9m + 7 (vertex 7 needs 9m + 8)
    let cc = (lin(-3, 0), lin(-3, 0));
    let (rep, _) = annulus(&p, &cc, &lin(3, -4), Shape::Square, &Dom::Ray(q(171)), Some(lin(9, 7)));
    c.case("NEGATIVE: P(m) in the square of half-side 9m + 7 about (-3m,-3m) (vertex 7 is at distance 9m + 8)", "item 3 fails", if rep.ok { "all pass" } else { "item 3 fails" }, !rep.ok && rep.lines.iter().filter(|l| l.contains("[FAIL]")).count() == 1 && rep.lines.iter().any(|l| l.contains("[FAIL] 3.")));
    // NEGATIVE: winding about a point outside (the centre (20m, 20m))
    let w = winding(&p, &(lin(20, 0), lin(20, 0)), &Dom::Ray(q(171)));
    c.eq("NEGATIVE: winding number of P(m) about (20m, 20m), outside", "0".to_string(), w.map_or("undecided".into(), |x| x.to_string()));
    // the known enclosure of the inradius of P(100): rho in [300.8816, 300.8846]
    let p100: Vec<Pt> = read_family("data/rooms13.txt").iter().map(|&(x, y, d, e)| (q(100 * x + d), q(100 * y + e))).collect();
    let eps = qr(1, 100000);
    match enclose_rho(&p100, &eps, 2_000_000) {
        Ok(lo2) => {
            let lo = sqrt_down(&lo2);
            let hi = (Q::one() + &eps) * sqrt_up(&lo2);
            let pass = lo <= qr(3008846, 10000) && hi >= qr(3008816, 10000) && &hi - &lo < qr(5, 1000);
            c.case("inradius of P(100): enclosure consistent with the known enclosure [300.8816, 300.8846] (enclose_rho, eps = 1e-5)", "an overlapping enclosure of width < 0.005", &format!("[{:.6}, {:.6}]", doorways::exact::f(&lo), doorways::exact::f(&hi)), pass);
        }
        Err(e) => c.case("inradius of P(100)", "enclosure", &e, false),
    }
    c.finish();
}

fn ring31(path: &str) {
    println!("\n==== cross-check: the 31-gon of the annulus note ({path}) against B. Matschke's note of 27 November 2026");
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| { println!("ERROR {path}: {e}"); std::process::exit(1) });
    let v = parse_poly(&text).expect("polygon");
    let c: Pt = (qr(-25534433, 10), q(8917955));
    let r2 = bd2(&v, &c);
    let rr2 = v.iter().map(|p| (&p.0 - &c.0) * (&p.0 - &c.0) + (&p.1 - &c.1) * (&p.1 - &c.1)).max().unwrap();
    let sq = inscribed_squares(&v);
    let mx = sq.squares.iter().map(|s| s.side2.clone()).max().unwrap();
    let want_r2: Q = "91767255297511349341452969/223315660100".parse().unwrap();
    let want_rr2: Q = "239510286515090929/100".parse().unwrap();
    let want_mx: Q = "218345098069381948294258772447802701252937355246617468228227127852646721/271265072962234470888146945252386091370270386953869211729".parse().unwrap();
    let w = winding(&consts(&v), &(trim(vec![c.0.clone()]), trim(vec![c.1.clone()])), &Dom::At(q(1)));
    println!("  winding number about the centre: {}", w.map_or("undecided".into(), |x| x.to_string()));
    println!("  inscribed squares: {} (continuous families: {})", sq.squares.len(), sq.families.len());
    println!("  r^2 = {}  [{}]", r2, if r2 == want_r2 { "EQUAL to Matschke's" } else { "DIFFERENT from Matschke's" });
    println!("  R^2 = {}  [{}]", rr2, if rr2 == want_rr2 { "EQUAL to Matschke's" } else { "DIFFERENT from Matschke's" });
    println!("  largest side^2 = {}  [{}]", mx, if mx == want_mx { "EQUAL to Matschke's" } else { "DIFFERENT from Matschke's" });
    let bound: Q = doorways::exact::parse_q("2.414225337337").unwrap();
    println!("  R^2 < (2.414225337337)^2 r^2: {}", rr2 < &bound * &bound * &r2);
    println!("  largest side^2 < 2 r^2: {}", mx < q(2) * &r2);
    println!("  largest side / r = {:.12} (floating point, for display)", (doorways::exact::f(&mx) / doorways::exact::f(&r2)).sqrt());
    println!("  R / r = {:.12} (floating point, for display)", (doorways::exact::f(&rr2) / doorways::exact::f(&r2)).sqrt());
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    validation();
    println!("\nannuli: exact rational arithmetic, Sturm sequences on [m0, infinity), Q(sqrt3) exact");
    let mut dp = vec![Dom::Ray(q(171))];
    dp.extend([20, 40, 80, 100].iter().map(|&m| Dom::At(q(m))));
    run_family("P", "data/rooms13.txt", &dp);
    run_family("H", "data/hub16.txt", &[Dom::Ray(q(135))]);
    if let Some(k) = a.iter().position(|x| x == "--ring31") { ring31(&a[k + 1]) }
}
