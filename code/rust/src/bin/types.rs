//! types: the parity law split by the type of the square (Hugelmeyer, arXiv:2301.01340: type I =
//! corners in the order of the curve with the square and the curve turning the same way, type III =
//! the opposite way, type II = not in cyclic order).  See drafts/hugelmeyer-types.md (notes repo).
//!
//!   types census FILE [index]    EXACT table per polygon (lines name|poly) and direction:
//!        N, B(r), n_L(r) of oddfold census (same r = rho_hi (1 + 1e-6), same code), each split
//!        into type I and type III; the number of type II (crossed) squares; the bridge
//!        trapezoids T(r) split four ways: convex/crossed type (e > a or e < a) times the
//!        orientation of (x1, x2, x3) relative to the curve (I = same, III = opposite).
//!        Checked per row: N_I odd, N_III even, N_II even, T_cross_I and T_cross_III even,
//!        T_conv_I = B_I and T_conv_III = B_III mod 2.
//!   types validate               the validation only.
//! Both modes begin with the validation: a block of lines "validation: ..." (a polygon with a
//! hand-known square of type III, one with a hand-known square of type II, the parities on
//! each, the reversed traversal and the mirror image, the latter on a polygon with a bridge
//! trapezoid; a bridge trapezoid of sign known by hand and its mirror image), then the older
//! lines VALIDATE (convex curves: all squares of type I).  A failed case stops the program
//! with exit code 1.
//!
//! The exact part (to "end of the copied machinery") is copied from bin/oddfold.rs (there copied
//! from bin/bridgex.rs); the only change is that `trapezoids` returns the count split four ways.
use doorways::exact;
use std::io::Write;
use std::time::Instant;
use doorways::exact::{f, inscribed_squares, parse_poly, Pt, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn n2(a: &Pt) -> Q { dot(a, a) }
fn d2(a: &Pt, b: &Pt) -> Q { n2(&sub(a, b)) }
fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1)) }

/// rational s with |s - sqrt(x)| <= 2^-k
fn sqrt_approx(x: &Q, k: u32) -> Q {
    let scale = BigInt::one() << (2 * k);
    let m = (x.numer() * &scale) / x.denom();
    Q::new(m.sqrt(), BigInt::one() << k)
}

// ---------------------------------------------------------------- B(r), exact

#[derive(Clone, PartialEq, PartialOrd)]
struct Pos { e: usize, t: Q } // point v[e] + t (v[e+1] - v[e]), 0 <= t < 1

fn pos_of(v: &[Pt], e: usize, c: &Pt) -> Pos {
    let n = v.len();
    let d = sub(&v[(e + 1) % n], &v[e]);
    let t = dot(&sub(c, &v[e]), &d) / n2(&d);
    if t >= Q::one() { Pos { e: (e + 1) % n, t: Q::zero() } } else if t.is_negative() { Pos { e, t: Q::zero() } } else { Pos { e, t } }
}
fn point(v: &[Pt], p: &Pos) -> Pt { lerp(&v[p.e], &v[(p.e + 1) % v.len()], &p.t) }

/// largest squared distance from the point at `a` over the forward arc from a to b
fn arcmax2(v: &[Pt], a: &Pos, b: &Pos) -> Q {
    let n = v.len();
    let pa = point(v, a);
    let mut m = d2(&pa, &point(v, b));
    if !(a.e == b.e && b.t > a.t) {
        let mut e = a.e;
        loop {
            e = (e + 1) % n;
            if e == b.e {
                if b.t.is_positive() { m = m.max(d2(&pa, &v[e])) }
                break;
            }
            m = m.max(d2(&pa, &v[e]));
        }
    }
    m
}

struct BInfo { total: usize, uncrossed: usize, crossed: usize, families: usize, ties: usize, b: usize, large: usize, multi: usize, on_threshold: usize }

fn count_b(v: &[Pt], sq: &doorways::exact::Squares, r2: &Q) -> BInfo {
    let mut info = BInfo { total: sq.squares.len(), uncrossed: 0, crossed: 0, families: sq.families.len(), ties: 0, b: 0, large: 0, multi: 0, on_threshold: 0 };
    for s in &sq.squares {
        let mut ps: Vec<(Pos, usize)> = (0..4).map(|k| (pos_of(v, s.edges[k], &s.corners[k]), k)).collect();
        ps.sort_by(|a, b| (a.0.e, &a.0.t).partial_cmp(&(b.0.e, &b.0.t)).unwrap());
        if (0..3).any(|k| ps[k].0 == ps[k + 1].0) { info.ties += 1 }
        let idx: Vec<usize> = ps.iter().map(|x| x.1).collect();
        let fwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 1) % 4);
        let bwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 3) % 4);
        if !(fwd || bwd) { info.crossed += 1; continue }
        info.uncrossed += 1;
        let mut k = 0;
        for i in 0..4 {
            let m = arcmax2(v, &ps[i].0, &ps[(i + 3) % 4].0);
            if &m == r2 { info.on_threshold += 1 }
            if &m < r2 { k += 1 }
        }
        info.b += k;
        if k == 0 { info.large += 1 }
        if k >= 2 { info.multi += 1 }
    }
    info
}

// ---------------------------------------------------------------- polynomials

type U = Vec<Q>; // polynomial in u, low degree first
type W = Vec<U>; // polynomial in w with coefficients in Q[u]

fn utrim(mut a: U) -> U { while a.last().map_or(false, |c| c.is_zero()) { a.pop(); } a }
fn uadd(a: &U, b: &U) -> U { let n = a.len().max(b.len()); utrim((0..n).map(|i| a.get(i).cloned().unwrap_or_else(Q::zero) + b.get(i).cloned().unwrap_or_else(Q::zero)).collect()) }
fn uscale(a: &U, c: &Q) -> U { utrim(a.iter().map(|x| x * c).collect()) }
fn usub(a: &U, b: &U) -> U { uadd(a, &uscale(b, &q(-1))) }
fn umul(a: &U, b: &U) -> U {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y } }
    utrim(r)
}
fn udivrem(a: &U, b: &U) -> (U, U) {
    let mut r = a.clone();
    let db = b.len() - 1;
    let mut qv = vec![Q::zero(); if a.len() > db { a.len() - db } else { 0 }];
    while r.len() > db {
        let dr = r.len() - 1;
        let c = &r[dr] / &b[db];
        for i in 0..=db { let x = &c * &b[i]; r[dr - db + i] -= x; }
        qv[dr - db] = c;
        r.pop();
        r = utrim(r);
    }
    (utrim(qv), r)
}
fn ugcd(a: &U, b: &U) -> U {
    // primitive remainder sequence over the integers (keeps the coefficients small)
    if a.is_empty() { return b.clone() }
    if b.is_empty() { return a.clone() }
    let (mut x, mut y) = (to_zp(a), to_zp(b));
    if x.len() < y.len() { std::mem::swap(&mut x, &mut y) }
    while !y.is_empty() { let r = if y.len() == 1 { vec![] } else { zprem(&x, &y) }; x = y; y = r; }
    x.into_iter().map(Q::from_integer).collect()
}
fn uderiv(a: &U) -> U { utrim(a.iter().enumerate().skip(1).map(|(i, c)| c * q(i as i64)).collect()) }
/// squarefree part with the roots at lo and hi divided out; returns (polynomial, had a root at lo, had a root at hi)
fn clean(a: &U, lo: &Q, hi: &Q) -> (U, bool, bool) {
    let g = ugcd(a, &uderiv(a));
    let mut p = if g.len() > 1 { udivrem(a, &g).0 } else { a.clone() };
    let (mut at_lo, mut at_hi) = (false, false);
    if p.len() > 1 && ueval(&p, lo).is_zero() { p = udivrem(&p, &vec![-lo.clone(), Q::one()]).0; at_lo = true }
    if p.len() > 1 && ueval(&p, hi).is_zero() { p = udivrem(&p, &vec![-hi.clone(), Q::one()]).0; at_hi = true }
    (p, at_lo, at_hi)
}
fn ueval(a: &U, x: &Q) -> Q { a.iter().rev().fold(Q::zero(), |acc, c| acc * x + c) }
fn wadd(a: &W, b: &W) -> W { let n = a.len().max(b.len()); (0..n).map(|i| uadd(a.get(i).unwrap_or(&vec![]), b.get(i).unwrap_or(&vec![]))).collect() }
fn wscale(a: &W, c: &Q) -> W { a.iter().map(|x| uscale(x, c)).collect() }
fn wsub(a: &W, b: &W) -> W { wadd(a, &wscale(b, &q(-1))) }
fn wmul(a: &W, b: &W) -> W {
    let mut r: W = vec![vec![]; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] = uadd(&r[i + j], &umul(x, y)) } }
    r
}
fn wget(a: &W, k: usize) -> U { a.get(k).cloned().unwrap_or_default() }

// integer polynomials for Sturm sequences
type ZP = Vec<BigInt>;
fn ztrim(mut a: ZP) -> ZP { while a.last().map_or(false, |c| c.is_zero()) { a.pop(); } a }
fn zprim(a: ZP) -> ZP {
    let a = ztrim(a);
    let g = a.iter().fold(BigInt::zero(), |g, c| g.gcd(c));
    if g.is_zero() || g.is_one() { a } else { a.into_iter().map(|c| c / &g).collect() }
}
fn to_zp(a: &U) -> ZP {
    let l = a.iter().fold(BigInt::one(), |l, c| l.lcm(c.denom()));
    zprim(a.iter().map(|c| c.numer() * (&l / c.denom())).collect())
}
fn zderiv(a: &ZP) -> ZP { ztrim(a.iter().enumerate().skip(1).map(|(i, c)| c * BigInt::from(i)).collect()) }
/// remainder of (positive multiple of a) by b
fn zprem(a: &ZP, b: &ZP) -> ZP {
    let mut r = a.clone();
    let db = b.len() - 1;
    let lb = b[db].clone();
    let lb2 = &lb * &lb; // positive
    while r.len() > db {
        let dr = r.len() - 1;
        // r := lb^2 * r - (lb * lc(r)) * x^(dr - db) * b      (multiplying by lb^2 keeps the sign)
        let c = &lb * &r[dr];
        for x in r.iter_mut() { *x = &*x * &lb2 }
        for i in 0..=db { r[dr - db + i] -= &c * &b[i]; }
        r = ztrim(r);
        if r.is_empty() { break }
    }
    zprim(r)
}
fn sturm(p: &ZP) -> Vec<ZP> {
    let mut ch = vec![p.clone(), zderiv(p)];
    while ch.last().unwrap().len() > 1 {
        let k = ch.len();
        let r = zprem(&ch[k - 2], &ch[k - 1]);
        if r.is_empty() { break }
        ch.push(r.into_iter().map(|c| -c).collect());
    }
    ch
}
/// sign of p at the rational x
fn zsign(p: &ZP, x: &Q) -> i32 {
    let (a, b) = (x.numer(), x.denom());
    let n = p.len() - 1;
    let mut acc = BigInt::zero();
    let mut bp = BigInt::one(); // b^(n-i) built from the top
    for i in (0..=n).rev() {
        acc = acc * a + &p[i] * &bp;
        bp *= b;
    }
    if acc.is_zero() { 0 } else if acc.is_positive() { 1 } else { -1 }
}
fn variations(ch: &[ZP], x: &Q) -> usize {
    let mut last = 0;
    let mut v = 0;
    for p in ch {
        let s = zsign(p, x);
        if s != 0 { if last != 0 && s != last { v += 1 } last = s }
    }
    v
}
/// isolated real roots of p in the open interval (lo, hi): rational approximations within 2^-bits * (hi - lo)
fn roots(p: &ZP, lo: &Q, hi: &Q, bits: u32, flags: &mut Vec<String>) -> Vec<Q> {
    let mut out = Vec::new();
    if p.len() <= 1 { return out }
    let ch = sturm(p);
    if ch.last().unwrap().len() > 1 { flags.push("INTERNAL: polynomial not squarefree".into()) }
    if zsign(p, lo) == 0 || zsign(p, hi) == 0 { flags.push("INTERNAL: root at an end of the interval".into()) }
    let mut stack = vec![(lo.clone(), hi.clone(), variations(&ch, lo), variations(&ch, hi))];
    let width = (hi - lo) / Q::from_integer(BigInt::one() << bits);
    while let Some((a, b, va, vb)) = stack.pop() {
        if va <= vb { continue }
        let cnt = va - vb;
        if cnt == 1 && &b - &a <= width { out.push((&a + &b) / q(2)); continue }
        let mut m = (&a + &b) / q(2);
        if zsign(p, &m) == 0 {
            // an exactly rational root: report it and split around it
            let eps = (&b - &a) / q(1 << 20);
            if &b - &a <= width { out.push(m); continue }
            m = &m + &eps;
            if zsign(p, &m) == 0 { flags.push("cluster of rational roots".into()); continue }
        }
        let vm = variations(&ch, &m);
        stack.push((a, m.clone(), va, vm));
        stack.push((m, b, vm, vb));
    }
    out
}

// ---------------------------------------------------------------- jumps and T(r)

struct Jump { k: usize, t: Q, p: Pt, j: usize, dips: usize } // p on edge k at parameter t; touches at vertex j; dip edges j .. j+dips-1

struct Margin { min: f64, what: String, worst: f64, worst_what: String }
impl Margin {
    fn new() -> Margin { Margin { min: f64::INFINITY, what: String::new(), worst: 0.0, worst_what: String::new() } }
    fn pos(&mut self, x: &Q, what: &str) -> bool {
        let a = f(x).abs();
        if a < self.min { self.min = a; self.what = what.to_string() }
        if !x.is_positive() && a >= self.worst { self.worst = a; self.worst_what = what.to_string() }
        x.is_positive()
    }
}

fn jumps(v: &[Pt], r2: &Q, mg: &mut Margin, flags: &mut Vec<String>) -> (Vec<Jump>, usize) {
    let n = v.len();
    let mut out = Vec::new();
    let mut skipped = 0;
    for j in 0..n {
        for k in 0..n {
            let (a, b) = (&v[k], &v[(k + 1) % n]);
            let d = sub(b, a);
            let ff = sub(a, &v[j]);
            let (aa, bb, cc) = (n2(&d), q(2) * dot(&ff, &d), n2(&ff) - r2);
            let disc = &bb * &bb - q(4) * &aa * &cc;
            if !disc.is_positive() { continue }
            // sqrt(disc) to 2^-200 relative to the scale 2*aa (so t is good to about 2^-200)
            let s = sqrt_approx(&(&disc / (q(4) * &aa * &aa)), 200); // = sqrt(disc) / (2 aa)
            for sgn in [-1i64, 1] {
                let t = -&bb / (q(2) * &aa) + q(sgn) * &s;
                // exact decision of 0 <= t < 1 through the quadratic: use the approximation and flag closeness
                let lo = t.clone();
                let hi = Q::one() - &t;
                if f(&lo).abs() < 1e-40 || f(&hi).abs() < 1e-40 { flags.push(format!("jump candidate at a vertex (edge {k}, vertex {j})")); continue }
                if lo.is_negative() || !hi.is_positive() { continue }
                if j == k { skipped += 1; continue } // would need a full turn: as in prove2, not a bridge
                let p = lerp(a, b, &t);
                // vertices strictly between p and v_j must be closer than r
                let mut ok = true;
                let mut e = (k + 1) % n;
                while e != j {
                    let x = r2 - d2(&p, &v[e]);
                    if f(&x).abs() < 1e-30 * f(r2) { flags.push("vertex at distance r from a candidate".into()) }
                    if !x.is_positive() { ok = false; break }
                    e = (e + 1) % n;
                }
                if !ok { continue }
                // the curve turns back into the disc after v_j
                let turn = -dot(&sub(&v[(j + 1) % n], &v[j]), &sub(&v[j], &p)) / r2;
                if f(&turn).abs() < 1e-30 { flags.push("tangential touch".into()) }
                if !turn.is_positive() { continue }
                // dip edges: j, j+1, ... while the vertices stay inside the disc
                let mut dips = 1;
                let mut e = (j + 1) % n;
                let mut wrapped = false;
                loop {
                    if e == k { wrapped = true; break } // edge k would come next: full turn
                    let x = r2 - d2(&p, &v[e]);
                    if f(&x).abs() < 1e-30 * f(r2) { flags.push("vertex at distance r in a dip".into()) }
                    if !x.is_positive() { break }
                    dips += 1;
                    e = (e + 1) % n;
                }
                if wrapped {
                    // the last admissible dip edge would be edge k itself up to p: prove2 skips these
                    skipped += 1;
                    continue;
                }
                let m1 = r2 - d2(&p, &v[(k + 1) % n]);
                let _ = mg.pos(&(m1.abs() / r2 + q(1)), "jump");
                out.push(Jump { k, t, p, j, dips });
            }
        }
    }
    (out, skipped)
}

/// number of special trapezoids with x1 = jp.p, x4 in the dip; exact for the rational point jp.p
fn trapezoids(v: &[Pt], jp: &Jump, r2: &Q, mg: &mut Margin, flags: &mut Vec<String>) -> [usize; 4] {
    let n = v.len();
    // the list of edges of the bridge arc
    let before = (jp.j + n - jp.k) % n; // edges k, ..., j-1
    let list: Vec<usize> = (0..before + jp.dips).map(|i| (jp.k + i) % n).collect();
    let jpos = before;
    let x1 = &jp.p;
    let cst = |x: &Q| -> U { utrim(vec![x.clone()]) };
    let verbose = std::env::var("VERBOSE").is_ok();
    if verbose { eprintln!("  jump: p on edge {} t={:.12} ({:.6},{:.6}), touches vertex {}, dip edges {}", jp.k, f(&jp.t), f(&jp.p.0), f(&jp.p.1), jp.j, jp.dips) }
    let mut count = [0usize; 4];
    for i2 in 0..list.len() {
        let (a2, b2) = (&v[list[i2]], &v[(list[i2] + 1) % n]);
        let dd2 = sub(b2, a2);
        // x2 = a2 + u dd2 : coordinates as polynomials in u, constant in w
        let x2: [W; 2] = [vec![utrim(vec![a2.0.clone(), dd2.0.clone()])], vec![utrim(vec![a2.1.clone(), dd2.1.clone()])]];
        let x1w: [W; 2] = [vec![cst(&x1.0)], vec![cst(&x1.1)]];
        let e21 = [wsub(&x2[0], &x1w[0]), wsub(&x2[1], &x1w[1])];
        let a2w = wadd(&wmul(&e21[0], &e21[0]), &wmul(&e21[1], &e21[1])); // |x2 - x1|^2
        let ulo = if i2 == 0 { jp.t.clone() } else { Q::zero() };
        for i3 in i2..list.len() {
            let (a3, b3) = (&v[list[i3]], &v[(list[i3] + 1) % n]);
            let dd3 = sub(b3, a3);
            let x3: [W; 2] = [vec![cst(&a3.0), cst(&dd3.0)], vec![cst(&a3.1), cst(&dd3.1)]];
            let dv = [wsub(&x3[0], &x2[0]), wsub(&x3[1], &x2[1])];
            let dsq = wadd(&wmul(&dv[0], &dv[0]), &wmul(&dv[1], &dv[1])); // |x3 - x2|^2
            let e1 = wsub(&dsq, &a2w);
            let c2 = wget(&e1, 2);
            if c2.len() != 1 { flags.push("E1 not quadratic in w".into()); continue }
            let c2 = c2[0].clone();
            let (f1, f0) = (wget(&e1, 1), wget(&e1, 0));
            // (m - x1) . d
            let half = Q::new(BigInt::one(), BigInt::from(2));
            let mx = [wsub(&wscale(&wadd(&x2[0], &x3[0]), &half), &x1w[0]), wsub(&wscale(&wadd(&x2[1], &x3[1]), &half), &x1w[1])];
            let md = wadd(&wmul(&mx[0], &dv[0]), &wmul(&mx[1], &dv[1]));
            for i4 in i3.max(jpos)..list.len() {
                let (a4, b4) = (&v[list[i4]], &v[(list[i4] + 1) % n]);
                let dd4 = sub(b4, a4);
                let nn: Pt = (-dd4.1.clone(), dd4.0.clone());
                let c = dot(&nn, &sub(x1, a4));
                let nd = wadd(&wscale(&dv[0], &nn.0), &wscale(&dv[1], &nn.1));
                let e2 = wadd(&wscale(&dsq, &c), &wscale(&wmul(&md, &nd), &q(2)));
                // reduce e2 modulo e1 (in w)
                let (g3, g2, g1, g0) = (wget(&e2, 3), wget(&e2, 2), wget(&e2, 1), wget(&e2, 0));
                let inv = Q::one() / &c2;
                let q1 = uscale(&g3, &inv);
                let g2p = usub(&g2, &umul(&q1, &f1));
                let g1p = usub(&g1, &umul(&q1, &f0));
                let q0 = uscale(&g2p, &inv);
                let r1 = usub(&g1p, &umul(&q0, &f1));
                let r0 = usub(&g0, &umul(&q0, &f0));
                let res = uadd(&usub(&uscale(&umul(&r0, &r0), &c2), &umul(&f1, &umul(&r0, &r1))), &umul(&f0, &umul(&r1, &r1)));
                if res.is_empty() { flags.push(format!("R identically zero for edges ({},{},{})", list[i2], list[i3], list[i4])); continue }
                let hi = Q::one();
                if ulo >= hi { continue }
                let res: U = to_zp(&res).into_iter().map(Q::from_integer).collect();
                let (cl, at_lo, at_hi) = clean(&res, &ulo, &hi);
                // roots of R exactly at an end (x2 at a vertex, or x2 = x1): decide whether they are real configurations
                for (at, u0, is_lo) in [(at_lo, &ulo, true), (at_hi, &hi, false)] {
                    if !at { continue }
                    if is_lo && i2 == 0 { continue } // x2 = x1, a = 0: not a trapezoid
                    let (r1v, r0v) = (ueval(&r1, u0), ueval(&r0, u0));
                    let lbl = format!("edges ({},{},{}) u={}", list[i2], list[i3], list[i4], if is_lo { 0 } else { 1 });
                    if r1v.is_zero() {
                        // E2 is a multiple of E1 there: real common roots iff the discriminant of E1 is >= 0
                        let (f1v, f0v) = (ueval(&f1, u0), ueval(&f0, u0));
                        if !(&f1v * &f1v - q(4) * &c2 * &f0v).is_negative() { flags.push(format!("VERTEX CONFIGURATION (both roots), {lbl}")) }
                        continue;
                    }
                    let w = -&r0v / &r1v;
                    let p2 = lerp(a2, b2, u0);
                    let p3 = lerp(a3, b3, &w);
                    if &p3 == x1 || p3 == p2 { continue } // x3 = x1 (then x4 = x2) or a = 0: structural, not a trapezoid
                    let ordered = w.is_positive() && w < Q::one();
                    flags.push(format!("VERTEX CONFIGURATION, {lbl}, x3 at w={:.6}{}", f(&w), if ordered { " (on its side)" } else { " (off its side: harmless)" }));
                }
                // multiple roots of R inside the interval
                let g = ugcd(&res, &uderiv(&res));
                let mult: Vec<Q> = if g.len() > 1 { let (gc, _, _) = clean(&g, &ulo, &hi); roots(&to_zp(&gc), &ulo, &hi, 140, flags) } else { vec![] };
                let zp = to_zp(&cl);
                for um in roots(&zp, &ulo, &hi, 140, flags) {
                    let is_mult = mult.iter().any(|m| f(&((m - &um).abs() * q(1 << 30) * q(1 << 30) * q(1 << 30))) < 1.0);
                    let (r1v, r0v) = (ueval(&r1, &um), ueval(&r0, &um));
                    if r1v.is_zero() { flags.push("r1 vanishes at a root".into()); continue }
                    let w = -&r0v / &r1v;
                    let p2 = lerp(a2, b2, &um);
                    let p3 = lerp(a3, b3, &w);
                    let asq = d2(&p2, x1);
                    // a genuine common root: |x2 x3|^2 = a^2 up to the root's precision
                    let resid = (d2(&p3, &p2) - &asq) / r2;
                    if f(&resid).abs() > 1e-25 { flags.push(format!("spurious root (residual {:.1e})", f(&resid))); continue }
                    if !asq.is_positive() { continue }
                    let dvv = sub(&p3, &p2);
                    let mm: Pt = ((&p2.0 + &p3.0) / q(2), (&p2.1 + &p3.1) / q(2));
                    let coef = q(2) * dot(&sub(&mm, x1), &dvv) / n2(&dvv);
                    let p4: Pt = (&x1.0 + &coef * &dvv.0, &x1.1 + &coef * &dvv.1);
                    let s4 = dot(&sub(&p4, a4), &dd4) / n2(&dd4);
                    let bsq = d2(&p4, x1);
                    // strict conditions, each with its normalised margin
                    let mut m = Margin::new();
                    let mut ok = true;
                    ok &= m.pos(&w, "x3 after the start of its side");
                    ok &= m.pos(&(Q::one() - &w), "x3 before the end of its side");
                    if i3 == i2 { ok &= m.pos(&(&w - &um), "x3 after x2") }
                    ok &= m.pos(&s4, "x4 after the start of its side");
                    ok &= m.pos(&(Q::one() - &s4), "x4 before the end of its side");
                    if i4 == i3 { ok &= m.pos(&(&s4 - &w), "x4 after x3") }
                    ok &= m.pos(&((r2 - &bsq) / r2), "x4 inside the disc (in the dip)");
                    ok &= m.pos(&((&asq - &bsq) / &asq), "a > b (relative to a^2)");
                    if i2 == 0 { ok &= m.pos(&(&um - &jp.t), "x2 after x1") }
                    if !ok { m.min = m.worst; m.what = format!("rejected by: {}", m.worst_what) }
                    if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [edges {},{},{}]", m.what, list[i2], list[i3], list[i4]) }
                    if ok && is_mult { flags.push(format!("ADMISSIBLE MULTIPLE ROOT, edges ({},{},{})", list[i2], list[i3], list[i4])) }
                    if verbose && (ok || m.min < 1e-3) {
                        eprintln!("    root: x1 edge {} t={:.9} | x2 edge {} u={:.9} | x3 edge {} w={:.9} | x4 edge {} s={:.9} | a/r={:.9} b/r={:.9} | {} | margin {:.2e} ({})",
                            jp.k, f(&jp.t), list[i2], f(&um), list[i3], f(&w), list[i4], f(&s4), (f(&asq) / f(r2)).sqrt(), (f(&bsq) / f(r2)).sqrt(), if ok { "COUNTED" } else { "rejected" }, m.min, m.what);
                    }
                    if ok { let esq = d2(&p3, x1); let or = crs(&sub(&p2, x1), &sub(&p3, &p2)); let (m1, m2) = (f(&((&esq - &asq) / &asq)).abs(), f(&(&or / &asq)).abs()); if m1 < 1e-9 || m2 < 1e-9 { flags.push(format!("TRAPEZOID TYPE UNDECIDED (margins {m1:.1e} {m2:.1e})")) } if std::env::var("VERBOSE").is_ok() { eprintln!("    type margins: e^2/a^2-1 = {:.4}, orient/a^2 = {:.4}", f(&((&esq - &asq) / &asq)), f(&(&or / &asq))) } count[(if esq > asq { 0 } else { 2 }) + (if or.is_positive() { 0 } else { 1 })] += 1 }
                }
            }
        }
    }
    count
}


// ---------------------------------------------------------------- end of the copied machinery

fn crs(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
/// twice the signed area (shoelace); positive = counterclockwise
fn shoelace(v: &[Pt]) -> Q { let n = v.len(); (0..n).fold(Q::zero(), |s, i| s + crs(&v[i], &v[(i + 1) % n])) }

struct Tally { n1: usize, n3: usize, n2: usize, b1: usize, b3: usize, l1: usize, l3: usize, ties: usize, on_thr: usize, multi: usize, lines: Vec<String> }

/// squares by type; markings with height < r by type
fn tally(v: &[Pt], sq: &exact::Squares, r2: &Q, ccw: bool, rho: f64) -> Tally {
    let mut t = Tally { n1: 0, n3: 0, n2: 0, b1: 0, b3: 0, l1: 0, l3: 0, ties: 0, on_thr: 0, multi: 0, lines: vec![] };
    for s in &sq.squares {
        let mut ps: Vec<(Pos, usize)> = (0..4).map(|k| (pos_of(v, s.edges[k], &s.corners[k]), k)).collect();
        ps.sort_by(|a, b| (a.0.e, &a.0.t).partial_cmp(&(b.0.e, &b.0.t)).unwrap());
        if (0..3).any(|k| ps[k].0 == ps[k + 1].0) { t.ties += 1 }
        let idx: Vec<usize> = ps.iter().map(|x| x.1).collect();
        // s.corners are counterclockwise (checked): fwd = the traversal meets them counterclockwise
        let chk = crs(&sub(&s.corners[1], &s.corners[0]), &sub(&s.corners[2], &s.corners[1]));
        assert!(chk.is_positive(), "enumerator corners not counterclockwise");
        let fwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 1) % 4);
        let bwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 3) % 4);
        if !(fwd || bwd) { t.n2 += 1; t.lines.push(format!("II  side {:.6}", f(&s.side2).sqrt())); continue }
        let one = fwd == ccw; // type I: square and curve turn the same way
        let hs: Vec<Q> = (0..4).map(|i| arcmax2(v, &ps[i].0, &ps[(i + 3) % 4].0)).collect();
        let k = hs.iter().filter(|m| *m < r2).count();
        t.on_thr += hs.iter().filter(|m| *m == r2).count();
        if k >= 2 { t.multi += 1 }
        if one { t.n1 += 1; t.b1 += k; if k == 0 { t.l1 += 1 } } else { t.n3 += 1; t.b3 += k; if k == 0 { t.l3 += 1 } }
        let hmin = hs.iter().map(|m| f(m).sqrt()).fold(f64::INFINITY, f64::min);
        t.lines.push(format!("{} {} side {:.6} hmin/rho {:.4}", if one { "I  " } else { "III" }, if k == 0 { "LARGE" } else { "small" }, f(&s.side2).sqrt(), hmin / rho));
    }
    t
}

fn census_one(name: &str, poly: &str) {
    let Ok(v0) = parse_poly(poly) else { println!("ROW\t{name}\tPARSE ERROR"); return };
    let n = v0.len();
    if !exact::is_simple(&v0) { println!("ROW\t{name}\t{n}\tNOT SIMPLE"); return }
    let sq0 = inscribed_squares(&v0);
    let eps_inv: u64 = std::env::var("ODDFOLD_EPS_INV").ok().and_then(|s| s.parse().ok()).unwrap_or(10_000_000);
    let eps = Q::new(BigInt::one(), BigInt::from(eps_inv));
    let lo2 = match exact::enclose_rho(&v0, &eps, 40_000_000) { Ok(x) => x, Err(e) => { println!("ROW\t{name}\t{n}\tRHO FAILED {e}"); return } };
    let one_eps = Q::one() + &eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    let r = exact::sqrt_up(&hi2) * (Q::one() + Q::new(BigInt::one(), BigInt::from(1_000_000)));
    let r2 = &r * &r;
    println!("POLY\t{name}\tn {n}\tsquares {} families {}\trho in [{:.9}, {:.9}] PROVED\tr = {:.9} (> rho proved)", sq0.squares.len(), sq0.families.len(), f(&lo2).sqrt(), f(&hi2).sqrt(), f(&r));
    for rev in [false, true] {
        let t1 = Instant::now();
        let (v, sq) = if !rev { (v0.clone(), sq0.clone()) } else {
            let mut v = v0.clone();
            v.reverse();
            let mut sq = sq0.clone();
            for s in sq.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } }
            (v, sq)
        };
        let a2 = shoelace(&v);
        let ccw = a2.is_positive();
        let dir = if rev { "bwd" } else { "fwd" };
        let b = count_b(&v, &sq, &r2);
        let blo = count_b(&v, &sq, &lo2);
        let ty = tally(&v, &sq, &r2, ccw, f(&lo2).sqrt());
        let decided = blo.b == b.b && blo.large == b.large && b.on_threshold == 0 && blo.on_threshold == 0 && b.families == 0;
        let mut flags: Vec<String> = Vec::new();
        let mut mg = Margin::new();
        let (js, _skipped) = jumps(&v, &r2, &mut mg, &mut flags);
        let mut t = [0usize; 4]; // conv+, conv-, cross+, cross-  (+: (x1,x2,x3) counterclockwise)
        let mut tm = Margin::new();
        for j in &js { let c = trapezoids(&v, j, &r2, &mut tm, &mut flags); for i in 0..4 { t[i] += c[i] } }
        // relative to the curve: I = same sense as the traversal
        let (tc1, tc3, tx1, tx3) = if ccw { (t[0], t[1], t[2], t[3]) } else { (t[1], t[0], t[3], t[2]) };
        let ttot = t.iter().sum::<usize>();
        flags.sort();
        flags.dedup();
        // agreement of the split tally with the unsplit one (count_b of oddfold)
        let agree = ty.n1 + ty.n3 == b.uncrossed && ty.n2 == b.crossed && ty.b1 + ty.b3 == b.b && ty.l1 + ty.l3 == b.large;
        let checks = [
            ("N_I odd", ty.n1 % 2 == 1), ("N_III even", ty.n3 % 2 == 0), ("N_II even", ty.n2 % 2 == 0),
            ("Tcross_I even", tx1 % 2 == 0), ("Tcross_III even", tx3 % 2 == 0),
            ("Tconv_I=B_I", (tc1 + ty.b1) % 2 == 0), ("Tconv_III=B_III", (tc3 + ty.b3) % 2 == 0),
            ("unsplit law", (ttot + b.b) % 2 == 0),
        ];
        let fails: Vec<&str> = checks.iter().filter(|c| !c.1).map(|c| c.0).collect();
        println!("ROW\t{name}\t{n}\t{dir}\tcurve {}\tN_I {}\tN_III {}\tN_II {}\tJ {}\tT {}\tTconv_I {}\tTconv_III {}\tTcross_I {}\tTcross_III {}\tB_I {}\tB_III {}\tnL_I {}\tnL_III {}\t{}\tsplit tally {}\tmulti {}\tties {}\tmargin {:.2e}\tflags: {}\tchecks: {}\t{:.1}s",
            if ccw { "ccw" } else { "cw" }, ty.n1, ty.n3, ty.n2, js.len(), ttot, tc1, tc3, tx1, tx3, ty.b1, ty.b3, ty.l1, ty.l3,
            if decided { "decided at rho" } else { "UNDECIDED at rho" }, if agree { "agrees" } else { "DISAGREES" }, ty.multi, ty.ties, tm.min,
            if flags.is_empty() { "none".to_string() } else { flags.join("; ") },
            if fails.is_empty() { "all hold".to_string() } else { format!("FAIL: {}", fails.join(", ")) }, t1.elapsed().as_secs_f64());
        for l in &ty.lines { println!("SQ\t{name}\t{dir}\t{l}"); }
        std::io::stdout().flush().ok();
    }
}

/// The numbers of one polygon in one direction, without printing: the tally of squares by
/// type, the bridge trapezoids split four ways RAW (conv+, conv-, cross+, cross-; + means
/// (x1, x2, x3) counterclockwise in the plane), the number of jump points, the flags.
fn numbers(v: &[Pt], sq: &exact::Squares, r2: &Q) -> (Tally, [usize; 4], usize, Vec<String>) {
    let ccw = shoelace(v).is_positive();
    let ty = tally(v, sq, r2, ccw, 1.0);
    let mut flags: Vec<String> = Vec::new();
    let mut mg = Margin::new();
    let (js, _) = jumps(v, r2, &mut mg, &mut flags);
    let mut t = [0usize; 4];
    let mut tm = Margin::new();
    for j in &js { let c = trapezoids(v, j, r2, &mut tm, &mut flags); for i in 0..4 { t[i] += c[i] } }
    flags.sort();
    flags.dedup();
    (ty, t, js.len(), flags)
}

/// r^2 of the census (r = rho_hi (1 + 1e-6)) with eps = 1/10000.
fn census_r2(v: &[Pt]) -> Option<Q> {
    let eps = Q::new(BigInt::one(), BigInt::from(10_000));
    let lo2 = exact::enclose_rho(v, &eps, 40_000_000).ok()?;
    let one_eps = Q::one() + &eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    let r = exact::sqrt_up(&hi2) * (Q::one() + Q::new(BigInt::one(), BigInt::from(1_000_000)));
    Some(&r * &r)
}

/// Validation block (referee repair R4), printed before everything else; a failed case stops
/// the program with exit code 1.  Polygons with squares of KNOWN type III and II, the parities
/// N_I odd, N_III even, N_II even on each, and two exact consistency tests that can fail:
/// the reversed traversal and the mirror image.
fn validation() {
    use doorways::selfcheck::{rat, Checks};
    let mut c = Checks::new("types");
    c.library();
    // (a) A triangle-shaped hole.  Outer corners (-10,-7), (30,-9); the hole is the triangle
    // (0,0), (14,0), (5,12) (sides 14, 15, 13), reached by a wedge-shaped cut that removes the
    // part of the triangle above y = 11.  The curve is counterclockwise, so it runs round the
    // hole CLOCKWISE: (23/4,11) -> (14,0) -> (0,0) -> (55/12,11).  The square of the triangle
    // on its side 14 has side 84/13 and corners (35/13,0), (119/13,0), (119/13,84/13),
    // (35/13,84/13), all on the kept parts of the three sides (heights 0 and 84/13 < 11).  The
    // curve meets them in the order (119/13,84/13), (119/13,0), (35/13,0), (35/13,84/13): top
    // right, bottom right, bottom left, top left, which is clockwise.  So this square is of
    // type III.
    let hole = "-10,-7;30,-9;10,30;23/4,11;14,0;0,0;55/12,11;6,31";
    // (b) A crossed square by construction.  The sides 0, 1, 6, 7 of this 12-gon pass through
    // (0,0), (1,0), (0,1), (1,1) at inner points (side 0 from (-1,-1/10) to (1/2,1/20) at
    // t = 2/3; side 1 from (1/2,1/20) to (2,-1/10) at t = 1/3; side 6 from (-1/2,9/10) to
    // (1/2,11/10) at t = 1/2; side 7 from (1/2,11/10) to (3/2,9/10) at t = 1/2).  So the unit
    // square is inscribed, and the curve meets its corners in the order (0,0), (1,0), (0,1),
    // (1,1), while round the square they come as (0,0), (1,0), (1,1), (0,1): the last two are
    // exchanged.  Not in cyclic order: type II.
    let cross = "-1,-1/10;1/2,1/20;2,-1/10;3,2;1/2,4;-2,11/5;-1/2,9/10;1/2,11/10;3/2,9/10;1/2,1/2;-3/5,7/10;-2,9/5";
    // (c) the 15-gon D15 of the census (it has a bridge trapezoid), for the mirror test
    let d15 = "3961684,-3968026;5758602,-9042692;8030711,-15282331;10872687,-14463503;9666997,-15146041;9448073,-15288887;11225358,-14913795;11463219,-12966197;3893865,-1239119;1093717,4516602;-3727596,5620333;-11795028,-827505;-1517341,-7651861;-1212533,-7380722;1183803,-5169756";
    let known: [(&str, &str, Option<(Q, [usize; 4], &str)>, &str); 3] = [
        ("triangle-shaped hole 13-14-15", hole, Some((rat(84, 13) * rat(84, 13), [3, 4, 4, 5], "III")), "the square of the hole on its side 14 (side 84/13, corners on sides 3, 4, 4, 5), met clockwise by the counterclockwise curve"),
        ("12-gon through the corners of the unit square", cross, Some((rat(1, 1), [0, 1, 6, 7], "II ")), "the unit square (corners on sides 0, 1, 6, 7), met in the order (0,0), (1,0), (0,1), (1,1)"),
        ("15-gon D15", d15, None, ""),
    ];
    for (name, text, sqr, why) in known.iter() {
        let Ok(v0) = parse_poly(text) else { c.case(name, "a polygon", "parse error", false); continue };
        let n = v0.len();
        let simple = exact::is_simple(&v0);
        let Some(r2) = census_r2(&v0) else { c.case(name, "an enclosure of rho", "failed", false); continue };
        let sq0 = inscribed_squares(&v0);
        let (ty, t, j, fl) = numbers(&v0, &sq0, &r2);
        let ccw = shoelace(&v0).is_positive();
        // the known square
        if let Some((side2, edges, want)) = sqr {
            let found: Vec<usize> = (0..sq0.squares.len()).filter(|&i| { let mut e = sq0.squares[i].edges; e.sort(); sq0.squares[i].side2 == *side2 && e == *edges }).collect();
            let got = if found.len() == 1 { ty.lines[found[0]][..3].to_string() } else { format!("{} squares found", found.len()) };
            c.case(&format!("{name}: {why}"), &format!("simple, counterclockwise, no sliding family, one such square, of type {}", want.trim()), &format!("simple {simple}, counterclockwise {ccw}, families {}, type {}", sq0.families.len(), got.trim()), simple && ccw && sq0.families.is_empty() && got == *want);
        }
        // (d) parities
        c.case(&format!("{name}: parities of the numbers of squares by type"), "N_I odd, N_III even, N_II even", &format!("N_I {} N_III {} N_II {}", ty.n1, ty.n3, ty.n2), ty.n1 % 2 == 1 && ty.n3 % 2 == 0 && ty.n2 % 2 == 0);
        // reversed traversal: the same squares; a type is relative to the sense of the curve,
        // so every type must stay, while the sense of the curve flips
        let mut vr = v0.clone();
        vr.reverse();
        let mut sqr2 = sq0.clone();
        for s in sqr2.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } }
        let tr = tally(&vr, &sqr2, &r2, shoelace(&vr).is_positive(), 1.0);
        let same: bool = ty.lines.iter().zip(tr.lines.iter()).all(|(a, b)| a[..3] == b[..3]);
        c.case(&format!("{name}: traversed the other way (the order of the corners along the curve and the sense of the curve both reverse: every type must stay)"), "sense of the curve reversed, type of every square unchanged", &format!("sense reversed {}, types unchanged {}, N_I {} N_III {} N_II {}", shoelace(&vr).is_positive() != ccw, same, tr.n1, tr.n3, tr.n2), shoelace(&vr).is_positive() != ccw && same && tr.lines.len() == ty.lines.len());
        // mirror image x -> -x, corners in the same order: an isometry, so the squares, the jump
        // points and the bridge trapezoids correspond one to one; every orientation in the
        // plane flips (raw counts + and - exchange) and so does the sense of the curve, hence
        // the counts by type (relative to the curve) must be the same.  Computed independently
        // (new enumeration of the squares of the mirror image).
        let vm: Vec<Pt> = v0.iter().map(|p| (-p.0.clone(), p.1.clone())).collect();
        let sqm = inscribed_squares(&vm);
        let (tm, tt, jm, flm) = numbers(&vm, &sqm, &r2);
        let ok = tm.n1 == ty.n1 && tm.n3 == ty.n3 && tm.n2 == ty.n2 && tm.b1 == ty.b1 && tm.b3 == ty.b3 && jm == j && tt == [t[1], t[0], t[3], t[2]] && fl.is_empty() && flm.is_empty() && shoelace(&vm).is_positive() != ccw;
        c.case(&format!("{name}: mirror image (same counts by type; raw trapezoid counts conv+, conv-, cross+, cross- exchange in pairs)"),
            &format!("N_I {} N_III {} N_II {}, B_I {} B_III {}, J {}, raw trapezoids {:?}, no flag", ty.n1, ty.n3, ty.n2, ty.b1, ty.b3, j, [t[1], t[0], t[3], t[2]]),
            &format!("N_I {} N_III {} N_II {}, B_I {} B_III {}, J {}, raw trapezoids {:?}, flags {:?} {:?}", tm.n1, tm.n3, tm.n2, tm.b1, tm.b3, jm, tt, fl, flm), ok);
        if *name == "15-gon D15" {
            // the test above must not be vacuous: D15 has a bridge trapezoid
            c.case("15-gon D15: the mirror test covers a bridge trapezoid (the test is not empty)", "T >= 1", &format!("T = {}", t.iter().sum::<usize>()), t.iter().sum::<usize>() >= 1);
        }
    }
    // (e) A bridge trapezoid of sign known by hand (referee repair R4 (ii)).  The trapezoid
    // x1 = (0,0), x2 = (-7/5,24/5), x3 = (18/5,24/5), x4 = (11/5,0): |x1 x2| = |x2 x3| =
    // |x3 x4| = a = 5 (7^2 + 24^2 = 25^2), |x4 x1| = b = 11/5 < a, |x1 x3| = e = 6 > a (convex
    // type), and det(x2 - x1, x3 - x2) = (-7/5)(0) - (24/5)(5) = -24 < 0: (x1, x2, x3) is
    // CLOCKWISE in the plane.  The 10-gon below is built round it: side 0 runs from (1/2,-1/2)
    // to (-1,1) through x1 (at t = 1/3), x2 lies on side 2 (x = -7/5), x3 on side 4 (x = 18/5),
    // the corner v6 = (7,0) is at distance exactly r = 7 from x1, the corners v1 .. v5 between
    // are closer (largest |v4|^2 = 1108/25 < 49), the curve turns back into the disc at v6 along
    // the dip side 6 from (7,0) to (1,0), which carries x4, and leaves the disc on side 7.  So
    // x1 is a jump point of first exit at r = 7 touching v6, and with x4 restricted to the dip
    // side 6 the trapezoid is counted with raw sign "conv-" (index 1: convex type, clockwise).
    // The mirror image x -> -x must give "conv+" (index 0).  (With x4 also allowed on side 7 a
    // second trapezoid, of the same raw sign, is counted; it is not known by hand and is only
    // used in the mirror test.)
    {
        let tz = "1/2,-1/2;-1,1;-7/5,1;-7/5,28/5;18/5,28/5;18/5,3;7,0;1,0;1,-8;-3,-8";
        let r2 = q(49);
        let one_side = |v: &[Pt], dips: Option<usize>| -> (usize, [usize; 4], Vec<String>, String) {
            let (mut mg, mut fl) = (Margin::new(), Vec::new());
            let (js, _) = jumps(v, &r2, &mut mg, &mut fl);
            let mine: Vec<&Jump> = js.iter().filter(|j| j.k == 0 && j.j == 6).collect();
            let mut t = [0usize; 4];
            let mut tf: Vec<String> = Vec::new();
            let mut tm = Margin::new();
            let mut at = String::from("none");
            for j in &mine {
                at = format!("t = {:.12}, |p - x1|^2 < 1e-30: {}", f(&j.t), f(&n2(&j.p)) < 1e-30);
                let jj = Jump { k: j.k, t: j.t.clone(), p: j.p.clone(), j: j.j, dips: dips.unwrap_or(j.dips) };
                let c4 = trapezoids(v, &jj, &r2, &mut tm, &mut tf);
                for i in 0..4 { t[i] += c4[i] }
            }
            // "spurious root": a root of the resultant that the residual test rejects (not counted)
            tf.retain(|s| !s.starts_with("spurious root"));
            (mine.len(), t, tf, at)
        };
        match parse_poly(tz) {
            Ok(v) => {
                let vm: Vec<Pt> = v.iter().map(|p| (-p.0.clone(), p.1.clone())).collect();
                let (nj, t, fl, at) = one_side(&v, Some(1));
                c.case("bridge trapezoid of the 10-gon 1/2,-1/2;-1,1;-7/5,1;-7/5,28/5;18/5,28/5;18/5,3;7,0;1,0;1,-8;-3,-8 at r = 7: x1 = (0,0) on side 0 is a jump point touching v6 = (7,0); with x4 on the dip side 6 exactly the trapezoid (0,0), (-7/5,24/5), (18/5,24/5), (11/5,0) (a = 5, b = 11/5, e = 6: convex; det = -24: clockwise)",
                    "1 jump point, raw trapezoids [conv+, conv-, cross+, cross-] = [0, 1, 0, 0], no flag", &format!("{nj} jump point ({at}), raw trapezoids {t:?}, flags {fl:?}"), nj == 1 && t == [0, 1, 0, 0] && fl.is_empty() && at.ends_with("true"));
                let (nj, t, fl, _) = one_side(&vm, Some(1));
                c.case("the same trapezoid in the mirror image x -> -x (det = +24: counterclockwise)", "1 jump point, raw trapezoids [1, 0, 0, 0], no flag", &format!("{nj} jump point, raw trapezoids {t:?}, flags {fl:?}"), nj == 1 && t == [1, 0, 0, 0] && fl.is_empty());
                let (_, t0, f0, _) = one_side(&v, None);
                let (_, tm, fm, _) = one_side(&vm, None);
                c.case("all bridge trapezoids of this jump point (x4 on sides 6 and 7), curve and mirror image: raw + and - exchange", &format!("mirror counts {:?}, at least the one above, no flag", [t0[1], t0[0], t0[3], t0[2]]), &format!("counts {t0:?}, mirror {tm:?}, flags {f0:?} {fm:?}"), tm == [t0[1], t0[0], t0[3], t0[2]] && t0[1] >= 1 && f0.is_empty() && fm.is_empty());
            }
            Err(e) => c.case("bridge trapezoid of the 10-gon", "a polygon", &format!("parse error {e}"), false),
        }
    }
    // NEGATIVE: a convex curve has no square of type III or II; none may be reported
    // (the triangle 13-14-15: its three squares are all of type I)
    let v = doorways::selfcheck::poly(doorways::selfcheck::TRI131415);
    let sq = inscribed_squares(&v);
    let ty = tally(&v, &sq, &q(1_000_000), shoelace(&v).is_positive(), 1.0);
    c.case("NEGATIVE triangle 13-14-15 (convex: no square of type III or II may be reported)", "N_I 3 N_III 0 N_II 0", &format!("N_I {} N_III {} N_II {}", ty.n1, ty.n3, ty.n2), ty.n1 == 3 && ty.n3 == 0 && ty.n2 == 0);
    c.finish();
}

fn validate() {
    // convex curves: every inscribed square is of type I, in both directions
    for (name, poly, want) in [("acute triangle", "0,0;5,0;2,4", 3usize), ("obtuse triangle", "0,0;7,0;-2,3", 1), ("convex pentagon", "0,0;6,1;7,5;3,8;-1,4", 0)] {
        let v0 = parse_poly(poly).unwrap();
        for rev in [false, true] {
            let mut v = v0.clone();
            let n = v.len();
            let mut sq = inscribed_squares(&v0);
            if rev { v.reverse(); for s in sq.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } } }
            let ccw = shoelace(&v).is_positive();
            let big = q(1_000_000);
            let ty = tally(&v, &sq, &big, ccw, 1.0);
            let ok = ty.n3 == 0 && ty.n2 == 0 && ty.n1 % 2 == 1 && (want == 0 || ty.n1 == want) && sq.families.is_empty() && (ccw != rev);
            println!("VALIDATE\t{name}\t{}\tcurve {}\tN_I {} N_III {} N_II {}\t{}", if rev { "bwd" } else { "fwd" }, if ccw { "ccw" } else { "cw" }, ty.n1, ty.n3, ty.n2, if ok { "ok (all type I, odd)" } else { "VALIDATION FAILED" });
            if !ok { std::process::exit(1) }
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("validate") => { validation(); validate() }
        Some("census") => {
            validation();
            validate();
            let body = std::fs::read_to_string(&a[2]).expect("file");
            let only: Option<usize> = a.get(3).and_then(|s| s.parse().ok());
            for (k, line) in body.lines().filter(|l| !l.starts_with('#') && l.contains('|')).enumerate() {
                if only.is_some_and(|o| o != k) { continue }
                let (name, poly) = line.split_once('|').unwrap();
                census_one(name.trim(), poly);
            }
        }
        _ => eprintln!("usage: types validate | types census FILE [index]"),
    }
}
