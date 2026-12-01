//! oddfold: the odd class (T(rho) odd, hence an EVEN number n_L of rho-large cyclic squares) and
//! death of the last two large squares by a fold.  See drafts/odd-fold.md (notes repo).
//!
//!   oddfold census FILE [f]      EXACT table per polygon (lines name|poly) and direction:
//!        squares (exact enumerator, families), proved rho enclosure [lo, hi], radius
//!        r = hi * (1 + 1e-6) (rational; so rho < r PROVED; with f: r = f * rho_float as bridgex),
//!        B(r), N, n_L(r) exact; "no threshold in [lo, r)" checked exactly (B(lo) = B(r)), so that
//!        n_L(r) is the number of rho-large squares (three-state: otherwise UNDECIDED);
//!        T(r): machinery of bridgex.rs / lawcheck.rs copied unchanged (rational point within
//!        2^-190 of each jump point, Sturm; margins printed; flags = undecided);
//!        law T + B even and N odd verified; the large squares listed with their sides (edges).
//!   oddfold run STARTS OUTDIR secs threads modes seed cap
//!        FLOATING POINT search inside the odd class of one direction (n_L even), objective:
//!        n_L down to 2, then the separation of the two large squares (towards a fold).
//!        Exact squares at every drop and at the end; everything it prints is a PROPOSAL until
//!        `oddfold census` (and `rlarge check`) has been run on the polygon.
//!
//! The exact part (from "use doorways::exact" to "end of the copied machinery") is copied
//! unchanged from bin/bridgex.rs; the float part from bin/nsmall.rs.
use doorways::exact;
use doorways::fp;
use glam::DVec2;
use std::io::Write;
use std::sync::Mutex;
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
fn trapezoids(v: &[Pt], jp: &Jump, r2: &Q, mg: &mut Margin, flags: &mut Vec<String>) -> usize {
    let n = v.len();
    // the list of edges of the bridge arc
    let before = (jp.j + n - jp.k) % n; // edges k, ..., j-1
    let list: Vec<usize> = (0..before + jp.dips).map(|i| (jp.k + i) % n).collect();
    let jpos = before;
    let x1 = &jp.p;
    let cst = |x: &Q| -> U { utrim(vec![x.clone()]) };
    let verbose = std::env::var("VERBOSE").is_ok();
    if verbose { eprintln!("  jump: p on edge {} t={:.12} ({:.6},{:.6}), touches vertex {}, dip edges {}", jp.k, f(&jp.t), f(&jp.p.0), f(&jp.p.1), jp.j, jp.dips) }
    let mut count = 0;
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
                    if ok { count += 1 }
                }
            }
        }
    }
    count
}


// ---------------------------------------------------------------- floating-point inradius, as in bottleneck.rs
// ---------------------------------------------------------------- end of the copied machinery (bridgex.rs)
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
/// Inradius (lower estimate) and a point attaining it: grid, then pattern search.
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (lo, hi) = bbox(v);
    let g = 40;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (0.0f64, lo);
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
        if d > best.0 { best = (d, p) }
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
fn parse(s: &str) -> Vec<DVec2> {
    s.trim().split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let (x, y) = p.split_once(',').expect("x,y");
        DVec2::new(x.trim().parse().expect("x"), y.trim().parse().expect("y"))
    }).collect()
}
fn enc(v: &[DVec2]) -> String {
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element().max(1e-300);
    let dec = (7.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
    v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";")
}
fn bpos(v: &[DVec2], c: DVec2, e: usize) -> f64 {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    let t = ((c - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    if t >= 1.0 { ((e + 1) % n) as f64 } else { e as f64 + t }
}
fn fwd(a: f64, b: f64, n: usize) -> f64 { let d = b - a; if d < 0.0 { d + n as f64 } else { d } }
fn arc_vmax(v: &[DVec2], a: f64, b: f64, from: DVec2) -> f64 {
    let n = v.len();
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let mut m = 0.0f64;
    while k - a < len - 1e-12 {
        if k - a > 1e-12 { m = m.max((v[(k as usize) % n] - from).length()) }
        k += 1.0;
    }
    m
}

#[derive(Clone, Debug)]
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}

fn fq(x: &Q) -> f64 { exact::f(x) }
// ------------------------------------------------------------------ squares with all thresholds
#[derive(Clone, Debug)]
struct S { c: [DVec2; 4], e: [usize; 4], side: f64, mf: [f64; 4], mb: [f64; 4], round: bool, ctr: DVec2 }
impl S {
    fn tf(&self) -> f64 { self.mf.iter().cloned().fold(f64::INFINITY, f64::min) }
    fn tb(&self) -> f64 { self.mb.iter().cloned().fold(f64::INFINITY, f64::min) }
}
fn point_in_quad(c: &[DVec2; 4], p: DVec2) -> bool {
    let s: Vec<f64> = (0..4).map(|i| cross(c[(i + 1) % 4] - c[i], p - c[i])).collect();
    s.iter().all(|x| *x > 0.0) || s.iter().all(|x| *x < 0.0)
}
fn build(v: &[DVec2], list: &[([DVec2; 4], [usize; 4], f64)], c0: DVec2) -> Vec<S> {
    let n = v.len();
    let mut out = Vec::new();
    for (c, e, side) in list {
        let p: Vec<f64> = (0..4).map(|j| bpos(v, c[j], e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let diag = side * std::f64::consts::SQRT_2;
        let (mut mf, mut mb) = ([0.0; 4], [0.0; 4]);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            mf[i] = arc_vmax(v, p[a], p[b], c[a]).max(diag);
            mb[i] = arc_vmax(v, p[a], p[b], c[b]).max(diag);
        }
        let cc = [c[y[0]], c[y[1]], c[y[2]], c[y[3]]];
        let ee = [e[y[0]], e[y[1]], e[y[2]], e[y[3]]];
        let ctr = (c[0] + c[1] + c[2] + c[3]) * 0.25;
        out.push(S { c: cc, e: ee, side: *side, mf, mb, round: point_in_quad(c, c0), ctr });
    }
    out
}
struct Ev { rho: f64, c0: DVec2, sq: Vec<S>, nall: usize, nv: usize }
fn eval_fp(v: &[DVec2]) -> Ev {
    let (rho, c0) = inradius(v);
    let all = fp::squares(v);
    let list: Vec<([DVec2; 4], [usize; 4], f64)> = all.iter().map(|s| (s.c, s.e, s.side)).collect();
    Ev { rho, c0, sq: build(v, &list, c0), nall: all.len(), nv: v.len() }
}
/// squares from the exact enumerator on the rounded polygon; None if not simple or sliding families
fn eval_exact(v: &[DVec2]) -> Option<Ev> {
    let text = enc(v);
    let qv = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&qv) { return None }
    let res = exact::inscribed_squares(&qv);
    if !res.families.is_empty() { return None }
    let w = parse(&text);
    let (rho, c0) = inradius(&w);
    let list: Vec<([DVec2; 4], [usize; 4], f64)> = res.squares.iter().map(|s| ([0, 1, 2, 3].map(|j| DVec2::new(fq(&s.corners[j].0), fq(&s.corners[j].1))), s.edges, fq(&s.side2).sqrt())).collect();
    Some(Ev { rho, c0, sq: build(&w, &list, c0), nall: res.squares.len(), nv: w.len() })
}

// ------------------------------------------------------------------ the search (floating point; proposals only)
#[derive(Clone, Copy, PartialEq)]
enum Mode { Fwd, Bwd }
fn mname(m: Mode) -> &'static str { match m { Mode::Fwd => "fwd", Mode::Bwd => "bwd" } }
fn thr(s: &S, m: Mode) -> f64 { if m == Mode::Fwd { s.tf() } else { s.tb() } }
/// separation of two squares: number of corners on different sides (best cyclic alignment), and
/// the mean corner distance in that alignment
fn separation(a: &S, b: &S) -> (usize, f64) {
    let mut best = (5usize, f64::INFINITY);
    for sh in 0..4 {
        let mis = (0..4).filter(|&i| a.e[i] != b.e[(i + sh) % 4]).count();
        let d = (0..4).map(|i| (a.c[i] - b.c[(i + sh) % 4]).length()).sum::<f64>() / 4.0;
        if (mis, d) < best { best = (mis, d) }
    }
    best
}
/// A twin pair (Section 2 of drafts/odd-fold.md): three corners on the same three sides, the fourth corners
/// on the two sides at one vertex.  Returns the mean corner distance if the two squares are of that shape.
fn twin(a: &S, b: &S, n: usize) -> Option<f64> {
    let mut best: Option<f64> = None;
    for sh in 0..4 {
        let bad: Vec<usize> = (0..4).filter(|&i| a.e[i] != b.e[(i + sh) % 4]).collect();
        if bad.len() != 1 { continue }
        let (x, y) = (a.e[bad[0]], b.e[(bad[0] + sh) % 4]);
        if (x + 1) % n != y && (y + 1) % n != x { continue }
        let d = (0..4).map(|i| (a.c[i] - b.c[(i + sh) % 4]).length()).sum::<f64>() / 4.0;
        if best.is_none_or(|m| d < m) { best = Some(d) }
    }
    best
}
/// (level, surrogate, n_L, mismatch, separation/rho), minimised lexicographically (level, surrogate).
/// Run 2 objective.  Target state: the large squares are exactly one twin pair (level 0), then their fold.
///   n_L = 0: level -1 (the thing sought);
///   a twin pair of large squares exists: level n_L - 2; surrogate = heights of the other large squares
///     (to make them small one by one: each such crossing changes the class, so the chain passes through
///     the even class at level 1) and, at level 0, the separation of the twins;
///   no twin pair among the large squares: level n_L + 1 (n_L >= 2), 100 for n_L = 1 (never entered from
///     the odd class: a single large square is route X, not F).
/// So from two unrelated large squares (level 3) the only way down is the birth of a large twin pair
/// (n_L = 4, level 2), then two crossings, then the fold.
fn score(e: &Ev, mode: Mode) -> (i64, f64, usize, usize, f64) {
    let nv = e.nv;
    let large: Vec<&S> = e.sq.iter().filter(|s| thr(s, mode) >= e.rho).collect();
    let n = large.len();
    if n == 0 { return (-1, 0.0, 0, 9, f64::NAN) }
    let mut tw: Option<(f64, usize, usize)> = None;
    for i in 0..n { for j in i + 1..n { if let Some(d) = twin(large[i], large[j], nv) { if tw.is_none_or(|t| d < t.0) { tw = Some((d, i, j)) } } } }
    let hs = |skip: (usize, usize)| large.iter().enumerate().filter(|(i, _)| *i != skip.0 && *i != skip.1).map(|(_, s)| 0.5 * (thr(s, mode) / e.rho - 1.0).min(4.0) / 4.0 + if eject() { 0.4 * (s.side / e.rho).min(2.5) / 2.5 + if s.round { 0.3 * (depth_in_square(s, e.c0) / e.rho).min(1.0) } else { 0.0 } } else { 0.1 * (s.side / e.rho).min(2.5) / 2.5 }).sum::<f64>();
    match tw {
        Some((d, i, j)) => {
            let sep = d / e.rho;
            (n as i64 - 2, hs((i, j)) + if n == 2 { sep.min(1.0) } else { 0.02 * sep.min(1.0) }, n, 1, sep)
        }
        None => {
            let (mis, sep) = if n == 2 { let (m, d) = separation(large[0], large[1]); (m, d / e.rho) } else { (9, f64::NAN) };
            (if n == 1 { 100 } else { n as i64 + 1 }, hs((usize::MAX, usize::MAX)), n, mis, sep)
        }
    }
}
fn table(e: &Ev, mode: Mode) -> String {
    let mut s = format!("    rho_float {:.6}  squares {} cyclic {}\n", e.rho, e.nall, e.sq.len());
    for q in e.sq.iter().filter(|q| thr(q, mode) >= e.rho) {
        s += &format!("    LARGE {}  side {:.5} rho  smallest height {:.5} rho  heights [{}]  sides {:?}  corners {}\n", mname(mode), q.side / e.rho, thr(q, mode) / e.rho,
            (if mode == Mode::Fwd { q.mf } else { q.mb }).iter().map(|x| format!("{:.4}", x / e.rho)).collect::<Vec<_>>().join(" "), q.e,
            q.c.iter().map(|c| format!("({:.4},{:.4})", c.x, c.y)).collect::<Vec<_>>().join(" "));
    }
    let near: Vec<String> = e.sq.iter().filter(|q| thr(q, mode) < e.rho && thr(q, mode) > 0.9 * e.rho).map(|q| format!("{:.4}", thr(q, mode) / e.rho)).collect();
    s += &format!("    small squares with smallest height above 0.9 rho: [{}]\n", near.join(", "));
    s
}
fn mutate(v: &[DVec2], r: &mut Rng, size: f64, cap: usize, fine: bool) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let u = r.f();
    if !fine && u < 0.04 && n < cap {
        let i = r.below(n);
        let m = (t[i] + t[(i + 1) % n]) * 0.5 + DVec2::new(r.sym(), r.sym()) * size * 0.002 * (0.01f64).powf(r.f());
        t.insert(i + 1, m);
        return t;
    }
    if !fine && u < 0.06 && n > 6 { let i = r.below(n); t.remove(i); return t }
    let scale = if fine { size * 0.01 * (0.00001f64).powf(r.f()) } else { size * 0.1 * (0.0002f64).powf(r.f()) };
    let i = r.below(n);
    let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
    let d = DVec2::new(r.sym(), r.sym()) * scale;
    for j in 0..k { t[(i + j) % n] += d }
    t
}
fn chain(name: &str, start: &[DVec2], mode: Mode, secs: f64, seed: u64, cap: usize, temp: f64) -> (String, String, String) {
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let mut out = String::new();
    let mut v = parse(&enc(start));
    let Some(e0) = eval_exact(&v) else { return ("refused".into(), enc(start), format!("[{name}] start refused by the exact enumerator (not simple or sliding families)\n")) };
    let (mut lev, mut sur, mut n, mut mis, mut sep) = score(&e0, mode);
    let mut twin_logged = false;
    out += &format!("[{name}] FLOATING POINT thresholds; exact squares at drops and at the end.  mode {} START n_L {} level {} surrogate {:.5} vertices {}\n{}", mname(mode), n, lev, sur, v.len(), table(&e0, mode));
    if n % 2 == 1 && lev != n as i64 - 2 { out += &format!("[{name}] start is not in the odd class in this direction (n_L odd) and has no large twin pair: not searched\n"); return (format!("n_L {n} (even class, not searched)"), enc(&v), out) }
    let t0 = Instant::now();
    let (mut evals, mut acc, mut drops, mut rej_exact) = (0u64, 0u64, 0u64, 0u64);
    // refusals while at n_L = 2: proposals with float n_L = 0 / 1 / 3 / >= 4
    let mut refused = [0u64; 4];
    let mut zero_logged = 0;
    let mut found0 = false;
    let mut sepmin = (if n == 2 { mis } else { 9 }, if n == 2 { sep } else { f64::INFINITY });
    let mut last_log = 0.0;
    while t0.elapsed().as_secs_f64() < secs {
        let fine = lev == 0 && rng.f() < 0.7;
        let w = mutate(&v, &mut rng, size, cap, fine);
        evals += 1;
        if !well_simple(&w, 3e-4) { continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 || f.sq.is_empty() && f.nall == 0 { continue }
        let (fl, fs, fnn, fm, fsep) = score(&f, mode);
        if lev == 0 { match fnn { 0 => refused[0] += 1, 1 => refused[1] += 1, 3 => refused[2] += 1, 2 => {}, _ => refused[3] += 1 } }
        if fl > lev { continue }
        if fl == lev {
            let d = fs - sur;
            if d < 0.0 || rng.f() < (-d / temp).exp() {
                v = w; sur = fs; n = fnn; mis = fm; sep = fsep; acc += 1;
                if n == 2 && (mis, sep) < sepmin { sepmin = (mis, sep) }
                if t0.elapsed().as_secs_f64() > last_log + 60.0 { last_log = t0.elapsed().as_secs_f64(); out += &format!("[{name}] t {:.0} s  n_L {} mismatch {} separation {:.6} rho  surrogate {:.5}\n", last_log, n, mis, sep, sur); }
            }
            continue;
        }
        // the level dropped in floating point: confirm with the exact enumerator on the rounded polygon
        let Some(x) = eval_exact(&w) else { rej_exact += 1; continue };
        let (xl, xs, xn, xm, xsep) = score(&x, mode);
        if xl >= lev {
            rej_exact += 1;
            if fnn == 0 && zero_logged < 6 { zero_logged += 1; out += &format!("[{name}] float proposed n_L = 0 (from n_L {} mismatch {} separation {:.6} rho); exact squares give n_L {}:\n{}POLY {}\n", n, mis, sep, xn, table(&x, mode), enc(&w)); }
            continue;
        }
        let text = enc(&w);
        drops += 1;
        out += &format!("[{name}] DROP level {} -> {}, n_L {} -> {} after {} evaluations, {:.0} s (exact squares, floating thresholds):\n{}POLY {}\n", lev, xl, n, xn, evals, t0.elapsed().as_secs_f64(), table(&x, mode), text);
        v = parse(&text); lev = xl; sur = xs; n = xn; mis = xm; sep = xsep; acc += 1;
        if n == 2 && (mis, sep) < sepmin { sepmin = (mis, sep) }
        if xn == 0 { found0 = true; out += &format!("[{name}] *** n_L = 0 PROPOSED in direction {} (exact squares, floating thresholds): CHECK WITH oddfold census AND rlarge check ***\n", mname(mode)); break }
    }
    let text = enc(&v);
    let fin = eval_exact(&parse(&text));
    let status;
    match &fin {
        Some(x) => {
            let (_, xs, xn, xm, xsep) = score(x, mode);
            status = format!("n_L {} mismatch {} separation {:.6}{}", xn, xm, xsep, if found0 { " N_L=0 PROPOSED" } else { "" });
            out += &format!("[{name}] END n_L {} (exact squares, floating thresholds) surrogate {:.5} mismatch {} separation {:.6} rho; smallest (mismatch, separation) seen in float {:?}; vertices {} evaluations {} accepted {} drops {} refused by exact {}; float proposals met at level 0 (twins only) with n_L 0/1/3/>=4: {:?}\n{}POLY {}\n",
                xn, xs, xm, xsep, sepmin, v.len(), evals, acc, drops, rej_exact, refused, table(x, mode), text);
        }
        None => { status = "END refused by exact".to_string(); out += &format!("[{name}] END: exact enumeration refused (not simple or sliding family)\nPOLY {}\n", text); }
    }
    (status, text, out)
}
fn run(startfile: &str, outdir: &str, secs: f64, threads: usize, modes: &str, seed: u64, cap: usize) {
    std::fs::create_dir_all(outdir).ok();
    let text = std::fs::read_to_string(startfile).expect("starts");
    let mut jobs: Vec<(String, Vec<DVec2>, Mode, u64)> = Vec::new();
    for (k, line) in text.lines().filter(|l| l.contains('|') && !l.starts_with('#')).enumerate() {
        let (name, poly) = line.split_once('|').unwrap();
        for m in modes.split(',') {
            let mode = if m == "bwd" { Mode::Bwd } else { Mode::Fwd };
            jobs.push((format!("{}:{}", name.trim(), mname(mode)), parse(poly), mode, seed + 1009 * k as u64 + mode as u64));
        }
    }
    println!("FLOATING POINT search in the odd class (n_L even), exact squares at every drop and at the end.  {} chains, {} s each, {} threads", jobs.len(), secs, threads);
    let next = Mutex::new(0usize);
    let prog = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let (name, v, mode, sd) = &jobs[k];
                let (status, poly, rep) = chain(name, v, *mode, secs, *sd, cap, 0.001);
                let file = name.replace([':', ' ', '/', ',', '=', '(', ')'], "_");
                std::fs::write(format!("{outdir}/{file}.txt"), &rep).ok();
                let mut f = prog.lock().unwrap();
                writeln!(f, "{name}|{poly}").ok();
                f.flush().ok();
                println!("{name}: {status}");
            });
        }
    });
}

// ------------------------------------------------------------------ the exact census
fn census_one(name: &str, poly: &str, fr: Option<f64>) {
    let Ok(v0) = parse_poly(poly) else { println!("ROW\t{name}\tPARSE ERROR"); return };
    let n = v0.len();
    if !exact::is_simple(&v0) { println!("ROW\t{name}\t{n}\tNOT SIMPLE"); return }
    let t0 = Instant::now();
    let sq0 = inscribed_squares(&v0);
    // relative width of the rho enclosure: 1e-7, or 1/ODDFOLD_EPS_INV from the environment (polygons whose covering is slow)
    let eps_inv: u64 = std::env::var("ODDFOLD_EPS_INV").ok().and_then(|s| s.parse().ok()).unwrap_or(10_000_000);
    let eps = Q::new(BigInt::one(), BigInt::from(eps_inv));
    let lo2 = match exact::enclose_rho(&v0, &eps, 40_000_000) { Ok(x) => x, Err(e) => { println!("ROW\t{name}\t{n}\tRHO FAILED {e}"); return } };
    let one_eps = Q::one() + &eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    // r: a rational number with rho <= sqrt(hi2) < r  (or f * rho_float, for the validation against filed rows)
    let r = match fr {
        Some(x) => BigRational::from_float(x * inradius(&parse(poly)).0).unwrap(),
        None => exact::sqrt_up(&hi2) * (Q::one() + Q::new(BigInt::one(), BigInt::from(1_000_000))),
    };
    let r2 = &r * &r;
    println!("POLY\t{name}\tn {n}\tsquares {} families {}\trho in [{:.9}, {:.9}] PROVED\tr = {:.9}{}", sq0.squares.len(), sq0.families.len(), f(&lo2).sqrt(), f(&hi2).sqrt(), f(&r),
        if fr.is_some() { " (f * rho_float)" } else { " (> rho proved)" });
    for rev in [false, true] {
        let t1 = Instant::now();
        let (v, sq) = if !rev { (v0.clone(), sq0.clone()) } else {
            let mut v = v0.clone();
            v.reverse();
            let mut sq = sq0.clone();
            for s in sq.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } }
            (v, sq)
        };
        let b = count_b(&v, &sq, &r2);
        let blo = count_b(&v, &sq, &lo2);
        // three-state: n_L(r) is the number of rho-large squares iff no height lies in [rho_lo, r)
        let decided = fr.is_none() && blo.b == b.b && blo.large == b.large && b.on_threshold == 0 && blo.on_threshold == 0 && b.families == 0;
        let mut flags: Vec<String> = Vec::new();
        let mut mg = Margin::new();
        let (js, skipped) = jumps(&v, &r2, &mut mg, &mut flags);
        let mut t = 0;
        let mut tm = Margin::new();
        for j in &js { t += trapezoids(&v, j, &r2, &mut tm, &mut flags); }
        flags.sort();
        flags.dedup();
        let law = (t + b.b) % 2 == 0;
        // the large squares: sides they lie on (in the listed orientation) and their corners
        let mut larges: Vec<String> = Vec::new();
        for s in &sq.squares {
            let ps: Vec<Pos> = (0..4).map(|k| pos_of(&v, s.edges[k], &s.corners[k])).collect();
            let mut ord: Vec<usize> = (0..4).collect();
            ord.sort_by(|&a, &c| (ps[a].e, &ps[a].t).partial_cmp(&(ps[c].e, &ps[c].t)).unwrap());
            let fw = (0..4).all(|k| ord[(k + 1) % 4] == (ord[k] + 1) % 4);
            let bw = (0..4).all(|k| ord[(k + 1) % 4] == (ord[k] + 3) % 4);
            if !(fw || bw) { continue }
            let hs: Vec<Q> = (0..4).map(|i| arcmax2(&v, &ps[ord[i]], &ps[ord[(i + 3) % 4]])).collect();
            if hs.iter().all(|m| m >= &r2) {
                let mut e: Vec<usize> = s.edges.iter().map(|&x| if rev { (2 * n - 2 - x) % n } else { x }).collect();
                e.sort();
                let hmin = hs.iter().map(|m| f(m).sqrt()).fold(f64::INFINITY, f64::min);
                larges.push(format!("side {:.6} hmin/rho {:.4} on {:?} at ({:.4},{:.4})", f(&s.side2).sqrt(), hmin / f(&lo2).sqrt(), e, f(&s.corners[0].0), f(&s.corners[0].1)));
            }
        }
        println!("ROW\t{name}\t{n}\t{}\tN {}\tcrossed {}\tJ {}\tT {}\tB {}\tn_L {}\t{}\t{}\t{}\tclass {}\tmulti {}\tevent margin {:.2e}\tflags: {}\t{:.1}s",
            if rev { "bwd" } else { "fwd" }, b.uncrossed, b.crossed, js.len(), t, b.b, b.large,
            if fr.is_some() { "n_L at r (not at rho)" } else if decided { "n_L = rho-large (no height in [rho_lo, r))" } else { "UNDECIDED at rho (a height in the enclosure, on the threshold, or sliding families)" },
            if law { "law T=B holds" } else { "LAW T=B FAILS" }, if b.uncrossed % 2 == 1 { "N odd" } else { "N EVEN" },
            if t % 2 == 1 { "ODD" } else { "even" }, b.multi, tm.min, if flags.is_empty() { "none".to_string() } else { flags.join("; ") }, t0.elapsed().as_secs_f64().min(t1.elapsed().as_secs_f64() + 0.0));
        for l in &larges { println!("LARGE\t{name}\t{}\t{l}", if rev { "bwd" } else { "fwd" }); }
        std::io::stdout().flush().ok();
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("census") => {
            let body = std::fs::read_to_string(&a[2]).expect("file");
            let fr: Option<f64> = a.get(3).and_then(|s| s.parse().ok());
            let only: Option<usize> = a.get(4).and_then(|s| s.parse().ok());
            for (k, line) in body.lines().filter(|l| !l.starts_with('#') && l.contains('|')).enumerate() {
                if only.is_some_and(|o| o != k) { continue }
                let (name, poly) = line.split_once('|').unwrap();
                census_one(name.trim(), poly, fr);
            }
        }
        Some("run") => run(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a.get(6).map(|s| s.as_str()).unwrap_or("fwd,bwd"), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(1), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(80)),
        _ => eprintln!("usage: oddfold census FILE [f|- [index]] | oddfold run STARTS OUTDIR secs threads [modes fwd,bwd] [seed] [vertex cap]"),
    }
}
/// depth of the incentre inside a square (as in nsmall.rs): the ejection term of run 4
fn depth_in_square(s: &S, c0: DVec2) -> f64 {
    (0..4).map(|i| seg_dist(c0, s.c[i], s.c[(i + 1) % 4])).fold(f64::INFINITY, f64::min)
}
/// run 4 (environment ODDFOLD_EJECT=1): the surrogate of a large square outside the twin pair gets the
/// terms of nsmall variant 2: 0.3 * depth of the incentre inside it, 0.4 * side (instead of 0.1 * side).
fn eject() -> bool { std::env::var("ODDFOLD_EJECT").is_ok_and(|v| v == "1") }
