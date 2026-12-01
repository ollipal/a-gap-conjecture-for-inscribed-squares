//! Exact test of the four parity laws of drafts/four-laws.md (Theorem 4.1):
//!     T^(k)(r) = B(r) + E_k(r)   (mod 2),   k = 1, 2, 3, 4,
//! for a polygon, a direction and the radius r = f * rho_float (as bridgex.rs; r <= rho certified).
//!
//!   laws4 FILE INDEX [f]      FILE: lines name|x,y;x,y;...
//!
//! T^(k)  events of kind k: special trapezoids (x1,x2,x3,x4) (|x1x2| = |x2x3| = |x3x4| = a,
//!        equal diagonals, b = |x4x1| < a, corners in cyclic order) such that x_k is a jump
//!        point p of first exit at radius r and x_{k-1} lies in the dip of p, strictly inside the
//!        disc; the other two corners lie on the arc between.  Counted with the machinery of
//!        lawcheck.rs / bridgex.rs (p replaced by a rational point within 2^-190; elimination to
//!        one polynomial; Sturm), for the two algebraic shapes
//!          kinds 1, 4: fixed F, A next to it (|FA| = a), B with |AB| = a, M = mirror of F in the
//!                      bisector of AB (k = 1: (F,A,B,M) = (x1,x2,x3,x4); k = 4: (x4,x3,x2,x1));
//!          kinds 2, 3: fixed F, A next to it (|FA| = a), B with |FB| = a, M = mirror of B in the
//!                      bisector of FA (k = 2: (B,F,A,M) = (x1,x2,x3,x4); k = 3: (M,A,F,B)).
//!        Each is classified as of CONVEX type ((x4-x1).(x3-x2) > 0) or CROSSED type (< 0).
//!        Kind 1, both types together, is bridgex's T.
//! B      r-small labellings of cyclic squares (exact, as bridgex).
//! E_k    top ends in state k: (i) inscribed equilateral triangles (p, x2, x3), met in this order
//!        along the direction, whose base x2x3 is parallel to the side of P through the apex p
//!        (the limits x4 -> x1 = p of special trapezoids); convex type iff x3 - x2 is antiparallel
//!        to the direction of the curve at p.  State 2 / 3 / 4 iff the arc x2->x3->p lies in
//!        B(x2,r) / x3->p->x2 in B(x3,r) / p->x2->x3 in B(p,r).  Roots of a quadratic, isolated
//!        to 2^-140, strict conditions with margins.  (ii) vertices where the two sides make an
//!        angle below 60 degrees (exact): one convex-type end each.  The note puts these in
//!        state 2; the wedge family (x1,x2 on the outgoing side, x3,x4 on the incoming side, big
//!        gap G_2) puts them in state 3.  Both variants are printed.
#![allow(clippy::all)]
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

// ---------------------------------------------------------------- floating-point inradius, as in bottleneck.rs
use glam::DVec2;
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
/// Inradius, a lower estimate: grid, then pattern search from the best few points.
fn inradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 44;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(5) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-7 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        best = best.max(d);
    }
    best
}


// ---------------------------------------------------------------- events of kind k

type P2 = [W; 2];
fn p2sub(a: &P2, b: &P2) -> P2 { [wsub(&a[0], &b[0]), wsub(&a[1], &b[1])] }
fn p2dot(a: &P2, b: &P2) -> W { wadd(&wmul(&a[0], &b[0]), &wmul(&a[1], &b[1])) }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }

/// events of kind `kind` (1..4) at the jump point jp: (convex, crossed)
fn events(v: &[Pt], jp: &Jump, r2: &Q, kind: usize, mg: &mut Margin, flags: &mut Vec<String>) -> (usize, usize) {
    let n = v.len();
    let before = (jp.j + n - jp.k) % n; // edges k, ..., j-1
    let list: Vec<usize> = (0..before + jp.dips).map(|i| (jp.k + i) % n).collect();
    let jpos = before;
    let fp = &jp.p;
    let type1 = kind == 1 || kind == 4;
    // slots of A, B, M among (c1, c2, c3) = the three other corners in the order of the arc
    let (sa, sb, sm) = match kind { 1 => (0, 1, 2), 4 => (2, 1, 0), 2 => (0, 2, 1), 3 => (2, 0, 1), _ => unreachable!() };
    let cst = |x: &Q| -> U { utrim(vec![x.clone()]) };
    let verbose = std::env::var("VERBOSE").is_ok();
    let half = Q::new(BigInt::one(), BigInt::from(2));
    let fw: P2 = [vec![cst(&fp.0)], vec![cst(&fp.1)]];
    let (mut conv, mut crossed) = (0, 0);
    let l = list.len();
    for i1 in 0..l { for i2 in i1..l { for i3 in i2.max(jpos)..l {
        let idx = [i1, i2, i3];
        let (ia, ib, im) = (idx[sa], idx[sb], idx[sm]);
        let (aa, ba) = (&v[list[ia]], &v[(list[ia] + 1) % n]);
        let (ab, bb) = (&v[list[ib]], &v[(list[ib] + 1) % n]);
        let (am, bm) = (&v[list[im]], &v[(list[im] + 1) % n]);
        let (da, db, dm) = (sub(ba, aa), sub(bb, ab), sub(bm, am));
        let nn: Pt = (-dm.1.clone(), dm.0.clone());
        let pa: P2 = [vec![utrim(vec![aa.0.clone(), da.0.clone()])], vec![utrim(vec![aa.1.clone(), da.1.clone()])]];
        let pb: P2 = [vec![cst(&ab.0), cst(&db.0)], vec![cst(&ab.1), cst(&db.1)]];
        let (e1, e2): (W, W) = if type1 {
            let dv = p2sub(&pb, &pa);
            let dsq = p2dot(&dv, &dv);
            let fa = p2sub(&pa, &fw);
            let e1 = wsub(&dsq, &p2dot(&fa, &fa));
            let mx: P2 = [wsub(&wscale(&wadd(&pa[0], &pb[0]), &half), &fw[0]), wsub(&wscale(&wadd(&pa[1], &pb[1]), &half), &fw[1])];
            let md = p2dot(&mx, &dv);
            let c = dot(&nn, &sub(fp, am));
            let nd = wadd(&wscale(&dv[0], &nn.0), &wscale(&dv[1], &nn.1));
            (e1, wadd(&wscale(&dsq, &c), &wscale(&wmul(&md, &nd), &q(2))))
        } else {
            let d = p2sub(&pa, &fw);
            let dsq = p2dot(&d, &d);
            let fb = p2sub(&pb, &fw);
            let e1 = wsub(&p2dot(&fb, &fb), &dsq);
            let mid: P2 = [wscale(&wadd(&pa[0], &fw[0]), &half), wscale(&wadd(&pa[1], &fw[1]), &half)];
            let bmid = p2sub(&pb, &mid);
            let amw: P2 = [vec![cst(&am.0)], vec![cst(&am.1)]];
            let bam = p2sub(&pb, &amw);
            let nb = wadd(&wscale(&bam[0], &nn.0), &wscale(&bam[1], &nn.1));
            let nd = wadd(&wscale(&d[0], &nn.0), &wscale(&d[1], &nn.1));
            (e1, wsub(&wmul(&nb, &dsq), &wscale(&wmul(&p2dot(&bmid, &d), &nd), &q(2))))
        };
        let c2 = wget(&e1, 2);
        if c2.len() != 1 { flags.push("E1 not quadratic in w".into()); continue }
        let c2 = c2[0].clone();
        let (f1, f0) = (wget(&e1, 1), wget(&e1, 0));
        let (g3, g2, g1, g0) = (wget(&e2, 3), wget(&e2, 2), wget(&e2, 1), wget(&e2, 0));
        let inv = Q::one() / &c2;
        let q1 = uscale(&g3, &inv);
        let g2p = usub(&g2, &umul(&q1, &f1));
        let g1p = usub(&g1, &umul(&q1, &f0));
        let q0 = uscale(&g2p, &inv);
        let r1 = usub(&g1p, &umul(&q0, &f1));
        let r0 = usub(&g0, &umul(&q0, &f0));
        let res = uadd(&usub(&uscale(&umul(&r0, &r0), &c2), &umul(&f1, &umul(&r0, &r1))), &umul(&f0, &umul(&r1, &r1)));
        let lbl = format!("kind {kind} edges ({},{},{})", list[i1], list[i2], list[i3]);
        if res.is_empty() { flags.push(format!("R identically zero, {lbl}")); continue }
        let ulo = if ia == 0 { jp.t.clone() } else { Q::zero() };
        let hi = Q::one();
        if ulo >= hi { continue }
        let res: U = to_zp(&res).into_iter().map(Q::from_integer).collect();
        let (cl, at_lo, at_hi) = clean(&res, &ulo, &hi);
        // evaluation of a candidate at the parameter um of A; returns (admissible, convex?, margin)
        let judge = |um: &Q, w: &Q, strict_a: bool| -> Option<(bool, bool, Margin, String)> {
            let w = w.clone();
            let pta = lerp(aa, ba, um);
            let ptb = lerp(ab, bb, &w);
            let (ptm, asq, resid, bsq, dotp) = if type1 {
                let dvv = sub(&ptb, &pta);
                if n2(&dvv).is_zero() { return None }
                let mm: Pt = ((&pta.0 + &ptb.0) / q(2), (&pta.1 + &ptb.1) / q(2));
                let coef = q(2) * dot(&sub(&mm, fp), &dvv) / n2(&dvv);
                let ptm: Pt = (&fp.0 + &coef * &dvv.0, &fp.1 + &coef * &dvv.1);
                let asq = d2(&pta, fp);
                let resid = (d2(&ptb, &pta) - &asq) / r2;
                let bsq = d2(&ptm, fp);
                let dotp = dot(&sub(&ptm, fp), &dvv);
                (ptm, asq, resid, bsq, dotp)
            } else {
                let d = sub(&pta, fp);
                if n2(&d).is_zero() { return None }
                let mm: Pt = ((&pta.0 + &fp.0) / q(2), (&pta.1 + &fp.1) / q(2));
                let coef = q(2) * dot(&sub(&ptb, &mm), &d) / n2(&d);
                let ptm: Pt = (&ptb.0 - &coef * &d.0, &ptb.1 - &coef * &d.1);
                let asq = n2(&d);
                let resid = (d2(&ptb, fp) - &asq) / r2;
                let bsq = d2(&ptm, &ptb);
                let dotp = dot(&sub(&ptm, &ptb), &d);
                (ptm, asq, resid, bsq, dotp)
            };
            if f(&resid).abs() > 1e-25 { return Some((false, false, Margin::new(), format!("spurious root (residual {:.1e})", f(&resid)))) }
            if !asq.is_positive() { return None }
            if f(&(&bsq / &asq)) < 1e-60 { return None } // b = 0: the structural solution M = its partner, not a trapezoid
            let sm_ = dot(&sub(&ptm, am), &dm) / n2(&dm);
            let mut par = [Q::zero(), Q::zero(), Q::zero()];
            par[sa] = um.clone(); par[sb] = w.clone(); par[sm] = sm_.clone();
            let mut pts = [pta.clone(), pta.clone(), pta.clone()];
            pts[sa] = pta.clone(); pts[sb] = ptb.clone(); pts[sm] = ptm.clone();
            let mut m = Margin::new();
            let mut ok = true;
            for s in 0..3 {
                if s == sa && !strict_a { continue }
                ok &= m.pos(&par[s], "corner after the start of its side");
                ok &= m.pos(&(Q::one() - &par[s]), "corner before the end of its side");
                if idx[s] == 0 { ok &= m.pos(&(&par[s] - &jp.t), "corner after the jump point") }
            }
            if i1 == i2 { ok &= m.pos(&(&par[1] - &par[0]), "second corner after first") }
            if i2 == i3 { ok &= m.pos(&(&par[2] - &par[1]), "third corner after second") }
            ok &= m.pos(&((r2 - d2(&pts[2], fp)) / r2), "last corner inside the disc (in the dip)");
            ok &= m.pos(&((&asq - &bsq) / &asq), "a > b (relative to a^2)");
            let convex = dotp.is_positive();
            ok &= m.pos(&(dotp.abs() / &asq), "type decided");
            if !ok { m.min = m.worst; m.what = format!("rejected by: {}", m.worst_what) }
            let desc = format!("u={:.9} w={:.9} s={:.9} a/r={:.9} b/r={:.9} {}", f(um), f(&w), f(&sm_), (f(&asq) / f(r2)).sqrt(), (f(&bsq) / f(r2)).sqrt(), if convex { "convex" } else { "crossed" });
            Some((ok, convex, m, desc))
        };
        let eval = |um: &Q, strict_a: bool| -> Option<(bool, bool, Margin, String)> {
            let (r1v, r0v) = (ueval(&r1, um), ueval(&r0, um));
            if r1v.is_zero() { return None }
            judge(um, &(-&r0v / &r1v), strict_a)
        };
        if !type1 && ib == 0 && im == ia {
            // B on the side of F and M on the side of A (the wedge configuration: two corners on
            // each of two sides).  B = F solves E2 for every u (then M = A), so E2 = (w - t_F) r1(u)
            // up to a constant and the genuine solutions are: r1(u*) = 0, then w from E1.
            let rr: U = to_zp(&g1).into_iter().map(Q::from_integer).collect();
            if rr.is_empty() { flags.push(format!("wedge case: r1 identically zero, {lbl}")); continue }
            let (cr, alo, ahi) = clean(&rr, &ulo, &hi);
            if alo || ahi { flags.push(format!("VERTEX CONFIGURATION (wedge case), {lbl}")) }
            if cr.len() > 1 {
                for us in roots(&to_zp(&cr), &ulo, &hi, 160, flags) {
                    let quad: U = utrim(vec![ueval(&f0, &us), ueval(&f1, &us), c2.clone()]);
                    let quad: U = to_zp(&quad).into_iter().map(Q::from_integer).collect();
                    let (lo0, hi0) = (Q::zero(), Q::one());
                    let (cq, blo, bhi) = clean(&quad, &lo0, &hi0);
                    if blo || bhi { flags.push(format!("VERTEX CONFIGURATION (wedge case, B at a vertex), {lbl}")) }
                    if cq.len() <= 1 { continue }
                    for wv in roots(&to_zp(&cq), &lo0, &hi0, 140, flags) {
                        if let Some((ok, convex, m, d)) = judge(&us, &wv, true) {
                            if d.starts_with("spurious") { flags.push(format!("{d}, wedge case, {lbl}")); continue }
                            if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [{lbl}, wedge case]", m.what) }
                            if verbose && (ok || m.min < 1e-3) { eprintln!("    {lbl} (wedge case) jump edge {} t={:.9}: {d} | {} | margin {:.2e} ({})", jp.k, f(&jp.t), if ok { "COUNTED" } else { "rejected" }, m.min, m.what) }
                            if ok { if convex { conv += 1 } else { crossed += 1 } }
                        }
                    }
                }
            }
            continue;
        }
        if !type1 && ib == im {
            // B and M on the same side: then FA is parallel to that side (x1x4 parallel to x2x3) and
            // E2 vanishes identically in w at that u; solve directly: u* from n.(A - F) = 0, then
            // |B - F| = |A - F| is a quadratic in w.
            let nda = dot(&nn, &da);
            if nda.is_zero() { if dot(&nn, &sub(aa, fp)).is_zero() { flags.push(format!("A, B, M sides parallel through F, {lbl}")) } continue }
            let us = -dot(&nn, &sub(aa, fp)) / &nda;
            // B, M on the side of F: then "FA parallel to that side" puts A on its line: collinear, not a trapezoid
            if ib == 0 { continue }
            if us == ulo || us == hi { if !(ia == 0 && us == ulo) { flags.push(format!("VERTEX CONFIGURATION (parallel case), {lbl}")) } continue }
            if us < ulo || us > hi { continue }
            let pta = lerp(aa, ba, &us);
            let asq = d2(&pta, fp);
            let quad: U = utrim(vec![n2(&sub(ab, fp)) - &asq, q(2) * dot(&db, &sub(ab, fp)), n2(&db)]);
            let quad: U = to_zp(&quad).into_iter().map(Q::from_integer).collect();
            let (lo0, hi0) = (Q::zero(), Q::one());
            let (cq, alo, ahi) = clean(&quad, &lo0, &hi0);
            if alo || ahi { flags.push(format!("VERTEX CONFIGURATION (parallel case, B at a vertex), {lbl}")) }
            if cq.len() != quad.len() - (alo as usize) - (ahi as usize) { flags.push(format!("DOUBLE ROOT (parallel case), {lbl}")) }
            if cq.len() > 1 {
                for wv in roots(&to_zp(&cq), &lo0, &hi0, 140, flags) {
                    if let Some((ok, convex, m, d)) = judge(&us, &wv, true) {
                        if d.starts_with("spurious") { flags.push(format!("{d}, parallel case, {lbl}")); continue }
                        if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [{lbl}, parallel case]", m.what) }
                        if verbose && (ok || m.min < 1e-3) { eprintln!("    {lbl} (parallel case) jump edge {} t={:.9}: {d} | {} | margin {:.2e} ({})", jp.k, f(&jp.t), if ok { "COUNTED" } else { "rejected" }, m.min, m.what) }
                        if ok { if convex { conv += 1 } else { crossed += 1 } }
                    }
                }
            }
            continue;
        }
        for (at, u0, is_lo) in [(at_lo, &ulo, true), (at_hi, &hi, false)] {
            if !at { continue }
            if is_lo && ia == 0 { continue } // A = F, a = 0
            match eval(u0, false) {
                Some((true, _, _, d)) => flags.push(format!("VERTEX CONFIGURATION (admissible otherwise), {lbl}, {d}")),
                Some(_) => {}
                None => {
                    let (f1v, f0v) = (ueval(&f1, u0), ueval(&f0, u0));
                    // type 1 with B, M on the side of F: E2 = 2 (n.(B-A)) md and n.(B-A) = 0 means A on that line: collinear
                    let collinear = type1 && ib == 0 && im == 0;
                    if !collinear && ueval(&r1, u0).is_zero() && ueval(&r0, u0).is_zero() && !(&f1v * &f1v - q(4) * &c2 * &f0v).is_negative() { flags.push(format!("VERTEX CONFIGURATION (both roots, unexamined), {lbl}")) }
                }
            }
        }
        let g = ugcd(&res, &uderiv(&res));
        let mult: Vec<Q> = if g.len() > 1 { let (gc, _, _) = clean(&g, &ulo, &hi); roots(&to_zp(&gc), &ulo, &hi, 140, flags) } else { vec![] };
        for um in roots(&to_zp(&cl), &ulo, &hi, 140, flags) {
            let is_mult = mult.iter().any(|m| f(&((m - &um).abs() * q(1 << 30) * q(1 << 30) * q(1 << 30))) < 1.0);
            match eval(&um, true) {
                None => {}
                Some((ok, convex, m, d)) => {
                    if d.starts_with("spurious") { if !(type1 && ib == 0 && im == 0) { flags.push(format!("{d}, {lbl}")) } continue }
                    if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [{lbl}]", m.what) }
                    if ok && is_mult { flags.push(format!("ADMISSIBLE MULTIPLE ROOT, {lbl}")) }
                    if verbose && (ok || m.min < 1e-3) { eprintln!("    {lbl} jump edge {} t={:.9}: {d} | {} | margin {:.2e} ({})", jp.k, f(&jp.t), if ok { "COUNTED" } else { "rejected" }, m.min, m.what) }
                    if ok { if convex { conv += 1 } else { crossed += 1 } }
                }
            }
        }
    }}}
    (conv, crossed)
}

// ---------------------------------------------------------------- top ends

/// inscribed equilateral triangles (p, x2, x3), in this order along the direction, with x2x3
/// parallel to the side through p: (convex type?, state 0|2|3|4)
fn triangle_ends(v: &[Pt], r2: &Q, mg: &mut Margin, flags: &mut Vec<String>) -> Vec<(bool, usize)> {
    let n = v.len();
    let mut out = Vec::new();
    let verbose = std::env::var("VERBOSE").is_ok();
    for ep in 0..n {
        let (ap, bp) = (&v[ep], &v[(ep + 1) % n]);
        let dp = sub(bp, ap);
        for e2 in 0..n { for e3 in 0..n {
            let (a2, b2) = (&v[e2], &v[(e2 + 1) % n]);
            let (a3, b3) = (&v[e3], &v[(e3 + 1) % n]);
            let (dd2, dd3) = (sub(b2, a2), sub(b3, a3));
            let (c2, c3) = (cross(&dd2, &dp), cross(&dd3, &dp));
            if c2.is_zero() || c3.is_zero() {
                if (c2.is_zero() && e2 != ep) || (c3.is_zero() && e3 != ep) { flags.push("parallel sides (triangle ends on them not examined)".into()) }
                continue;
            }
            // (x3 - x2) x dp = 0:  w = alpha + beta u
            let alpha = -cross(&sub(a3, a2), &dp) / &c3;
            let beta = &c2 / &c3;
            let x2: [U; 2] = [utrim(vec![a2.0.clone(), dd2.0.clone()]), utrim(vec![a2.1.clone(), dd2.1.clone()])];
            let x3: [U; 2] = [utrim(vec![&a3.0 + &alpha * &dd3.0, &beta * &dd3.0]), utrim(vec![&a3.1 + &alpha * &dd3.1, &beta * &dd3.1])];
            let hq = Q::new(BigInt::one(), BigInt::from(2));
            let mid: [U; 2] = [uscale(&uadd(&x2[0], &x3[0]), &hq), uscale(&uadd(&x2[1], &x3[1]), &hq)];
            // s(u) = (mid - ap).dp / |dp|^2
            let s: U = uscale(&uadd(&uscale(&usub(&mid[0], &vec![ap.0.clone()]), &dp.0), &uscale(&usub(&mid[1], &vec![ap.1.clone()]), &dp.1)), &(Q::one() / n2(&dp)));
            let p: [U; 2] = [uadd(&vec![ap.0.clone()], &uscale(&s, &dp.0)), uadd(&vec![ap.1.clone()], &uscale(&s, &dp.1))];
            let (px, py) = (usub(&p[0], &x2[0]), usub(&p[1], &x2[1]));
            let (bx, by) = (usub(&x3[0], &x2[0]), usub(&x3[1], &x2[1]));
            let poly = usub(&uadd(&umul(&px, &px), &umul(&py, &py)), &uadd(&umul(&bx, &bx), &umul(&by, &by)));
            if poly.is_empty() { flags.push(format!("triangle polynomial identically zero, edges ({ep},{e2},{e3})")); continue }
            let (lo, hi) = (Q::zero(), Q::one());
            let poly: U = to_zp(&poly).into_iter().map(Q::from_integer).collect();
            let (cl, at_lo, at_hi) = clean(&poly, &lo, &hi);
            for (at, u0) in [(at_lo, &lo), (at_hi, &hi)] {
                if !at { continue }
                let w0 = &alpha + &beta * u0;
                let s0 = ueval(&s, u0);
                let (t2, t3, tp) = (lerp(a2, b2, u0), lerp(a3, b3, &w0), lerp(ap, bp, &s0));
                if t2 == t3 || t2 == tp || t3 == tp { continue }
                if w0 >= Q::zero() && w0 <= Q::one() && s0 >= Q::zero() && s0 <= Q::one() { flags.push(format!("triangle end with x2 at a vertex (unexamined), edges ({ep},{e2},{e3})")) }
            }
            if cl.len() <= 1 { continue }
            for um in roots(&to_zp(&cl), &lo, &hi, 140, flags) {
                let w = &alpha + &beta * &um;
                let sv = ueval(&s, &um);
                let mut m = Margin::new();
                let mut ok = true;
                ok &= m.pos(&w, "x3 on its side"); ok &= m.pos(&(Q::one() - &w), "x3 on its side");
                ok &= m.pos(&sv, "apex on its side"); ok &= m.pos(&(Q::one() - &sv), "apex on its side");
                let (pp, q2, q3) = (Pos { e: ep, t: sv.clone() }, Pos { e: e2, t: um.clone() }, Pos { e: e3, t: w.clone() });
                let (ptp, pt2, pt3) = (lerp(ap, bp, &sv), lerp(a2, b2, &um), lerp(a3, b3, &w));
                let base2 = d2(&pt3, &pt2);
                ok &= m.pos(&(&base2 / r2), "non-degenerate");
                // order p -> x2 -> x3 going forward
                let key = |x: &Pos| -> (usize, Q) { let off = (x.e + n - pp.e) % n; if off == 0 && x.t < pp.t { (n, x.t.clone()) } else { (off, x.t.clone()) } };
                let (k2, k3) = (key(&q2), key(&q3));
                if e2 == ep { ok &= m.pos(&(&um - &sv).abs(), "x2 distinct from apex") }
                if e3 == ep { ok &= m.pos(&(&w - &sv).abs(), "x3 distinct from apex") }
                if e2 == e3 { ok &= m.pos(&(&w - &um).abs(), "x2, x3 distinct") }
                let ordered = k2 < k3;
                if !ok || !ordered { continue }
                let dotp = dot(&sub(&pt3, &pt2), &dp);
                let convex = dotp.is_negative();
                // states
                let mut st = 0;
                let mut cnt = 0;
                for (k, a, b, c) in [(2usize, &q2, &pp, &pt2), (3, &q3, &q2, &pt3), (4, &pp, &q3, &ptp)] {
                    let _ = c;
                    let mm = arcmax2(v, a, b);
                    let x = (r2 - &mm) / r2;
                    let ax = f(&x).abs();
                    if ax < m.min { m.min = ax; m.what = format!("state {k} decided") }
                    if x.is_positive() { st = k; cnt += 1 }
                }
                if cnt > 1 { flags.push("triangle end small at two corners".into()) }
                if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [triangle edges {ep},{e2},{e3}]", m.what) }
                if verbose { eprintln!("  triangle end: apex edge {ep} s={:.6}, x2 edge {e2} u={:.6}, x3 edge {e3} w={:.6}, side/r={:.6}, {} type, state {st}, margin {:.2e}", f(&sv), f(&um), f(&w), (f(&base2) / f(r2)).sqrt(), if convex { "convex" } else { "crossed" }, m.min) }
                out.push((convex, st));
            }
        }}
    }
    out
}

/// inscribed equilateral triangles (v_i, x2, x3) with apex at a vertex, in this order along the
/// direction, such that x3 - x2 lies in the open cone -(s d_out + t d_in) (convex type) or
/// +(s d_out + t d_in) (crossed type), s, t > 0: the limits x1 -> v_i from the outgoing side,
/// x4 -> v_i from the incoming side.  Returns (convex?, state).
fn vertex_triangle_ends(v: &[Pt], r2: &Q, mg: &mut Margin, flags: &mut Vec<String>) -> Vec<(bool, usize)> {
    let n = v.len();
    let mut out = Vec::new();
    let verbose = std::env::var("VERBOSE").is_ok();
    for i in 0..n {
        let vp = &v[i];
        let dout = sub(&v[(i + 1) % n], vp);
        let din = sub(vp, &v[(i + n - 1) % n]);
        let cone = cross(&dout, &din);
        for e2 in 0..n { for e3 in 0..n {
            let (a2, b2) = (&v[e2], &v[(e2 + 1) % n]);
            let (a3, b3) = (&v[e3], &v[(e3 + 1) % n]);
            let (dd2, dd3) = (sub(b2, a2), sub(b3, a3));
            // x2 - v = g + u dd2
            let g = sub(a2, vp);
            let h = sub(a3, vp);
            let x2v: [U; 2] = [utrim(vec![g.0.clone(), dd2.0.clone()]), utrim(vec![g.1.clone(), dd2.1.clone()])];
            let n2x2 = uadd(&umul(&x2v[0], &x2v[0]), &umul(&x2v[1], &x2v[1]));
            // E1: c2 w^2 + f1 w + f0 = |x3 - v|^2 - |x2 - v|^2
            let c2 = n2(&dd3);
            let f1: U = utrim(vec![q(2) * dot(&h, &dd3)]);
            let f0 = usub(&utrim(vec![n2(&h)]), &n2x2);
            // linear: 2 (x2 - v).(x3 - v) = |x2 - v|^2 :  r1 w + r0 = 0
            let r1 = uscale(&uadd(&uscale(&x2v[0], &dd3.0), &uscale(&x2v[1], &dd3.1)), &q(2));
            let r0 = usub(&uscale(&uadd(&uscale(&x2v[0], &h.0), &uscale(&x2v[1], &h.1)), &q(2)), &n2x2);
            let res = uadd(&usub(&uscale(&umul(&r0, &r0), &c2), &umul(&f1, &umul(&r0, &r1))), &umul(&f0, &umul(&r1, &r1)));
            if res.is_empty() { flags.push(format!("vertex-triangle polynomial identically zero, vertex {i} edges ({e2},{e3})")); continue }
            let (lo, hi) = (Q::zero(), Q::one());
            let res: U = to_zp(&res).into_iter().map(Q::from_integer).collect();
            let (cl, _, _) = clean(&res, &lo, &hi);
            if cl.len() <= 1 { continue }
            for um in roots(&to_zp(&cl), &lo, &hi, 140, flags) {
                let (r1v, r0v) = (ueval(&r1, &um), ueval(&r0, &um));
                if r1v.is_zero() { continue }
                let w = -&r0v / &r1v;
                let (pt2, pt3) = (lerp(a2, b2, &um), lerp(a3, b3, &w));
                let side2 = d2(&pt2, vp);
                if f(&(&side2 / r2)) < 1e-40 { continue }
                let resid = (d2(&pt3, vp) - &side2) / &side2;
                if f(&resid).abs() > 1e-25 { continue }
                let mut m = Margin::new();
                let mut ok = true;
                ok &= m.pos(&w, "x3 on its side"); ok &= m.pos(&(Q::one() - &w), "x3 on its side");
                let (pp, q2, q3) = (Pos { e: i, t: Q::zero() }, Pos { e: e2, t: um.clone() }, Pos { e: e3, t: w.clone() });
                let key = |x: &Pos| -> (usize, Q) { ((x.e + n - i) % n, x.t.clone()) };
                if e2 == e3 { ok &= m.pos(&(&w - &um).abs(), "x2, x3 distinct") }
                if !ok || !(key(&q2) < key(&q3)) { continue }
                // x3 - x2 = -(s dout + t din) or +(s dout + t din), s, t > 0
                let bvec = sub(&pt3, &pt2);
                if cone.is_zero() { flags.push("straight vertex".into()); continue }
                let sc = cross(&bvec, &din) / &cone;   // coefficient of dout
                let tc = -cross(&bvec, &dout) / &cone; // coefficient of din
                let nrm = n2(&bvec).to_f64().unwrap_or(1.0).sqrt() / n2(&dout).to_f64().unwrap_or(1.0).sqrt();
                let mcone = (f(&sc).abs()).min(f(&tc).abs()) / nrm.max(1e-300);
                if mcone < m.min { m.min = mcone; m.what = "cone condition decided".into() }
                let convex = sc.is_negative() && tc.is_negative();
                let crossed = sc.is_positive() && tc.is_positive();
                if !(convex || crossed) { continue }
                let mut st = 0;
                let mut cnt = 0;
                for (k, a, b) in [(2usize, &q2, &pp), (3, &q3, &q2), (4, &pp, &q3)] {
                    let mm = arcmax2(v, a, b);
                    let x = (r2 - &mm) / r2;
                    let ax = f(&x).abs();
                    if ax < m.min { m.min = ax; m.what = format!("state {k} decided") }
                    if x.is_positive() { st = k; cnt += 1 }
                }
                if cnt > 1 { flags.push("triangle end small at two corners".into()) }
                if m.min < mg.min { mg.min = m.min; mg.what = format!("{} [vertex {i}, edges {e2},{e3}]", m.what) }
                if verbose { eprintln!("  vertex-triangle end: apex vertex {i}, x2 edge {e2} u={:.6}, x3 edge {e3} w={:.6}, side/r={:.6}, {} type, state {st}, margin {:.2e}", f(&um), f(&w), (f(&side2) / f(r2)).sqrt(), if convex { "convex" } else { "crossed" }, m.min) }
                out.push((convex, st));
            }
        }}
    }
    out
}

/// vertices at which the two sides make an angle below 60 degrees (exact)
fn sharp_vertices(v: &[Pt], flags: &mut Vec<String>) -> usize {
    let n = v.len();
    let mut c = 0;
    for i in 0..n {
        let a = sub(&v[(i + n - 1) % n], &v[i]);
        let b = sub(&v[(i + 1) % n], &v[i]);
        let d = dot(&a, &b);
        let lhs = q(4) * &d * &d;
        let rhs = n2(&a) * n2(&b);
        if d.is_positive() && lhs == rhs { flags.push("vertex of exactly 60 degrees".into()) }
        if d.is_positive() && lhs > rhs { c += 1 }
    }
    c
}

/// Validation, printed before the rows.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("laws4");
    c.library();
    doorways::validate_law!(c, roots, jumps, count_b, Margin);
    c.finish();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 { eprintln!("usage: see the header of laws4.rs"); std::process::exit(2) }
    validation();
    let body = std::fs::read_to_string(&args[1]).expect("file");
    let idx: usize = args[2].parse().expect("index");
    let fr: f64 = args.get(3).map_or(0.999, |s| s.parse().unwrap());
    let line = body.lines().filter(|l| !l.starts_with('#') && l.contains('|')).nth(idx).expect("no such line");
    let (name, poly) = line.split_once('|').unwrap();
    let v0 = parse_poly(poly).expect("polygon");
    let n = v0.len();
    let vf: Vec<DVec2> = poly.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect();
    let rho_f = inradius(&vf);
    let rf = fr * rho_f;
    let r = BigRational::from_float(rf).unwrap();
    let r2 = &r * &r;
    let eps = Q::new(BigInt::one(), BigInt::from(1000));
    let cert = match doorways::exact::enclose_rho(&v0, &eps, 4_000_000) {
        Ok(lo2) => if r2 <= lo2 { "r<=rho PROVED" } else { "r<=rho NOT PROVED" },
        Err(_) => "r<=rho NOT PROVED (enclosure failed)",
    };
    let sq0 = inscribed_squares(&v0);
    for rev in [false, true] {
        let t1 = std::time::Instant::now();
        let (v, sq) = if !rev { (v0.clone(), sq0.clone()) } else {
            let mut v = v0.clone();
            v.reverse();
            let mut sq = sq0.clone();
            for s in sq.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } }
            (v, sq)
        };
        let b = count_b(&v, &sq, &r2);
        let mut flags: Vec<String> = Vec::new();
        let mut mg = Margin::new();
        let (js, skipped) = jumps(&v, &r2, &mut mg, &mut flags);
        let mut tm = Margin::new();
        let mut tc = [[0usize; 2]; 5];
        for k in 1..=4 { for j in &js { let (c, x) = events(&v, j, &r2, k, &mut tm, &mut flags); tc[k][0] += c; tc[k][1] += x; } }
        let mut em = Margin::new();
        let mut tri = triangle_ends(&v, &r2, &mut em, &mut flags);
        let ntri_side = tri.len();
        let vt = vertex_triangle_ends(&v, &r2, &mut em, &mut flags);
        let ntri_vertex = vt.len();
        tri.extend(vt);
        let sharp = sharp_vertices(&v, &mut flags);
        let mut e = [[0usize; 2]; 5]; // e[state][0 convex | 1 crossed], state 0 = free
        for (cv, st) in &tri { e[*st][if *cv { 0 } else { 1 }] += 1 }
        flags.sort();
        flags.dedup();
        // law k, convex type: T_conv^(k) = B + E_k (+ sharp in state 2 [note] or 3 [wedge family])
        let mut note = String::new();
        let mut wedge = String::new();
        let mut cr = String::new();
        for k in 1..=4 {
            let ek_note = e[k][0] + if k == 2 { sharp } else { 0 };
            let ek_wedge = e[k][0] + if k == 3 { sharp } else { 0 };
            note.push(if (tc[k][0] + b.b + ek_note) % 2 == 0 { 'Y' } else { 'N' });
            wedge.push(if (tc[k][0] + b.b + ek_wedge) % 2 == 0 { 'Y' } else { 'N' });
            cr.push(if (tc[k][1] + e[k][1]) % 2 == 0 { 'Y' } else { 'N' });
        }
        println!(
            "ROW\t{name}\t{n}\t{}\t{fr}\t{:.9}\t{cert}\tsq={} cyc={} fam={}\tJ={} skipped={}\tB={} large={}\tTconv={},{},{},{}\tTcross={},{},{},{}\ttri(side apex)={} tri(vertex apex)={}\tTriConv(free,2,3,4)={},{},{},{}\tTriCross(free,2,3,4)={},{},{},{}\tsharp={}\tlaws(sharp->3)={}\tlaws(sharp->2)={}\tcrossed laws={}\tmargins: events {:.2e} ({}); triangles {:.2e} ({})\tflags: {}\t{:.1}s",
            if rev { "rev" } else { "fwd" }, rf, b.total, b.uncrossed, b.families, js.len(), skipped, b.b, b.large,
            tc[1][0], tc[2][0], tc[3][0], tc[4][0], tc[1][1], tc[2][1], tc[3][1], tc[4][1],
            ntri_side, ntri_vertex, e[0][0], e[2][0], e[3][0], e[4][0], e[0][1], e[2][1], e[3][1], e[4][1], sharp, wedge, note, cr,
            tm.min, if tm.what.is_empty() { "-" } else { &tm.what }, em.min, if em.what.is_empty() { "-" } else { &em.what },
            if flags.is_empty() { "none".to_string() } else { flags.join("; ") }, t1.elapsed().as_secs_f64()
        );
    }
}
