//! Certified counts of special trapezoids on the bridges of first exit, for the hypothesis of
//! Theorem nb:U of the gap draft (papers/trapezoids/gap_nobottle.tex), replacing the floating-point scan of
//! bin/bottleneck.rs (results/bottleneck/scan_all.txt).  The exact machinery (rational
//! arithmetic, elimination to one polynomial of degree <= 6, Sturm sequences) is copied
//! unchanged from bin/lawcheck.rs; see the header there, reproduced below, for what is exact
//! and what rests on margins.
//!
//!   bridgex FILE INDEX [f]     FILE: lines name|x,y;x,y;...   INDEX: 0-based among those lines
//!
//! For the polygon and BOTH orientations (fwd = vertices as listed, rev = reversed), at the
//! radius r = f * rho_float (default f = 0.999; rho_float is the floating-point inradius exactly
//! as bottleneck.rs computes it, and r is that f64 number taken as an exact rational, so the
//! radius is the same number as in the scan; r <= rho is then CERTIFIED by an exact witness
//! point of depth >= r from exact::enclose_rho):
//!   J      jump points of first exit at radius r (p on a side, the curve from p stays in the
//!          open disc B(p, r) until it touches the circle at a vertex E(p) and turns back in);
//!   T      special trapezoids with first corner a jump point p and last corner in the dip of
//!          p strictly between its ends E(p) and e*(p) (x4 on the dip sides, strictly inside
//!          the disc, not at a vertex) -- the configurations excluded in Theorem nb:U;
//!   B      r-small labelings of cyclic (uncrossed) inscribed squares; large = number of
//!          r-large cyclic squares (no T_i inside the open disc B(p_i, r)), exact.
//! One line "ROW" per orientation, tab separated.
//!
//! ---- header of lawcheck.rs ----
//! Exact / certified recheck of "Law L":  T(r) = B(r)  (mod 2)   (see bin/prove2.rs for the
//! floating-point test and drafts/proof-attempt-gap-2.md for the statement).
//!
//! B(r)  EXACT.  Squares from `exact::inscribed_squares` (rational arithmetic); corner positions
//!       along the boundary, the cyclic order and "all three other corners come before the first
//!       exit at radius r" are decided by exact comparisons of rational squared distances with
//!       r^2 (r is a rational number: the f64 value fr * diam used by prove2, taken exactly).
//!
//! T(r)  CERTIFIED NUMERICS, in rational arithmetic.  A jump point p lies on an edge at distance
//!       exactly r from a vertex v; its coordinates are quadratic irrationals.  We replace p by a
//!       rational point p' on the same edge with |p' - p| < 2^-190 * (edge length) and then count
//!       EXACTLY the special trapezoids with first corner p':  for each choice of edges for
//!       x2, x3, x4 the conditions
//!           |x2 x3| = |x1 x2|   and   x4 := mirror image of x1 in the bisector of x2 x3 lies on
//!           the line of the third edge
//!       are two polynomial equations in the parameters (u, w) of x2 and x3; eliminating w gives
//!       a polynomial R(u) of degree <= 6 with rational coefficients, whose real roots in the
//!       admissible interval are counted and isolated by a Sturm sequence (integer arithmetic).
//!       At each root the remaining strict inequalities (x3 and x4 on their sides, the order
//!       along the curve, x4 in the dip, a > b) are evaluated in rational arithmetic and the
//!       smallest normalised margin is recorded.  A count is certain when all roots are simple
//!       and all margins are far above the perturbation 2^-190; anything else is FLAGGED.
//!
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


/// Validation, printed before the rows.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("bridgex");
    c.library();
    doorways::validate_law!(c, roots, jumps, count_b, Margin);
    c.finish();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 { eprintln!("usage: see the header of bridgex.rs"); std::process::exit(2) }
    validation();
    let body = std::fs::read_to_string(&args[1]).expect("file");
    let idx: usize = args[2].parse().expect("index");
    let fr: f64 = args.get(3).map_or(0.999, |s| s.parse().unwrap());
    let line = body.lines().filter(|l| !l.starts_with('#') && l.contains('|')).nth(idx).expect("no such line");
    let (name, poly) = line.split_once('|').unwrap();
    let v0 = parse_poly(poly).expect("polygon");
    let n = v0.len();
    if n > 45 || n < 3 { println!("SKIP\t{name}\tn={n}\tmore than 45 vertices (as in the float scan)"); return }
    let vf: Vec<DVec2> = poly.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect();
    let rho_f = inradius(&vf);
    let rf = fr * rho_f;
    let r = BigRational::from_float(rf).unwrap();
    let r2 = &r * &r;
    // certified r <= rho: an exact interior witness point of depth^2 = lo2 >= r^2
    let eps = Q::new(BigInt::one(), BigInt::from(1000));
    let (cert, ratio) = match doorways::exact::enclose_rho(&v0, &eps, 4_000_000) {
        Ok(lo2) => (if r2 <= lo2 { "r<=rho PROVED" } else { "r<=rho NOT PROVED" }, (f(&r2) / f(&lo2)).sqrt()),
        Err(_) => ("r<=rho NOT PROVED (enclosure failed)", f64::NAN),
    };
    let ccw = doorways::exact::area2(&v0).is_positive();
    let t0 = std::time::Instant::now();
    let sq0 = inscribed_squares(&v0);
    let tsq = t0.elapsed().as_secs_f64();
    for rev in [false, true] {
        let t1 = std::time::Instant::now();
        let (v, sq) = if !rev { (v0.clone(), sq0.clone()) } else {
            let mut v = v0.clone();
            v.reverse();
            // edge e of v0 (v0[e] -> v0[e+1]) is edge n-2-e of the reversed list
            let mut sq = sq0.clone();
            for s in sq.squares.iter_mut() { for k in 0..4 { s.edges[k] = (2 * n - 2 - s.edges[k]) % n } }
            (v, sq)
        };
        let b = count_b(&v, &sq, &r2);
        let mut flags: Vec<String> = Vec::new();
        let mut mg = Margin::new();
        let (js, skipped) = jumps(&v, &r2, &mut mg, &mut flags);
        let mut t = 0;
        let mut per: Vec<String> = Vec::new();
        let mut tm = Margin::new();
        for j in &js { let c = trapezoids(&v, j, &r2, &mut tm, &mut flags); t += c; per.push(c.to_string()); }
        flags.sort();
        flags.dedup();
        let law = (t + b.b) % 2 == 0;
        println!(
            "ROW\t{name}\t{n}\t{}\t{}\t{fr}\t{:.9}\t{cert}\t{:.6}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.2e}\t{}\t{}\t{:.1}",
            if rev { "rev" } else { "fwd" }, if ccw != rev { "ccw" } else { "cw" }, rf, ratio,
            b.total, b.uncrossed, b.crossed, b.families, b.ties, js.len(), skipped, t, if per.is_empty() { "-".to_string() } else { per.join(",") },
            b.b, b.large, b.multi, b.on_threshold, if law { "T=B" } else { "T!=B" }, tm.min, if tm.what.is_empty() { "-" } else { &tm.what },
            if flags.is_empty() { "none".to_string() } else { flags.join("; ") }, tsq + t1.elapsed().as_secs_f64()
        );
    }
}
