//! twopoint_check: an independent exact spot-check of the certificate of `sqrt2n certify`.
//!
//! Claim checked at sample points only (this is a test, not a proof): for a point a of the
//! polygon and a radius R, the circle |x - a| = R meets the polygon in exactly two points.
//! Everything is rational arithmetic; the intersection of the circle with a side is a
//! quadratic in the side parameter, and its roots in [0, 1) are counted by sign tests
//! (no square roots).  Written without reference to the module `cert` of sqrt2n.rs.
//!
//!   twopoint_check "<poly>" R_LO R_HI [M = 512]     radii as rationals, e.g. 12415473/10000000
//!   twopoint_check selftest
//!
//! For each side and each t = k/M, k = 0..M-1 (so every vertex and every dyadic piece end
//! point up to depth log2 M), and for R = R_LO, R_HI and the midpoint: the number of points.

use doorways::exact::{parse_poly, parse_q, Pt, Q};
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

/// number of roots in [0, 1) of A t^2 + B t + C, A > 0 (tangency counts once)
fn roots01(a: &Q, b: &Q, c: &Q) -> usize {
    let disc = b * b - q(4) * a * c;
    if disc.is_negative() {
        return 0;
    }
    let f1 = a + b + c;
    let tv = -b / (q(2) * a); // vertex
    let in_open = |t: &Q| t.is_positive() && t < &Q::one();
    if disc.is_zero() {
        return if tv.is_zero() || in_open(&tv) { 1 } else { 0 };
    }
    // two distinct real roots
    if c.is_zero() {
        // root at 0, the other at -B/A
        let other = -b / a;
        return 1 + if in_open(&other) { 1 } else { 0 };
    }
    if f1.is_zero() {
        // root at 1 (not counted here), the other at C/A
        let other = c / a;
        return if in_open(&other) { 1 } else { 0 };
    }
    if c.is_positive() != f1.is_positive() {
        return 1;
    }
    if c.is_positive() {
        // both ends outside: two roots inside iff the vertex is inside (disc > 0 already)
        return if in_open(&tv) { 2 } else { 0 };
    }
    0
}

fn count(v: &[Pt], a: &Pt, r2: &Q) -> usize {
    let n = v.len();
    let mut tot = 0;
    for i in 0..n {
        let p = &v[i];
        let w = &v[(i + 1) % n];
        let d = (&w.0 - &p.0, &w.1 - &p.1);
        let e = (&p.0 - &a.0, &p.1 - &a.1);
        let aa = &d.0 * &d.0 + &d.1 * &d.1;
        let bb = q(2) * (&d.0 * &e.0 + &d.1 * &e.1);
        let cc = &e.0 * &e.0 + &e.1 * &e.1 - r2;
        tot += roots01(&aa, &bb, &cc);
    }
    tot
}

fn run(v: &[Pt], radii: &[Q], m: i64) -> (usize, usize, Vec<String>) {
    let n = v.len();
    let mut tested = 0;
    let mut bad = 0;
    let mut msgs = Vec::new();
    for i in 0..n {
        let p = &v[i];
        let w = &v[(i + 1) % n];
        for k in 0..m {
            let t = Q::new(k.into(), m.into());
            let a = (&p.0 + (&w.0 - &p.0) * &t, &p.1 + (&w.1 - &p.1) * &t);
            for r in radii {
                let c = count(v, &a, &(r * r));
                tested += 1;
                if c != 2 {
                    bad += 1;
                    if msgs.len() < 20 {
                        msgs.push(format!("side {i} t = {k}/{m} R = {r}: {c} points"));
                    }
                }
            }
        }
    }
    (tested, bad, msgs)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("selftest") {
        // 10 x 1 rectangle: the circle of radius 1 about the midpoint of a long side touches the
        // opposite side: 3 points.  Radius 2/5: 2 points.  Radius 2: 4 points.  Unit square,
        // radius 1/2 about a side midpoint: passes through two corners: 2 points.
        let rect = parse_poly("0,0;10,0;10,1;0,1").unwrap();
        let a = (q(5), q(0));
        let c1 = count(&rect, &a, &q(1));
        let c2 = count(&rect, &a, &(Q::new(4.into(), 25.into())));
        let c3 = count(&rect, &a, &q(4)); // radius 2: 4 points (two on each long side)
        let sq = parse_poly("0,0;1,0;1,1;0,1").unwrap();
        let c4 = count(&sq, &(Q::new(1.into(), 2.into()), q(0)), &Q::new(1.into(), 4.into()));
        let c5 = count(&sq, &(q(0), q(0)), &Q::new(1.into(), 4.into()));
        println!("selftest: rectangle r=1 -> {c1} (expect 3); r=2/5 -> {c2} (expect 2); r=2 -> {c3} (expect 4); square midpoint r=1/2 -> {c4} (expect 2); square corner r=1/2 -> {c5} (expect 2)");
        println!("{}", if (c1, c2, c3, c4, c5) == (3, 2, 4, 2, 2) { "SELFTEST PASS" } else { "SELFTEST FAIL" });
        return;
    }
    let v = parse_poly(&args[0]).expect("polygon");
    let lo = parse_q(&args[1]).expect("R_LO");
    let hi = parse_q(&args[2]).expect("R_HI");
    let m: i64 = args.get(3).map_or(512, |x| x.parse().unwrap());
    let mid = (&lo + &hi) / q(2);
    let (tested, bad, msgs) = run(&v, &[lo.clone(), mid, hi.clone()], m);
    println!("vertices {}  points per side {}  radii {} .. {}  tests {}  with a count other than 2: {}", v.len(), m, lo, hi, tested, bad);
    for s in msgs {
        println!("  {s}");
    }
    println!("{}", if bad == 0 { "ALL COUNTS ARE 2" } else { "SOME COUNTS ARE NOT 2" });
}
