//! fingercheck: exact check of the pairs named in the proof of Proposition mid:finger (paper C).
//!
//! EXACT rational arithmetic throughout.  For a polygon and two boundary points p, q (given as
//! edge index and rational parameter) it computes, for each of the two closed arcs A_1, A_2 of
//! the polygon from p to q, the largest squared distance from p, from q and from the midpoint
//! m = (p + q)/2 (the maximum of a distance over a polygonal arc is attained at a vertex of the
//! arc or at an end), and so reach(p, q)^2, reach(q, p)^2 and reach_m(p, q)^2 exactly.
//! It then checks the statements of the proof and of the last paragraph of the proposition.
//!
//!   fingercheck            (run from code/: reads results/sharp/finger_square.poly and
//!                           results/sharp/finger_dumbbell.poly)
//! Validation block first (known answers, negative cases); exit code 1 on any failure.
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};

type Pt = (Q, Q);

fn q(s: &str) -> Q {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') { return Q::new(a.parse().unwrap(), b.parse().unwrap()); }
    let (neg, t) = match s.strip_prefix('-') { Some(t) => (true, t), None => (false, s) };
    let (i, f) = t.split_once('.').unwrap_or((t, ""));
    let den = BigInt::from(10).pow(f.len() as u32);
    let num: BigInt = format!("{}{}", i, f).parse().unwrap();
    let v = Q::new(num, den);
    if neg { -v } else { v }
}
fn r(a: i64, b: i64) -> Q { Q::new(a.into(), b.into()) }
fn read_poly(text: &str) -> Vec<Pt> {
    text.trim().split(';').map(|p| { let (x, y) = p.split_once(',').unwrap(); (q(x), q(y)) }).collect()
}
fn d2(a: &Pt, b: &Pt) -> Q { let (dx, dy) = (&a.0 - &b.0, &a.1 - &b.1); &dx * &dx + &dy * &dy }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let (a, b) = (&v[e], &v[(e + 1) % v.len()]);
    (&a.0 + (&b.0 - &a.0) * t, &a.1 + (&b.1 - &a.1) * t)
}

/// the two arcs from p (edge i, parameter s) to q (edge j, parameter t), i != j, as point lists
fn arcs(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> (Vec<Pt>, Vec<Pt>) {
    let n = v.len();
    assert!(i != j);
    let (p, qq) = (point(v, i, s), point(v, j, t));
    // forward: p, v_{i+1}, ..., v_j, q ; backward: p, v_i, v_{i-1}, ..., v_{j+1}, q
    let mut fw = vec![p.clone()];
    let mut k = (i + 1) % n;
    loop { fw.push(v[k].clone()); if k == j { break } k = (k + 1) % n; }
    fw.push(qq.clone());
    let mut bw = vec![p.clone()];
    let mut k = i;
    loop { bw.push(v[k].clone()); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    bw.push(qq);
    (fw, bw)
}
fn maxd2(arc: &[Pt], c: &Pt) -> Q { arc.iter().map(|x| d2(x, c)).fold(Q::zero(), |m, x| if x > m { x } else { m }) }

struct Reach { pq2: Q, reach_p2: Q, reach_q2: Q, reachm2: Q, arcs: [(Q, Q, Q); 2] }
fn reaches(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Reach {
    let (p, qq) = (point(v, i, s), point(v, j, t));
    let m = (( &p.0 + &qq.0) / r(2, 1), (&p.1 + &qq.1) / r(2, 1));
    let (a, b) = arcs(v, i, s, j, t);
    let fa = (maxd2(&a, &p), maxd2(&a, &qq), maxd2(&a, &m));
    let fb = (maxd2(&b, &p), maxd2(&b, &qq), maxd2(&b, &m));
    let mn = |x: &Q, y: &Q| if x < y { x.clone() } else { y.clone() };
    Reach { pq2: d2(&p, &qq), reach_p2: mn(&fa.0, &fb.0), reach_q2: mn(&fa.1, &fb.1), reachm2: mn(&fa.2, &fb.2), arcs: [fa, fb] }
}

fn main() {
    let (pass, total) = (std::cell::Cell::new(0), std::cell::Cell::new(0));
    let check = |name: &str, ok: bool, got: String| {
        total.set(total.get() + 1);
        if ok { pass.set(pass.get() + 1) }
        println!("{}: got {}: {}", name, got, if ok { "PASS" } else { "FAIL" });
    };
    // ---- validation
    let sq = read_poly("0,0;2,0;2,2;0,2");
    let x = reaches(&sq, 0, &r(1, 2), 2, &r(1, 2)); // a = (1,0), b = (1,2)
    check("validation: 2x2 square, a = (1,0), b = (1,2): expected reach^2 5, reach_m^2 2, |a-b|^2 4",
        x.reach_p2 == r(5, 1) && x.reachm2 == r(2, 1) && x.pq2 == r(4, 1), format!("{} {} {}", x.reach_p2, x.reachm2, x.pq2));
    let tri = read_poly("0,0;4,0;0,3");
    let x = reaches(&tri, 0, &r(1, 2), 2, &r(1, 2)); // a = (2,0), b = (0,3/2): arcs through (0,0) and through (4,0),(0,3)
    // midpoint (1, 3/4): arc through (0,0): max(25/16, 25/16, 25/16) = 25/16; other arc: (4,0) 9 + 9/16, (0,3) 1 + 81/16
    check("validation: 3-4-5 triangle, a = (2,0), b = (0,3/2): expected reach_m^2 25/16, reach(a,b)^2 = |a-b|^2 = 25/4 (arc through (0,0): max(4, 25/4); other arc: max(4, 13, 25/4))",
        x.reachm2 == r(25, 16) && x.reach_p2 == r(25, 4), format!("{} {}", x.reachm2, x.reach_p2));
    let p1 = read_poly(&std::fs::read_to_string("results/sharp/finger_square.poly").expect("results/sharp/finger_square.poly"));
    let p2 = read_poly(&std::fs::read_to_string("results/sharp/finger_dumbbell.poly").expect("results/sharp/finger_dumbbell.poly"));
    // NEGATIVE: a pair near the tip of the finger of P1, at height 49/10: reach(p,q) = |(199/100,5)-p| about 1/10 < 1/2
    let x = reaches(&p1, 5, &r(1, 10), 3, &r(9, 10));
    check("validation: NEGATIVE P1, pair across the finger at height 49/10: expected reach^2 < 1/4 and reach_m^2 < 1/4",
        x.reach_p2 < r(1, 4) && x.reachm2 < r(1, 4), format!("reach^2 {} reach_m^2 {}", x.reach_p2, x.reachm2));
    let ok_validation = pass.get() == total.get();
    println!("validation: fingercheck: {} of {} cases PASS", pass.get(), total.get());
    if !ok_validation { eprintln!("validation FAILED"); std::process::exit(1) }

    // ---- P1: vertices as in the proposition
    let want1 = read_poly("0,0;4,0;4,4;201/100,4;201/100,5;199/100,5;199/100,4;0,4");
    check("P1: file results/sharp/finger_square.poly has the vertices of the proposition", p1 == want1, format!("{} vertices", p1.len()));
    // p = (199/100, 9/2) on edge 5 (v5 = (199/100,5) -> v6 = (199/100,4)) at 1/2; q = (201/100, 9/2) on edge 3 at 1/2
    let (pp, qq) = (point(&p1, 5, &r(1, 2)), point(&p1, 3, &r(1, 2)));
    check("P1: p = (199/100, 9/2), q = (201/100, 9/2)", pp == (r(199, 100), r(9, 2)) && qq == (r(201, 100), r(9, 2)), format!("{:?} {:?}", pp, qq));
    let x = reaches(&p1, 5, &r(1, 2), 3, &r(1, 2));
    check("P1: |p - q| = 1/50", x.pq2 == r(1, 2500), format!("|p-q|^2 = {}", x.pq2));
    let m = (r(2, 1), r(9, 2));
    let (v5, v6) = (p1[5].clone(), p1[6].clone());
    check("P1: (199/100,5) and (199/100,4) at distance 1/2 from p, more than 1/2 from q, sqrt(1/4 + 1/10^4) from m",
        d2(&v5, &pp) == r(1, 4) && d2(&v6, &pp) == r(1, 4) && d2(&v5, &qq) > r(1, 4) && d2(&v6, &qq) > r(1, 4)
            && d2(&v5, &m) == r(1, 4) + r(1, 10000) && d2(&v6, &m) == r(1, 4) + r(1, 10000),
        format!("{} {} {} {} {} {}", d2(&v5, &pp), d2(&v6, &pp), d2(&v5, &qq), d2(&v6, &qq), d2(&v5, &m), d2(&v6, &m)));
    println!("P1: arc maxima (squared distance from p, from q, from m): arc 1 ({}, {}, {}), arc 2 ({}, {}, {})",
        x.arcs[0].0, x.arcs[0].1, x.arcs[0].2, x.arcs[1].0, x.arcs[1].1, x.arcs[1].2);
    check("P1: reach(p,q) >= 1/2, reach(q,p) >= 1/2, reach_m(p,q) > 1/2 (exact)",
        x.reach_p2 >= r(1, 4) && x.reach_q2 >= r(1, 4) && x.reachm2 > r(1, 4),
        format!("reach(p,q)^2 = {}, reach(q,p)^2 = {}, reach_m^2 = {}", x.reach_p2, x.reach_q2, x.reachm2));

    // ---- P2
    let want2 = read_poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    check("P2: file results/sharp/finger_dumbbell.poly has the vertices of the proposition", p2 == want2, format!("{} vertices", p2.len()));
    // p = (-3/2, 1001/100) on edge 12 (v12 = (0,1001/100) -> v13 = (-3,1001/100)) at 1/2;
    // q = (-3/2, 999/100) on edge 14 (v14 = (-3,999/100) -> v15 = (0,999/100)) at 1/2
    let (pp, qq) = (point(&p2, 12, &r(1, 2)), point(&p2, 14, &r(1, 2)));
    check("P2: p = (-3/2, 1001/100), q = (-3/2, 999/100)", pp == (r(-3, 2), r(1001, 100)) && qq == (r(-3, 2), r(999, 100)), format!("{:?} {:?}", pp, qq));
    let x = reaches(&p2, 12, &r(1, 2), 14, &r(1, 2));
    check("P2: |p - q| = 1/50", x.pq2 == r(1, 2500), format!("|p-q|^2 = {}", x.pq2));
    let m = (r(-3, 2), r(10, 1));
    let (v13, v12) = (p2[13].clone(), p2[12].clone());
    check("P2: (-3,1001/100) and (0,1001/100) at distance 3/2 from p and more than 3/2 from m",
        d2(&v13, &pp) == r(9, 4) && d2(&v12, &pp) == r(9, 4) && d2(&v13, &m) > r(9, 4) && d2(&v12, &m) > r(9, 4),
        format!("{} {} {} {}", d2(&v13, &pp), d2(&v12, &pp), d2(&v13, &m), d2(&v12, &m)));
    println!("P2: arc maxima (squared distance from p, from q, from m): arc 1 ({}, {}, {}), arc 2 ({}, {}, {})",
        x.arcs[0].0, x.arcs[0].1, x.arcs[0].2, x.arcs[1].0, x.arcs[1].1, x.arcs[1].2);
    check("P2: reach(p,q) >= 3/2, reach(q,p) >= 3/2, reach_m(p,q) > 3/2 (exact)",
        x.reach_p2 >= r(9, 4) && x.reach_q2 >= r(9, 4) && x.reachm2 > r(9, 4),
        format!("reach(p,q)^2 = {}, reach(q,p)^2 = {}, reach_m^2 = {}", x.reach_p2, x.reach_q2, x.reachm2));

    // ---- the arithmetic of the last paragraph (exact; 0.8944 < 2/sqrt5 since 0.8944^2 * 5 < 4)
    let k = r(8944, 10000);
    check("0.8944 < 2/sqrt5", &k * &k * r(5, 1) < r(4, 1), format!("0.8944^2 * 5 = {}", &k * &k * r(5, 1)));
    check("P1: 0.2 * 2.483325 < 1/2", r(2, 10) * q("2.483325") < r(1, 2), format!("{}", r(2, 10) * q("2.483325")));
    let a = &k * q("0.0091") * q("2.480841");
    check("P1: 0.8944 * 0.0091 * 2.480841 > 0.0201 > 1/50", a > q("0.0201") && q("0.0201") > r(1, 50), format!("{}", a));
    let b = &k * q("0.0224") * q("0.999");
    check("P2: 0.8944 * 0.0224 * 0.999 > 0.02001 > 1/50, 1.5 * 1 <= 3/2", b > q("0.02001") && q("0.02001") > r(1, 50), format!("{}", b));
    println!("fingercheck: {} of {} checks PASS", pass.get(), total.get());
    if pass.get() != total.get() { std::process::exit(1) }
}
