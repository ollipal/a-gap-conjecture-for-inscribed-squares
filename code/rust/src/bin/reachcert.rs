//! Exact certificate of the reach of the corner pairs of the inscribed squares of a polygon.
//!
//!   reachcert "<poly>" [name] [eps=1/1000000] [rho_lo rho_hi]
//!
//! Everything is rational arithmetic; decimals are produced by exact comparisons, never by
//! floating point: a printed enclosure [k/10^6, (k'+0)/10^6] of reach/rho means that
//! reach^2 * 10^12 >= k^2 * rho_hi^2 and reach^2 * 10^12 <= k'^2 * rho_lo^2 were checked exactly.
//!
//!   * polygon: as written (decimal or rational coordinates), simple (exact test);
//!   * squares: the exact enumerator (all inscribed squares, in any order of the corners along
//!     the polygon; sliding families reported, the list is complete iff there are none);
//!   * reach(a, b) = min over the two closed arcs from a to b of max |x - a|; on a polygonal arc
//!     the maximum of |x - a| is attained at a vertex inside the arc or at b; computed as an
//!     exact rational squared distance (same routine as `greedy cert`, copied);
//!   * inradius: lo2 <= rho^2 <= hi2 from exact::enclose_rho (witness disc and covering), or,
//!     if rho_lo rho_hi are given (decimals from a filed certificate), those are used and said so.
//!
//! Output per square: side, whether its corners are met in cyclic order along the polygon, and
//! for each of the four neighbouring corner pairs {i, i+1} the two ordered reaches a->b, b->a;
//! then per square the largest neighbouring reach, and for the polygon
//!   c_min = min over squares of (largest neighbouring reach)/rho   ("every square has a
//!           neighbouring pair of reach >= c_min rho"), and tau2 = max over squares of the same.

use doorways::exact::{self, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Zero};

fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// largest squared distance from `from` to a vertex strictly inside the forward arc a -> b
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) }
    }
    m
}
/// reach(a, b)^2, exact
fn qreach2(v: &[Pt], pa: &(usize, Q), pb: &(usize, Q), a: &Pt, b: &Pt) -> Q {
    let d = qd2(a, b);
    qarc(v, pa, pb, a).max(d.clone()).min(qarc(v, pb, pa, a).max(d))
}

fn qi(k: u64) -> Q { Q::from_integer(BigInt::from(k)) }
/// largest k with (k / 10^6)^2 * den2 <= num2   (lower bound k/10^6 for sqrt(num2/den2))
fn lower(num2: &Q, den2: &Q) -> u64 {
    let s = qi(1_000_000_000_000);
    let (mut lo, mut hi) = (0u64, 4_000_000_000u64);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if &(&qi(mid) * &qi(mid)) * den2 <= num2 * &s { lo = mid } else { hi = mid - 1 }
    }
    lo
}
/// smallest k with (k / 10^6)^2 * den2 >= num2   (upper bound k/10^6 for sqrt(num2/den2))
fn upper(num2: &Q, den2: &Q) -> u64 {
    let s = qi(1_000_000_000_000);
    let (mut lo, mut hi) = (0u64, 4_000_000_000u64);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if &(&qi(mid) * &qi(mid)) * den2 >= num2 * &s { hi = mid } else { lo = mid + 1 }
    }
    lo
}
fn dec(k: u64) -> String { format!("{}.{:06}", k / 1_000_000, k % 1_000_000) }
/// enclosure of sqrt(r2)/rho given lo2 <= rho^2 <= hi2
fn encl(r2: &Q, lo2: &Q, hi2: &Q) -> String { format!("[{}, {}]", dec(lower(r2, hi2)), dec(upper(r2, lo2))) }

/// Validation, printed before every certificate.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("reachcert");
    c.library();
    doorways::validate_reach!(c, qpos, qarc);
    // decimal bounds of a square root by exact comparisons: sqrt 2 = 1.41421356..., sqrt(9/4) = 3/2
    let r = doorways::selfcheck::rat;
    c.eq("largest k with (k/10^6)^2 <= 2 (sqrt 2 = 1.4142135...)", 1_414_213u64, lower(&r(2, 1), &Q::one()));
    c.eq("smallest k with (k/10^6)^2 >= 2 (sqrt 2 = 1.4142135...)", 1_414_214u64, upper(&r(2, 1), &Q::one()));
    c.eq("lower and upper bound of sqrt(9/4) = 3/2 (exact: both 1500000)", "1500000 1500000".to_string(), format!("{} {}", lower(&r(9, 4), &Q::one()), upper(&r(9, 4), &Q::one())));
    c.finish();
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() >= 2 { validation() }
    if a.len() < 2 { eprintln!("usage: reachcert \"<poly>\" [name] [eps] [rho_lo rho_hi]"); std::process::exit(2) }
    let name = a.get(2).map_or("polygon", |s| s.as_str());
    let eps = exact::parse_q(a.get(3).map_or("1/1000000", |s| s.as_str())).expect("eps");
    let v = exact::parse_poly(&a[1]).expect("polygon");
    let n = v.len();
    println!("REACHCERT polygon {name}  vertices {n}   (rational arithmetic; every printed bound is an exact comparison)");
    if !exact::is_simple(&v) { println!("NOT SIMPLE (exact)"); return }
    println!("simple: yes (exact)");
    let res = exact::inscribed_squares(&v);
    println!("inscribed squares {}   sliding families {}{}", res.squares.len(), res.families.len(), if res.families.is_empty() { "   (list complete)" } else { "   (LIST INCOMPLETE)" });
    let (lo2, hi2) = if a.len() >= 6 {
        let (l, h) = (exact::parse_q(&a[4]).expect("rho_lo"), exact::parse_q(&a[5]).expect("rho_hi"));
        println!("inradius rho in [{}, {}]  (GIVEN on the command line, from a filed certificate)", a[4], a[5]);
        (&l * &l, &h * &h)
    } else {
        let lo2 = exact::enclose_rho(&v, &eps, 60_000_000).expect("rho");
        let one_eps = Q::one() + &eps;
        let hi2 = &lo2 * &one_eps * &one_eps;
        println!("inradius: lo2 <= rho^2 <= hi2 = lo2 (1 + eps)^2, eps = {eps}  (PROVED: witness and covering);  rho in [{}e-6, {}e-6] (exact bounds of sqrt)", lower(&lo2, &Q::one()), upper(&hi2, &Q::one()));
        (lo2, hi2)
    };
    let mut cmin: Option<Q> = None;
    let mut tau2 = Q::zero();
    let mut tauall = Q::zero();
    for (k, s) in res.squares.iter().enumerate() {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
        // cyclic order along the polygon: keys of corners 1, 2, 3 relative to corner 0 increasing or decreasing
        let ks: Vec<(usize, Q)> = (1..4).map(|j| qkey(&p[0], &p[j], n)).collect();
        let cyc = (ks[0] < ks[1] && ks[1] < ks[2]) || (ks[0] > ks[1] && ks[1] > ks[2]);
        println!("square #{k}  side/rho in {}  corners in cyclic order along the polygon: {}", encl(&s.side2, &lo2, &hi2), if cyc { "yes" } else { "no" });
        let mut best = Q::zero();
        for i in 0..4 {
            let j = (i + 1) % 4;
            let rij = qreach2(&v, &p[i], &p[j], &s.corners[i], &s.corners[j]);
            let rji = qreach2(&v, &p[j], &p[i], &s.corners[j], &s.corners[i]);
            println!("    corners {i},{j}:  reach({i}->{j})/rho in {}   reach({j}->{i})/rho in {}", encl(&rij, &lo2, &hi2), encl(&rji, &lo2, &hi2));
            best = best.max(rij).max(rji);
        }
        for (i, j) in [(0usize, 2usize), (2, 0), (1, 3), (3, 1)] {
            let r = qreach2(&v, &p[i], &p[j], &s.corners[i], &s.corners[j]);
            tauall = tauall.max(r);
        }
        tauall = tauall.max(best.clone());
        println!("    largest neighbouring reach / rho in {}", encl(&best, &lo2, &hi2));
        tau2 = tau2.max(best.clone());
        cmin = Some(match cmin { None => best, Some(c) => c.min(best) });
    }
    if let Some(c) = cmin {
        println!("c_min = min over squares of the largest neighbouring reach / rho  in {}", encl(&c, &lo2, &hi2));
        println!("tau2  = max over squares of the largest neighbouring reach / rho  in {}", encl(&tau2, &lo2, &hi2));
        println!("tau_all = largest reach over all pairs of corners / rho            in {}", encl(&tauall, &lo2, &hi2));
        println!("VERDICT|{name}|{n}|squares {}|families {}|every square has a neighbouring pair of reach >= {} rho|tau2 in {}|tau_all in {}",
            res.squares.len(), res.families.len(), dec(lower(&c, &hi2)), encl(&tau2, &lo2, &hi2), encl(&tauall, &lo2, &hi2));
    }
}
