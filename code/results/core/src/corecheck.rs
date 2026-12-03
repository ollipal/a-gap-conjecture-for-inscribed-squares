//! corecheck: exact facts about "cores" of the 42-gon horn_m4_G2_T5 for the note
//! drafts/moonshot-core-lemma.md (2026-12-02).  New, unreviewed.  BigRational throughout; no
//! floating point enters a decision (f64 only in "display" renderings).
//!
//! What it decides (all exact):
//!  A. the corridor pair (v37, pA), pA = v3 + (4/5)(v4 - v3): |.|^2 < GLO2 (so shorter than
//!     g_mid), its cut-off arc (v37 .. v41, v0 .. v3, pA) lies in the open disc B(m, rho_lo), is
//!     fat at its own chord and not confined at tau^2 = GLO2; the chord midpoint is INSIDE P.
//!  B. the wall pair (qB, v0), qB = v36 + (7/8)(v37 - v36): the same for the arc
//!     (qB, v37 .. v41, v0); the chord midpoint is OUTSIDE P (a notch).
//!  C. the two cut-off arcs are interlaced (neither contains the other), the two chords are
//!     disjoint, and the end points of the union arc are farther apart than GHI.
//!  D. the cores K1 (arc A replaced by its chord) and K2 (arc B replaced by its chord) are simple,
//!     positively oriented; they are written to files.  The inscribed squares of each (exact
//!     list of the library) are printed with: cyclic or not, side^2, and whether a corner lies on
//!     the inserted chord.
//! Usage: corecheck HORN.poly OUTDIR
use doorways::exact::{area2, f, inscribed_squares, inside, is_simple, parse_poly, seg_d2, segments_cross, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{Signed, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1)) }
/// max of |x - c|^2 over a polygonal arc given by its points (attained at a listed point).
fn maxd2(arc: &[Pt], c: &Pt) -> Q { arc.iter().map(|x| d2(x, c)).max().unwrap() }
/// lower bound for width^2 of a set containing the triangle abc: (least altitude)^2 = (2 area)^2 / (longest side)^2.
fn tri_width2(a: &Pt, b: &Pt, c: &Pt) -> Q {
    let ar2 = cross(&sub(b, a), &sub(c, a));
    let l2 = d2(a, b).max(d2(b, c)).max(d2(c, a));
    &ar2 * &ar2 / l2
}
/// cyclic: the counter-clockwise corner order is the boundary order or its reverse.
fn cyclic(v: &[Pt], edges: &[usize; 4], corners: &[Pt; 4]) -> bool {
    let key: Vec<(usize, Q)> = (0..4).map(|k| (edges[k], d2(&corners[k], &v[edges[k]]))).collect();
    let mut idx: Vec<usize> = (0..4).collect();
    idx.sort_by(|&a, &b| key[a].cmp(&key[b]));
    // idx = corners in boundary order; cyclic iff consecutive in idx differ by +1 always or -1 always (mod 4)
    let up = (0..4).all(|k| (idx[k] + 1) % 4 == idx[(k + 1) % 4]);
    let dn = (0..4).all(|k| (idx[k] + 3) % 4 == idx[(k + 1) % 4]);
    up || dn
}
fn fmt_poly(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

fn report_arc(tag: &str, arc: &[Pt], glo2: &Q, rho_lo2: &Q, tri: (&Pt, &Pt, &Pt)) -> bool {
    let (p, r) = (&arc[0], &arc[arc.len() - 1]);
    let dd = d2(p, r);
    let m = mid(p, r);
    let fm = maxd2(arc, &m);
    let e = maxd2(arc, p).min(maxd2(arc, r));
    let w2 = tri_width2(tri.0, tri.1, tri.2);
    let short = dd < *glo2;
    let indisc = fm < *rho_lo2;
    let fat = w2 > dd && e > q(2) * &dd && q(4) * &fm > q(5) * &dd;
    let notconf = w2 >= *glo2 && e >= q(2) * glo2 && q(4) * &fm >= q(5) * glo2;
    println!("{tag}: chord^2 = {dd} (chord {:.6} display); chord^2 < GLO2: {short}", f(&dd).sqrt());
    println!("{tag}: max |x - m|^2 on the arc = {:.3} (display) < RHO_LO2: {indisc}  (the arc lies in the open disc B(m, rho))", f(&fm));
    println!("{tag}: fat at its own chord (w^2 >= triangle bound {:.1} > d^2, E^2 > 2 d^2, F^2 > (5/4) d^2): {fat}", f(&w2));
    println!("{tag}: not confined at tau^2 = GLO2 (w^2 >= tau^2, E^2 >= 2 tau^2, F^2 >= (5/4) tau^2): {notconf}");
    short && indisc && fat && notconf
}

fn squares_report(tag: &str, v: &[Pt], cap: usize, glo2: &Q) {
    let sq = inscribed_squares(v);
    println!("{tag}: n = {}, squares in the exact list: {}, sliding families: {} (list complete only if 0)", v.len(), sq.squares.len(), sq.families.len());
    let (mut cyc, mut cyc_big, mut cyc_big_cap, mut cyc_big_free) = (0, 0, 0, 0);
    let mut least_free: Option<Q> = None;
    let mut least_cap: Option<Q> = None;
    for s in &sq.squares {
        let c = cyclic(v, &s.edges, &s.corners);
        // a corner on the closed cap edge (edge index cap), decided exactly by the distance to the segment
        let oncap = (0..4).any(|k| seg_d2(&s.corners[k], &v[cap], &v[(cap + 1) % v.len()]).is_zero());
        if c { cyc += 1; }
        if c && s.side2 >= *glo2 {
            cyc_big += 1;
            if oncap { cyc_big_cap += 1; if least_cap.as_ref().map_or(true, |x| s.side2 < *x) { least_cap = Some(s.side2.clone()); } }
            else { cyc_big_free += 1; if least_free.as_ref().map_or(true, |x| s.side2 < *x) { least_free = Some(s.side2.clone()); } }
        }
        if oncap { println!("{tag}: SQUARE with a corner on the inserted chord: side {:.6} (display), cyclic {c}, side^2 >= GLO2 {}, edges {:?}", f(&s.side2).sqrt(), s.side2 >= *glo2, s.edges); }
    }
    println!("{tag}: RESULT cyclic squares {cyc}; cyclic with side^2 >= GLO2: {cyc_big}, of which with a corner on the inserted chord {cyc_big_cap}, without {cyc_big_free}");
    println!("{tag}: RESULT least side (display) among cyclic squares with side^2 >= GLO2: with a corner on the chord {:?}, without {:?}", least_cap.map(|x| f(&x).sqrt()), least_free.map(|x| f(&x).sqrt()));
}

fn main() {
    let mut ch = Checks::new("corecheck");
    // known answers
    let sqr = poly("0,0;4,0;4,4;0,4");
    ch.eq("maxd2 of three sides of the 4-square from the midpoint of the fourth = 20 (F = (sqrt5/2) 4)", q(20), maxd2(&[sqr[0].clone(), sqr[1].clone(), sqr[2].clone(), sqr[3].clone()], &mid(&sqr[0], &sqr[3])));
    ch.eq("tri_width2 of the 3-4-5 triangle = (12/5)^2", rat(144, 25), tri_width2(&(q(0), q(0)), &(q(3), q(0)), &(q(0), q(4))));
    ch.eq("lerp at 1/4 of (0,0)-(4,8) = (1,2)", "1,2".to_string(), { let p = lerp(&(q(0), q(0)), &(q(4), q(8)), &rat(1, 4)); format!("{},{}", p.0, p.1) });
    {
        let s = inscribed_squares(&sqr);
        // the square itself: corners at the vertices; cyclic
        let any_cyc = s.squares.iter().any(|x| cyclic(&sqr, &x.edges, &x.corners));
        ch.case("the 4-square has a cyclic inscribed square", "true", &any_cyc.to_string(), any_cyc);
    }
    {
        // NEGATIVE: corners in the boundary order 0,2,1,3 are not cyclic
        let c = [(q(1), q(0)), (q(4), q(1)), (q(3), q(0)), (q(4), q(3))];
        let e = [0usize, 1, 0, 1];
        let got = cyclic(&sqr, &e, &c);
        ch.case("NEGATIVE: quadruple with boundary order 0,2,1,3 is not cyclic", "false", &got.to_string(), !got);
        let c2 = [(q(1), q(0)), (q(3), q(0)), (q(4), q(1)), (q(4), q(3))];
        let got2 = cyclic(&sqr, &e_ok(), &c2);
        ch.case("quadruple in boundary order is cyclic", "true", &got2.to_string(), got2);
    }
    {
        // NEGATIVE: the three sides of a square are not fat and an arc of a big square is not in a small disc
        let arc = [sqr[0].clone(), sqr[1].clone(), sqr[2].clone(), sqr[3].clone()];
        let ok = report_arc("validation-arc (three sides of the 4-square; must print false for fat)", &arc, &q(100), &q(1000), (&sqr[0], &sqr[1], &sqr[2]));
        ch.case("NEGATIVE: three sides of a square are refused (not fat: equality)", "false", &ok.to_string(), !ok);
    }
    ch.case("NEGATIVE: crossing chords detected", "true", &segments_cross(&(q(0), q(0)), &(q(2), q(2)), &(q(0), q(2)), &(q(2), q(0))).to_string(), segments_cross(&(q(0), q(0)), &(q(2), q(2)), &(q(0), q(2)), &(q(2), q(0))));
    ch.library();
    ch.finish();

    let args: Vec<String> = std::env::args().skip(1).collect();
    let text = std::fs::read_to_string(&args[0]).expect("read");
    let v = parse_poly(text.lines().next().unwrap()).expect("parse");
    let out = &args[1];
    let n = v.len();
    assert_eq!(n, 42);
    println!("POLYGON {}: n = {n}, simple {}, positively oriented {}", args[0], is_simple(&v), area2(&v).is_positive());
    // certified enclosures from horn_m4_G2_T5.gapmid.txt: rho in [471.774930742, 471.779648491], g_mid in [57.949301454, 58.007308763]
    let glo2 = q(3358); // < 57.949301454^2 = 3358.12...
    let ghi2 = q(3365); // > 58.007308763^2 = 3364.85...
    let rho_lo2 = q(222571); // < 471.774930742^2 = 222571.58...
    println!("CONSTANTS: GLO2 = 3358 < g_lo^2, GHI2 = 3365 > g_hi^2, RHO_LO2 = 222571 < rho_lo^2 (g_lo, g_hi, rho_lo from the gapmid file; checks: {} {} {})",
        glo2 < rat(57949301454, 1000000000) * rat(57949301454, 1000000000), ghi2 > rat(58007308763, 1000000000) * rat(58007308763, 1000000000), rho_lo2 < rat(471774930742, 1000000000) * rat(471774930742, 1000000000));

    // A: corridor pair
    let pa = lerp(&v[3], &v[4], &rat(4, 5));
    let mut arc_a: Vec<Pt> = vec![v[37].clone(), v[38].clone(), v[39].clone(), v[40].clone(), v[41].clone(), v[0].clone(), v[1].clone(), v[2].clone(), v[3].clone(), pa.clone()];
    let ok_a = report_arc("A (corridor pair v37, pA on side 3)", &arc_a, &glo2, &rho_lo2, (&v[1], &v[2], &v[3]));
    println!("A: midpoint of the chord strictly inside P: {}", inside(&v, &mid(&v[37], &pa)));
    // B: wall pair
    let qb = lerp(&v[36], &v[37], &rat(7, 8));
    let arc_b: Vec<Pt> = vec![qb.clone(), v[37].clone(), v[38].clone(), v[39].clone(), v[40].clone(), v[41].clone(), v[0].clone()];
    let ok_b = report_arc("B (wall pair qB on side 36, v0)", &arc_b, &glo2, &rho_lo2, (&v[38], &v[39], &v[40]));
    let mb = mid(&qb, &v[0]);
    println!("B: midpoint of the chord strictly inside P: {} ; on the boundary: {}", inside(&v, &mb), doorways::exact::bd2(&v, &mb).is_zero());
    // C: interlacing.  Boundary order: qB (side 36) < v37 < v0 (after the wrap) < pA (side 3).
    let cross_ch = segments_cross(&v[37], &pa, &qb, &v[0]);
    let du = d2(&qb, &pa);
    println!("C: arc A = [v37 -> pA] contains v0 and not qB; arc B = [qB -> v0] contains v37 and not pA: INTERLACED (by the side indices 36 < 37 <= 41 < 42 = 0 < 3)");
    println!("C: the chords [v37, pA] and [qB, v0] meet: {cross_ch}; |qB - pA|^2 = {:.3} (display) > GHI2: {}", f(&du), du > ghi2);
    println!("RESULT A ok {ok_a}; B ok {ok_b}; chords disjoint {}; union chord longer than g_mid {}", !cross_ch, du > ghi2);

    // D: cores
    let mut k1: Vec<Pt> = vec![pa.clone()];
    for i in 4..=37 { k1.push(v[i].clone()); }
    let mut k2: Vec<Pt> = vec![];
    for i in 0..=36 { k2.push(v[i].clone()); }
    k2.push(qb.clone());
    for (nm, k) in [("K1", &k1), ("K2", &k2)] {
        println!("{nm}: n = {}, simple {}, positively oriented {}", k.len(), is_simple(k), area2(k).is_positive());
        std::fs::write(format!("{out}/horn_core_{nm}.poly"), fmt_poly(k) + "\n").expect("write");
    }
    arc_a.clear();
    // cap edge of K1: from v37 (index 34) to pA (index 0): edge 34.  Cap edge of K2: from qB (index 37) to v0: edge 37.
    squares_report("K1", &k1, 34, &glo2);
    squares_report("K2", &k2, 37, &glo2);
    squares_report("P", &v, 41, &glo2);
}
fn e_ok() -> [usize; 4] { [0, 0, 1, 1] }
