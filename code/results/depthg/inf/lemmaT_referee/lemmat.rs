//! lemmat (referee's checker, 2026-12-01): an EXACT check of the hypothesis of Lemma T on a polygon.
//!
//! Lemma T: three points in a closed disc of radius R with pairwise distances >= g give R >= g/sqrt3.
//! Checked here, for a polygon P with rational corners, all in rational arithmetic:
//!   (a) three corners A, B, C of P; their circumcentre c (rational) and R^2 = |c - A|^2 (rational);
//!   (b) dist(c, P)^2 == R^2 EXACTLY (so the open disc B(c, R) misses P and A, B, C are nearest points);
//!   (c) c lies in the closed region of an inscribed square that is cyclic (exact order test);
//!   (d) every two of A, B, C are a counted pair: max(reach(a,b), reach(b,a))^2 >= rho_hi^2, rho_hi a
//!       PROVED upper bound of the inradius (exact::enclose_rho, relative width 1e-5).
//! If (a)-(d) hold then delta(P) >= R (by (b), (c)) and R >= g/sqrt3 (by (d) and Lemma T), with eta = 0.
//! Floats only PROPOSE the triples (a prefilter); every statement printed as EXACT is decided on rationals.
//! A triple the prefilter misses is merely not reported: the output is an existence statement.
//! The list of squares is used only for (c); its completeness (sliding families) is printed, not needed.
//! Routines on_edge, order_cyclic, in_closed_square, arc_maxima, reach2 are copied from depthinf.rs.
//!
//!   lemmat <file of name|poly lines>      (validation is printed first; nothing is printed if it fails)
use doorways::exact::{bd2, enclose_rho, f, inscribed_squares, is_simple, parse_poly, sqrt_down, sqrt_up, Pt, Q, Square};
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn on_edge(v: &[Pt], e: usize, c: &Pt) -> Option<Q> {
    let n = v.len();
    let (a, b) = (&v[e], &v[(e + 1) % n]);
    let (d, w) = (sub(b, a), sub(c, a));
    if !(&d.0 * &w.1 - &d.1 * &w.0).is_zero() { return None }
    let t = (&d.0 * &w.0 + &d.1 * &w.1) / (&d.0 * &d.0 + &d.1 * &d.1);
    if t.is_negative() || t > Q::one() { None } else { Some(t) }
}
fn position(v: &[Pt], s: &Square, j: usize) -> Option<(usize, Q)> {
    let t = on_edge(v, s.edges[j], &s.corners[j])?;
    Some(if t == Q::one() { ((s.edges[j] + 1) % v.len(), Q::zero()) } else { (s.edges[j], t) })
}
fn order_cyclic(p: &[(usize, Q)]) -> Option<bool> {
    for i in 0..4 { for j in i + 1..4 { if p[i] == p[j] { return None } } }
    let asc = (0..4).filter(|&j| p[j] < p[(j + 1) % 4]).count();
    Some(asc == 3 || asc == 1)
}
fn cyclic(v: &[Pt], s: &Square) -> Option<bool> {
    let p: Option<Vec<(usize, Q)>> = (0..4).map(|j| position(v, s, j)).collect();
    order_cyclic(&p?)
}
fn in_closed_square(c: &[Pt; 4], p: &Pt) -> bool {
    let dot = |a: &Pt, b: &Pt| &a.0 * &b.0 + &a.1 * &b.1;
    let (e1, e2, d) = (sub(&c[1], &c[0]), sub(&c[3], &c[0]), sub(p, &c[0]));
    let (a, b, l) = (dot(&d, &e1), dot(&d, &e2), dot(&e1, &e1));
    !a.is_negative() && !b.is_negative() && a <= l && b <= l
}
/// corners i and j (i != j): squared reach from v[i], = min over the two arcs of the largest squared distance from v[i]
fn reach2v(v: &[Pt], i: usize, j: usize) -> Q {
    let n = v.len();
    let a = &v[i];
    let ab = d2(a, &v[j]);
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], a)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], a)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    fw.max(ab.clone()).min(bw.max(ab))
}
fn circum(a: &Pt, b: &Pt, c: &Pt) -> Option<Pt> {
    let d = q(2) * (&a.0 * (&b.1 - &c.1) + &b.0 * (&c.1 - &a.1) + &c.0 * (&a.1 - &b.1));
    if d.is_zero() { return None }
    let (a2, b2, c2) = (&a.0 * &a.0 + &a.1 * &a.1, &b.0 * &b.0 + &b.1 * &b.1, &c.0 * &c.0 + &c.1 * &c.1);
    let ux = (&a2 * (&b.1 - &c.1) + &b2 * (&c.1 - &a.1) + &c2 * (&a.1 - &b.1)) / &d;
    let uy = (&a2 * (&c.0 - &b.0) + &b2 * (&a.0 - &c.0) + &c2 * (&b.0 - &a.0)) / &d;
    Some((ux, uy))
}
fn dec(x: &Q, d: usize, up: bool) -> String {
    let s = num_traits::pow(num_bigint::BigInt::from(10), d);
    let y = x * Q::from_integer(s.clone());
    let n = if up { y.ceil().to_integer() } else { y.floor().to_integer() };
    let neg = n.is_negative();
    let a = n.abs();
    let (ip, fp_) = (&a / &s, &a % &s);
    format!("{}{}.{:0>width$}", if neg { "-" } else { "" }, ip, fp_.to_string(), width = d)
}
struct Hit { tri: [usize; 3], c: Pt, r2: Q, empty: bool, squares: Vec<usize>, counted: [i8; 3], d2s: [Q; 3] }
struct Out { n: usize, nsq: usize, fam: usize, ncyc: usize, rho_lo: Q, rho_hi: Q, proposals: usize, hits: Vec<Hit> }
/// every triple of corners proposed by the float prefilter, with the exact verdicts (a)-(d)
fn check(v: &[Pt]) -> Result<Out, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    let n = v.len();
    let res = inscribed_squares(v);
    let cyc: Vec<Option<bool>> = res.squares.iter().map(|s| cyclic(v, s)).collect();
    let eps = Q::new(1.into(), 100_000.into());
    let lo2 = enclose_rho(v, &eps, 20_000_000)?;
    let (rho_lo, rho_hi) = (sqrt_down(&lo2), sqrt_up(&lo2) * (Q::one() + &eps));
    let (rho_lo2, rho_hi2) = (&rho_lo * &rho_lo, &rho_hi * &rho_hi);
    // float prefilter (a PROPOSAL only)
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let fbd = |p: (f64, f64)| -> f64 {
        let mut best = f64::INFINITY;
        for i in 0..n {
            let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
            let (dx, dy) = (bx - ax, by - ay);
            let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
            best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
        }
        best
    };
    let mut hits = Vec::new();
    let mut proposals = 0;
    for i in 0..n { for j in i + 1..n { for k in j + 1..n {
        let (a, b, c) = (vf[i], vf[j], vf[k]);
        let d = 2.0 * (a.0 * (b.1 - c.1) + b.0 * (c.1 - a.1) + c.0 * (a.1 - b.1));
        if d.abs() < 1e-12 { continue }
        let (a2, b2, c2) = (a.0 * a.0 + a.1 * a.1, b.0 * b.0 + b.1 * b.1, c.0 * c.0 + c.1 * c.1);
        let u = ((a2 * (b.1 - c.1) + b2 * (c.1 - a.1) + c2 * (a.1 - b.1)) / d, (a2 * (c.0 - b.0) + b2 * (a.0 - c.0) + c2 * (b.0 - a.0)) / d);
        let r = (u.0 - a.0).hypot(u.1 - a.1);
        if (fbd(u) - r).abs() > 1e-6 * r { continue }
        proposals += 1;
        // exact from here on
        let Some(cc) = circum(&v[i], &v[j], &v[k]) else { continue };
        let r2 = d2(&cc, &v[i]);
        let empty = bd2(v, &cc) == r2;
        let squares: Vec<usize> = (0..res.squares.len()).filter(|&s| cyc[s] == Some(true) && in_closed_square(&res.squares[s].corners, &cc)).collect();
        let st = |x: usize, y: usize| -> i8 { let r = reach2v(v, x, y).max(reach2v(v, y, x)); if r >= rho_hi2 { 1 } else if r < rho_lo2 { -1 } else { 0 } };
        hits.push(Hit { tri: [i, j, k], c: cc, r2, empty, squares, counted: [st(i, j), st(j, k), st(i, k)], d2s: [d2(&v[i], &v[j]), d2(&v[j], &v[k]), d2(&v[i], &v[k])] });
    } } }
    Ok(Out { n, nsq: res.squares.len(), fam: res.families.len(), ncyc: cyc.iter().filter(|x| **x == Some(true)).count(), rho_lo, rho_hi, proposals, hits })
}
impl Hit { fn certified(&self) -> bool { self.empty && !self.squares.is_empty() && self.counted.iter().all(|x| *x == 1) } }
fn report(name: &str, v: &[Pt]) {
    println!("POLYGON {name}");
    let o = match check(v) { Ok(o) => o, Err(e) => { println!("  UNDECIDED: {e}"); return } };
    println!("  corners {}  inscribed squares {} (exact)  sliding families {}  cyclic {} (exact)  rho in [{}, {}] (PROVED)", o.n, o.nsq, o.fam, o.ncyc, dec(&o.rho_lo, 6, false), dec(&o.rho_hi, 6, true));
    println!("  triples proposed by the float prefilter: {}", o.proposals);
    let w = |x: i8| match x { 1 => "counted (reach >= rho proved)", -1 => "NOT counted (reach < rho proved)", _ => "UNDECIDED" };
    let mut best: Option<&Hit> = None;
    for h in &o.hits {
        let r_lo = sqrt_down(&h.r2);
        let side = |x: &Q| dec(&sqrt_down(x), 6, false);
        println!("  triple v{}, v{}, v{}: circumcentre ({}, {}) (rounded down; exact rational inside), R >= {}; dist(c, P)^2 == R^2 exactly: {}; c in closed cyclic squares {:?} (exact); |AB| >= {} {}, |BC| >= {} {}, |AC| >= {} {}  => {}",
            h.tri[0], h.tri[1], h.tri[2], dec(&h.c.0, 9, false), dec(&h.c.1, 9, false), dec(&r_lo, 9, false), h.empty, h.squares,
            side(&h.d2s[0]), w(h.counted[0]), side(&h.d2s[1]), w(h.counted[1]), side(&h.d2s[2]), w(h.counted[2]),
            if h.certified() { "HYPOTHESIS OF LEMMA T CERTIFIED with eta = 0" } else { "not a certificate" });
        if h.certified() && best.map_or(true, |b| h.r2 > b.r2) { best = Some(h) }
    }
    match best {
        Some(h) => {
            // consequences, exact: delta >= R; g <= min side (each pair is counted); R >= g/sqrt3 is Lemma T, and the
            // stronger exact fact 3 R^2 >= (min side)^2 is checked on the rationals as a test of the lemma itself
            let m = h.d2s.iter().cloned().min().unwrap_or_else(Q::zero);
            let big = h.d2s.iter().cloned().max().unwrap_or_else(Q::zero);
            println!("  RESULT {name}: CERTIFIED.  delta >= R >= {} (corners v{}, v{}, v{}); g <= shortest side <= {}; 3 R^2 >= (shortest side)^2 exactly: {}; R / shortest side >= {}; longest side / shortest side <= {}",
                dec(&sqrt_down(&h.r2), 9, false), h.tri[0], h.tri[1], h.tri[2], dec(&sqrt_up(&m), 6, true), q(3) * &h.r2 >= m, dec(&(sqrt_down(&h.r2) / sqrt_up(&m)), 5, false), dec(&(sqrt_up(&big) / sqrt_down(&m)), 5, true));
        }
        None => println!("  RESULT {name}: NO certified triple (UNDECIDED: the prefilter proposes, it does not exclude)"),
    }
}
fn validate() -> bool {
    let mut ok = true;
    let mut say = |c: bool, t: String| { println!("VALIDATION {}: {t}", if c { "ok  " } else { "FAIL" }); ok &= c };
    // 1. circumcentre by hand: (0,0),(4,0),(0,3) -> (2, 3/2), R^2 = 25/4
    let t = parse_poly("0,0;4,0;0,3").unwrap_or_default();
    let c = circum(&t[0], &t[1], &t[2]);
    say(c == Some((q(2), Q::new(3.into(), 2.into()))) && c.as_ref().map(|c| d2(c, &t[0])) == Some(Q::new(25.into(), 4.into())), "circumcentre of (0,0),(4,0),(0,3) is (2, 3/2), R^2 = 25/4".into());
    // 2. NEGATIVE: the unit square.  Any three corners have circumcentre (1/2,1/2), R^2 = 1/2, but dist^2 = 1/4: not empty.
    let sq = parse_poly("0,0;1,0;1,1;0,1").unwrap_or_default();
    let c = circum(&sq[0], &sq[1], &sq[2]).unwrap_or_default();
    say(c == (Q::new(1.into(), 2.into()), Q::new(1.into(), 2.into())) && bd2(&sq, &c) == Q::new(1.into(), 4.into()) && d2(&c, &sq[0]) == Q::new(1.into(), 2.into()), "NEGATIVE unit square: circumcentre (1/2,1/2), R^2 = 1/2, dist^2 = 1/4, so 'dist^2 == R^2' is false".into());
    let o = check(&sq);
    say(o.as_ref().map_or(false, |o| o.hits.iter().all(|h| !h.certified())), format!("NEGATIVE unit square through the whole checker: no triple certified ({} proposed)", o.as_ref().map_or(0, |o| o.proposals)));
    // 3. NEGATIVE for 'counted': rectangle 4 x 3 with an extra corner (1,0): rho = 3/2; reach((0,0),(1,0)) = 1 < rho; reach((0,0),(4,0)) = 4 >= rho
    let r = parse_poly("0,0;1,0;4,0;4,3;0,3").unwrap_or_default();
    say(reach2v(&r, 0, 1) == q(1) && reach2v(&r, 1, 0) == q(1) && reach2v(&r, 0, 2) == q(16) && reach2v(&r, 0, 3) == q(25) && reach2v(&r, 3, 0) == q(25) && reach2v(&r, 2, 4) == q(25),
        "reach^2 by hand on the rectangle with corners (0,0),(1,0),(4,0),(4,3),(0,3): 1, 1, 16, 25, 25, 25 (the pair (0,0),(1,0) has reach 1 < rho = 3/2: not counted)".into());
    // 4. POSITIVE: the integer 41-gon.  Filed: 7 squares, 3 cyclic, the largest square (side^2 = 184609714) is empty,
    //    its centre (-29, 2943) is at dist^2 = side^2/2 = 92304857 from the polygon; delta/g = 1/sqrt2.
    let g = parse_poly(include_str!("gon41.txt").trim()).unwrap_or_default();
    match check(&g) {
        Ok(o) => {
            let want_c = (q(-29), q(2943));
            let good: Vec<&Hit> = o.hits.iter().filter(|h| h.c == want_c && h.r2 == q(92_304_857) && h.certified()).collect();
            say(o.nsq == 7 && o.fam == 0 && o.ncyc == 3, format!("integer 41-gon: squares {} families {} cyclic {} (filed 7, 0, 3)", o.nsq, o.fam, o.ncyc));
            say(!good.is_empty(), format!("POSITIVE integer 41-gon: {} certified triple(s) with circumcentre (-29, 2943) and R^2 = 92304857 = side^2/2 exactly (filed: the empty square)", good.len()));
            say(good.iter().all(|h| h.squares.contains(&0)) && good.iter().all(|h| q(3) * &h.r2 >= h.d2s.iter().cloned().min().unwrap_or_else(Q::zero)), "integer 41-gon: the centre lies in cyclic square #0, and 3 R^2 >= (shortest side)^2".into());
        }
        Err(e) => say(false, format!("integer 41-gon: {e}")),
    }
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    ok
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if !validate() { println!("validation failed: no output"); std::process::exit(1) }
    let Some(file) = a.first() else { return };
    let text = std::fs::read_to_string(file).unwrap_or_default();
    for line in text.lines().filter(|l| l.contains(';')) {
        let (name, poly) = line.rsplit_once('|').unwrap_or(("polygon", line));
        match parse_poly(poly.trim()) { Ok(v) => report(name.trim(), &v), Err(e) => println!("POLYGON {name}\n  UNDECIDED: {e}") }
    }
}
