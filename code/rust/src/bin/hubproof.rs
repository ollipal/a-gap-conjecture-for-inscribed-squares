//! Non-local inscribed squares in the hub families, for ALL m at once.
//!
//!   hubproof <family file> <m0> e0,e1,e2,e3 [--scan] [--controls PATH]
//!
//! Run from the directory code/; the family files are data/hub16.txt (H) and
//! data/rooms13.txt (P), copies of the files of the same names of the repository of [small].
//! Every run begins with a validation block: Sturm signs of polynomials with known roots, a
//! family with a square known by hand, and the two controls of results/hubproof/controls.txt
//! (run on the family H, file data/hub16.txt or --controls PATH).  A failed case stops the
//! program with exit code 1.
//!
//! The family file lists rows `x y dx dy`; corner i of the polygon is m*(x, y) + (dx, dy).
//! Everything is exact: polynomials in m with rational coefficients, and "f keeps one sign
//! on [m0, infinity)" is decided by f(m0) != 0 and a Sturm count of the roots in (m0, inf).
//!
//! Proved for every REAL m >= m0 (printed as PASS/FAIL per item):
//!   1. the polygon is simple: for every pair of non-adjacent sides, the two ends of one lie
//!      strictly on the same side of the line of the other (one of two polynomial products is
//!      positive on the ray); consecutive sides are never collinear;
//!   2. there is an inscribed square with corners c_k = z + R^k w on the four given sides
//!      (R = quarter turn), obtained by solving the 4x4 linear system with Cramer's rule:
//!      the determinant keeps one sign, w != 0, each corner lies strictly inside its side,
//!      and the corners are met in this order along the polygon (cyclic order);
//!   3. twice the area A2(m) of the polygon keeps one sign; rho^2 <= Area / pi < Area / 3;
//!   4. for a pair of neighbouring corners (a, b) and each of the two arcs between them, a
//!      vertex w of the polygon on that arc with 3 |w - a|^2 > Area for all m >= m0.
//!      Then reach(a, b) > rho: the square is non-local.
//! With --scan the smallest integer m0 for which everything passes is searched downwards.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

type Q = BigRational;
type P = Vec<Q>; // coefficients, low degree first

fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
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
fn pscale(a: &P, c: &Q) -> P { trim(a.iter().map(|x| x * c).collect()) }
fn pconst(c: Q) -> P { trim(vec![c]) }
fn peval(a: &P, x: &Q) -> Q { a.iter().rev().fold(Q::zero(), |acc, c| acc * x + c) }
fn pdiff(a: &P) -> P { trim(a.iter().enumerate().skip(1).map(|(i, c)| c * q(i as i64)).collect()) }
fn prem(a: &P, b: &P) -> P {
    let mut r = a.clone();
    while !r.is_empty() && r.len() >= b.len() {
        let f = r.last().unwrap() / b.last().unwrap();
        let s = r.len() - b.len();
        for (i, c) in b.iter().enumerate() { let t = c * &f; r[s + i] -= t }
        r.pop(); // the leading coefficient is now exactly zero
        r = trim(r);
    }
    r
}
fn sgn(x: &Q) -> i32 { if x.is_zero() { 0 } else if x.is_positive() { 1 } else { -1 } }
fn variations(s: &[i32]) -> usize {
    let v: Vec<i32> = s.iter().cloned().filter(|x| *x != 0).collect();
    v.windows(2).filter(|w| w[0] != w[1]).count()
}
/// Some(sign) if f has no zero on [m0, infinity), with that sign there; None otherwise
/// (also None for the zero polynomial).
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
    let roots = variations(&at0) as i64 - variations(&atinf) as i64;
    if roots == 0 { Some(s0) } else { None }
}

type V = (P, P);
fn vsub(a: &V, b: &V) -> V { (psub(&a.0, &b.0), psub(&a.1, &b.1)) }
fn cross(a: &V, b: &V) -> P { psub(&pmul(&a.0, &b.1), &pmul(&a.1, &b.0)) }
fn dot(a: &V, b: &V) -> P { padd(&pmul(&a.0, &b.0), &pmul(&a.1, &b.1)) }
fn orient(p: &V, r: &V, s: &V) -> P { cross(&vsub(r, p), &vsub(s, p)) }

fn det(m: &Vec<Vec<P>>) -> P {
    let n = m.len();
    if n == 1 { return m[0][0].clone() }
    let mut acc: P = vec![];
    for j in 0..n {
        if m[0][j].is_empty() { continue }
        let minor: Vec<Vec<P>> = (1..n).map(|i| (0..n).filter(|c| *c != j).map(|c| m[i][c].clone()).collect()).collect();
        let t = pmul(&m[0][j], &det(&minor));
        acc = if j % 2 == 0 { padd(&acc, &t) } else { psub(&acc, &t) };
    }
    acc
}
fn pstr(p: &P) -> String {
    if p.is_empty() { return "0".into() }
    p.iter().enumerate().filter(|(_, c)| !c.is_zero()).map(|(i, c)| if i == 0 { format!("{}", c) } else { format!("({})m^{}", c, i) }).collect::<Vec<_>>().join(" + ")
}

struct Report { ok: bool, lines: Vec<String> }
impl Report {
    fn item(&mut self, pass: bool, s: String) { if !pass { self.ok = false } self.lines.push(format!("  [{}] {}", if pass { "PASS" } else { "FAIL" }, s)) }
    fn note(&mut self, s: String) { self.lines.push(format!("         {}", s)) }
}

fn verify(vs: &[V], edges: &[usize; 4], m0: &Q) -> Report {
    let n = vs.len();
    let mut rep = Report { ok: true, lines: vec![] };
    // 1. simple
    let mut bad = vec![];
    for i in 0..n {
        let (p, r) = (&vs[i], &vs[(i + 1) % n]);
        let o = orient(&vs[(i + n - 1) % n], p, r);
        if sign_on_ray(&o, m0).is_none() { bad.push(format!("corner {} straight or reversing for some m", i)) }
        for j in (i + 2)..n {
            if (j + 1) % n == i { continue }
            let (s, t) = (&vs[j], &vs[(j + 1) % n]);
            let a = pmul(&orient(p, r, s), &orient(p, r, t));
            let b = pmul(&orient(s, t, p), &orient(s, t, r));
            if sign_on_ray(&a, m0) != Some(1) && sign_on_ray(&b, m0) != Some(1) { bad.push(format!("sides {} and {} not separated by one fixed line test", i, j)) }
        }
    }
    rep.item(bad.is_empty(), format!("1. simple for every real m >= m0 ({} pairs of non-adjacent sides, {} corners){}", n * (n - 3) / 2, n, if bad.is_empty() { String::new() } else { format!(": {}", bad.join("; ")) }));
    // 3. area
    let mut a2: P = vec![];
    for i in 0..n { a2 = padd(&a2, &cross(&vs[i], &vs[(i + 1) % n])) }
    let sa = sign_on_ray(&a2, m0);
    rep.item(sa.is_some(), format!("3. twice the signed area A2(m) = {} keeps sign {:?}", pstr(&a2), sa));
    let area = pscale(&a2, &(q(sa.unwrap_or(1) as i64) / q(2))); // Area(m) > 0
    // 2. square, both orientations of the quarter turn
    let mut best: Option<Report> = None;
    for sigma in [1i64, -1] {
        let mut r2 = Report { ok: true, lines: vec![] };
        // unknowns zx, zy, wx, wy; corner k = z + M_k w
        let mk = |k: usize| -> [[i64; 2]; 2] {
            match (k, sigma) { (0, _) => [[1, 0], [0, 1]], (2, _) => [[-1, 0], [0, -1]], (1, 1) | (3, -1) => [[0, -1], [1, 0]], _ => [[0, 1], [-1, 0]] }
        };
        let pk: Vec<&V> = edges.iter().map(|e| &vs[*e]).collect();
        let dk: Vec<V> = edges.iter().map(|e| vsub(&vs[(*e + 1) % n], &vs[*e])).collect();
        let mut a: Vec<Vec<P>> = vec![];
        let mut rhs: Vec<P> = vec![];
        for k in 0..4 {
            let m = mk(k);
            let (dx, dy) = (&dk[k].0, &dk[k].1);
            let c = |a0: i64, a1: i64| psub(&pscale(dy, &q(a0)), &pscale(dx, &q(a1)));
            a.push(vec![dy.clone(), pneg(dx), c(m[0][0], m[1][0]), c(m[0][1], m[1][1])]);
            rhs.push(cross(pk[k], &dk[k]));
        }
        let den = det(&a);
        let sd = sign_on_ray(&den, m0);
        r2.item(sd.is_some(), format!("2a. determinant of the system (degree {}) keeps sign {:?}", den.len().saturating_sub(1), sd));
        if sd.is_none() { if best.is_none() { best = Some(r2) } continue }
        let sd = sd.unwrap();
        let sol: Vec<P> = (0..4).map(|i| { let mut b = a.clone(); for k in 0..4 { b[k][i] = rhs[k].clone() } det(&b) }).collect();
        let (zx, zy, wx, wy) = (&sol[0], &sol[1], &sol[2], &sol[3]);
        let w2 = padd(&pmul(wx, wx), &pmul(wy, wy));
        r2.item(sign_on_ray(&w2, m0) == Some(1), "2b. the square does not degenerate (|w|^2 > 0)".into());
        // side^2 = 2 |w|^2 / den^2 ; constant?
        let d2 = pmul(&den, &den);
        let side2_m0 = q(2) * peval(&w2, m0) / peval(&d2, m0);
        let constant = psub(&pscale(&w2, &q(2)), &pscale(&d2, &side2_m0)).is_empty();
        r2.note(format!("side^2 at m0 = {}{}", side2_m0, if constant { "  (identically: the side does not depend on m)" } else { "  (depends on m)" }));
        let corner: Vec<V> = (0..4).map(|k| { let m = mk(k);
            (padd(zx, &padd(&pscale(wx, &q(m[0][0])), &pscale(wy, &q(m[0][1])))), padd(zy, &padd(&pscale(wx, &q(m[1][0])), &pscale(wy, &q(m[1][1])))))
        }).collect(); // numerators; true corner = corner / den
        // parameters along the sides
        let mut tn: Vec<P> = vec![];
        let mut inside = true;
        for k in 0..4 {
            let pd = (pmul(&pk[k].0, &den), pmul(&pk[k].1, &den));
            let nk = dot(&vsub(&corner[k], &pd), &dk[k]);
            let dd = dot(&dk[k], &dk[k]);
            let lo = sign_on_ray(&nk, m0) == Some(sd);
            let hi = sign_on_ray(&psub(&nk, &pmul(&dd, &den)), m0) == Some(-sd);
            if !(lo && hi) { inside = false }
            tn.push(pmul(&nk, &pconst(Q::one())));
            let _ = dd;
        }
        r2.item(inside, format!("2c. each corner lies strictly inside its side {:?}", edges));
        // cyclic order
        let mut cyc = true;
        let mut wraps = 0;
        for k in 0..4 {
            let (e, f) = (edges[k], edges[(k + 1) % 4]);
            if e == f {
                // same side: parameter must increase, unless this is the wrap-around
                let dd = dot(&dk[k], &dk[k]);
                let _ = dd;
                let diff = psub(&tn[(k + 1) % 4], &tn[k]);
                match sign_on_ray(&diff, m0) { Some(s) if s == sd => {}, Some(_) => wraps += 1, None => cyc = false }
            } else if f < e { wraps += 1 }
        }
        if wraps != 1 { cyc = false }
        r2.item(cyc, "2d. the corners are met in this order along the polygon (cyclic order)".into());
        // 4. reach
        let mut pairs_ok = vec![];
        for k in 0..4 {
            for swap in [false, true] {
                let (ia, ib) = if swap { ((k + 1) % 4, k) } else { (k, (k + 1) % 4) };
                let (ea, eb) = (edges[k], edges[(k + 1) % 4]);
                // forward arc from corner k to corner k+1: vertices ea+1 ..= eb ; other arc: eb+1 ..= ea
                let fwd: Vec<usize> = if ea == eb { if sign_on_ray(&psub(&tn[(k + 1) % 4], &tn[k]), m0) == Some(sd) { vec![] } else { (1..=n).map(|i| (ea + i) % n).collect() } } else { let mut v = vec![]; let mut i = (ea + 1) % n; loop { v.push(i); if i == eb { break } i = (i + 1) % n } v };
                let back: Vec<usize> = (0..n).filter(|i| !fwd.contains(i)).collect();
                let far = |arc: &Vec<usize>| -> Option<usize> {
                    arc.iter().cloned().find(|w| {
                        let wd = (pmul(&vs[*w].0, &den), pmul(&vs[*w].1, &den));
                        let d = vsub(&wd, &corner[ia]);
                        let g = psub(&pscale(&dot(&d, &d), &q(3)), &pmul(&area, &d2));
                        sign_on_ray(&g, m0) == Some(1)
                    })
                };
                if let (Some(w1), Some(w2)) = (far(&fwd), far(&back)) {
                    pairs_ok.push(format!("a = corner on side {}, b = corner on side {}: vertex {} on one arc and vertex {} on the other satisfy 3|w - a|^2 > Area", edges[ia], edges[ib], w1, w2));
                }
            }
        }
        r2.item(!pairs_ok.is_empty(), format!("4. neighbouring corners (a, b) with reach(a, b) > sqrt(Area/3) > rho: {} ordered pairs", pairs_ok.len()));
        for s in &pairs_ok { r2.note(s.clone()) }
        // corners at m0 for the record
        let dv = peval(&den, m0);
        let cs: Vec<String> = corner.iter().map(|c| format!("({}, {})", peval(&c.0, m0) / &dv, peval(&c.1, m0) / &dv)).collect();
        r2.note(format!("corners at m = m0: {}", cs.join("  ")));
        let better = best.as_ref().map_or(true, |b| !b.ok && r2.ok);
        if better { best = Some(r2) }
    }
    let b = best.unwrap();
    if !b.ok { rep.ok = false }
    rep.lines.extend(b.lines);
    rep
}

fn read_family(path: &str) -> Result<Vec<V>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut vs: Vec<V> = vec![];
    for l in text.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        let t: Vec<i64> = l.split_whitespace().map(|x| x.parse().expect("integer")).collect();
        vs.push((trim(vec![q(t[2]), q(t[0])]), trim(vec![q(t[3]), q(t[1])])));
    }
    Ok(vs)
}

/// Which items of a report pass, e.g. "1 3 2a 2b 2c" and which fail.
fn failed_items(rep: &Report) -> String {
    let f: Vec<&str> = rep.lines.iter().filter(|l| l.starts_with("  [FAIL]")).filter_map(|l| l.split_whitespace().nth(1)).map(|s| s.trim_end_matches('.')).collect();
    if f.is_empty() { "none".into() } else { f.join(" ") }
}

/// Validation, printed before every proof.  `hub` is the file of the family H (the two
/// controls of results/hubproof/controls.txt are run on it).
fn validation(hub: &str) {
    use doorways::selfcheck::Checks;
    let mut c = Checks::new("hubproof");
    let poly = |co: &[i64]| -> P { trim(co.iter().map(|x| q(*x)).collect()) };
    let show = |s: Option<i32>| match s { Some(1) => "sign +".to_string(), Some(-1) => "sign -".to_string(), _ => "undecided".to_string() };
    // Sturm: signs on a ray, polynomials with roots known by sight
    c.eq("sign on [3, inf) of (m - 1)(m - 2) = m^2 - 3m + 2 (both roots below 3)", "sign +".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(3))));
    c.eq("sign on [6, inf) of 5 - m (root 5 below 6)", "sign -".to_string(), show(sign_on_ray(&poly(&[5, -1]), &q(6))));
    c.eq("sign on [0, inf) of m^2 + 1 (no real root)", "sign +".to_string(), show(sign_on_ray(&poly(&[1, 0, 1]), &q(0))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 1)(m - 2) (two roots on the ray: no constant sign)", "undecided".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(0))));
    c.eq("NEGATIVE sign on [3, inf) of (m - 3)^2 (zero at the start of the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[9, -6, 1]), &q(3))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 4)^2 (double root on the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[16, -8, 1]), &q(0))));
    // A family with a square known by hand: the right triangle m (0,0), m (4,0), m (0,3).  Its
    // square on the hypotenuse has side 60 m / 37 and corners on sides 0, 1, 1, 2; the corner a
    // on side 0 is at distance 100 m / 37 from the corner (4m, 0) and at distance
    // > 3 m from (0, 3m), and 3 (100/37)^2 > 6 = Area / m^2, so every item passes.
    let lin = |x: i64, y: i64| -> V { (trim(vec![q(0), q(x)]), trim(vec![q(0), q(y)])) };
    let tri = vec![lin(0, 0), lin(4, 0), lin(0, 3)];
    let rep = verify(&tri, &[0, 1, 1, 2], &q(1));
    let side = rep.lines.iter().find(|l| l.contains("side^2 at m0")).cloned().unwrap_or_default();
    c.case("family m (0,0), m (4,0), m (0,3), sides 0,1,1,2, m >= 1 (the square on the hypotenuse of the 3-4-5 triangle, side 60 m / 37)", "all items pass, side^2 at m0 = 3600/1369 (depends on m)",
        &format!("failed items: {}; {}", failed_items(&rep), side.trim()), rep.ok && side.contains("= 3600/1369 ") && side.contains("depends on m"));
    // NEGATIVE: the unit square scaled by m: squares on sides 0,1,2,3 form a sliding family, the
    // system is singular and no square may be reported.
    let sq = vec![lin(0, 0), lin(1, 0), lin(1, 1), lin(0, 1)];
    let rep = verify(&sq, &[0, 1, 2, 3], &q(1));
    c.case("NEGATIVE family m (unit square), sides 0,1,2,3 (a sliding family of squares: singular system, must fail item 2a)", "failed items: 2a", &format!("failed items: {}", failed_items(&rep)), !rep.ok && failed_items(&rep) == "2a");
    // The two controls of results/hubproof/controls.txt, on the family H.
    match read_family(hub) {
        Ok(h) => {
            let rep = verify(&h, &[0, 0, 2, 1], &q(12711));
            c.case(&format!("NEGATIVE control 1 of results/hubproof/controls.txt: {hub}, a local square, sides 0,0,2,1, m0 = 12711 (must fail item 4)"), "failed items: 2d 4", &format!("failed items: {}", failed_items(&rep)), !rep.ok && failed_items(&rep) == "2d 4");
            let rep = verify(&h, &[0, 6, 11, 12], &q(135));
            c.case(&format!("NEGATIVE control 2 of results/hubproof/controls.txt: {hub}, wrong sides 0,6,11,12, m0 = 135 (must fail item 2c)"), "failed items: 2c", &format!("failed items: {}", failed_items(&rep)), !rep.ok && failed_items(&rep) == "2c");
        }
        Err(e) => c.case("controls of results/hubproof/controls.txt on the family H", "the file of the family H (option --controls PATH)", &format!("not readable: {e}"), false),
    }
    c.finish();
}

fn main() {
    let mut a: Vec<String> = std::env::args().collect();
    // --controls PATH: the file of the family H for the two controls (default data/hub16.txt,
    // relative to the directory code/, from which the program is run)
    let mut hub = "data/hub16.txt".to_string();
    if let Some(k) = a.iter().position(|x| x == "--controls") {
        if k + 1 < a.len() { hub = a[k + 1].clone(); a.drain(k..k + 2); }
    }
    if a.len() < 4 { eprintln!("usage: hubproof <family file> <m0> e0,e1,e2,e3 [--scan] [--controls data/hub16.txt]   (run from the directory code/; family files data/hub16.txt, data/rooms13.txt)"); std::process::exit(2) }
    validation(&hub);
    let vs = match read_family(&a[1]) { Ok(v) => v, Err(e) => { println!("ERROR family file {e}"); std::process::exit(1) } };
    let m0: i64 = a[2].parse().expect("m0");
    let e: Vec<usize> = a[3].split(',').map(|x| x.parse().expect("side")).collect();
    let edges = [e[0], e[1], e[2], e[3]];
    println!("hubproof: family {} ({} corners), sides {:?}", a[1], vs.len(), edges);
    println!("exact rational arithmetic; signs on [m0, infinity) by Sturm sequences");
    let rep = verify(&vs, &edges, &q(m0));
    println!("m0 = {}", m0);
    for l in &rep.lines { println!("{}", l) }
    println!("{}", if rep.ok { format!("ALL ITEMS PASS: for every real m >= {} the polygon is simple and has a non-local inscribed square on sides {:?}", m0, edges) } else { "SOME ITEM FAILS".into() });
    if a.iter().any(|x| x == "--scan") {
        let mut least = None;
        let mut m = m0;
        while m >= 1 { if verify(&vs, &edges, &q(m)).ok { least = Some(m); m -= 1 } else { break } }
        match least { Some(l) => println!("scan: everything passes for every integer start m0 from {} to {}; fails at m0 = {}", l, m0, l - 1), None => println!("scan: fails already at m0 = {}", m0) }
    }
}
