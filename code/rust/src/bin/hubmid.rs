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

struct Report { ok: bool, lines: Vec<String>, data: Option<(Vec<V>, P, Vec<(usize, Vec<usize>, Vec<usize>)>)> }
impl Report {
    fn item(&mut self, pass: bool, s: String) { if !pass { self.ok = false } self.lines.push(format!("  [{}] {}", if pass { "PASS" } else { "FAIL" }, s)) }
    fn note(&mut self, s: String) { self.lines.push(format!("         {}", s)) }
}

fn verify(vs: &[V], edges: &[usize; 4], m0: &Q) -> Report {
    let n = vs.len();
    let mut rep = Report { ok: true, lines: vec![], data: None };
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
        let mut r2 = Report { ok: true, lines: vec![], data: None };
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
        // 4. reach (as hubproof, kept for the validation) and 4m. midpoint reach
        let mut pairs_ok = vec![];
        let mut mid_ok = vec![];
        let mut arcs_all = vec![];
        for k in 0..4 {
            let (ea, eb) = (edges[k], edges[(k + 1) % 4]);
            let fwd: Vec<usize> = if ea == eb { if sign_on_ray(&psub(&tn[(k + 1) % 4], &tn[k]), m0) == Some(sd) { vec![] } else { (1..=n).map(|i| (ea + i) % n).collect() } } else { let mut v = vec![]; let mut i = (ea + 1) % n; loop { v.push(i); if i == eb { break } i = (i + 1) % n } v };
            let back: Vec<usize> = (0..n).filter(|i| !fwd.contains(i)).collect();
            arcs_all.push((k, fwd.clone(), back.clone()));
            let far_from = |arc: &Vec<usize>, cen: &V, scale: &Q| -> Option<usize> {
                // cen / (scale * den) is the centre; test 3 |w - centre|^2 > Area
                arc.iter().cloned().find(|w| {
                    let wd = (pscale(&pmul(&vs[*w].0, &den), scale), pscale(&pmul(&vs[*w].1, &den), scale));
                    let d = vsub(&wd, cen);
                    let g = psub(&pscale(&dot(&d, &d), &q(3)), &pscale(&pmul(&area, &d2), &(scale * scale)));
                    sign_on_ray(&g, m0) == Some(1)
                })
            };
            for swap in [false, true] {
                let (ia, ib) = if swap { ((k + 1) % 4, k) } else { (k, (k + 1) % 4) };
                if let (Some(w1), Some(w2)) = (far_from(&fwd, &corner[ia], &Q::one()), far_from(&back, &corner[ia], &Q::one())) {
                    pairs_ok.push(format!("a = corner on side {}, b = corner on side {}: vertex {} on one arc and vertex {} on the other satisfy 3|w - a|^2 > Area", edges[ia], edges[ib], w1, w2));
                }
            }
            // midpoint numerator: (c_k + c_{k+1}) = 2 den * midpoint, so use scale 2
            let mnum = (padd(&corner[k].0, &corner[(k + 1) % 4].0), padd(&corner[k].1, &corner[(k + 1) % 4].1));
            if let (Some(w1), Some(w2)) = (far_from(&fwd, &mnum, &q(2)), far_from(&back, &mnum, &q(2))) {
                mid_ok.push(format!("{{a, b}} = corners on sides {} and {}: vertex {} on one arc and vertex {} on the other satisfy 3|w - (a+b)/2|^2 > Area", ea, eb, w1, w2));
            }
        }
        r2.item(!pairs_ok.is_empty(), format!("4. neighbouring corners (a, b) with reach(a, b) > sqrt(Area/3) > rho: {} ordered pairs", pairs_ok.len()));
        for s in &pairs_ok { r2.note(s.clone()) }
        r2.item(!mid_ok.is_empty(), format!("4m. neighbouring corners {{a, b}} with reachm(a, b) > sqrt(Area/3) > rho: {} unordered pairs", mid_ok.len()));
        for s in &mid_ok { r2.note(s.clone()) }
        r2.data = Some((corner.clone(), den.clone(), arcs_all));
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
    rep.data = b.data;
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


/// Exact reachm(a, b)^2 for points a (inside side ia) and b (inside side ib), a polygon with
/// rational corners; a before b along side ia when ia == ib (then the forward arc has no vertex).
/// On a polygonal arc |x - mid|^2 is convex along each side, so its maximum is at a vertex of
/// the arc or at an end a, b (both at distance |a - b| / 2).
fn reachm2(poly: &[(Q, Q)], a: &(Q, Q), ia: usize, b: &(Q, Q), ib: usize) -> Q {
    let n = poly.len();
    let fwd: Vec<usize> = if ia == ib { vec![] } else { let mut v = vec![]; let mut i = (ia + 1) % n; loop { v.push(i); if i == ib { break } i = (i + 1) % n } v };
    let back: Vec<usize> = (0..n).filter(|i| !fwd.contains(i)).collect();
    let mx = (&a.0 + &b.0) / q(2); let my = (&a.1 + &b.1) / q(2);
    let end = ((&a.0 - &b.0) * (&a.0 - &b.0) + (&a.1 - &b.1) * (&a.1 - &b.1)) / q(4);
    let mut res: Option<Q> = None;
    for arc in [&fwd, &back] {
        let mut m = end.clone();
        for &w in arc.iter() { let d = (&poly[w].0 - &mx) * (&poly[w].0 - &mx) + (&poly[w].1 - &my) * (&poly[w].1 - &my); if d > m { m = d } }
        res = Some(match res { None => m, Some(r) => if m < r { m } else { r } });
    }
    res.unwrap()
}
/// The same by dense sampling of both arcs in floating point (independent check, proposes only).
fn reachm_float(poly: &[(f64, f64)], a: (f64, f64), ia: usize, b: (f64, f64), ib: usize) -> f64 {
    let n = poly.len();
    let mid = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
    let fwd: Vec<usize> = if ia == ib { vec![] } else { let mut v = vec![]; let mut i = (ia + 1) % n; loop { v.push(i); if i == ib { break } i = (i + 1) % n } v };
    let mut back = vec![]; let mut i = (ib + 1) % n; loop { back.push(i); if i == ia { break } i = (i + 1) % n }
    let path_max = |pts: Vec<(f64, f64)>| -> f64 {
        let mut mx: f64 = 0.0;
        for w in pts.windows(2) { for t in 0..=4000 { let s = t as f64 / 4000.0; let x = (w[0].0 + s * (w[1].0 - w[0].0), w[0].1 + s * (w[1].1 - w[0].1)); mx = mx.max(((x.0 - mid.0).powi(2) + (x.1 - mid.1).powi(2)).sqrt()) } }
        mx
    };
    let mut p1 = vec![a]; p1.extend(fwd.iter().map(|w| poly[*w])); p1.push(b);
    let mut p2 = vec![b]; p2.extend(back.iter().map(|w| poly[*w])); p2.push(a);
    path_max(p1).min(path_max(p2))
}
/// Exact values at one rational m: the polygon, its area, the side^2 of the square, and for each
/// pair of neighbouring corners reachm^2 (exact) and reachm by sampling (float).
fn at_m(vs: &[V], rep: &Report, edges: &[usize; 4], m: &Q) -> (Q, Q, Vec<(usize, usize, Q, f64)>) {
    let (corner, den, _) = rep.data.as_ref().expect("square data");
    let poly: Vec<(Q, Q)> = vs.iter().map(|v| (peval(&v.0, m), peval(&v.1, m))).collect();
    let n = poly.len();
    let mut a2 = Q::zero();
    for i in 0..n { a2 += &poly[i].0 * &poly[(i + 1) % n].1 - &poly[i].1 * &poly[(i + 1) % n].0 }
    let area = a2.abs() / q(2);
    let dv = peval(den, m);
    let c: Vec<(Q, Q)> = corner.iter().map(|x| (peval(&x.0, m) / &dv, peval(&x.1, m) / &dv)).collect();
    let side2 = (&c[1].0 - &c[0].0) * (&c[1].0 - &c[0].0) + (&c[1].1 - &c[0].1) * (&c[1].1 - &c[0].1);
    let pf: Vec<(f64, f64)> = poly.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let mut out = vec![];
    for k in 0..4 {
        let (ea, eb) = (edges[k], edges[(k + 1) % 4]);
        let (a, b) = (&c[k], &c[(k + 1) % 4]);
        out.push((ea, eb, reachm2(&poly, a, ea, b, eb), reachm_float(&pf, (f(&a.0), f(&a.1)), ea, (f(&b.0), f(&b.1)), eb)));
    }
    (area, side2, out)
}
fn f(x: &Q) -> f64 { use num_traits::ToPrimitive; x.to_f64().unwrap() }

/// Validation, printed before every proof.  `hub` is the file of the family H (the two
/// controls of results/hubproof/controls.txt are run on it).
fn validation(hub: &str, rooms: &str) {
    use doorways::selfcheck::Checks;
    let mut c = Checks::new("hubmid");
    let poly = |co: &[i64]| -> P { trim(co.iter().map(|x| q(*x)).collect()) };
    let show = |s: Option<i32>| match s { Some(1) => "sign +".to_string(), Some(-1) => "sign -".to_string(), _ => "undecided".to_string() };
    // Sturm: signs on a ray, polynomials with roots known by sight
    c.eq("sign on [3, inf) of (m - 1)(m - 2) = m^2 - 3m + 2 (both roots below 3)", "sign +".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(3))));
    c.eq("sign on [6, inf) of 5 - m (root 5 below 6)", "sign -".to_string(), show(sign_on_ray(&poly(&[5, -1]), &q(6))));
    c.eq("sign on [0, inf) of m^2 + 1 (no real root)", "sign +".to_string(), show(sign_on_ray(&poly(&[1, 0, 1]), &q(0))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 1)(m - 2) (two roots on the ray: no constant sign)", "undecided".to_string(), show(sign_on_ray(&poly(&[2, -3, 1]), &q(0))));
    c.eq("NEGATIVE sign on [3, inf) of (m - 3)^2 (zero at the start of the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[9, -6, 1]), &q(3))));
    c.eq("NEGATIVE sign on [0, inf) of (m - 4)^2 (double root on the ray)", "undecided".to_string(), show(sign_on_ray(&poly(&[16, -8, 1]), &q(0))));
    // reachm on hand cases.  Unit square, a = (1/2, 0) on side 0, b = (1/2, 1) on side 2: the
    // midpoint is the centre, each arc has two corners at squared distance 1/2: reachm^2 = 1/2.
    let us: Vec<(Q, Q)> = vec![(q(0), q(0)), (q(1), q(0)), (q(1), q(1)), (q(0), q(1))];
    let h = Q::new(1.into(), 2.into());
    c.eq("reachm^2 of the unit square, a = (1/2,0), b = (1/2,1) (by hand 1/2)", Q::new(1.into(), 2.into()), reachm2(&us, &(h.clone(), q(0)), 0, &(h.clone(), q(1)), 2));
    // NEGATIVE: a = (1/4,0), b = (3/4,0) on the same side: the short arc is the segment, reachm =
    // |a-b|/2 = 1/4 < rho = 1/2: not midpoint-admissible.
    let r = reachm2(&us, &(Q::new(1.into(), 4.into()), q(0)), 0, &(Q::new(3.into(), 4.into()), q(0)), 0);
    c.case("NEGATIVE reachm^2 of the unit square, a = (1/4,0), b = (3/4,0) (by hand 1/16 < rho^2 = 1/4: inadmissible)", "1/16, below 1/4", &format!("{}", r), r == Q::new(1.into(), 16.into()));
    // The family with a square known by hand: the right triangle m (0,0), m (4,0), m (0,3), its
    // square on the hypotenuse (side 60 m / 37, corners on sides 0, 1, 1, 2).  Items 1-4 as in
    // hubproof; item 4m is reported, not expected.
    let lin = |x: i64, y: i64| -> V { (trim(vec![q(0), q(x)]), trim(vec![q(0), q(y)])) };
    let tri = vec![lin(0, 0), lin(4, 0), lin(0, 3)];
    let rep = verify(&tri, &[0, 1, 1, 2], &q(1));
    let side = rep.lines.iter().find(|l| l.contains("side^2 at m0")).cloned().unwrap_or_default();
    let fi = failed_items(&rep);
    let fi_no4m: Vec<&str> = fi.split(' ').filter(|x| *x != "4m" && *x != "none").collect();
    c.case("family m (0,0), m (4,0), m (0,3), sides 0,1,1,2, m >= 1 (hubproof's hand case, side 60 m / 37)", "items 1-4 pass, side^2 at m0 = 3600/1369",
        &format!("failed items: {}; {}", fi, side.trim()), fi_no4m.is_empty() && side.contains("= 3600/1369 "));
    // exact reachm at m = 1 against dense float sampling (independent check of the vertex rule)
    let (_, _, pr) = at_m(&tri, &rep, &[0, 1, 1, 2], &q(1));
    let worst = pr.iter().map(|(_, _, e, fl)| (f(e).sqrt() - fl).abs()).fold(0.0, f64::max);
    c.case("triangle m = 1: exact reachm of the 4 neighbouring pairs vs sampling of the arcs (floating point)", "agree within 1e-6", &format!("max difference {:.2e}", worst), worst < 1e-6);
    let sq = vec![lin(0, 0), lin(1, 0), lin(1, 1), lin(0, 1)];
    let rep = verify(&sq, &[0, 1, 2, 3], &q(1));
    c.case("NEGATIVE family m (unit square), sides 0,1,2,3 (sliding family: singular system, must fail item 2a)", "failed items: 2a", &format!("failed items: {}", failed_items(&rep)), !rep.ok && failed_items(&rep) == "2a");
    match (read_family(hub), read_family(rooms)) {
        (Ok(hv), Ok(pv)) => {
            let rep = verify(&hv, &[0, 0, 2, 1], &q(12711));
            c.case("NEGATIVE control 1 of results/hubproof/controls.txt: H, local square, sides 0,0,2,1, m0 = 12711 (must fail items 4 and 4m)", "failed items: 2d 4 4m", &format!("failed items: {}", failed_items(&rep)), !rep.ok && failed_items(&rep) == "2d 4 4m");
            // reproduce hubproof (results/hubproof/H_all_m_from28.txt, P_all_m_from6.txt)
            let hr = verify(&hv, &[0, 6, 11, 11], &q(28));
            let l4 = hr.lines.iter().find(|l| l.contains("] 4. ")).cloned().unwrap_or_default();
            c.case("reproduce hubproof H, sides 0,6,11,11, m0 = 28: item 4", "[PASS] ... 6 ordered pairs", l4.trim(), l4.contains("[PASS]") && l4.contains(": 6 ordered pairs"));
            let pr_ = verify(&pv, &[1, 5, 8, 10], &q(6));
            let l4 = pr_.lines.iter().find(|l| l.contains("] 4. ")).cloned().unwrap_or_default();
            c.case("reproduce hubproof P, sides 1,5,8,10, m0 = 6: item 4", "[PASS] ... 4 ordered pairs", l4.trim(), l4.contains("[PASS]") && l4.contains(": 4 ordered pairs"));
            // single m against gapmid's certified enclosures of g_mid
            let cases: [(&str, &Vec<V>, &Report, [usize; 4], i64, (f64, f64)); 5] = [
                ("H", &hv, &hr, [0, 6, 11, 11], 30, (13.1382, 13.1514)), ("H", &hv, &hr, [0, 6, 11, 11], 100, (13.7524, 13.7661)),
                ("H", &hv, &hr, [0, 6, 11, 11], 1000, (13.9634, 13.9773)), ("P", &pv, &pr_, [1, 5, 8, 10], 100, (1.2423, 1.2435)),
                ("P", &pv, &pr_, [1, 5, 8, 10], 1000, (1.2159, 1.2172))];
            for (name, v, rep, e, m, (lo, hi)) in cases.iter() {
                let (area, side2, prs) = at_m(v, rep, e, &q(*m));
                let a3 = &area / q(3);
                let lo_q = Q::new(((lo * 10000.0).round() as i64).into(), 10000.into());
                let hi_q = Q::new(((hi * 10000.0).round() as i64).into(), 10000.into());
                let mut adm = 0; let mut desc = vec![]; let mut worst: f64 = 0.0; let mut consistent = true;
                for (ea, eb, r2, fl) in prs.iter() {
                    worst = worst.max((f(r2).sqrt() - fl).abs());
                    let ok = r2 > &a3;
                    if ok { adm += 1; if side2 < &lo_q * &lo_q { consistent = false } }
                    desc.push(format!("{}-{}: reachm ~ {:.4}{}", ea, eb, f(r2).sqrt(), if ok { " > sqrt(Area/3)" } else { "" }));
                }
                // a pair with |a-b| < g_mid lower end must be inadmissible: here the check is that the
                // square's side is not below g_mid's certified lower end whenever a pair is admissible
                c.case(&format!("{name}({m}): reachm of neighbouring corners, exact (sqrt shown in floating point), sqrt(Area/3) ~ {:.4}, S ~ {:.4}; gapmid g_mid in [{lo}, {hi}]; {}", f(&a3).sqrt(), f(&side2).sqrt(), desc.join(", ")),
                    "some pair admissible (reachm^2 > Area/3), S >= g_mid lower end, exact vs sampled reachm within 1e-6",
                    &format!("{adm} admissible pairs, S^2 >= lo^2: {consistent}, S^2 >= hi^2: {}, sampling difference {:.2e}", side2 >= &hi_q * &hi_q, worst),
                    adm > 0 && consistent && worst < 1e-6);
            }
        }
        _ => c.case("family files", "data/hub16.txt and data/rooms13.txt readable", "not readable", false),
    }
    c.finish();
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 4 { eprintln!("usage: hubmid <family file> <m0> e0,e1,e2,e3 [--scan]   (run from code/)"); std::process::exit(2) }
    validation("data/hub16.txt", "data/rooms13.txt");
    let vs = match read_family(&a[1]) { Ok(v) => v, Err(e) => { println!("ERROR family file {e}"); std::process::exit(1) } };
    let m0: Q = a[2].parse().expect("m0 (rational)");
    let e: Vec<usize> = a[3].split(',').map(|x| x.parse().expect("side")).collect();
    let edges = [e[0], e[1], e[2], e[3]];
    println!("hubmid: family {} ({} corners), sides {:?}", a[1], vs.len(), edges);
    println!("exact rational arithmetic; signs on [m0, infinity) by Sturm sequences; item 4m: for a pair of neighbouring corners and each arc between them a vertex w with 3|w - (a+b)/2|^2 > Area, so reachm(a, b) > sqrt(Area/3) > rho and S = |a - b| >= g_mid");
    let rep = verify(&vs, &edges, &m0);
    println!("m0 = {}", m0);
    for l in &rep.lines { println!("{}", l) }
    println!("{}", if rep.ok { format!("ALL ITEMS PASS: for every real m >= {} the polygon is simple, has an inscribed square on sides {:?}, and S >= g_mid", m0, edges) } else { "SOME ITEM FAILS".into() });
    if a.iter().any(|x| x == "--scan") {
        // smallest integer m0 (searching downwards) from which everything passes
        let mut m = m0.to_integer(); let mut least = None;
        while m >= BigInt::from(1) { if verify(&vs, &edges, &Q::from_integer(m.clone())).ok { least = Some(m.clone()); m -= 1 } else { break } }
        match least { Some(l) => println!("scan: everything passes for every integer start m0 from {} to {}; fails at m0 = {}", l, m0, &l - 1), None => println!("scan: fails already at m0 = {}", m0) }
    }
}
