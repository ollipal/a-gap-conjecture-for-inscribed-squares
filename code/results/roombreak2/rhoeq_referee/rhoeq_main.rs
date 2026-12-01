//! rhoeq (referee scratch): EXACT proof that rho(P) = rho(M) for a door polygon P of a room M.
//!
//! Method (no algebraic numbers needed).  W = closed axis-parallel square, centre c0 (rational),
//! half side hw.  C = the edges common to M and P (same two end points, same order).
//!  (1) W lies inside M and inside P, and for every x in W:  d_M(x) = dist(x, C) = d_P(x).
//!      Proof per non-common edge e (of M or of P), one of
//!        FAR:     dist(c0, e) - delta > dist(c0, C) + delta   (delta = half diagonal of W), or
//!        CLAMPED: for all four corners x of W the nearest point of e is the same end point q of e
//!                 (sign of a dot product, linear in x), and q is an end point of a common edge;
//!                 then dist(x, e) = |x - q| >= dist(x, C).
//!  (2) sup of d_M over M \ W  <  L   and   sup of d_P over P \ W  <  L,   L = d_M(c0) = d_P(c0)
//!      (exact squared depth of c0): covering by squares, d is 1-Lipschitz, as exact::enclose_rho.
//!  Then rho(M) = max_W d_M = max_W d_P = rho(P), exactly.
//! Anything not proved is reported NOT PROVED; nothing is guessed.  Floats only order the heap
//! and propose c0.
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }

/// PROVED (true): every point of polygon v outside the open square W has d < sqrt(l2).
fn outside_w_below(v: &[Pt], c0: &Pt, hw: &Q, l2: &Q, max_cells: usize) -> Result<usize, String> {
    let l_lo = exact::sqrt_down(l2);
    let s2 = Q::new(14_142_136.into(), 10_000_000.into());
    let xs: Vec<&Q> = v.iter().map(|p| &p.0).collect();
    let ys: Vec<&Q> = v.iter().map(|p| &p.1).collect();
    let (x0, x1) = ((*xs.iter().min().unwrap()).clone(), (*xs.iter().max().unwrap()).clone());
    let (y0, y1) = ((*ys.iter().min().unwrap()).clone(), (*ys.iter().max().unwrap()).clone());
    let h0 = (&x1 - &x0).max(&y1 - &y0) / q(2);
    let mut stack: Vec<(Q, Q, Q)> = vec![((&x0 + &x1) / q(2), (&y0 + &y1) / q(2), h0)];
    let mut count = 0usize;
    while let Some((cx, cy, h)) = stack.pop() {
        count += 1;
        if count > max_cells { return Err(format!("covering did not finish in {max_cells} cells")) }
        // cell inside W (closed cell inside closed W): nothing to prove
        if (&cx - &c0.0).abs() + &h <= *hw && (&cy - &c0.1).abs() + &h <= *hw { continue }
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        let g2 = exact::bd2(v, &c);
        if !exact::inside(v, &c) && g2 > &diag * &diag { continue } // cell does not meet the polygon
        if exact::sqrt_up(&g2) + &diag < l_lo { continue } // proved on this cell (strict)
        if h < hw / q(1_000_000) { return Err("a cell 1e-6 of W is still undecided (max not isolated in W)".into()) }
        let half = &h / q(2);
        for sx in [-1, 1] { for sy in [-1, 1] { stack.push((&cx + q(sx) * &half, &cy + q(sy) * &half, half.clone())); } }
    }
    Ok(count)
}

fn dist2_edges(x: &Pt, edges: &[(Pt, Pt)]) -> Q { edges.iter().map(|e| exact::seg_d2(x, &e.0, &e.1)).min().unwrap() }

fn prove(m: &[Pt], p: &[Pt], hw: &Q, verbose: bool) -> Result<String, String> {
    if !exact::is_simple(m) || !exact::is_simple(p) { return Err("not simple".into()) }
    let ed = |v: &[Pt]| -> Vec<(Pt, Pt)> { (0..v.len()).map(|i| (v[i].clone(), v[(i + 1) % v.len()].clone())).collect() };
    let (em, ep) = (ed(m), ed(p));
    let common: Vec<(Pt, Pt)> = em.iter().filter(|e| ep.contains(e)).cloned().collect();
    let non: Vec<(Pt, Pt)> = em.iter().filter(|e| !ep.contains(e)).chain(ep.iter().filter(|e| !em.contains(e))).cloned().collect();
    if common.is_empty() { return Err("no common edge".into()) }
    // c0: the witness of enclose_rho is not exported, so propose by a float pattern search and round
    let mf: Vec<(f64, f64)> = m.iter().map(|a| (exact::f(&a.0), exact::f(&a.1))).collect();
    let fbd = |x: (f64, f64)| -> f64 { let n = mf.len(); (0..n).map(|i| { let (a, b) = (mf[i], mf[(i + 1) % n]); let d = (b.0 - a.0, b.1 - a.1); let t = (((x.0 - a.0) * d.0 + (x.1 - a.1) * d.1) / (d.0 * d.0 + d.1 * d.1)).clamp(0.0, 1.0); (a.0 + t * d.0 - x.0).hypot(a.1 + t * d.1 - x.1) }).fold(f64::INFINITY, f64::min) };
    let fin = |x: (f64, f64)| -> bool { let n = mf.len(); let mut c = false; for i in 0..n { let (a, b) = (mf[i], mf[(i + 1) % n]); if (a.1 > x.1) != (b.1 > x.1) && x.0 < a.0 + (x.1 - a.1) / (b.1 - a.1) * (b.0 - a.0) { c = !c } } c };
    let (mut bx, mut bd) = ((0.0, 0.0), -1.0);
    let (lo, hi) = (mf.iter().fold((f64::INFINITY, f64::INFINITY), |s, a| (s.0.min(a.0), s.1.min(a.1))), mf.iter().fold((f64::NEG_INFINITY, f64::NEG_INFINITY), |s, a| (s.0.max(a.0), s.1.max(a.1))));
    for i in 0..200 { for j in 0..200 { let x = (lo.0 + (hi.0 - lo.0) * (i as f64 + 0.5) / 200.0, lo.1 + (hi.1 - lo.1) * (j as f64 + 0.5) / 200.0); if fin(x) { let d = fbd(x); if d > bd { bd = d; bx = x } } } }
    let mut h = (hi.0 - lo.0).max(hi.1 - lo.1) / 200.0;
    while h > 1e-13 { let mut moved = false; for k in 0..16 { let a = k as f64 * std::f64::consts::PI / 8.0; let x = (bx.0 + a.cos() * h, bx.1 + a.sin() * h); if fin(x) { let d = fbd(x); if d > bd { bd = d; bx = x; moved = true } } } if !moved { h *= 0.5 } }
    let c0: Pt = (exact::parse_q(&format!("{:.12}", bx.0))?, exact::parse_q(&format!("{:.12}", bx.1))?);
    if !exact::inside(m, &c0) || !exact::inside(p, &c0) { return Err("c0 not inside both".into()) }
    let l2 = exact::bd2(m, &c0);
    if exact::bd2(p, &c0) != l2 { return Err("d_M(c0) != d_P(c0)".into()) }
    if std::env::var("DEBUG").is_ok() { let l = exact::f(&l2).sqrt(); println!("  c0 ({:.9},{:.9}) L {:.9}", exact::f(&c0.0), exact::f(&c0.1), l); for (i, e) in em.iter().enumerate() { println!("  M edge {i}: dist(c0) - L = {:.3e}{}", exact::f(&exact::seg_d2(&c0, &e.0, &e.1)).sqrt() - l, if ep.contains(e) { "" } else { "  (not in P)" }); } for e in ep.iter().filter(|e| !em.contains(e)) { println!("  P-only edge ({:.6},{:.6})-({:.6},{:.6}): dist(c0) - L = {:.3e}", exact::f(&e.0 .0), exact::f(&e.0 .1), exact::f(&e.1 .0), exact::f(&e.1 .1), exact::f(&exact::seg_d2(&c0, &e.0, &e.1)).sqrt() - l); } }
    // (1)
    let delta = hw * Q::new(14_142_136.into(), 10_000_000.into());
    let two = q(2);
    let bar = exact::sqrt_up(&l2) + &two * &delta;
    let bar2 = &bar * &bar;
    if exact::sqrt_down(&l2) <= delta { return Err("W too large".into()) } // W inside both: no boundary point within delta of c0
    let corners: Vec<Pt> = [(-1, -1), (1, -1), (1, 1), (-1, 1)].iter().map(|s| (&c0.0 + q(s.0) * hw, &c0.1 + q(s.1) * hw)).collect();
    let is_common_end = |x: &Pt| common.iter().any(|e| &e.0 == x || &e.1 == x);
    let (mut nfar, mut nclamp, mut npair) = (0, 0, 0);
    let cr = |a: &Pt, b: &Pt| &a.0 * &b.1 - &a.1 * &b.0;
    // PAIRED: an edge e of M and an edge f of P, f a sub-segment of e (exactly collinear), and every corner of W projects into f: dist(x, e) = dist(x, f) on W
    let inside_proj = |x: &Pt, f: &(Pt, Pt)| { let d = sub(&f.1, &f.0); let t = dot(&sub(x, &f.0), &d); !t.is_negative() && t <= dot(&d, &d) };
    let paired = |e: &(Pt, Pt), f: &(Pt, Pt)| { let d = sub(&e.1, &e.0); cr(&d, &sub(&f.0, &e.0)).is_zero() && cr(&d, &sub(&f.1, &e.0)).is_zero() && inside_proj(&f.0, e) && inside_proj(&f.1, e) && corners.iter().all(|x| inside_proj(x, f)) };
    let mnon: Vec<(Pt, Pt)> = em.iter().filter(|e| !ep.contains(e)).cloned().collect();
    let pnon: Vec<(Pt, Pt)> = ep.iter().filter(|e| !em.contains(e)).cloned().collect();
    for e in &non {
        if exact::seg_d2(&c0, &e.0, &e.1) > bar2 { nfar += 1; continue }
        if mnon.iter().any(|a| pnon.iter().any(|b| (a == e || b == e) && paired(a, b))) { npair += 1; continue }
        let d = sub(&e.1, &e.0);
        let at_start = corners.iter().all(|x| !dot(&sub(x, &e.0), &d).is_positive());
        let at_end = corners.iter().all(|x| !dot(&sub(x, &e.1), &d).is_negative());
        if (at_start && is_common_end(&e.0)) || (at_end && is_common_end(&e.1)) { nclamp += 1; continue }
        return Err(format!("step (1) fails: a non-common edge ({:.9},{:.9})-({:.9},{:.9}) is neither far, clamped nor paired", exact::f(&e.0 .0), exact::f(&e.0 .1), exact::f(&e.1 .0), exact::f(&e.1 .1)));
    }
    // (2)
    let cm = outside_w_below(m, &c0, hw, &l2, 20_000_000).map_err(|e| format!("step (2) on M: {e}"))?;
    let cp = outside_w_below(p, &c0, hw, &l2, 20_000_000).map_err(|e| format!("step (2) on P: {e}"))?;
    let _ = verbose;
    Ok(format!("c0 = ({}, {}), W half side {}, L = d(c0) = {:.12} (L^2 exact rational); common edges {}, non-common {} (far {nfar}, clamped at a common vertex {nclamp}, paired sub-segment {npair}); coverings: M {cm} cells, P {cp} cells", c0.0, c0.1, hw, exact::f(&l2).sqrt(), common.len(), non.len()))
}
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    let v = exact::parse_poly(&text)?;
    Ok(if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v })
}
fn validate() -> bool {
    let hw = Q::new(1.into(), 100.into());
    let mut ok = true;
    // V1: triangle (0,0),(6,0),(2,3), rho = 18/(11+sqrt13); the incircle touches the base at distance s - a = (6 + sqrt13 - 5)/2 = 2.30 from (0,0).
    //     Door on the base at x in [0.2, 0.3] with a corridor going down: far from the touching point, so rho(P) = rho(M) (known). Must be PROVED.
    let m = load("0,0;6,0;2,3").unwrap();
    let p = load("0,0;0.2,0;0.21,-2;0.29,-2.01;0.3,0;6,0;2,3").unwrap();
    let r = prove(&m, &p, &hw, false);
    println!("VALIDATION 1 (triangle, door away from the touching point: rho(P) = rho(M) known true): {} -> {}", match &r { Ok(s) => format!("PROVED [{s}]"), Err(e) => format!("NOT PROVED ({e})") }, if r.is_ok() { "PASS" } else { "FAIL" });
    ok &= r.is_ok();
    if let Ok(s) = &r { let l: f64 = s.split("L = d(c0) = ").nth(1).and_then(|t| t.split(' ').next()).and_then(|t| t.parse().ok()).unwrap_or(0.0); let t = (l - 18.0 / (11.0 + 13f64.sqrt())).abs() < 1e-9; println!("VALIDATION 1b (L equals 18/(11+sqrt13) = {:.10} to 1e-9): {}", 18.0 / (11.0 + 13f64.sqrt()), if t { "PASS" } else { "FAIL" }); ok &= t; }
    // V2: same triangle, door on the base AT the touching point x in [2.2, 2.4], chamber below: the disc can sink into the door, rho(P) > rho(M) (known). Must be NOT PROVED.
    let p = load("0,0;2.2,0;2.2,-0.1;1.3,-0.12;1.25,-2;3.4,-2.1;3.3,-0.13;2.4,-0.1;2.4,0;6,0;2,3").unwrap();
    let r = prove(&m, &p, &hw, false);
    println!("VALIDATION 2 (triangle, door at the touching point: rho(P) > rho(M) known): {} -> {}", match &r { Ok(_) => "PROVED (WRONG)".to_string(), Err(e) => format!("NOT PROVED ({e})") }, if r.is_err() { "PASS" } else { "FAIL" });
    ok &= r.is_err();
    // V3: rectangle 4 x 2 (M = P): the deepest points form a segment, not inside any small W: step (2) must refuse.
    let m3 = load("0,0;4,0;4,2;0,2").unwrap();
    let r = prove(&m3, &m3, &hw, false);
    let t = matches!(&r, Err(e) if e.contains("step (2)"));
    println!("VALIDATION 3 (rectangle 4 x 2, M = P: maximum of d not isolated, the covering must refuse): {} -> {}", match &r { Ok(_) => "PROVED (WRONG)".to_string(), Err(e) => format!("NOT PROVED ({e})") }, if t { "PASS" } else { "FAIL" });
    ok &= t;
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    ok
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if !validate() { println!("validation failed; no result"); return }
    if a.len() < 3 { return }
    let (m, p) = (load(&a[0]).unwrap(), load(&a[1]).unwrap());
    let hw = exact::parse_q(a.get(3).map_or("1/100", String::as_str)).unwrap();
    match prove(&m, &p, &hw, true) {
        Ok(s) => println!("RESULT {}: rho(P) = rho(M) PROVED exactly. {s}", a[2]),
        Err(e) => println!("RESULT {}: rho(P) = rho(M) NOT PROVED ({e})", a[2]),
    }
}
