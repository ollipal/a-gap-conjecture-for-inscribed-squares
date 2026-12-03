//! hublaw: the hub law of P(m), redone in exact arithmetic with m as a SYMBOL.
//!
//! For the quadruple of hub walls (edges 5, 8, 10, 1 of data/rooms13.txt; vertex i =
//! (m x_i + d_i, m y_i + e_i)) the rectangle c0 = p, c1 = p + v, c2 = p + v + sRv, c3 = p + sRv
//! with c_j on the line of edge e_j is the solution of the 4 x 4 system of rectx (same rows:
//! n = (d_y, -d_x), c = n . a; row j = [n_x, n_y, al n_x + be s n_y, al n_y - be s n_x | c]).
//! Here every entry is a polynomial in (s, m) with rational coefficients, so D(s, m) = det and
//! the numerators are computed symbolically (Leibniz expansion over Q[s, m]).
//!
//! Outputs: D(s, m) and |V(s, m)|^2; the series of s_inf(m) - 1 in 1/m (exact rationals, by
//! fixed-point iteration on power series, justified by the implicit function theorem: the
//! equation in t = s - 1, u = 1/m has B(0) != 0); the series of S(m)^2 = |V(1)|^2 / D(1)^2;
//! and the comparison of (s_inf - 1)(1 - S/R) with the certified k0(rho) of
//! results/rectangles/summary.txt (S2), in rational interval arithmetic.
//!
//!   hublaw          (run from code/)
//! Validation first (aborts on failure): the symbolic D and |V|^2 evaluated at m = 40, 100,
//! 200, 400 equal, digit for digit, the polynomials printed by `rectx quad` (files
//! results/rectangles/hubcross_quad.txt, results/nearsq/quad_P200.txt); the square side at
//! m = 100 equals exact::inscribed_squares (40003041854348309/40393943718129); NEGATIVE: the
//! evaluation at m = 101 must not match the m = 100 polynomials, and a one-unit change of a
//! vertex must change D.
use doorways::exact::{f, inscribed_squares, parse_q, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Signed, Zero};

fn qi(n: i64) -> Q { Q::from_integer(n.into()) }

// bivariate polynomials: a[i][j] coefficient of s^i m^j
type B = Vec<Vec<Q>>;
fn bnorm(mut a: B) -> B {
    for r in a.iter_mut() { while r.last().map_or(false, |c| c.is_zero()) { r.pop(); } }
    while a.last().map_or(false, |r| r.is_empty()) { a.pop(); }
    a
}
fn badd(a: &B, b: &B) -> B {
    let n = a.len().max(b.len());
    let mut r: B = vec![vec![]; n];
    for i in 0..n {
        let (x, y) = (a.get(i).cloned().unwrap_or_default(), b.get(i).cloned().unwrap_or_default());
        let k = x.len().max(y.len());
        r[i] = (0..k).map(|j| x.get(j).cloned().unwrap_or_else(Q::zero) + y.get(j).cloned().unwrap_or_else(Q::zero)).collect();
    }
    bnorm(r)
}
fn bscale(a: &B, c: &Q) -> B { bnorm(a.iter().map(|r| r.iter().map(|x| x * c).collect()).collect()) }
fn bmul(a: &B, b: &B) -> B {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r: B = vec![vec![]; a.len() + b.len() - 1];
    for (i, ra) in a.iter().enumerate() { for (k, rb) in b.iter().enumerate() {
        if ra.is_empty() || rb.is_empty() { continue }
        let t = &mut r[i + k];
        if t.len() < ra.len() + rb.len() - 1 { t.resize(ra.len() + rb.len() - 1, Q::zero()); }
        for (j, x) in ra.iter().enumerate() { for (l, y) in rb.iter().enumerate() { t[j + l] += x * y; } }
    } }
    bnorm(r)
}
/// affine in m: c0 + c1 m (constant in s)
fn bm(c0: Q, c1: Q) -> B { bnorm(vec![vec![c0, c1]]) }
fn bs() -> B { vec![vec![], vec![Q::one()]] }
fn bconst(c: Q) -> B { bnorm(vec![vec![c]]) }
fn bevalm(a: &B, m: &Q) -> Vec<Q> {
    let mut r: Vec<Q> = a.iter().map(|row| { let mut v = Q::zero(); for c in row.iter().rev() { v = v * m + c; } v }).collect();
    while r.last().map_or(false, |c| c.is_zero()) { r.pop(); }
    r
}
fn coef_s(a: &B, i: usize) -> Vec<Q> { a.get(i).cloned().unwrap_or_default() }
fn mpoly_str(p: &[Q]) -> String {
    if p.is_empty() { return "0".into() }
    let mut parts = vec![];
    for (j, c) in p.iter().enumerate().rev() { if c.is_zero() { continue } parts.push(match j { 0 => format!("{c}"), 1 => format!("{c} m"), _ => format!("{c} m^{j}") }); }
    parts.join(" + ").replace("+ -", "- ")
}
fn spoly_str(p: &[Q]) -> String { p.iter().enumerate().rev().map(|(i, c)| format!("({c}) s^{i}")).collect::<Vec<_>>().join(" + ") }

fn det4(m: &[[B; 4]; 4]) -> B {
    let mut r: B = vec![];
    for a in 0..4 { for b in 0..4 { for c in 0..4 { for d in 0..4 {
        let p = [a, b, c, d];
        let mut ok = true;
        for i in 0..4 { for j in i + 1..4 { if p[i] == p[j] { ok = false } } }
        if !ok { continue }
        let mut inv = 0;
        for i in 0..4 { for j in i + 1..4 { if p[i] > p[j] { inv += 1 } } }
        let mut t = bconst(qi(if inv % 2 == 0 { 1 } else { -1 }));
        for i in 0..4 { t = bmul(&t, &m[i][p[i]]); if t.is_empty() { break } }
        r = badd(&r, &t);
    } } } }
    r
}

/// vertices as affine functions of m: (x0 + x1 m, y0 + y1 m)
type VA = ((Q, Q), (Q, Q));
fn load(path: &str) -> Result<Vec<VA>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut v = vec![];
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let w: Vec<Q> = l.split_whitespace().map(parse_q).collect::<Result<_, _>>()?;
        v.push(((w[2].clone(), w[0].clone()), (w[3].clone(), w[1].clone())));
    }
    Ok(v)
}
const AB: [(i64, i64); 4] = [(0, 0), (1, 0), (1, 1), (0, 1)];
/// D, numerators (p_x, p_y, v_x, v_y), |V|^2
fn quad_sym(v: &[VA], e: [usize; 4]) -> (B, [B; 4], B) {
    let n = v.len();
    let mut mat: [[B; 4]; 4] = Default::default();
    let mut rhs: [B; 4] = Default::default();
    for j in 0..4 {
        let (a, b) = (&v[e[j]], &v[(e[j] + 1) % n]);
        let ax = bm(a.0.0.clone(), a.0.1.clone());
        let ay = bm(a.1.0.clone(), a.1.1.clone());
        let dx = bm(&b.0.0 - &a.0.0, &b.0.1 - &a.0.1);
        let dy = bm(&b.1.0 - &a.1.0, &b.1.1 - &a.1.1);
        let nx = dy.clone();
        let ny = bscale(&dx, &qi(-1));
        let c = badd(&bmul(&nx, &ax), &bmul(&ny, &ay));
        let (al, be) = (qi(AB[j].0), qi(AB[j].1));
        let s = bs();
        mat[j] = [nx.clone(), ny.clone(),
            badd(&bscale(&nx, &al), &bmul(&bscale(&s, &be), &ny)),
            badd(&bscale(&ny, &al), &bscale(&bmul(&bscale(&s, &be), &nx), &qi(-1)))];
        rhs[j] = c;
    }
    let d = det4(&mat);
    let num: [B; 4] = std::array::from_fn(|k| { let mut mm = mat.clone(); for j in 0..4 { mm[j][k] = rhs[j].clone(); } det4(&mm) });
    let v2 = badd(&bmul(&num[2], &num[2]), &bmul(&num[3], &num[3]));
    (d, num, v2)
}
fn parse_spoly(line: &str) -> Result<Vec<Q>, String> {
    // "(c) s^2 + (c) s^1 + (c) s^0"
    let mut out: Vec<(usize, Q)> = vec![];
    for part in line.split(" + ") {
        let part = part.trim();
        let (c, e) = part.rsplit_once(" s^").ok_or(format!("bad {part}"))?;
        let c = c.trim().trim_start_matches('(').trim_end_matches(')');
        out.push((e.parse().map_err(|_| "exp")?, parse_q(c)?));
    }
    let n = out.iter().map(|x| x.0).max().unwrap_or(0) + 1;
    let mut r = vec![Q::zero(); n];
    for (e, c) in out { r[e] = c; }
    while r.last().map_or(false, |c| c.is_zero()) { r.pop(); }
    Ok(r)
}
fn rectx_quads() -> Result<Vec<(i64, Vec<Q>, Vec<Q>)>, String> {
    let mut out = vec![];
    for path in ["results/rectangles/hubcross_quad.txt", "results/nearsq/quad_P200.txt"] {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let lines: Vec<&str> = text.lines().collect();
        for (i, l) in lines.iter().enumerate() {
            if let Some(rest) = l.strip_prefix("QUAD [5, 8, 10, 1] of data/rooms13.txt m = ") {
                let m: i64 = rest.trim().parse().map_err(|_| "m")?;
                let d = parse_spoly(lines[i + 1].trim().strip_prefix("D(s) = ").ok_or("D")?)?;
                let v = parse_spoly(lines[i + 2].trim().strip_prefix("|V(s)|^2 = ").ok_or("V")?)?;
                if !out.iter().any(|x: &(i64, Vec<Q>, Vec<Q>)| x.0 == m) { out.push((m, d, v)); }
            }
        }
    }
    Ok(out)
}

// power series in u (truncated at N)
const N: usize = 7;
fn smul(a: &[Q], b: &[Q]) -> Vec<Q> { let mut r = vec![Q::zero(); N]; for i in 0..N { for j in 0..N - i { r[i + j] += &a[i] * &b[j]; } } r }
fn sinv(a: &[Q]) -> Vec<Q> { // 1/a, a[0] != 0
    let mut r = vec![Q::zero(); N];
    r[0] = Q::one() / &a[0];
    for k in 1..N { let mut s = Q::zero(); for i in 1..=k { s += &a[i] * &r[k - i]; } r[k] = -s / &a[0]; }
    r
}
/// p(m) of degree <= dg, as u^dg p(1/u): series in u
fn rev(p: &[Q], dg: usize) -> Vec<Q> { let mut r = vec![Q::zero(); N]; for (j, c) in p.iter().enumerate() { if dg - j < N { r[dg - j] = c.clone(); } } r }
fn peval(p: &[Q], x: &Q) -> Q { let mut r = Q::zero(); for c in p.iter().rev() { r = r * x + c; } r }

/// root of the quadratic d in (lo, hi) by exact bisection to width w (sign change required)
fn bisect(d: &[Q], mut lo: Q, mut hi: Q, w: &Q) -> (Q, Q) {
    let sl = peval(d, &lo).is_positive();
    assert!(peval(d, &hi).is_positive() != sl);
    while &(&hi - &lo) > w { let mid = (&lo + &hi) / qi(2); if peval(d, &mid).is_positive() == sl { lo = mid } else { hi = mid } }
    (lo, hi)
}

fn run() -> Result<(), String> {
    let v = load("data/rooms13.txt")?;
    let e = [5usize, 8, 10, 1];
    let (d, num, v2) = quad_sym(&v, e);
    println!("== VALIDATION");
    let mut fails = 0;
    let mut chk = |ok: bool, msg: String| { println!("  [{}] {msg}", if ok { "ok" } else { "FAIL" }); if !ok { fails += 1; } };
    let rq = rectx_quads()?;
    chk(rq.len() == 4, format!("rectx quad output found for m = {:?}", rq.iter().map(|x| x.0).collect::<Vec<_>>()));
    for (m, dd, vv) in &rq {
        let mq = qi(*m);
        chk(bevalm(&d, &mq) == *dd && bevalm(&v2, &mq) == *vv, format!("m = {m}: symbolic D(s, m) and |V(s, m)|^2 at m = {m} equal the rectx quad polynomials exactly"));
    }
    let (_, d100, v100) = rq.iter().find(|x| x.0 == 100).cloned().ok_or("no m=100")?;
    chk(bevalm(&d, &qi(101)) != d100 && bevalm(&v2, &qi(101)) != v100, "NEGATIVE: evaluation at m = 101 does NOT match the m = 100 polynomials".into());
    let mut vbad = v.clone();
    vbad[11].0.0 += qi(1);
    let (dbad, _, _) = quad_sym(&vbad, e);
    chk(bevalm(&dbad, &qi(100)) != d100, "NEGATIVE: moving vertex v11 by one unit changes D at m = 100 (rejected as a match)".into());
    // square side at m = 100 = exact::inscribed_squares
    let p100: Vec<Pt> = v.iter().map(|p| (&p.0.0 + qi(100) * &p.0.1, &p.1.0 + qi(100) * &p.1.1)).collect();
    let sq = inscribed_squares(&p100);
    let one = Q::one();
    let s100 = peval(&v100, &one) / (peval(&d100, &one) * peval(&d100, &one));
    let want = parse_q("40003041854348309/40393943718129")?;
    chk(sq.squares.len() == 1 && sq.squares[0].side2 == want && s100 == want, format!("m = 100: |V(1)|^2/D(1)^2 = {s100} = side^2 of the only square of exact::inscribed_squares"));
    if fails > 0 { return Err(format!("VALIDATION FAILED ({fails})")) }
    println!("VALIDATION PASSED\n");

    // ---------------------------------------------------------------- statements
    let c: Vec<Vec<Q>> = (0..3).map(|i| coef_s(&d, i)).collect();
    println!("(H1) PROVED (exact, symbolic in m).  For the hub quadruple (edges 5, 8, 10, 1) of P(m),");
    println!("     D(s, m) = c2(m) s^2 + c1(m) s + c0(m) with");
    for i in (0..3).rev() { println!("       c{i}(m) = {}", mpoly_str(&c[i])); }
    let d1: Vec<Q> = { let n = c.iter().map(|x| x.len()).max().unwrap(); (0..n).map(|j| c.iter().map(|x| x.get(j).cloned().unwrap_or_else(Q::zero)).fold(Q::zero(), |a, b| a + b)).collect() };
    let d1 = { let mut d1 = d1; while d1.last().map_or(false, |c| c.is_zero()) { d1.pop(); } d1 };
    println!("       D(1, m) = {}", mpoly_str(&d1));
    println!("     (the polynomials of the note, open-case-near-squares.md section 5, are hereby confirmed");
    println!("     by project code; they agree with rectx quad at m = 40, 100, 200, 400 digit for digit.)");
    println!("     |V(s, m)|^2 = v2(m) s^2 + v1(m) s + v0(m) (V = (v_x, v_y) numerators, v = V/D):");
    for i in (0..3).rev() { println!("       v{i}(m) = {}", mpoly_str(&coef_s(&v2, i))); }
    // other numerators' degrees
    println!("     degrees in (s, m) of the numerators p_x, p_y, v_x, v_y: {:?}", num.iter().map(|b| (b.len() as i64 - 1, b.iter().map(|r| r.len() as i64 - 1).max().unwrap_or(-1))).collect::<Vec<_>>());

    // series of t = s_inf - 1 in u = 1/m: c2 t^2 + (2 c2 + c1) t + D(1) = 0, multiplied by u^4
    let dg = 4;
    let c2u = rev(&c[2], dg);
    let bu: Vec<Q> = rev(&{ let n = c[2].len().max(c[1].len()); (0..n).map(|j| qi(2) * c[2].get(j).cloned().unwrap_or_else(Q::zero) + c[1].get(j).cloned().unwrap_or_else(Q::zero)).collect::<Vec<_>>() }, dg);
    let au = rev(&d1, dg);
    assert!(!bu[0].is_zero() && au[0].is_zero());
    let binv = sinv(&bu);
    let mut t = vec![Q::zero(); N];
    for _ in 0..N + 1 { let rhs: Vec<Q> = au.iter().zip(smul(&c2u, &smul(&t, &t))).map(|(a, b)| -(a + b)).collect(); t = smul(&rhs, &binv); }
    // check residual is O(u^N)
    let res: Vec<Q> = (0..N).map(|k| &au[k] + &smul(&bu, &t)[k] + &smul(&c2u, &smul(&t, &t))[k]).collect();
    let resid_ok = res.iter().all(|x| x.is_zero());
    println!("\n(H2) PROVED (exact).  With u = 1/m, the root s_inf(m) of D(., m) near 1 is an analytic function of u");
    println!("     at u = 0 (implicit function theorem: in t = s - 1 the equation u^4 D(1 + t, 1/u) = 0 has the");
    println!("     simple root t = 0 at u = 0, coefficient of t there = {}), and", bu[0]);
    print!("       s_inf(m) = 1");
    for k in 1..N - 1 { print!(" + ({}) m^-{k}", t[k]); }
    println!(" + O(m^-{})", N - 1);
    println!("     (series residual identically 0 up to u^{}: {resid_ok}).  In particular", N - 1);
    println!("       lim m (s_inf(m) - 1) = {}  (= 1/28: {}),  second coefficient {} ~ {:.6}.", t[1], t[1] == Q::new(1.into(), 28.into()), t[2], f(&t[2]));
    println!("     The other root of D(., m) tends to -1 (product of roots c0/c2 -> -1), so s_inf(m) is the only root > 0.");

    // S^2 series: |V(1)|^2 / D(1)^2
    let vv1: Vec<Q> = { let cs: Vec<Vec<Q>> = (0..3).map(|i| coef_s(&v2, i)).collect(); let n = cs.iter().map(|x| x.len()).max().unwrap(); (0..n).map(|j| cs.iter().map(|x| x.get(j).cloned().unwrap_or_else(Q::zero)).fold(Q::zero(), |a, b| a + b)).collect() };
    let vv1 = { let mut x = vv1; while x.last().map_or(false, |c| c.is_zero()) { x.pop(); } x };
    let dv = vv1.len() - 1;
    let dd = 2 * (d1.len() - 1);
    let d1sq: Vec<Q> = { let mut r = vec![Q::zero(); 2 * d1.len() - 1]; for (i, a) in d1.iter().enumerate() { for (j, b) in d1.iter().enumerate() { r[i + j] += a * b; } } r };
    println!("\n(H3) PROVED (exact).  The only square of P(m) (when it is the hub one, as for m = 40, 100, 200, 400 by");
    println!("     summary.txt S1) has side^2 S(m)^2 = |V(1, m)|^2 / D(1, m)^2 with |V(1, m)|^2 = {}", mpoly_str(&vv1));
    if dv == dd {
        let ser = smul(&rev(&vv1, dv), &sinv(&rev(&d1sq, dd)));
        println!("     As m -> infinity: S(m)^2 = {} + ({}) / m + O(1/m^2), i.e. S(infinity) = sqrt({}) ~ {:.6}.", ser[0], ser[1], ser[0], f(&ser[0]).sqrt());
    } else { println!("     degrees: numerator {dv}, denominator {dd}"); }

    // e and comparison with certified k0(rho)
    println!("\n(H4) certified (rational interval arithmetic) comparison of the hub law");
    println!("       k0(R) - 1 ~ (s_inf - 1)(1 - S/R)          (the note's SKETCH)");
    println!("     with the PROVED k0(rho) brackets of results/rectangles/summary.txt (S2), R = rho in the");
    println!("     proved enclosure of the sweep files.  All numbers below are enclosures (rounded outward).");
    let data: [(i64, &str, &str, &str, &str); 4] = [
        (40, "120.891334534", "120.892543447", "1.000636418783862", "1.000636421175271"),
        (100, "300.881591797", "300.884600613", "1.000317248045456", "1.000317248415230"),
        (200, "600.877787731", "600.883796509", "1.000168686584544", "1.000168686675994"),
        (400, "1200.874909165", "1200.886917914", "1.000086825357669", "1.000086825380410"),
    ];
    let w = Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 40));
    println!("       m   s_inf - 1 (enclosure)        S            formula (s_inf-1)(1-S/rho)   certified k0(rho)-1          residual/(k0-1)     m(s_inf-1)   m(k0-1)");
    for (m, rlo, rhi, klo, khi) in data {
        let mq = qi(m);
        let dm = bevalm(&d, &mq);
        let vm = bevalm(&v2, &mq);
        let (tlo, thi) = bisect(&dm, Q::one() + Q::new(1.into(), 1000000.into()), qi(2), &w);
        let (tlo, thi) = (tlo - Q::one(), thi - Q::one());
        let s2 = peval(&vm, &Q::one()) / (peval(&dm, &Q::one()) * peval(&dm, &Q::one()));
        let (slo, shi) = (sqrt_down(&s2), sqrt_up(&s2));
        let (rlo, rhi) = (parse_q(rlo)?, parse_q(rhi)?);
        let flo = &tlo * (Q::one() - &shi / &rlo);
        let fhi = &thi * (Q::one() - &slo / &rhi);
        let (klo, khi) = (parse_q(klo)? - Q::one(), parse_q(khi)? - Q::one());
        // relative residual (formula - k0)/k0 enclosure
        let relo = (&flo - &khi) / &khi;
        let rehi = (&fhi - &klo) / &klo;
        println!("     {m:4}  [{:.12e}, {:.12e}]  {:.6}  [{:.10e}, {:.10e}]  [{:.10e}, {:.10e}]  [{:+.3e}, {:+.3e}]  {:.6}  {:.6}",
            f(&tlo), f(&thi), f(&slo), f(&flo), f(&fhi), f(&klo), f(&khi), f(&relo), f(&rehi), f(&(&tlo * &mq)), f(&(&klo * &mq)));
        // e (floating point, unconfirmed): s_inf |V(s_inf)| / |D'(s_inf)|
        let sf = 1.0 + f(&tlo);
        let vsf = (f(&vm[2]) * sf * sf + f(&vm[1]) * sf + f(&vm[0])).sqrt();
        let dp = (2.0 * f(&dm[2]) * sf + f(&dm[1])).abs();
        println!("           e = s_inf |V(s_inf)|/|D'(s_inf)| ~ {:.7} (floating point, unconfirmed)", sf * vsf / dp);
    }
    println!("     Reading: the formula reproduces the certified threshold with the relative error printed in the");
    println!("     'residual' column (an enclosure, certified); the formula itself is a first-order law, not an identity.");
    println!("\n(H5) Erratum (no file edited).  results/rectangles/summary.txt, notation paragraph, says");
    println!("     \"v1 = (-3,-3) to v2 = (-6m-3,-1)\".  The data file data/rooms13.txt row 3 is \"-6 0 3 -1\", i.e.");
    let v2p = &v[2];
    println!("     v2 = ({} m + {}, {} m + {}) = (-6m+3, -1); at m = 100: ({}, {}).  The summary line should read (-6m+3, -1).",
        v2p.0.1, v2p.0.0, v2p.1.1, v2p.1.0, &v2p.0.0 + qi(100) * &v2p.0.1, &v2p.1.0 + qi(100) * &v2p.1.1);
    Ok(())
}
fn main() { if let Err(e) = run() { println!("ERROR: {e}"); std::process::exit(1); } }
