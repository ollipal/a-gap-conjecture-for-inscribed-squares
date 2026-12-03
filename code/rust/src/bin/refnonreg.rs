// refnonreg: referee checks for drafts/long-shot-nonregular-arcs.md
// (report: drafts/referee-long-shot-nonregular-arcs.md (the author's working notes, not part of this repository)).
//
// Standalone (no dependencies).  Build and run from code/:
//   rustc -O -o /tmp/refnonreg rust/src/bin/refnonreg.rs
//   /tmp/refnonreg results/spiral/spiralcert_2000.txt
//
// Everything reported as CERTIFIED is computed in interval arithmetic: every f64 operation is
// rounded to nearest and then widened by next_down / next_up; sin, cos, exp by Taylor series with
// an explicit remainder bound; pi in [PI, next_up(PI)]; arctan v in [v - v^3/3, v] for v >= 0.
// Section F is plain f64 and is labelled "floating point, unconfirmed".
// The program validates itself first and aborts on failure.  What it cannot decide it reports as
// UNDECIDED.

use std::f64::consts::PI;

#[derive(Clone, Copy, Debug)]
struct I {
    lo: f64,
    hi: f64,
}

fn w(lo: f64, hi: f64) -> I {
    assert!(lo.is_finite() && hi.is_finite() && lo <= hi, "bad interval {lo} {hi}");
    I { lo: lo.next_down(), hi: hi.next_up() }
}
fn int(n: i64) -> I {
    assert!(n.abs() < (1 << 52));
    I { lo: n as f64, hi: n as f64 }
}
fn frac(p: i64, q: i64) -> I {
    div(int(p), int(q))
}
fn pi() -> I {
    // f64 PI = 3.141592653589793115997963..., pi = 3.14159265358979323846...
    I { lo: PI, hi: PI.next_up() }
}
fn add(a: I, b: I) -> I {
    w(a.lo + b.lo, a.hi + b.hi)
}
fn sub(a: I, b: I) -> I {
    w(a.lo - b.hi, a.hi - b.lo)
}
fn neg(a: I) -> I {
    I { lo: -a.hi, hi: -a.lo }
}
fn mul(a: I, b: I) -> I {
    let p = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi];
    let lo = p.iter().cloned().fold(f64::INFINITY, f64::min);
    let hi = p.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    w(lo, hi)
}
fn recip(a: I) -> I {
    assert!(a.lo > 0.0, "recip of interval not > 0: {a:?}");
    w(1.0 / a.hi, 1.0 / a.lo)
}
fn div(a: I, b: I) -> I {
    mul(a, recip(b))
}
fn sqrt(a: I) -> I {
    assert!(a.lo > 0.0);
    w(a.lo.sqrt(), a.hi.sqrt())
}
fn hull(a: I, b: I) -> I {
    I { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
}
fn pt(x: f64) -> I {
    I { lo: x, hi: x }
}
fn powi(a: I, n: u32) -> I {
    let mut r = int(1);
    for _ in 0..n {
        r = mul(r, a);
    }
    r
}

// Taylor at a point (degenerate interval x), |x| <= 2.
fn sin_pt(x: f64) -> I {
    assert!(x.abs() <= 2.0);
    let xi = pt(x);
    let x2 = mul(xi, xi);
    let mut term = xi; // x^(2k+1)/(2k+1)!
    let mut sum = xi;
    for k in 1..=20i64 {
        term = div(mul(term, x2), int((2 * k) * (2 * k + 1)));
        sum = if k % 2 == 1 { sub(sum, term) } else { add(sum, term) };
    }
    // remainder: next term x^43/43! in absolute value, alternating with decreasing terms (|x|<=2)
    let rem = div(mul(term, x2), int(42 * 43));
    let r = rem.lo.abs().max(rem.hi.abs());
    w(sum.lo - r, sum.hi + r)
}
fn cos_pt(x: f64) -> I {
    assert!(x.abs() <= 2.0);
    let xi = pt(x);
    let x2 = mul(xi, xi);
    let mut term = int(1);
    let mut sum = int(1);
    for k in 1..=20i64 {
        term = div(mul(term, x2), int((2 * k - 1) * (2 * k)));
        sum = if k % 2 == 1 { sub(sum, term) } else { add(sum, term) };
    }
    let rem = div(mul(term, x2), int(41 * 42));
    let r = rem.lo.abs().max(rem.hi.abs());
    w(sum.lo - r, sum.hi + r)
}
// sin on an interval inside [-1.5, 1.5] (monotone there since 1.5 < pi/2)
fn sin(a: I) -> I {
    assert!(a.lo >= -1.5 && a.hi <= 1.5);
    I { lo: sin_pt(a.lo).lo, hi: sin_pt(a.hi).hi }
}
fn cos(a: I) -> I {
    assert!(a.lo >= -1.5 && a.hi <= 1.5);
    if a.lo >= 0.0 {
        I { lo: cos_pt(a.hi).lo, hi: cos_pt(a.lo).hi }
    } else if a.hi <= 0.0 {
        I { lo: cos_pt(a.lo).lo, hi: cos_pt(a.hi).hi }
    } else {
        I { lo: cos_pt(a.lo).lo.min(cos_pt(a.hi).lo), hi: 1.0 }
    }
}
// exp at a point, |x| <= 1: sum_{k<=25} x^k/k!, remainder <= 3 |x|^26/26!
fn exp_pt(x: f64) -> I {
    assert!(x.abs() <= 1.0);
    let xi = pt(x);
    let mut term = int(1);
    let mut sum = int(1);
    for k in 1..=25i64 {
        term = div(mul(term, xi), int(k));
        sum = add(sum, term);
    }
    let rem = mul(int(3), div(mul(term, xi), int(26)));
    let r = rem.lo.abs().max(rem.hi.abs());
    w(sum.lo - r, sum.hi + r)
}
fn exp(a: I) -> I {
    I { lo: exp_pt(a.lo).lo, hi: exp_pt(a.hi).hi }
}
fn sinh(a: I) -> I {
    // increasing
    let l = sub(exp_pt(a.lo), exp_pt(-a.lo));
    let h = sub(exp_pt(a.hi), exp_pt(-a.hi));
    I { lo: l.lo / 2.0, hi: h.hi / 2.0 } // division by 2 is exact
}
// arctan on [v.lo, v.hi] with 0 <= v.lo: v - v^3/3 <= arctan v <= v
fn atan_small(v: I) -> I {
    assert!(v.lo >= 0.0 && v.hi <= 0.5);
    let l = pt(v.lo);
    let lo = sub(l, div(powi(l, 3), int(3)));
    I { lo: lo.lo, hi: v.hi }
}
fn contains(a: I, x: f64) -> bool {
    a.lo <= x && x <= a.hi
}
fn show(a: I) -> String {
    format!("[{:.12e}, {:.12e}]", a.lo, a.hi)
}

// ---------------------------------------------------------------------------------------------
// Theorem A: the two functions on a box (m, eta), pattern j (j_1 = j, j_3 = -j), g(u) = 1/u.
// Computed directly from the definitions of Lemma 3.1 of the note; the only rewriting is
// delta/Sigma = (sqrt u0 - sqrt u2)/(sqrt u0 + sqrt u2) = 2q/(sqrt u0 + sqrt u2)^2 and
// 1/psi3 - 1/psi1 = (psi1 - psi3)/(psi1 psi3), both exact identities (they avoid cancellation).
// Returns (Psi_S, Psi_D, omega_1, omega_3, psi_1, psi_3).
fn psi(j: i64, m: I, eta: I) -> (I, I, I, I, I, I) {
    let two = int(2);
    let q = div(add(pi(), eta), two);
    let u0 = add(m, q);
    let u2 = sub(m, q);
    let su = add(sqrt(u0), sqrt(u2));
    let ds = div(mul(two, q), mul(su, su)); // delta/Sigma > 0
    let h = div(eta, two);
    let s = sin(h);
    let k = cos(h);
    let kps = add(k, s);
    let kms = sub(k, s);
    let om1 = atan_small(mul(ds, div(kms, kps)));
    let om3 = atan_small(mul(ds, div(kps, kms)));
    let tpj = mul(int(2 * j), pi());
    let psi1 = add(add(add(m, pi()), tpj), om1);
    let psi3 = sub(sub(m, tpj), om3);
    let ps = sub(add(recip(u0), recip(u2)), add(recip(psi1), recip(psi3)));
    let dpsi = add(add(add(pi(), mul(int(4 * j), pi())), om1), om3);
    let pd = add(
        div(mul(two, sin(eta)), sqrt(mul(u0, u2))),
        div(dpsi, mul(psi1, psi3)),
    );
    (ps, pd, om1, om3, psi1, psi3)
}

// certify the four boundary signs of the Poincare-Miranda rectangle Q_j by subdivision
fn certify_j(j: i64) -> Result<usize, String> {
    let m_lo = mul(int(6 * j * j), pi());
    let m_hi = mul(int(12 * j * j), pi());
    let eta_lo = neg(div(frac(8, 10), int(j)));
    let eta_hi = int(0);
    let mut n = 64usize;
    loop {
        let mut ok = true;
        // sides m = const: Psi_S < 0 at m_lo, > 0 at m_hi, for all eta
        for i in 0..n {
            let a = eta_lo.lo + (eta_hi.hi - eta_lo.lo) * (i as f64) / (n as f64);
            let b = eta_lo.lo + (eta_hi.hi - eta_lo.lo) * ((i + 1) as f64) / (n as f64);
            // pieces overlap by the widening; their union covers [eta_lo, 0]
            let e = I { lo: a.min(b).next_down(), hi: a.max(b).next_up() };
            let (ps_lo, _, _, _, _, _) = psi(j, m_lo, e);
            let (ps_hi, _, _, _, _, _) = psi(j, m_hi, e);
            if !(ps_lo.hi < 0.0 && ps_hi.lo > 0.0) {
                ok = false;
                break;
            }
        }
        // sides eta = const: Psi_D < 0 at eta_lo, > 0 at eta = 0, for all m
        if ok {
            for i in 0..n {
                let a = m_lo.lo + (m_hi.hi - m_lo.lo) * (i as f64) / (n as f64);
                let b = m_lo.lo + (m_hi.hi - m_lo.lo) * ((i + 1) as f64) / (n as f64);
                // pieces overlap by the widening; their union covers [6 pi j^2, 12 pi j^2]
                let mm = I { lo: a.next_down(), hi: b.next_up() };
                let (_, pd_lo, _, _, _, _) = psi(j, mm, eta_lo);
                let (_, pd_hi, _, _, _, _) = psi(j, mm, eta_hi);
                if !(pd_lo.hi < 0.0 && pd_hi.lo > 0.0) {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return Ok(n);
        }
        n *= 2;
        if n > (1 << 20) {
            return Err(format!("UNDECIDED for j = {j} up to {n} pieces per side"));
        }
    }
}

fn parse_boxes(line: &str) -> Vec<I> {
    // all "[lo, hi]" pairs of a line, as exact f64 values of the printed decimals, widened once
    // (the printed decimals are the shortest round-trip representation of the program's f64 end
    // points, so parsing returns the same f64; the widening is an extra safety margin)
    let mut out = Vec::new();
    let mut rest = line;
    while let Some(a) = rest.find('[') {
        let Some(b) = rest[a..].find(']') else { break };
        let inner = &rest[a + 1..a + b];
        let parts: Vec<&str> = inner.split(',').map(|s| s.trim()).collect();
        if parts.len() == 2 {
            if let (Ok(lo), Ok(hi)) = (parts[0].parse::<f64>(), parts[1].parse::<f64>()) {
                out.push(w(lo, hi));
            }
        }
        rest = &rest[a + b + 1..];
    }
    out
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: refnonreg <spiralcert_2000.txt>");
    let text = std::fs::read_to_string(&path).expect("cannot read spiralcert output");

    println!("=== VALIDATION (aborts on failure) ===");
    // known values (to 17 significant digits, from standard tables)
    let checks: [(&str, I, f64); 8] = [
        ("sin(0.4)", sin(frac(4, 10)), 0.38941834230865050),
        ("cos(0.2)", cos(frac(2, 10)), 0.98006657784124163),
        ("sin(1)", sin(int(1)), 0.84147098480789651),
        ("cos(1)", cos(int(1)), 0.54030230586813972),
        ("exp(1)", exp(int(1)), 2.7182818284590452),
        ("exp(-1/2)", exp(frac(-1, 2)), 0.60653065971263342),
        ("sinh(1/2)", sinh(frac(1, 2)), 0.52109530549374736),
        ("sqrt(2)", sqrt(int(2)), 1.4142135623730951),
    ];
    for (name, iv, val) in checks {
        let ok = contains(iv, val) && (iv.hi - iv.lo) < 1e-12;
        println!("  {name} in {}  contains {val}: {ok}", show(iv));
        assert!(ok, "validation failed: {name}");
    }
    let s2c2 = add(powi(sin(frac(7, 10)), 2), powi(cos(frac(7, 10)), 2));
    println!("  sin^2(0.7)+cos^2(0.7) in {} contains 1: {}", show(s2c2), contains(s2c2, 1.0));
    assert!(contains(s2c2, 1.0));
    let at = atan_small(frac(1, 10)); // arctan(0.1) = 0.099668652491162...
    println!("  arctan(0.1) in {} contains 0.09966865249116203: {}", show(at), contains(at, 0.09966865249116203));
    assert!(contains(at, 0.09966865249116203));
    // interval arguments: sin([0.3,0.4]) must contain sin(0.35) = 0.34289780745545134
    let sv = sin(I { lo: 0.3, hi: 0.4 });
    assert!(contains(sv, 0.34289780745545134) && sv.lo < 0.2956 && sv.hi > 0.3894);
    println!("  sin([0.3,0.4]) in {}: ok", show(sv));

    // The square C1 (certified by spiralcert) must be a common zero of (Psi_S, Psi_D) with j = 2:
    // positive validation of psi(); a shifted box must exclude zero: negative validation.
    let mut c1: Vec<I> = Vec::new();
    {
        let mut in_c1 = false;
        for line in text.lines() {
            if line.starts_with("=== C1") {
                in_c1 = true;
                continue;
            }
            if in_c1 && line.starts_with("===") {
                break;
            }
            if in_c1 {
                let t = line.trim_start();
                if t.starts_with("t0 in") || t.starts_with("t1 in") || t.starts_with("t2 in") || t.starts_with("t3 in") {
                    c1.push(parse_boxes(line)[0]);
                }
            }
        }
    }
    assert!(c1.len() == 4, "C1 not found in the certified output");
    let (t0, t1, t2, t3) = (c1[0], c1[1], c1[2], c1[3]);
    let m = div(add(t0, t2), int(2));
    let eta = sub(sub(t0, t2), pi());
    let (ps, pd, om1, om3, psi1, psi3) = psi(2, m, eta);
    println!("  C1: m in {}, eta in {}", show(m), show(eta));
    println!("  C1: Psi_S in {}, Psi_D in {} (both must contain 0)", show(ps), show(pd));
    assert!(contains(ps, 0.0) && contains(pd, 0.0), "validation failed: C1 is not a zero");
    let m_bad = add(m, frac(1, 100));
    let (ps_bad, _, _, _, _, _) = psi(2, m_bad, eta);
    println!("  negative: m shifted by 0.01: Psi_S in {} excludes 0: {}", show(ps_bad), !contains(ps_bad, 0.0));
    assert!(!contains(ps_bad, 0.0));
    let eta_bad = add(eta, frac(1, 100));
    let (_, pd_bad, _, _, _, _) = psi(2, m, eta_bad);
    println!("  negative: eta shifted by 0.01: Psi_D in {} excludes 0: {}", show(pd_bad), !contains(pd_bad, 0.0));
    assert!(!contains(pd_bad, 0.0));
    println!("=== VALIDATION PASSED ===\n");

    println!("=== A. Theorem A: C1 against the rectangle Q_2 (CERTIFIED, interval arithmetic) ===");
    let q_m_lo = mul(int(24), pi());
    let q_m_hi = mul(int(48), pi());
    println!("  m in {} inside [24 pi, 48 pi] = [{:.6}, {:.6}]: {}", show(m), q_m_lo.hi, q_m_hi.lo, m.lo > q_m_lo.hi && m.hi < q_m_hi.lo);
    println!("  eta in {} inside [-0.4, 0]: {}", show(eta), eta.lo > -0.4 && eta.hi < 0.0);
    let om1_c = sub(sub(t1, m), mul(int(5), pi()));
    let om3_c = sub(sub(m, mul(int(4), pi())), t3);
    println!("  t1 - m - 5 pi in {}; omega_1 of Lemma 3.1 at C1 in {}; intersect: {}", show(om1_c), show(om1), om1_c.lo <= om1.hi && om1.lo <= om1_c.hi);
    println!("  m - 4 pi - t3 in {}; omega_3 of Lemma 3.1 at C1 in {}; intersect: {}", show(om3_c), show(om3), om3_c.lo <= om3.hi && om3.lo <= om3_c.hi);
    println!("  psi_1 in {} vs t1 in {}; psi_3 in {} vs t3 in {}", show(psi1), show(t1), show(psi3), show(t3));
    assert!(m.lo > q_m_lo.hi && m.hi < q_m_hi.lo && eta.lo > -0.4 && eta.hi < 0.0);
    println!("  => C1 is a zero of (Psi_S, Psi_D) in the interior of Q_2 with j_1 = 2, j_3 = -2.");
    // j = 3, 4: six-decimal values printed in spiralcert_2000.txt (lines 'seed pattern (1, 13, -1)'
    // and '(1, 17, -1)'); boxes +-2e-6 around the printed decimals (the file states certified
    // enclosures of width <= 1e-7; the printed value is a rounding of a point of the enclosure).
    for (j, ts) in [
        (3i64, [243.576104f64, 260.896285, 263.960438, 284.422664]),
        (4i64, [425.766430f64, 449.359513, 452.442050, 479.176929]),
    ] {
        let b = |x: f64| I { lo: x - 2e-6, hi: x + 2e-6 };
        let (p3, u2, u0, p1) = (b(ts[0]), b(ts[1]), b(ts[2]), b(ts[3]));
        let m = div(add(u0, u2), int(2));
        let eta = sub(sub(u0, u2), pi());
        let (ps, pd, _, _, psi1, psi3) = psi(j, m, eta);
        let inq = m.lo > mul(int(6 * j * j), pi()).hi && m.hi < mul(int(12 * j * j), pi()).lo && eta.hi < 0.0 && eta.lo > -0.8 / (j as f64);
        let meet = |a: I, b: I| a.lo <= b.hi && b.lo <= a.hi;
        println!(
            "  j = {j}: (m, eta) in Q_j: {inq}; Psi_S, Psi_D contain 0: {} {}; psi_1, psi_3 of the lemma meet the printed parameters: {} {}",
            contains(ps, 0.0), contains(pd, 0.0), meet(psi1, p1), meet(psi3, p3)
        );
    }

    println!("\n=== B. Theorem A: boundary signs of Q_j by subdivision (CERTIFIED, independent of the note's inequalities) ===");
    println!("  Q_j = [6 pi j^2, 12 pi j^2] x [-0.8/j, 0]; claims: Psi_S < 0 on m = 6 pi j^2, Psi_S > 0 on m = 12 pi j^2,");
    println!("  Psi_D < 0 on eta = -0.8/j, Psi_D > 0 on eta = 0.");
    let jmax = 60;
    let mut all = true;
    let mut maxn = 0;
    for j in 2..=jmax {
        match certify_j(j) {
            Ok(n) => {
                maxn = maxn.max(n);
            }
            Err(e) => {
                all = false;
                println!("  {e}");
            }
        }
    }
    println!("  j = 2..={jmax}: all four signs certified: {all} (at most {maxn} pieces per side)");
    match certify_j(1) {
        Ok(n) => println!("  j = 1 (not claimed by the note): all four signs certified with {n} pieces (remark only)"),
        Err(_) => println!("  j = 1 (not claimed by the note): signs NOT certified on Q_1 (eta range would be [-0.8, 0])"),
    }

    println!("\n=== C. Theorem A: the constants of the proof for all j >= 2 (CERTIFIED) ===");
    let tan02 = div(sin(frac(2, 10)), cos(frac(2, 10)));
    let ratio = div(add(int(1), tan02), sub(int(1), tan02));
    println!("  (1+tan 0.2)/(1-tan 0.2) in {} <= 1.51: {}", show(ratio), ratio.hi <= 1.51);
    let ds = frac(1, 94); // pi/(4 u_2) with u_2 >= 23.5 pi
    println!("  pi/(4 * 23.5 pi) = 1/94 in {} <= 0.0107: {}; 1.51/94 in {} <= 0.0162: {}", show(ds), ds.hi <= 0.0107, show(mul(frac(151, 100), ds)), mul(frac(151, 100), ds).hi <= 0.0162);
    let s04 = mul(int(2), sin(frac(4, 10)));
    println!("  0.8 * sin(0.4)/0.4 = 2 sin 0.4 in {} >= 0.7788: {}", show(s04), s04.lo >= 0.7788);
    // (b): 2 * 0.7788/j * (5 pi j^2 - 0.011) > 4 pi j + pi + 0.027 for j >= 2.
    //  <=  (10*0.7788 - 4) pi j > pi + 0.027 + 0.0172/j, enough: (7.788 - 4) pi * 2 > pi + 0.04
    let lhs_b = mul(mul(frac(3788, 1000), pi()), int(2));
    let rhs_b = add(pi(), frac(4, 100));
    println!("  (b): 3.788 pi * 2 in {} > pi + 0.04 in {}: {}", show(lhs_b), show(rhs_b), lhs_b.lo > rhs_b.hi);
    // (c) upper side at j = 2 in the note's displayed chain
    let note_mid = add(add(mul(frac(7896, 100), int(4)), mul(frac(399, 10), int(2))), frac(7, 100));
    let note_rhs = mul(frac(989, 10), int(4));
    println!("  (c) NOTE'S DISPLAYED STEP at j = 2: 78.96 j^2 + 39.9 j + 0.07 in {} <= 98.9 j^2 in {}: {}  <-- the slip", show(note_mid), show(note_rhs), note_mid.hi <= note_rhs.lo);
    let true2 = mul(int(2), mul(add(mul(int(4), pi()), frac(107, 10000)), add(mul(int(5), pi()), frac(162, 10000))));
    let need = mul(mul(int(12), pi()), mul(pi(), int(4)));
    println!("  (c) actual quantity at j = 2: 2 (4 pi + 0.0107)(5 pi + 0.0162) in {} < pi * 12 pi j^2 in {}: {}", show(true2), show(need), true2.hi < need.lo);
    // repaired form: pi*12 pi j^2 - 2 (2 pi j + 0.0107)(2 pi j + pi + 0.0162)
    //   = 4 pi j (pi j - pi - 0.0269) - 0.0214 (pi + 0.0162); increasing in j >= 2; at j = 2:
    let rep = sub(
        mul(mul(int(8), pi()), sub(pi(), frac(269, 10000))),
        mul(frac(214, 10000), add(pi(), frac(162, 10000))),
    );
    println!("  (c) repaired, upper side, value at j = 2: 8 pi (pi - 0.0269) - 0.0214 (pi + 0.0162) in {} > 0: {}", show(rep), rep.lo > 0.0);
    // lower side: RHS - LHS >= pi^3 j^4 (12 - 36*0.0162/pi) + 24 pi^3 j^3 - 3 pi^3 j^2 - (pi+0.0162) pi^2/4
    let p3 = powi(pi(), 3);
    let c4 = sub(int(12), div(mul(int(36), frac(162, 10000)), pi()));
    let low = sub(mul(p3, c4), mul(add(pi(), frac(162, 10000)), div(mul(pi(), pi()), int(4))));
    println!("  (c) repaired, lower side: pi^3 (12 - 0.5832/pi) - (pi + 0.0162) pi^2/4 in {} > 0: {} (and 24 j^3 >= 3 j^2)", show(low), low.lo > 0.0);

    println!("\n=== D. Logarithmic spirals: the certified resonant squares of Task 4 against Proposition LS (CERTIFIED) ===");
    println!("  theta_0 = 0, theta_1..3 = t1..t3, kappa = a*.  A = th0 - th2, B = th1 - th3, Delta = th0 + th2 - th1 - th3.");
    println!("  T_min = (max theta - min theta)/(2 pi) is the least T such that the four parameters lie in an interval of length 2 pi T.");
    let one_over_4pi = recip(mul(int(4), pi()));
    println!("  1/(4 pi) in {}", show(one_over_4pi));
    let mut rows = 0;
    let mut min_kt2 = f64::INFINITY;
    let mut min_absd = f64::INFINITY;
    let mut all_above = true;
    let mut all_delta = true;
    for line in text.lines() {
        if !line.trim_start().starts_with("certified resonant a* in") {
            continue;
        }
        let b = parse_boxes(line);
        assert!(b.len() >= 4);
        let (kap, th1, th2, th3) = (b[0], b[1], b[2], b[3]);
        let th0 = int(0);
        let lo = th0.lo.min(th1.lo).min(th2.lo).min(th3.lo);
        let hi = th0.hi.max(th1.hi).max(th2.hi).max(th3.hi);
        // span enclosure: the max and the min are attained by fixed corners (boxes are tiny and
        // far apart); enclose max - min by [max of los - min of his, max of his - min of los]
        let lo2 = th0.hi.min(th1.hi).min(th2.hi).min(th3.hi);
        let hi2 = th0.lo.max(th1.lo).max(th2.lo).max(th3.lo);
        let span = w(hi2 - lo2, hi - lo);
        let t = div(span, mul(int(2), pi()));
        let kt2 = mul(kap, mul(t, t));
        let kt = mul(kap, t);
        let delta = sub(add(th0, th2), add(th1, th3));
        let dpi = div(delta, pi());
        let absd_lo = if delta.lo > 0.0 { delta.lo } else if delta.hi < 0.0 { -delta.hi } else { 0.0 };
        let above = kt2.lo > one_over_4pi.hi;
        let dbig = absd_lo > pi().hi / 2.0;
        all_above &= above;
        all_delta &= dbig;
        min_kt2 = min_kt2.min(kt2.lo);
        min_absd = min_absd.min(absd_lo);
        rows += 1;
        println!(
            "  kappa {:.10}  T_min in [{:.6}, {:.6}]  kappa*T in [{:.6}, {:.6}]  kappa*T^2 in [{:.6}, {:.6}]  Delta/pi in [{:.6}, {:.6}]  kT^2 > 1/(4pi): {}  |Delta| > pi/2: {}",
            kap.lo, t.lo, t.hi, kt.lo, kt.hi, kt2.lo, kt2.hi, dpi.lo, dpi.hi, above, dbig
        );
    }
    println!("  rows: {rows} (22 boxes, 21 distinct a*)");
    println!("  all have kappa T_min^2 > 1/(4 pi): {all_above}; least lower bound of kappa T_min^2: {min_kt2:.6}");
    println!("  all have |Delta| > pi/2: {all_delta}; least lower bound of |Delta|: {min_absd:.6}");

    println!("\n=== E. Proposition LS with c_0 = 1/(4 pi): the constants of the referee's proof (CERTIFIED) ===");
    // kappa <= 1/(4 pi), x <= eps <= 1/2, S = sinh x <= sinh(1/2); sin Delta < S^2; Delta < (pi/2) S^2;
    // c = Delta/sin Delta at the bound; E^2 <= exp(2 kappa Delta); need c (E^2 + S^2) < 2.
    let s = sinh(frac(1, 2));
    let s2 = mul(s, s);
    let dmax = mul(div(pi(), int(2)), s2);
    let c = div(dmax, sin(dmax));
    let e2 = exp(mul(mul(int(2), one_over_4pi), dmax));
    let tot = mul(c, add(e2, s2));
    println!("  sinh(1/2) in {}; S^2 <= {:.6}; Delta < (pi/2) S^2 <= {:.6}", show(s), s2.hi, dmax.hi);
    println!("  c = Delta/sin Delta <= {:.6}; E^2 <= {:.6}; c (E^2 + S^2) <= {:.6} < 2: {}", c.hi, e2.hi, tot.hi, tot.hi < 2.0);
    // n = 0 exclusion: kappa cosh(kappa pi/2) <= 2/pi for kappa <= 2/5
    let kk = frac(2, 5);
    let arg = mul(kk, div(pi(), int(2)));
    let cosh = div(add(exp(arg), exp(neg(arg))), int(2));
    let lhs = mul(kk, cosh);
    let rhs = div(int(2), pi());
    println!("  n = 0 case: 0.4 cosh(0.2 pi) in {} < 2/pi in {}: {}", show(lhs), show(rhs), lhs.hi < rhs.lo);
    // Lemma R (kappa <= 1/10, kappa T <= 1/10): eps <= pi/5, sinh^2(pi/5) <= 1/2, Delta <= pi/6,
    // c <= pi/3, E^2 <= exp(pi/30)
    let s5 = sinh(div(pi(), int(5)));
    let s52 = mul(s5, s5);
    let totr = mul(div(pi(), int(3)), add(exp(div(pi(), int(30))), frac(1, 2)));
    println!("  Lemma R: sinh^2(pi/5) in {} <= 1/2: {}; (pi/3)(exp(pi/30) + 1/2) in {} < 2: {}", show(s52), s52.hi <= 0.5, show(totr), totr.hi < 2.0);

    println!("\n=== F. Sanity checks in plain f64 (floating point, unconfirmed; not used in any proof) ===");
    // F1: the identities cosh((i-kappa)A) = exp(-(i-kappa)Delta), cosh((i-kappa)B) = exp((i-kappa)Delta)
    // at the midpoints of the certified boxes.
    let mut worst = 0.0f64;
    for line in text.lines() {
        if !line.trim_start().starts_with("certified resonant a* in") {
            continue;
        }
        let b = parse_boxes(line);
        let mid = |i: I| 0.5 * (i.lo + i.hi);
        let (k, t1, t2, t3) = (mid(b[0]), mid(b[1]), mid(b[2]), mid(b[3]));
        let a = -t2;
        let bb = t1 - t3;
        let d = t2 - t1 - t3;
        // cosh((i-k)X) = cos X cosh kX - i sin X sinh kX
        let ca = (a.cos() * (k * a).cosh(), -a.sin() * (k * a).sinh());
        let cb = (bb.cos() * (k * bb).cosh(), -bb.sin() * (k * bb).sinh());
        let ea = ((k * d).exp() * d.cos(), -(k * d).exp() * d.sin());
        let eb = ((-k * d).exp() * d.cos(), (-k * d).exp() * d.sin());
        let r = (ca.0 - ea.0).abs().max((ca.1 - ea.1).abs()).max((cb.0 - eb.0).abs()).max((cb.1 - eb.1).abs());
        worst = worst.max(r);
    }
    println!("  F1 (floating point, unconfirmed): largest residual of the two Step 1 identities over the certified squares: {worst:.3e}");
    // F2: the one-parameter family (x, a, y, b)(kappa, Delta) of the referee's proof and the
    // inequality x - y < kappa (a + b); also the exact relations sinh y = sin a / E, sin b = sinh x / E.
    let mut worst_ratio = 0.0f64;
    let mut cnt = 0u64;
    let mut worst_id = 0.0f64;
    for ik in 1..=100 {
        let kap = 0.001 * ik as f64; // up to 0.1
        for id in 1..=2000 {
            let d = 0.0005 * id as f64; // Delta up to 1.0
            let e = (kap * d).exp();
            let sd = d.sin();
            let dd = e * e - 1.0;
            let u = 0.5 * (dd + (dd * dd + 4.0 * e * e * sd * sd).sqrt()); // sinh^2 x
            let v = u - dd; // sin^2 a
            if v >= 1.0 || u / (e * e) >= 1.0 {
                continue;
            }
            let x = u.sqrt().asinh();
            let a = v.sqrt().asin();
            let y = (v.sqrt() / e).asinh();
            let b = (u.sqrt() / e).asin();
            // residuals of the four defining equations for (y, b)
            let r1 = (y.sinh() * b.sin() - sd / e).abs();
            let r2 = (b.sin().powi(2) - y.sinh().powi(2) - (1.0 - 1.0 / (e * e))).abs();
            // cos Delta > 0 consistency: cosh x cos a = E cos Delta
            let r3 = (x.cosh() * a.cos() - e * d.cos()).abs();
            worst_id = worst_id.max(r1).max(r2).max(r3);
            if x > 0.63 {
                continue;
            }
            let ratio = (x - y) / (kap * (a + b));
            worst_ratio = worst_ratio.max(ratio);
            cnt += 1;
        }
    }
    println!("  F2 (floating point, unconfirmed): {cnt} grid points with kappa <= 0.1, x <= 0.63: max of (x-y)/(kappa(a+b)) = {worst_ratio:.6} (the proof needs < 1; the expansion predicts about 1/2); largest identity residual {worst_id:.3e}");
}
