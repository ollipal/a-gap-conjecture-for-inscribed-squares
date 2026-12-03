// refbeadconst: interval check of the decimal constants of Section "beads" of the spirals paper
// (papers/spirals/sp_beads.tex) that are not certified by beads_cert.rs or refbeads.rs.
//
// Standalone (no dependencies). Build and run from code/:
//   rustc -O -o /tmp/refbeadconst rust/src/bin/refbeadconst.rs && /tmp/refbeadconst > results/beads/refbeadconst.txt
//
// Every line of the output is an inequality between enclosures. An inequality is printed as PROVED only
// if it holds for all points of the enclosures; otherwise the program prints NOT PROVED and exits with
// status 1 at the end. Nothing is guessed.
//
// Interval arithmetic: round to nearest, then widen by one ulp on each side. exp by argument halving and
// a Taylor polynomial with remainder; log by a verified bracket (exp of the candidate bounds); sqrt from
// the correctly rounded f64 sqrt, widened. No sine, cosine or arctangent is used: where the paper needs
// an arcsine it is bounded by arcsin x <= x / sqrt(1 - x^2) (0 <= x < 1).
//
// VALIDATION (printed first; the program aborts if it fails): enclosures of e, e^-1, log 2, sinh 1,
// cosh 1, sqrt 2, exp(-10), pi against digits known independently; and two NEGATIVE controls, statements that
// are false and must come out as certified false: "h(1.0958) >= 0.01" (the constant of the first draft
// of the proof, corrected by the referee) and "8 sinh(pi) > 93".

use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug)]
struct Iv {
    lo: f64,
    hi: f64,
}
fn iv(lo: f64, hi: f64) -> Iv {
    assert!(lo.is_finite() && hi.is_finite() && lo <= hi, "bad interval [{}, {}]", lo, hi);
    Iv { lo, hi }
}
fn out(lo: f64, hi: f64) -> Iv {
    iv(lo.next_down(), hi.next_up())
}
/// a small integer or dyadic number, exactly
fn ex(x: f64) -> Iv {
    iv(x, x)
}
/// the rational n/d with integers n, d (exactly representable), enclosed
fn rat(n: i64, d: i64) -> Iv {
    assert!(d > 0 && n.abs() < (1i64 << 52) && d < (1i64 << 52));
    ex(n as f64) / ex(d as f64)
}
/// a decimal constant given as an integer mantissa and a power of ten: m / 10^k, enclosed
fn dec(m: i64, k: u32) -> Iv {
    rat(m, 10i64.pow(k))
}
impl Add for Iv {
    type Output = Iv;
    fn add(self, o: Iv) -> Iv {
        out(self.lo + o.lo, self.hi + o.hi)
    }
}
impl Sub for Iv {
    type Output = Iv;
    fn sub(self, o: Iv) -> Iv {
        out(self.lo - o.hi, self.hi - o.lo)
    }
}
impl Neg for Iv {
    type Output = Iv;
    fn neg(self) -> Iv {
        iv(-self.hi, -self.lo)
    }
}
impl Mul for Iv {
    type Output = Iv;
    fn mul(self, o: Iv) -> Iv {
        let c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let lo = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let hi = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        out(lo, hi)
    }
}
impl Div for Iv {
    type Output = Iv;
    fn div(self, o: Iv) -> Iv {
        assert!(o.lo > 0.0 || o.hi < 0.0, "division by an interval containing 0");
        let c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi];
        let lo = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let hi = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        out(lo, hi)
    }
}
impl Iv {
    fn sqrt(self) -> Iv {
        assert!(self.lo >= 0.0);
        let lo = self.lo.sqrt().next_down().max(0.0);
        iv(lo, self.hi.sqrt().next_up())
    }
    fn sq(self) -> Iv {
        self * self
    }
}

/// exp of a point, enclosed. |y| <= 1/2 after halving k times; Taylor to degree 18, remainder
/// |y|^19/19! * e^{1/2} <= 2 |y|^19/19!.
fn exp_pt(x: f64) -> Iv {
    assert!(x.abs() < 700.0);
    let mut k = 0u32;
    let mut y = x;
    while y.abs() > 0.5 {
        y *= 0.5; // exact
        k += 1;
    }
    let yi = ex(y);
    let mut term = ex(1.0);
    let mut sum = ex(1.0);
    for n in 1..=18 {
        term = term * yi / ex(n as f64);
        sum = sum + term;
    }
    let rem = (term * yi / ex(19.0)) * ex(2.0);
    let r = rem.lo.abs().max(rem.hi.abs());
    let mut e = out(sum.lo - r, sum.hi + r);
    assert!(e.lo > 0.0);
    for _ in 0..k {
        e = e.sq();
    }
    e
}
fn exp(x: Iv) -> Iv {
    iv(exp_pt(x.lo).lo, exp_pt(x.hi).hi)
}
/// log of a positive point, enclosed: the bracket [l - d, l + d] is verified with exp.
fn ln_pt(x: f64) -> Iv {
    assert!(x > 0.0);
    let l = x.ln();
    let d = 1e-13 * (1.0 + l.abs());
    let (a, b) = (l - d, l + d);
    assert!(exp_pt(a).hi <= x && exp_pt(b).lo >= x, "log bracket not verified");
    iv(a, b)
}
fn ln(x: Iv) -> Iv {
    iv(ln_pt(x.lo).lo, ln_pt(x.hi).hi)
}
fn sinh(x: Iv) -> Iv {
    (exp(x) - exp(-x)) / ex(2.0)
}
fn cosh(x: Iv) -> Iv {
    // used only for x >= 0, where cosh is increasing
    assert!(x.lo >= 0.0);
    let a = (exp(ex(x.lo)) + exp(ex(-x.lo))) / ex(2.0);
    let b = (exp(ex(x.hi)) + exp(ex(-x.hi))) / ex(2.0);
    iv(a.lo, b.hi)
}
fn pi() -> Iv {
    // 3.141592653589793 (f64) < pi < its successor
    iv(std::f64::consts::PI, std::f64::consts::PI.next_up())
}
/// the functions of the section
fn h(p: Iv) -> Iv {
    exp(-(ex(8.0) * sinh(p / ex(2.0))))
}
fn ell(p: Iv) -> Iv {
    assert!(p.lo >= 0.0);
    ex(4.0) * cosh(p / ex(2.0))
}
fn r(p: Iv) -> Iv {
    (ex(1.0) + h(p)).sqrt()
}
/// upper bound of arcsin x for 0 <= x < 1: x / sqrt(1 - x^2)
fn asin_up(x: Iv) -> Iv {
    assert!(x.lo >= 0.0 && x.hi < 1.0);
    x / (ex(1.0) - x.sq()).sqrt()
}

struct Tally {
    proved: usize,
    failed: usize,
}
impl Tally {
    /// a < b for all points
    fn lt(&mut self, what: &str, a: Iv, b: Iv) {
        let ok = a.hi < b.lo;
        self.line(what, a, "<", b, ok);
    }
    fn le(&mut self, what: &str, a: Iv, b: Iv) {
        let ok = a.hi <= b.lo;
        self.line(what, a, "<=", b, ok);
    }
    /// a <= b for integers (exact)
    fn int_le(&mut self, what: &str, a: i64, b: i64) {
        let ok = a <= b;
        if ok {
            self.proved += 1;
        } else {
            self.failed += 1;
        }
        println!("  {}  {}:  {} <= {}", if ok { "PROVED    " } else { "NOT PROVED" }, what, a, b);
    }
    fn line(&mut self, what: &str, a: Iv, rel: &str, b: Iv, ok: bool) {
        if ok {
            self.proved += 1;
        } else {
            self.failed += 1;
        }
        println!(
            "  {}  {}:  [{:.10e}, {:.10e}] {} [{:.10e}, {:.10e}]",
            if ok { "PROVED    " } else { "NOT PROVED" },
            what,
            a.lo,
            a.hi,
            rel,
            b.lo,
            b.hi
        );
    }
}

fn contains(x: Iv, lo: f64, hi: f64) -> bool {
    // the enclosure x must lie inside the known bracket [lo, hi] widened by 1e-12 and contain its middle
    x.lo >= lo - 1e-12 && x.hi <= hi + 1e-12 && x.lo <= 0.5 * (lo + hi) && x.hi >= 0.5 * (lo + hi)
}

fn main() {
    println!("refbeadconst: interval check of the decimal constants of the section on beads (spirals paper)");
    println!("h(p) = exp(-8 sinh(p/2)), ell(p) = 4 cosh(p/2), r(p) = sqrt(1 + h(p))");
    println!();
    println!("VALIDATION");
    let checks: [(&str, Iv, f64, f64); 7] = [
        ("e", exp(ex(1.0)), 2.718281828459045, 2.718281828459046),
        ("exp(-1)", exp(ex(-1.0)), 0.367879441171442, 0.367879441171443),
        ("log 2", ln(ex(2.0)), 0.693147180559945, 0.693147180559946),
        ("sinh 1", sinh(ex(1.0)), 1.175201193643801, 1.175201193643802),
        ("cosh 1", cosh(ex(1.0)), 1.543080634815243, 1.543080634815244),
        ("sqrt 2", ex(2.0).sqrt(), 1.414213562373095, 1.414213562373096),
        ("exp(-10)", exp(ex(-10.0)), 4.539992976248485e-5, 4.539992976248486e-5),
    ];
    for (name, x, lo, hi) in checks {
        let ok = contains(x, lo, hi);
        println!("  {} in [{:.16e}, {:.16e}]  known digits [{}, {}]  {}", name, x.lo, x.hi, lo, hi, if ok { "ok" } else { "FAILED" });
        assert!(ok, "validation failed: {}", name);
    }
    let p = pi();
    // the f64 nearest to pi is 0x400921FB54442D18 = 3.14159265358979311599..., below pi = 3.14159265358979323846...;
    // its successor is 3.14159265358979356008..., above pi
    assert!(p.lo.to_bits() == 0x400921FB54442D18 && p.hi.to_bits() == 0x400921FB54442D19);
    println!("  pi in [{:.16e}, {:.16e}]  ok", p.lo, p.hi);
    // negative controls: false statements must be certified false
    let n1 = h(dec(10958, 4));
    let neg1 = n1.hi < 0.01;
    println!("  NEGATIVE control: h(1.0958) in [{:.8e}, {:.8e}]; 'h(1.0958) >= 0.01' certified false: {}", n1.lo, n1.hi, neg1);
    assert!(neg1);
    let n2 = ex(8.0) * sinh(p);
    let neg2 = n2.hi < 93.0;
    println!("  NEGATIVE control: 8 sinh(pi) in [{:.10}, {:.10}]; '8 sinh(pi) > 93' certified false: {}", n2.lo, n2.hi, neg2);
    assert!(neg2);
    println!("VALIDATION PASSED");
    println!();

    let mut t = Tally { proved: 0, failed: 0 };
    let one = ex(1.0);
    let two = ex(2.0);
    let rt2 = two.sqrt();
    let h2pi = h(two * p);
    let h3pi = h(ex(3.0) * p);
    let l2pi = ell(two * p);
    let l3pi = ell(ex(3.0) * p);

    println!("A. The cap (Section 'Jordan arc, smoothness, non-regularity')");
    t.lt("8 sinh(pi) > 92", ex(92.0), ex(8.0) * sinh(p));
    t.lt("ell(2 pi) < 47", l2pi, ex(47.0));
    t.lt("a_k <= ell(2 pi) h(2 pi)/2 < 1e-38", l2pi * h2pi / two, ex(1e-38));
    t.lt("(C3): h(2 pi) ell(3 pi)^2 h(3 pi) < 1 (the product decreases in T)", h2pi * l3pi.sq() * h3pi, one);
    t.lt("(C2): 5 eps < 2 r_+, from eps <= h(2 pi)/2", ex(5.0) * h2pi / two, two);
    let eta = |x: Iv| ex(3.0) * x.sq() - two * x * x.sq();
    let err = ex(1e-37);
    t.le("cap simple: eta(0.3) + 1e-37 <= 0.217", eta(dec(3, 1)) + err, dec(217, 3));
    t.le("cap simple: eta(0.4) - 1e-37 >= 0.351", dec(351, 3), eta(dec(4, 1)) - err);
    t.le("cap simple: eta(0.6) + 1e-37 <= 0.649", eta(dec(6, 1)) + err, dec(649, 3));
    t.le("cap simple: eta(0.7) - 1e-37 >= 0.783", dec(783, 3), eta(dec(7, 1)) - err);
    t.lt("cap simple: 0.217 < 0.351 and 0.649 < 0.783", dec(649, 3) - dec(351, 3), dec(783, 3) - dec(217, 3) + dec(298, 3));
    t.lt("cap: xi' >= 0.4 - 1e-37 > 0 on [0, 0.4] (xi' = 2 - 4 tau)", err, two - ex(4.0) * dec(4, 1));
    t.lt("cap: eta' >= 6 * 0.3 * 0.7 - 1e-37 > 0 on [0.3, 0.7]", err, ex(6.0) * dec(3, 1) * dec(7, 1));
    t.lt("figure: h(2) < 1e-4", h(two), dec(1, 4));
    println!();

    println!("B. Reduction to one bead (units of R_i; R_j <= R_i/1000 for j > i)");
    let rm1 = r(-one);
    t.lt("r(-1) > 8.1", dec(81, 1), rm1);
    t.lt("r(-1) < 8.11", rm1, dec(811, 2));
    t.lt("delta * (3/2)/80 < 0.0624, with delta <= 3.326255 (certified in beads_cert.txt)", dec(3326255, 6) * rat(3, 160), dec(624, 4));
    t.lt("REMARK: delta * (3/2)/80 > 0.062367 already for delta >= 3.326253, so '<= 0.062367' is false in the last digit", dec(62367, 6), dec(3326253, 6) * rat(3, 160));
    t.le("D_0 >= 200 (1 - 1/1000) - 2 sqrt2 >= 196.9", dec(1969, 1), ex(200.0) * (one - dec(1, 3)) - two * rt2);
    t.le("D_0 <= 200 + 2 sqrt2 <= 203", ex(200.0) + two * rt2, ex(203.0));
    t.lt("side >= 196.9/sqrt2 > 139", ex(139.0), dec(1969, 1) / rt2);
    t.lt("2 sqrt2 < 139", two * rt2, ex(139.0));
    t.le("200/1000 + sqrt2/1000 <= 0.202", dec(2, 1) + rt2 / ex(1000.0), dec(202, 3));
    t.le("2 * 0.202 <= 0.41", two * dec(202, 3), dec(41, 2));
    t.lt("sqrt2 * 203 < 288", rt2 * ex(203.0), ex(288.0));
    t.lt("288 < 196900", ex(288.0), ex(196900.0));
    t.le("288 + sqrt2 <= 290", ex(288.0) + rt2, ex(290.0));
    t.le("D' >= (200 - sqrt2) - 0.202 >= 196.8", dec(1968, 1), ex(200.0) - rt2 - dec(202, 3));
    t.le("|e| <= sqrt2 (1 + 1/1000) <= 2.83", rt2 * (one + dec(1, 3)), dec(283, 2));
    t.le("|y(P_i)| <= sqrt2 <= 1.42", rt2, dec(142, 2));
    t.lt("side case: 196.8 - 2.83 - 1.42 > 190", ex(190.0), dec(1968, 1) - dec(283, 2) - dec(142, 2));
    t.lt("diagonal case: 196.8/2 - 1.42 - 1.42 > 95", ex(95.0), dec(1968, 1) / two - dec(142, 2) - dec(142, 2));
    t.lt("8.11 < 95", dec(811, 2), ex(95.0));
    t.lt("4 + sqrt2 < 5.4143", ex(4.0) + rt2, dec(54143, 4));
    t.lt("r(-0.82) > 5.4143", dec(54143, 4), r(-dec(82, 2)));
    t.le("r(-0.82) >= 5.4914", dec(54914, 4), r(-dec(82, 2)));
    println!();

    println!("C. One bead: zones");
    let hf = h(ex(3.0));
    t.lt("h(3) < 4.0007e-8", hf, dec(40007, 12));
    t.lt("2 h(3) < 0.01", two * hf, dec(1, 2));
    t.lt("h_+ <= h(2 pi) < 0.01", h2pi, dec(1, 2));
    println!("  Thin zone, h_0 <= 0.01. Given: 2 sqrt2 rho |m| <= h_0, |m|^2 + rho^2 >= 1.");
    let h0 = dec(1, 2);
    let prod = h0 / (two * rt2); // bound of rho |m|
    // Case N: |m| <= rho, so rho^2 >= 1/2, |m| <= prod / sqrt(1/2), rho^2 >= 1 - |m|^2
    let mmax = prod / (one / two).sqrt();
    let rho2min = one - mmax.sq();
    t.le("Case N: rho^2 >= 1 - (h_0/2)^2 >= 0.99997", dec(99997, 5), rho2min);
    let ratio_coeff = (one / (two * rt2)) / dec(99997, 5); // |m|/rho <= coeff * h_0
    t.le("Case N: |m|/rho <= h_0/(2 sqrt2 * 0.99997) <= 0.3537 h_0", ratio_coeff, dec(3537, 4));
    t.le("Case N: 2 arcsin(0.3537 * 0.01) <= 0.0071", two * asin_up(dec(3537, 4) * h0), dec(71, 4));
    // Case S: |m| > rho: |m|^2 >= 0.99997, rho <= prod/|m|
    let side_coeff = rt2 * (one / (two * rt2)) / dec(99997, 5).sqrt();
    t.le("Case S: side = sqrt2 rho <= h_0/(2 sqrt(0.99997)) <= 0.50001 h_0", side_coeff, dec(50001, 5));
    // rho/|m| <= rho|m|/|m|^2 <= coeff * h_0 with the same coeff as in Case N; arcsin x <= x/sqrt(1-x^2)
    let x = dec(3537, 4) * h0;
    t.le("Case S: 2 arcsin(0.3537 h_0) <= 2 * 0.3537 h_0/sqrt(1 - (0.3537 * 0.01)^2) <= 0.72 h_0", two * dec(3537, 4) / (one - x.sq()).sqrt(), dec(72, 2));
    t.le("p_0 >= 1.0956: h(1.0956) >= 0.01", h0, h(dec(10956, 4)));
    t.le("log 2/ell(1.0956) <= 0.15020", ln(two) / ell(dec(10956, 4)), dec(15020, 5));
    // at h = 0.01: sinh(p/2) = log(100)/8, ell = 4 sqrt(1 + sinh^2)
    let sh = ln(ex(100.0)) / ex(8.0);
    let lh = ex(4.0) * (one + sh.sq()).sqrt() * h0;
    t.le("ell h at h = 0.01 is <= 0.04616", lh, dec(4616, 5));
    println!("  Lemma BN");
    t.lt("(b): 0.16 ell(2 pi - 0.16) > log 2, so h(p_e - 0.16) > 2 h_+", ln(two), dec(16, 2) * ell(two * p - dec(16, 2)));
    t.le("(b): 0.0071 + h(2 pi)/2 <= 0.008 (cap within eps <= h_+/2 of the angle pi)", dec(71, 4) + h2pi / two, dec(8, 3));
    t.le("(b): 0.008 + 0.0071 <= 0.0151 <= 0.016", dec(8, 3) + dec(71, 4), dec(16, 3));
    t.lt("(b): 3 pi/2 - 0.016 > pi + 0.001 and 3 pi/2 + 0.016 < 2 pi - 0.16", p + dec(1, 3) + dec(16, 3), ex(3.0) * p / two);
    t.lt("(b): 3 pi/2 + 0.016 < 2 pi - 0.16", ex(3.0) * p / two + dec(16, 3), two * p - dec(16, 2));
    t.lt("(b): pi/2 + 0.008 < pi and pi/2 - 0.008 > 0 (z_0 near pi/2 is possible, near 3 pi/2 not)", dec(8, 3), p / two);
    println!("  Lemma BD");
    t.int_le("(i): 0.72 * 0.01 <= 0.0072 (integers, units 1e-4)", 72 * 1, 72);
    t.lt("(i): 0.1502 + 0.0072 < pi", dec(1502, 4) + dec(72, 4), p);
    t.le("(ii): sl <= ell h/2 <= 0.04616/2 <= 0.0231", dec(4616, 5) / two, dec(231, 4));
    t.lt("(ii): 0.0072 + 0.0231 < pi/2", dec(72, 4) + dec(231, 4), p / two);
    t.le("(ii): cap angle <= (eps/2)/0.99 <= (h_+/4)/0.99 <= 0.26 h_+", (one / ex(4.0)) / dec(99, 2), dec(26, 2));
    t.int_le("(ii): 0.72 + 0.26/2 <= 0.85 (integers, units 1e-2)", 72 + 13, 85);
    t.le("(ii): ell(p_e)/ell(p_0) <= exp(omega/2) <= exp(0.00425) <= 1.01", exp(dec(425, 5)), dec(101, 2));
    t.lt("(ii): exp(0.85 * 1.01 * 0.04616) < 2", exp(dec(85, 2) * dec(101, 2) * dec(4616, 5)), two);
    let a = (p - dec(85, 4)) / two;
    t.le("(iv): a = (pi - 0.0085)/2 >= 1.5665", dec(15665, 4), a);
    let br = sinh(dec(5478, 4) + dec(15665, 4)) - sinh(dec(5478, 4));
    t.le("(iv): sinh(0.5478 + 1.5665) - sinh(0.5478) >= 3.5059", dec(35059, 4), br);
    t.le("(iv): 8 * 3.5059 >= 28", ex(28.0), ex(8.0) * dec(35059, 4));
    t.le("(iv): sqrt(1.01) <= 1.01, so h_next (1 + sqrt(1 + h_0)) <= 2.01 h_next", (one + h0).sqrt(), dec(101, 2));
    let wcoef = (one - dec(201, 2) * exp(-ex(28.0))) / (two * (one + h0));
    t.le("(iv): w/h_0 >= (1 - 2.01 e^-28)/(2 * 1.01) >= 1/2.03", one / dec(203, 2), wcoef);
    t.lt("(iv): 0.04616 * 0.72 < 0.04", dec(4616, 5) * dec(72, 2), dec(4, 2));
    t.int_le("(iv): 1 - 0.04/2 >= 0.98 (integers, units 1e-2; 1 - e^-t >= t - t^2/2 = t (1 - t/2))", 98, 100 - 2);
    t.le("(iv): 0.98/2.03 >= 0.48", dec(48, 2), dec(98, 2) / dec(203, 2));
    t.le("(v): cosh(1.5665) >= 2.4993", dec(24993, 4), cosh(dec(15665, 4)));
    t.lt("(v): 0.48 * 4 = 1.92 > 1", one, dec(48, 2) * ex(4.0));
    println!();

    println!("D. The hairpin (all T >= 1; h_+ <= h(2 pi), h_-/h_+ <= h(3 pi)/h(2 pi), eps <= h_+/2)");
    t.le("side <= 0.50001 * 2 h_+ <= 1.0001 h_+", dec(50001, 5) * two, dec(10001, 4));
    t.le("diagonal <= sqrt2 * 1.0001 h_+ <= 1.5 h_+", rt2 * dec(10001, 4), dec(15, 1));
    let epscoef = (one - h3pi / h2pi) / (two * (one + h2pi).sqrt());
    t.le("eps/h_+ >= (1 - h_-/h_+)/(2 sqrt(1 + h_+)) >= 0.49", dec(49, 2), epscoef);
    t.le("s_0/eps >= 0.95/sqrt(1 + 2 h(2 pi)) >= 0.94  (r sin s_0 >= 0.95 eps, r <= sqrt(1 + 2 h_+))", dec(94, 2), dec(95, 2) / (one + two * h2pi).sqrt());
    t.le("s_1/eps <= 0.05/sqrt(1 - 0.05^2) <= 0.06  (sin s_1 <= 0.05 eps, eps < 1)", dec(5, 2) / (one - dec(5, 2).sq()).sqrt(), dec(6, 2));
    let x3 = dec(105, 2) * h2pi / two;
    t.le("s_3/eps <= 1.05/sqrt(1 - (1.05 eps)^2) <= 1.07  (sin s_3 <= 1.05 eps)", dec(105, 2) / (one - x3.sq()).sqrt(), dec(107, 2));
    t.lt("ell(p_e + pi) * 1.07 eps <= ell(3 pi) * 1.07 h(2 pi)/2 < 1e-37 < log 2, so h(c_3) <= 2 h_-", l3pi * dec(107, 2) * h2pi / two, ex(1e-37));
    t.le("ell(p_e - 2 eps)/ell(p_e) >= exp(-eps) >= exp(-h(2 pi)/2) >= 0.99", dec(99, 2), exp(-(h2pi / two)));
    t.int_le("0.94 - 0.06 >= 0.88 (integers, units 1e-2)", 88, 94 - 6);
    t.le("0.99 * 0.88 >= 0.87", dec(87, 2), dec(99, 2) * dec(88, 2));
    t.le("0.87 * 0.49 >= 0.4", dec(4, 1), dec(87, 2) * dec(49, 2));
    t.lt("cosh(pi/2) > 2.5", dec(25, 1), cosh(p / two));
    t.lt("0.8 cosh(1) > 1", one, dec(8, 1) * cosh(one));
    t.le("y = pi T >= pi >= 1", one, p);
    println!();

    println!("RESULT: {} inequalities PROVED, {} NOT PROVED", t.proved, t.failed);
    if t.failed > 0 {
        std::process::exit(1);
    }
}
