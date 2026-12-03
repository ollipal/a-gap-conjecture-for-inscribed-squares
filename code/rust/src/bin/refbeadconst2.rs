// refbeadconst2: interval check of the decimal constants of the sections "Rectangles on the arc" and
// "Coils converging to a circle" of the paper on beads (papers/beads/beads_rect.tex, beads_coils.tex)
// that are written by hand in the text, and of the bounds quoted there from single printed numbers of
// the result files. It continues refbeadconst.rs (same interval kernel, copied; no dependencies).
//
// Build and run from code/:
//   cargo build --release --manifest-path rust/Cargo.toml --bin refbeadconst2
//   rust/target/release/refbeadconst2 > results/beads/refbeadconst2.txt
//
// Every line of the output is an inequality between enclosures. An inequality is printed as PROVED only
// if it holds for all points of the enclosures; otherwise the program prints NOT PROVED and exits with
// status 1 at the end. Nothing is guessed.
//
// Interval arithmetic: as in refbeadconst.rs (round to nearest, widen by one ulp on each side; exp by
// halving and a Taylor polynomial with remainder; log by a verified bracket). New here: sine and cosine
// on [0, 1] by their alternating Taylor series with the first omitted term as remainder, and the sines,
// cosines and tangents of pi/8, pi/12, pi/16 by half-angle formulas (square roots only). The two routes
// are compared in the validation. Arcsine and arctangent are bounded by arcsin x <= x/sqrt(1 - x^2) and
// arctan x <= x.
//
// VALIDATION (printed first; the program aborts if it fails): known digits of e, log 2, sinh 1, cosh 1,
// sqrt 2, sin(1/2), cos(1/2), sin(pi/16), tan(pi/16); agreement of the Taylor and the half-angle
// enclosures of sin(pi/8) and cos(pi/8); and four NEGATIVE controls, false statements that must come out
// as certified false: "0.195 * 196.9 >= 38.4" and "203/0.195 <= 1041" (the reduction of the draft, which
// quoted kappa > 0.195 only), "0.8 tan(pi/16) cosh(1) > 1" (the hairpin inequality needs y >= pi), and
// "0.0151 * 0.01 - 1.9799 + 0.01 * 0.0156 <= -1.9796" (a constant of the draft of Theorem E).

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


/// sin of a point of [0, 1], enclosed: alternating series, terms decreasing, remainder <= first omitted term.
fn sin_pt(x: f64) -> Iv {
    assert!((0.0..=1.0).contains(&x));
    let xi = ex(x);
    let x2 = xi.sq();
    let mut term = xi;
    let mut sum = xi;
    for k in 1..=12 {
        term = -(term * x2 / ex(((2 * k) * (2 * k + 1)) as f64));
        sum = sum + term;
    }
    let rem = term * x2 / ex((26 * 27) as f64);
    let rr = rem.lo.abs().max(rem.hi.abs());
    out(sum.lo - rr, sum.hi + rr)
}
fn cos_pt(x: f64) -> Iv {
    assert!((0.0..=1.0).contains(&x));
    let xi = ex(x);
    let x2 = xi.sq();
    let mut term = ex(1.0);
    let mut sum = ex(1.0);
    for k in 1..=12 {
        term = -(term * x2 / ex(((2 * k - 1) * (2 * k)) as f64));
        sum = sum + term;
    }
    let rem = term * x2 / ex((25 * 26) as f64);
    let rr = rem.lo.abs().max(rem.hi.abs());
    out(sum.lo - rr, sum.hi + rr)
}
/// sin is increasing and cos decreasing on [0, 1]
fn sin(x: Iv) -> Iv {
    iv(sin_pt(x.lo).lo, sin_pt(x.hi).hi)
}
fn cos(x: Iv) -> Iv {
    iv(cos_pt(x.hi).lo, cos_pt(x.lo).hi)
}
/// L(p) = 8 sinh(p/2) of the bead
fn bigl(p: Iv) -> Iv {
    ex(8.0) * sinh(p / ex(2.0))
}

/// a false statement "a >= b" (or "a > b") must be certified false: a < b for all points
fn neg_control(what: &str, a: Iv, b: Iv) {
    let ok = a.hi < b.lo;
    println!("  NEGATIVE control: '{}' certified false ([{:.10e}, {:.10e}] < [{:.10e}, {:.10e}]): {}", what, a.lo, a.hi, b.lo, b.hi, ok);
    assert!(ok, "negative control failed: {}", what);
}
fn contains(x: Iv, lo: f64, hi: f64) -> bool {
    // the enclosure x must lie inside the known bracket [lo, hi] widened by 1e-12 and contain its middle
    x.lo >= lo - 1e-12 && x.hi <= hi + 1e-12 && x.lo <= 0.5 * (lo + hi) && x.hi >= 0.5 * (lo + hi)
}

/// hypotheses (Q'), (S'), (L') of the one-evaluation proposition at p_lo, for a law L with l = L' and period per
/// (pi for a double coil), shape bounds kappa (lower), mu (upper), phi_s (lower), and om = theta + add.
/// Returns (theta, om, Q', S', rho, c_w, c_w termwise, product, product with the termwise constant).
#[allow(clippy::too_many_arguments)]
fn thin(lfun: &dyn Fn(Iv) -> Iv, lam: Iv, plo: Iv, per: Iv, kappa: Iv, mu: Iv, phis: Iv, cap: bool) -> (Iv, Iv, Iv, Iv, Iv, Iv, Iv, Iv, Iv) {
    let one = ex(1.0);
    let two = ex(2.0);
    let l0 = lfun(plo);
    let xh = ex(exp(-l0).hi); // X: upper bound of h(p_lo)
    let nu = xh / (ex(4.0) * kappa);
    assert!(nu.hi < 0.25);
    let theta = ex((two * asin_up(nu / (one - nu))).hi);
    let om = if cap { ex((theta + dec(13, 2) * xh).hi) } else { theta };
    let q = lam * (phis - theta);
    let s = theta + lam * xh / two; // arctan x <= x
    let l1 = lfun(plo + per - om);
    let rho = exp(-(l1 - l0));
    let cw = ((one - rho) / mu - (one + xh).sqrt() * rho) / (two * (one + xh));
    let cwt = (one - rho) / (two * mu * (one + xh)) - rho / two;
    let u = lam * xh;
    assert!(u.hi < 2.0 && cw.lo > 0.0 && cwt.lo > 0.0);
    let e = exp(l1 - two * l0);
    let pr = ex(lam.lo) * ex(cw.lo) * (one - u / two) * e;
    let prt = ex(lam.lo) * ex(cwt.lo) * (one - u / two) * e;
    (theta, om, q, s, rho, cw, cwt, pr, prt)
}

fn main() {
    println!("refbeadconst2: interval check of the hand constants of the sections on rectangles and on coils (paper on beads)");
    println!("h(p) = exp(-8 sinh(p/2)), ell(p) = 4 cosh(p/2), r(p) = sqrt(1 + h(p)), L(p) = 8 sinh(p/2)");
    println!();
    let one = ex(1.0);
    let two = ex(2.0);
    let p = pi();
    let rt2 = two.sqrt();
    // half-angle route
    let c4 = rt2 / two;
    let c8 = ((one + c4) / two).sqrt();
    let s8 = ((one - c4) / two).sqrt();
    let c16 = ((one + c8) / two).sqrt();
    let s16 = ((one - c8) / two).sqrt();
    let t16 = s16 / c16;
    let cot16 = c16 / s16;
    let c6 = ex(3.0).sqrt() / two;
    let s12 = ((one - c6) / two).sqrt();

    println!("VALIDATION");
    let checks: [(&str, Iv, f64, f64); 9] = [
        ("e", exp(ex(1.0)), 2.718281828459045, 2.718281828459046),
        ("log 2", ln(ex(2.0)), 0.693147180559945, 0.693147180559946),
        ("sinh 1", sinh(ex(1.0)), 1.175201193643801, 1.175201193643802),
        ("cosh 1", cosh(ex(1.0)), 1.543080634815243, 1.543080634815244),
        ("sqrt 2", rt2, 1.414213562373095, 1.414213562373096),
        ("sin(1/2) (Taylor)", sin(ex(0.5)), 0.479425538604203, 0.479425538604204),
        ("cos(1/2) (Taylor)", cos(ex(0.5)), 0.877582561890372, 0.877582561890373),
        ("sin(pi/16) (half angles)", s16, 0.195090322016128, 0.195090322016129),
        ("tan(pi/16) (half angles)", t16, 0.1989123673796575, 0.1989123673796585),
    ];
    for (name, x, lo, hi) in checks {
        let ok = contains(x, lo, hi);
        println!("  {} in [{:.16e}, {:.16e}]  known digits [{}, {}]  {}", name, x.lo, x.hi, lo, hi, if ok { "ok" } else { "FAILED" });
        assert!(ok, "validation failed: {}", name);
    }
    assert!(p.lo.to_bits() == 0x400921FB54442D18 && p.hi.to_bits() == 0x400921FB54442D19);
    println!("  pi in [{:.16e}, {:.16e}]  ok", p.lo, p.hi);
    let (st, ct) = (sin(p / ex(8.0)), cos(p / ex(8.0)));
    let agree = st.lo <= s8.hi && s8.lo <= st.hi && ct.lo <= c8.hi && c8.lo <= ct.hi && st.hi - st.lo < 1e-13 && s8.hi - s8.lo < 1e-13 && ct.hi - ct.lo < 1e-13 && c8.hi - c8.lo < 1e-13;
    println!("  sin(pi/8): Taylor [{:.16e}, {:.16e}], half angle [{:.16e}, {:.16e}]; cos(pi/8): Taylor [{:.16e}, {:.16e}], half angle [{:.16e}, {:.16e}]; the enclosures meet and are narrower than 1e-13: {}", st.lo, st.hi, s8.lo, s8.hi, ct.lo, ct.hi, c8.lo, c8.hi, agree);
    assert!(agree);
    neg_control("0.195 * 196.9 >= 38.4", dec(195, 3) * dec(1969, 1), dec(384, 1));
    neg_control("203/0.195 <= 1041, i.e. 1041 >= 203/0.195", ex(1041.0), ex(203.0) / dec(195, 3));
    neg_control("0.8 tan(pi/16) cosh(1) > 1", dec(8, 1) * t16 * cosh(one), one);
    neg_control("0.0151 * 0.01 - 1.9799 + 0.01 * 0.0156 <= -1.9796, i.e. -1.9796 >= that sum", -dec(19796, 4), dec(151, 4) * dec(1, 2) - dec(19799, 4) + dec(1, 2) * dec(156, 4));
    println!("VALIDATION PASSED");
    println!();

    let mut t = Tally { proved: 0, failed: 0 };
    let h2pi = h(two * p);
    let l3pi = ell(ex(3.0) * p);
    let plo = dec(1095659790, 9);
    let lam = ell(plo);
    let hlo = h(plo);
    let xh = ex(hlo.hi);

    println!("A. Shapes");
    t.lt("kappa >= sin(pi/16) > 0.19509", dec(19509, 5), s16);
    t.lt("tan(pi/16) > 0.1989", dec(1989, 4), t16);
    t.lt("sin(pi/8) > 0.3826", dec(3826, 4), s8);
    t.lt("pi/2 - 1.1782 < pi/8 (the wide run contains [pi/8, pi/2])", p / two - dec(11782, 4), p / ex(8.0));
    t.le("pi/2 - pi/3 <= 0.55 (pi/3 is in the interval)", p / two - p / ex(3.0), dec(55, 2));
    t.le("pi/2 - 3 pi/8 <= 0.55 (3 pi/8 is in the interval)", p / ex(8.0), dec(55, 2));
    t.lt("pi/2 - pi/4 > 0.55 (pi/4 is not)", dec(55, 2), p / ex(4.0));
    let fa = p / ex(4.0) - dec(275, 3); // (pi/2 - 0.55)/2
    let fb = p / ex(4.0) - dec(5891, 4); // (pi/2 - 1.1782)/2
    let (ka, mua) = (sin(fa), cos(fa) / sin(fa));
    let (kb, mub) = (sin(fb), cos(fb) / sin(fb));
    println!("  kappa at phi_s = pi/2 - 0.55: [{:.10}, {:.10}], mu: [{:.10}, {:.10}]; at phi_s = pi/2 - 1.1782: kappa [{:.10}, {:.10}], mu [{:.10}, {:.10}]", ka.lo, ka.hi, mua.lo, mua.hi, kb.lo, kb.hi, mub.lo, mub.hi);
    println!();

    println!("B. Reduction to one bead for rectangles (units of R_i; phi_s >= pi/8; D_0 in [196.9, 203], D' >= 196.8, |e| <= 2.83, |y(P_i)| <= 1.42 from refbeadconst.txt)");
    t.le("smallest distance: 0.19509 * 196.9 >= 38.4", dec(384, 1), dec(19509, 5) * dec(1969, 1));
    t.le("largest distance: 203/0.19509 <= 1041", ex(203.0) / dec(19509, 5), ex(1041.0));
    t.lt("third core corner in K_i or K_j: 2 sqrt2 < 38.4", two * rt2, dec(384, 1));
    t.lt("third core corner in K_m, m > i: 0.41 < 38.4", dec(41, 2), dec(384, 1));
    t.lt("third core corner in K_m, m < i: 1041 < 196900", ex(1041.0), ex(196900.0));
    t.le("1041 + sqrt2 <= 1043", ex(1041.0) + rt2, ex(1043.0));
    t.lt("the disc B(c_i, 1043) does not reach bead i - 1: 200 + 1043 < 110000", ex(200.0) + ex(1043.0), ex(110000.0));
    t.int_le("2.83 + 1.42 <= 4.25 (integers, units 1e-2)", 283 + 142, 425);
    t.lt("side case: 0.1989 * 196.8 - 4.25 > 34.8", dec(348, 1), dec(1989, 4) * dec(1968, 1) - dec(425, 2));
    t.le("|y(M)| <= 1.42 <= 2.84 and |e|/2 <= 1.415 <= 1.42", dec(283, 2) / two, dec(142, 2));
    t.lt("diagonal case: (196.8/2) * 0.3826 - 1.42 - 2.84 > 33.3", dec(333, 1), dec(1968, 1) / two * dec(3826, 4) - dec(142, 2) - dec(284, 2));
    t.lt("8.11 < 33.3", dec(811, 2), dec(333, 1));
    let rad = |k: Iv| rt2 * (one + two / k);
    t.le("interval |phi - pi/2| <= 0.55: sqrt2 (1 + 2/kappa) <= 7.2040", rad(ka), dec(72040, 4));
    t.lt("7.2040 < 7.21", dec(72040, 4), dec(721, 2));
    let r95 = r(-dec(95, 2));
    t.le("r(-0.95) >= 7.2561", dec(72561, 4), r95);
    t.lt("7.21 < 7.2561 <= r(-0.95) < 7.257", r95, dec(7257, 3));
    t.lt("7.21 < 8.1 (legs, S-bends, segments)", dec(721, 2), dec(81, 1));
    t.lt("7.21 < 200 - 290/1000 - 8.11/1000 (other beads)", dec(721, 2), ex(200.0) - dec(29, 2) - dec(811, 5));
    t.le("7.256 <= r(-0.95)", dec(7256, 3), r95);
    t.le("phi = pi/4: sqrt2 (1 + 2/sin(pi/8)) >= 8.80", dec(880, 2), rad(s8));
    t.le("phi = pi/4: sqrt2 (1 + 2/sin(pi/8)) <= 8.81", rad(s8), dec(881, 2));
    t.lt("8.81 < 10 (no S-bend for pi/4) and r(-1) < 8.11 < 8.80 (the legs are reached)", dec(811, 2), dec(880, 2));
    t.le("phi = pi/6: sqrt2 (1 + 2/sin(pi/12)) >= 12.34", dec(1234, 2), rad(s12));
    t.le("phi = pi/6: sqrt2 (1 + 2/sin(pi/12)) <= 12.35", rad(s12), dec(1235, 2));
    t.le("phi = pi/8: sqrt2 (1 + 2/sin(pi/16)) >= 15.91", dec(1591, 2), rad(s16));
    t.le("phi = pi/8: sqrt2 (1 + 2/sin(pi/16)) <= 15.92", rad(s16), dec(1592, 2));
    let hf = h(dec(3002, 3));
    t.lt("h(3.002) < 3.927e-8", hf, dec(3927, 11));
    t.lt("2 * 3.927e-8 < 0.01", two * dec(3927, 11), dec(1, 2));
    t.lt("closing remark: the direction of u, psi in [-1.423078108, -1.423078107] (beads_cert.txt), lies in the cone [-1.4855, 0]", -dec(14855, 4), -dec(1423078108, 9));
    println!();

    println!("C. Thin zone of the bead: p_lo = 1.095659790, period pi");
    t.le("h(p_lo) >= 0.01", dec(1, 2), hlo);
    t.lt("X = h(p_lo) < 0.0100001", hlo, dec(100001, 7));
    t.le("ell(p_lo) >= 4.6153", dec(46153, 4), lam);
    t.le("ell(p_lo) <= 4.6154", lam, dec(46154, 4));
    t.le("monotonicity of M: cosh((pi - 0.03)/2) >= 2", two, cosh((p - dec(3, 2)) / two));
    let rows: [(&str, Iv, Iv, Iv, bool, i64, u32, i64, u32, i64, u32, f64); 6] = [
        ("squares, om = theta", rt2 / two, one, p / two, false, 71, 4, 71, 4, 7217, 3, 3.473e10),
        ("squares, om = theta + 0.13 X", rt2 / two, one, p / two, true, 71, 4, 84, 4, 7217, 3, 3.3e10),
        ("phi_s >= pi/2 - 0.55, om = theta", ka, mua, p / two - dec(55, 2), false, 10788, 6, 10788, 6, 46615, 4, 1.627e10),
        ("phi_s >= pi/2 - 0.55, om = theta + 0.13 X", ka, mua, p / two - dec(55, 2), true, 10788, 6, 12088, 6, 46615, 4, 1.592e10),
        ("phi_s >= pi/2 - 1.1782, om = theta", kb, mub, p / two - dec(11782, 4), false, 28686, 6, 28686, 6, 16795, 4, 4.279e9),
        ("phi_s >= pi/2 - 1.1782, om = theta + 0.13 X", kb, mub, p / two - dec(11782, 4), true, 28686, 6, 29986, 6, 16795, 4, 4.188e9),
    ];
    let lbead = |q: Iv| bigl(q);
    for (name, kap, mu, phis, cap, thm, thk, omm, omk, qm, qk, prod) in rows {
        let (theta, om, q, s, rho, cw, cwt, pr, prt) = thin(&lbead, lam, plo, p, kap, mu, phis, cap);
        println!("  {}: rho <= {:.3e}, c_w >= {:.6}, termwise constant >= {:.6}", name, rho.hi, cw.lo, cwt.lo);
        t.le(&format!("    theta <= {}e-{}", thm, thk), theta, dec(thm, thk));
        t.le(&format!("    om <= {}e-{}", omm, omk), om, dec(omm, omk));
        t.le("    om <= 0.03", om, dec(3, 2));
        t.lt("    theta < phi_s", theta, phis);
        t.le(&format!("    (Q') ell (phi_s - theta) >= {}e-{} > log 2", qm, qk), dec(qm, qk), q);
        t.lt("    log 2 < the bound of (Q')", ln(two), dec(qm, qk));
        t.lt("    (S') theta + ell X/2 <= 0.0518 < pi/2 (arctan x <= x)", s, dec(518, 4));
        t.le(&format!("    (L') product >= {:e}", prod), ex(prod), pr);
        t.le("    (L') product with the termwise constant (1 - rho)/(2 mu (1 + X)) - rho/2 >= (1 - 1e-9) * product", (one - ex(1e-9)) * ex(pr.hi), prt);
        t.lt("    c_w: the numerator (1 - rho)/mu - sqrt(1 + X) rho is positive", ex(0.0), (one - rho) / mu - (one + xh).sqrt() * rho);
    }
    // the law with the smallest margin of the paper's tables
    let c = ex(0.25);
    let ldexp = move |q: Iv| exp(c * q);
    let plo2 = dec(6108718496, 9);
    let l02 = ldexp(plo2);
    let lam2 = c * l02;
    t.le("exp(-exp(p/4)), double coil, p_lo = 6.108718496: h(p_lo) >= 0.01", dec(1, 2), exp(-l02));
    t.le("    monotonicity: exp((pi - 0.0071)/4) >= 2", two, exp((p - dec(71, 4)) / ex(4.0)));
    let (theta, _om, q, s, rho, cw, cwt, pr, prt) = thin(&ldexp, lam2, plo2, p, rt2 / two, one, p / two, false);
    println!("  exp(-exp(p/4)), squares: theta <= {:.6}, rho <= {:.3e}, c_w >= {:.6}, termwise constant >= {:.6}; product in [{:.6}, {:.6}], with the termwise constant in [{:.6}, {:.6}]", theta.hi, rho.hi, cw.lo, cwt.lo, pr.lo, pr.hi, prt.lo, prt.hi);
    t.le("    (Q') >= 1.800", dec(18, 1), q);
    t.lt("    (S') < pi/2", s, p / two);
    t.le("    (L') product >= 1.344", dec(1344, 3), pr);
    t.le("    (L') product with the termwise constant >= 1.344", dec(1344, 3), prt);
    println!("  Lemma on the thin zone of the bead with its cap (theta <= 0.028686, om <= 0.029986 <= 0.03)");
    t.lt("Case N on the cap: 0.161 + 0.028686 < pi/8", dec(161, 3) + dec(28686, 6), p / ex(8.0));
    t.le("ell(p_e) <= exp(om_0/2) ell(p_0): exp(0.03/2) <= 1.016", exp(dec(15, 3)), dec(1016, 3));
    let expo = dec(1016, 3) * dec(4616, 5) * (dec(28686, 6) / dec(1, 2) + dec(13, 2));
    t.le("1.016 * 0.04616 * (0.028686/0.01 + 0.13) <= 0.141", expo, dec(141, 3));
    t.lt("0.141 < log 2", dec(141, 3), ln(two));
    t.int_le("the cap: 0.26 h_+ < 0.13 h_0 for h_0 > 2 h_+ (0.26 <= 2 * 0.13; integers, units 1e-2)", 26, 2 * 13);
    println!();

    println!("D. The hairpin for rectangles (phi_s >= pi/8; all T >= 1; h_+ <= h(2 pi), eps in [0.49 h_+, h_+/2] from refbeadconst.txt)");
    let nu = two * h2pi / (ex(4.0) * s16);
    t.le("diameter <= h_+/(kappa sqrt(1 - nu)) <= 1.0001 h_+/kappa, nu <= 2 h(2 pi)/(4 sin(pi/16))", one / (one - nu).sqrt(), dec(10001, 4));
    t.le("scaled diameter: 1.0001/0.49 <= 2.1", dec(10001, 4) / dec(49, 2), dec(21, 1));
    t.le("s_0/(l eps) >= 0.95/sqrt(1 + 2 h(2 pi)) >= 0.94", dec(94, 2), dec(95, 2) / (one + two * h2pi).sqrt());
    let x1 = dec(105, 2) * cot16 * h2pi / two; // 1.05 l eps, l <= cot(pi/16), eps <= h(2 pi)/2
    t.le("s_1/(l eps) <= 0.05/sqrt(1 - (0.05 l eps)^2) <= 0.06", dec(5, 2) / (one - x1.sq()).sqrt(), dec(6, 2));
    t.le("s_0/(l eps), s_3/(l eps) <= 1.05/sqrt(1 - (1.05 l eps)^2) <= 1.06", dec(105, 2) / (one - x1.sq()).sqrt(), dec(106, 2));
    t.le("1.06 l <= 1.06 cot(pi/16) <= 6", dec(106, 2) * cot16, ex(6.0));
    t.lt("ell(p_e + pi) s_3 <= 3 ell(3 pi) h(2 pi) < 1e-36 (s_3 <= 6 eps <= 3 h_+)", ex(3.0) * l3pi * h2pi, ex(1e-36));
    t.lt("1e-36 < log 2, so h(zeta_3) <= 2 h_-", ex(1e-36), ln(two));
    t.le("ell(p_e - 6 eps)/ell(p_e) >= exp(-3 eps) >= exp(-1.5 h(2 pi)) >= 0.99", dec(99, 2), exp(-(dec(15, 1) * h2pi)));
    t.int_le("0.94 - 0.06 >= 0.88 (integers, units 1e-2)", 88, 94 - 6);
    t.le("0.99 * 0.88 * 0.49 >= 0.4", dec(4, 1), dec(99, 2) * dec(88, 2) * dec(49, 2));
    t.lt("cosh(pi/2) > 2", two, cosh(p / two));
    t.lt("0.8 tan(pi/16) cosh(pi) > 1", one, dec(8, 1) * t16 * cosh(p));
    println!();

    println!("E. The existence theorem (sigma = 0.01, 0 <= w <= h_0 <= 0.01)");
    let sg = dec(1, 2);
    t.lt("r_0 <= sqrt(1.01) < 1.005", (one + sg).sqrt(), dec(1005, 3));
    t.int_le("denominator r_0 - r_1 sin w >= 1 - 1.005 * 0.01 >= 0.98995 (integers, units 1e-5)", 98995, 100000 - 1005);
    t.int_le("numerator r_0 - r_1 cos w <= sigma w/2 + (1.005/2) w^2, and 1.005 <= 2 * 0.5025 (integers, units 1e-4)", 10050, 2 * 5025);
    t.le("delta/w <= (0.005 + 0.5025 * 0.01)/0.98995 <= 0.0102", (dec(5, 3) + dec(5025, 4) * sg) / dec(98995, 5), dec(102, 4));
    t.le("tan(theta_2 - p)/w <= 1.005/0.98995 <= 1.0153", dec(1005, 3) / dec(98995, 5), dec(10153, 4));
    t.int_le("f(h_0): 2 (1 - 0.01 - 0.005) >= 1.97 (integers, units 1e-3)", 1970, 2 * (1000 - 10 - 5));
    t.int_le("bracket: 1.005 * 1.01 - 1 <= 0.01505 (integers, units 1e-5)", 1005 * 101 - 100000, 1505);
    t.int_le("2 (cos w - sin w) >= 2 (1 - w^2/2 - w) = 2 - w^2 - 2w >= 1.9799 at w = 0.01 (decreasing in w; integers, units 1e-4)", 19799, 20000 - 1 - 200);
    t.int_le("d(numerator)/dw <= sigma/2 + 1.005 * 0.01 <= 0.01505 (integers, units 1e-5)", 500 + 1005, 1505);
    t.le("|d(denominator)/dw| <= 1.005 + sigma/2 * 0.01 <= 1.0051", dec(1005, 3) + sg / two * sg, dec(10051, 4));
    t.int_le("numerator <= 0.005 * 0.01 + 0.5025 * 0.0001 <= 1.0025e-4 (integers, units 1e-8)", 5000 + 5025, 10025);
    t.le("|d theta_3/dw| <= (0.01505 * 1.005 + 1.0025e-4 * 1.0051)/0.98995^2 <= 0.0156", (dec(1505, 5) * dec(1005, 3) + dec(10025, 8) * dec(10051, 4)) / dec(98995, 5).sq(), dec(156, 4));
    t.le("df/dw <= 0.0151 * 0.01 - 1.9799 + 0.01 * 0.0156 <= -1.9795", dec(151, 4) * sg - dec(19799, 4) + sg * dec(156, 4), -dec(19795, 4));
    t.le("1/1.97 <= 0.5077", one / dec(197, 2), dec(5077, 4));
    t.lt("W <= 0.5077 h_0 < 0.51 h_0", dec(5077, 4), dec(51, 2));
    t.le("delta <= 0.0102 * 0.5077 h_0 <= 0.0052 h_0 <= 0.01 h_0", dec(102, 4) * dec(5077, 4), dec(52, 4));
    t.le("theta_2 - p <= 1.0153 * 0.5077 h_0 <= 0.52 h_0", dec(10153, 4) * dec(5077, 4), dec(52, 2));
    t.le("W^+ <= 0.5077 * 0.01 <= 0.0051", dec(5077, 4) * sg, dec(51, 4));
    t.int_le("second corollary: 2 * 0.5077 <= 1.0154 (integers, units 1e-4)", 2 * 5077, 10154);
    t.lt("example: 0.218 pi < 0.685", dec(218, 3) * p, dec(685, 3));
    t.lt("example: 0.685 < log 2", dec(685, 3), ln(two));
    // (t - 1)(t^2 + 1)(t^3 + t^2 - 1) = 1 - t - t^3 + t^6, coefficients in ascending order, exact integers
    let mul = |a: &[i64], b: &[i64]| {
        let mut c = vec![0i64; a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                c[i + j] += x * y;
            }
        }
        c
    };
    let prod = mul(&mul(&[-1, 1], &[1, 0, 1]), &[-1, 0, 1, 1]);
    let target = [1i64, -1, 0, -1, 0, 0, 1];
    let diff: i64 = prod.iter().zip(target.iter()).map(|(a, b)| (a - b).abs()).sum::<i64>() + (prod.len() as i64 - 7).abs();
    t.int_le("(t - 1)(t^2 + 1)(t^3 + t^2 - 1) = 1 - t - t^3 + t^6 (sum of |differences of coefficients|, integers)", diff, 0);
    println!();

    println!("RESULT: {} inequalities PROVED, {} NOT PROVED", t.proved, t.failed);
    if t.failed > 0 {
        std::process::exit(1);
    }
}
