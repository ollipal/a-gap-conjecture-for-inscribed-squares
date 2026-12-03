// refnonreg2: referee checks for drafts/long-shot-nonregular-arcs-2.md
// (report: drafts/referee-long-shot-nonregular-arcs-2.md (the author's working notes, not part of this repository)).
//
// Standalone (no dependencies).  Build and run from code/:
//   rustc -O -o /tmp/refnonreg2 rust/src/bin/refnonreg2.rs
//   /tmp/refnonreg2 > results/spiral/refnonreg2.txt
//
// Sections V, A, B are CERTIFIED: interval arithmetic (every f64 operation rounded to nearest and
// widened by next_down / next_up; sin, cos, exp, log by series with explicit remainder; pi in
// [PI, next_up(PI)]; arctan v in [v - v^3/3, v] for v >= 0).  The interval kernel is the one of
// refnonreg.rs, copied; log, a general sine and the generic spirals are new and validated in V.
// Floating point is used only to PROPOSE a centre for a rectangle; existence of a square is then
// concluded from certified strict signs on the four sides of the rectangle (Poincare-Miranda).
// Sections C, D are plain f64 and every line of them is labelled "floating point, unconfirmed".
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
// New interval functions (validated in section V).
fn absmax(a: I) -> f64 {
    a.lo.abs().max(a.hi.abs())
}
// 2 atanh(z) = log((1+z)/(1-z)) for |z| <= 0.34: 2 sum_{k<=K} z^(2k+1)/(2k+1), K <= 60,
// remainder <= 2 |z|^(2K+3) / (1 - z^2) (geometric series), for every K.
fn atanh2(z: I) -> I {
    let zm = absmax(z);
    assert!(zm <= 0.34);
    let z2 = mul(z, z);
    let mut term = z;
    let mut sum = z;
    for k in 1..=60i64 {
        term = mul(term, z2);
        sum = add(sum, div(term, int(2 * k + 1)));
        if absmax(term) < 1e-40 {
            break; // the remainder bound below holds for every stopping index
        }
    }
    let r = (absmax(term) * zm * zm / (1.0 - zm * zm) * 1.0001).next_up();
    let s = w(sum.lo - r, sum.hi + r);
    mul(int(2), s)
}
fn ln2() -> I {
    atanh2(frac(1, 3))
}
fn ln_pt(x: f64) -> I {
    assert!(x.is_finite() && x > 1e-300);
    let mut k = 0i64;
    let mut y = x;
    while y > 1.4 {
        y *= 0.5; // exact
        k += 1;
    }
    while y < 0.7 {
        y *= 2.0; // exact
        k -= 1;
    }
    let z = div(sub(pt(y), int(1)), add(pt(y), int(1)));
    add(mul(int(k), ln2()), atanh2(z))
}
fn ln(a: I) -> I {
    I { lo: ln_pt(a.lo).lo, hi: ln_pt(a.hi).hi }
}
// log(x/m0) for x/m0 in [1/2, 2], without range reduction
fn ln_ratio_pt(x: f64, m0: f64) -> I {
    atanh2(div(sub(pt(x), pt(m0)), add(pt(x), pt(m0))))
}
// sine of any interval of width < 0.1 (reduction by multiples of pi/2 with the enclosure of pi)
fn sin_any(a: I) -> I {
    assert!(a.hi - a.lo < 0.1 && absmax(a) < 1e9);
    let hp = div(pi(), int(2));
    let q = (0.5 * (a.lo + a.hi) / (PI / 2.0)).round() as i64;
    let s = sub(a, mul(int(q), hp));
    match q.rem_euclid(4) {
        0 => sin(s),
        1 => cos(s),
        2 => neg(sin(s)),
        _ => neg(cos(s)),
    }
}
fn cos_any(a: I) -> I {
    sin_any(add(a, div(pi(), int(2))))
}
fn inside(a: I, b: I) -> bool {
    b.lo <= a.lo && a.hi <= b.hi
}
fn meets(a: I, b: I) -> bool {
    a.lo <= b.hi && b.lo <= a.hi
}

// ---------------------------------------------------------------------------------------------
// Spirals r^2 = g(theta).  Everything is computed for the ratio g(u)/g(m0), m0 a fixed f64
// (the square equations are homogeneous in g).  All three g are strictly decreasing on the ranges
// used, so the ratio on an interval is enclosed by its values at the end points.
#[derive(Clone, Copy, Debug)]
enum Sp {
    Pow(i64, i64), // g = theta^(-p/q)
    LogLog,        // g = 1/log log theta
    Osc(i64, i64), // g = 1/(theta + A sin(theta/P)), 0 < A < P
}
fn sp_name(sp: Sp) -> String {
    match sp {
        Sp::Pow(p, q) => format!("g = theta^(-{p}/{q})  (r = theta^(-{p}/{}))", 2 * q),
        Sp::LogLog => "g = 1/log log theta".to_string(),
        Sp::Osc(a, p) => format!("g = 1/(theta + {a} sin(theta/{p}))"),
    }
}
fn gr_pt(sp: Sp, m0: f64, x: f64) -> I {
    match sp {
        Sp::Pow(p, q) => {
            let e = neg(mul(frac(p, q), ln_ratio_pt(x, m0)));
            assert!(absmax(e) <= 1.0);
            exp(e)
        }
        Sp::LogLog => div(ln(ln_pt(m0)), ln(ln_pt(x))),
        Sp::Osc(a, p) => {
            let num = add(pt(m0), mul(int(a), sin_any(div(pt(m0), int(p)))));
            let den = add(pt(x), mul(int(a), sin_any(div(pt(x), int(p)))));
            div(num, den)
        }
    }
}
fn gr(sp: Sp, m0: f64, u: I) -> I {
    I { lo: gr_pt(sp, m0, u.hi).lo, hi: gr_pt(sp, m0, u.lo).hi }
}
// Certified upper bounds, valid for ALL theta >= th (each expression is decreasing in theta):
// the pitch -g'/(2g), and g(theta)/g(theta + W).
//   Pow:    pitch = (p/q)/(2 theta);  ratio = (1 + W/theta)^(p/q).
//   LogLog: pitch = 1/(2 theta log theta log log theta); ratio = loglog(theta+W)/loglog(theta),
//           whose logarithmic derivative is P(theta+W) - P(theta) < 0, P = 2 pitch decreasing.
//   Osc:    pitch = (1 + (A/P) cos)/(2 (theta + A sin)) <= (1 + A/P)/(2 (theta - A));
//           ratio = (theta + W + A sin')/(theta + A sin) <= (theta + W + A)/(theta - A).
fn pitch_ub(sp: Sp, th: f64) -> I {
    let t = pt(th);
    match sp {
        Sp::Pow(p, q) => div(frac(p, q), mul(int(2), t)),
        Sp::LogLog => {
            let l = ln_pt(th);
            recip(mul(mul(int(2), t), mul(l, ln(l))))
        }
        Sp::Osc(a, p) => div(add(int(1), frac(a, p)), mul(int(2), sub(t, int(a)))),
    }
}
fn ratio_ub(sp: Sp, th: f64, wl: I) -> I {
    let t = pt(th);
    match sp {
        Sp::Pow(p, q) => exp(mul(frac(p, q), ln(div(add(t, wl), t)))),
        Sp::LogLog => div(ln(ln(add(t, wl))), ln(ln_pt(th))),
        Sp::Osc(a, _) => div(add(add(t, wl), int(a)), sub(t, int(a))),
    }
}

struct Psi {
    ps: I,
    pd: I,
    u0: I,
    u2: I,
    psi1: I,
    psi3: I,
}
// Form I of Lemma P (N1 Lemma 3.1), pattern (j, -j), divided by g(m0).  Straight from the
// definitions; delta >= 0 is a fact (u2 < u0, g decreasing), so the enclosure of r2 - r0 is
// intersected with [0, infinity).
fn psi_g(sp: Sp, j: i64, m0: f64, m: I, eta: I) -> Psi {
    let two = int(2);
    let q = div(add(pi(), eta), two);
    let u0 = add(m, q);
    let u2 = sub(m, q);
    let g0 = gr(sp, m0, u0);
    let g2 = gr(sp, m0, u2);
    let r0 = sqrt(g0);
    let r2 = sqrt(g2);
    let sig = add(r0, r2);
    let mut del = sub(r2, r0);
    assert!(del.hi >= 0.0);
    if del.lo < 0.0 {
        del.lo = 0.0;
    }
    let ds = div(del, sig);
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
    let g1 = gr(sp, m0, psi1);
    let g3 = gr(sp, m0, psi3);
    let ps = sub(add(g0, g2), add(g1, g3));
    let pd = add(sub(mul(mul(two, mul(r0, r2)), sin(eta)), g1), g3);
    Psi { ps, pd, u0, u2, psi1, psi3 }
}
fn piece(lo: f64, hi: f64, i: usize, n: usize) -> I {
    let a = lo + (hi - lo) * (i as f64) / (n as f64);
    let b = lo + (hi - lo) * ((i + 1) as f64) / (n as f64);
    // consecutive pieces overlap by the widening; their union covers [lo, hi]
    I { lo: a.min(b).next_down().max(lo.next_down()), hi: a.max(b).next_up().min(hi.next_up()) }
}
// Psi_D < 0 on eta = elo and Psi_D > 0 on eta = ehi, for all m in [mlo, mhi]
fn eta_sides(sp: Sp, j: i64, m0: f64, mlo: f64, mhi: f64, elo: f64, ehi: f64) -> Option<usize> {
    let n = (((mhi - mlo) / 0.5).ceil() as usize).max(64);
    for i in 0..n {
        let mm = piece(mlo, mhi, i, n);
        if !(psi_g(sp, j, m0, mm, pt(elo)).pd.hi < 0.0) {
            return None;
        }
        if !(psi_g(sp, j, m0, mm, pt(ehi)).pd.lo > 0.0) {
            return None;
        }
    }
    Some(n)
}
// Psi_S of one strict sign on m = mlo and of the opposite strict sign on m = mhi, for all eta in
// [elo, ehi].  Returns (pieces, sign at mlo).
fn m_sides(sp: Sp, j: i64, m0: f64, mlo: f64, mhi: f64, elo: f64, ehi: f64) -> Option<(usize, i32)> {
    let mut n = 16usize;
    while n <= 4096 {
        let mut s_lo = 0i32;
        let mut s_hi = 0i32;
        let mut ok = true;
        for i in 0..n {
            let e = piece(elo, ehi, i, n);
            let a = psi_g(sp, j, m0, pt(mlo), e).ps;
            let b = psi_g(sp, j, m0, pt(mhi), e).ps;
            let sa = if a.lo > 0.0 { 1 } else if a.hi < 0.0 { -1 } else { 0 };
            let sb = if b.lo > 0.0 { 1 } else if b.hi < 0.0 { -1 } else { 0 };
            if sa == 0 || sb == 0 || sa == sb || (i > 0 && (sa != s_lo || sb != s_hi)) {
                ok = false;
                break;
            }
            s_lo = sa;
            s_hi = sb;
        }
        if ok {
            return Some((n, s_lo));
        }
        n *= 4;
    }
    None
}
struct Cert {
    m: I,
    eta: I,
    n_m: usize,
    n_e: usize,
    s_lo: i32,
}
// Search for a rectangle around the float proposal (ms, es) on which the four signs are certified.
fn certify_square(sp: Sp, j: i64, ms: f64, es: f64, de_cap: f64) -> Option<Cert> {
    for k in 0..=15 {
        let dm = ms * 1e-11 * 4f64.powi(k);
        let mut found = None;
        for i in 0..=22 {
            let de = 1e-13 * 4f64.powi(i);
            if de > de_cap {
                break;
            }
            if let Some(n) = eta_sides(sp, j, ms, ms - dm, ms + dm, es - de, es + de) {
                found = Some((de, n));
                break;
            }
        }
        if let Some((de, n_m)) = found {
            if let Some((n_e, s_lo)) = m_sides(sp, j, ms, ms - dm, ms + dm, es - de, es + de) {
                return Some(Cert { m: I { lo: ms - dm, hi: ms + dm }, eta: I { lo: es - de, hi: es + de }, n_m, n_e, s_lo });
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------------------------
// Floating point (proposals only).  dlg(u, m0) = log g(u) - log g(m0), computed stably.
fn dlg_sp(sp: Sp, u: f64, m0: f64) -> f64 {
    match sp {
        Sp::Pow(p, q) => -(p as f64 / q as f64) * ((u - m0) / m0).ln_1p(),
        Sp::LogLog => {
            let l0 = m0.ln();
            let a = ((u - m0) / m0).ln_1p() / l0;
            let b = a.ln_1p() / l0.ln();
            -b.ln_1p()
        }
        Sp::Osc(a, p) => {
            let (a, p) = (a as f64, p as f64);
            -((u - m0 + a * ((u / p).sin() - (m0 / p).sin())) / (m0 + a * (m0 / p).sin())).ln_1p()
        }
    }
}
// returns (Psi_S, Psi_D)/g(m) and the parameters psi3 < u2 < u0 < psi1
fn psi_f(dlg: &dyn Fn(f64, f64) -> f64, j: i64, m: f64, eta: f64) -> (f64, f64, [f64; 4]) {
    let q = (PI + eta) / 2.0;
    let (u0, u2) = (m + q, m - q);
    let (d0, d2) = (dlg(u0, m), dlg(u2, m));
    let rho = ((d2 - d0) / 4.0).tanh();
    let (s, k) = ((eta / 2.0).sin(), (eta / 2.0).cos());
    let om1 = (rho * (k - s) / (k + s)).atan();
    let om3 = (rho * (k + s) / (k - s)).atan();
    let psi1 = m + PI + 2.0 * PI * (j as f64) + om1;
    let psi3 = m - 2.0 * PI * (j as f64) - om3;
    let (d1, d3) = (dlg(psi1, m), dlg(psi3, m));
    let ps = d0.exp_m1() + d2.exp_m1() - d1.exp_m1() - d3.exp_m1();
    let pd = 2.0 * ((d0 + d2) / 2.0).exp() * eta.sin() - d1.exp_m1() + d3.exp_m1();
    (ps, pd, [psi3, u2, u0, psi1])
}
fn eta_f(dlg: &dyn Fn(f64, f64) -> f64, j: i64, m: f64, eta_min: f64) -> Option<f64> {
    let (mut a, mut b) = (eta_min, 0.0);
    if !(psi_f(dlg, j, m, a).1 < 0.0 && psi_f(dlg, j, m, b).1 > 0.0) {
        return None;
    }
    for _ in 0..70 {
        let c = 0.5 * (a + b);
        if psi_f(dlg, j, m, c).1 < 0.0 {
            a = c;
        } else {
            b = c;
        }
    }
    Some(0.5 * (a + b))
}
fn ff(dlg: &dyn Fn(f64, f64) -> f64, j: i64, m: f64, eta_min: f64) -> Option<f64> {
    eta_f(dlg, j, m, eta_min).map(|e| psi_f(dlg, j, m, e).0)
}
// sign changes of F_j on [m_start, m_end] found by sampling (may miss pairs of zeros)
fn scan(dlg: &dyn Fn(f64, f64) -> f64, j: i64, m_start: f64, m_end: f64, step_abs: f64, step_rel: f64, eta_min: f64, max_n: usize) -> (Vec<(f64, f64)>, bool) {
    let mut out = Vec::new();
    let mut m = m_start;
    let mut all_defined = true;
    let mut f = match ff(dlg, j, m, eta_min) {
        Some(v) => v,
        None => return (out, false),
    };
    while m < m_end && out.len() < max_n {
        let m2 = m + step_abs.max(step_rel * m);
        let f2 = match ff(dlg, j, m2, eta_min) {
            Some(v) => v,
            None => {
                all_defined = false;
                break;
            }
        };
        if (f < 0.0) != (f2 < 0.0) {
            let (mut a, mut b, fa) = (m, m2, f);
            for _ in 0..80 {
                let c = 0.5 * (a + b);
                let fc = ff(dlg, j, c, eta_min).unwrap_or(f64::NAN);
                if (fc < 0.0) == (fa < 0.0) {
                    a = c;
                } else {
                    b = c;
                }
            }
            let ms = 0.5 * (a + b);
            out.push((ms, eta_f(dlg, j, ms, eta_min).unwrap_or(f64::NAN)));
        }
        m = m2;
        f = f2;
    }
    (out, all_defined)
}
// least theta (float, bisection) from which a decreasing function is <= bound
fn first_below(f: &dyn Fn(f64) -> f64, bound: f64, lo0: f64) -> f64 {
    let (mut lo, mut hi) = (lo0, 1e18);
    if f(lo) <= bound {
        return lo;
    }
    for _ in 0..200 {
        let c = (lo * hi).sqrt();
        if f(c) <= bound {
            hi = c;
        } else {
            lo = c;
        }
    }
    hi
}

// ---------------------------------------------------------------------------------------------
// Proposition J: g = exp(-4 kappa theta) (theta <= 0), exp(-2 kappa theta) (theta >= 0),
// kappa = 1/(1000 n).
fn gj_pt(n: i64, x: f64) -> I {
    let c = if x <= 0.0 { frac(4, 1000 * n) } else { frac(2, 1000 * n) };
    let e = neg(mul(c, pt(x)));
    assert!(absmax(e) <= 1.0);
    exp(e)
}
fn gj(n: i64, u: I) -> I {
    I { lo: gj_pt(n, u.hi).lo, hi: gj_pt(n, u.lo).hi }
}
fn gjf(n: i64, x: f64) -> f64 {
    let k = 1.0 / (1000.0 * n as f64);
    if x <= 0.0 { (-4.0 * k * x).exp() } else { (-2.0 * k * x).exp() }
}
struct F2 {
    e_in: I,
    e_out: I,
    u0: I,
    u2: I,
    psi_in: I,
    psi_out: I,
}
// Form II of Lemma P, a = 4n turns out, b = 6n turns in.
fn form2(n: i64, m: I, phi: I) -> F2 {
    let u0 = add(m, phi);
    let u2 = sub(m, phi);
    let r0 = sqrt(gj(n, u0));
    let r2 = sqrt(gj(n, u2));
    let sg = div(add(r0, r2), int(2));
    let mut dl = div(sub(r2, r0), int(2));
    assert!(dl.hi >= 0.0);
    if dl.lo < 0.0 {
        dl.lo = 0.0;
    }
    let x = sin(mul(int(2), phi));
    let t = div(sin(phi), cos(phi));
    let one = int(1);
    let a_out = atan_small(div(mul(dl, sub(one, t)), mul(sg, add(one, t))));
    let a_in = atan_small(div(mul(dl, add(one, t)), mul(sg, sub(one, t))));
    let psi_out = sub(add(m, a_out), mul(int(8 * n), pi()));
    let psi_in = add(sub(m, a_in), mul(int(12 * n), pi()));
    let s2 = mul(sg, sg);
    let d2 = mul(dl, dl);
    let e_out = sub(add(mul(s2, add(one, x)), mul(d2, sub(one, x))), gj(n, psi_out));
    let e_in = sub(add(mul(s2, sub(one, x)), mul(d2, add(one, x))), gj(n, psi_in));
    F2 { e_in, e_out, u0, u2, psi_in, psi_out }
}
fn form2_f(n: i64, m: f64, phi: f64) -> (f64, f64) {
    let (r0, r2) = (gjf(n, m + phi).sqrt(), gjf(n, m - phi).sqrt());
    let (sg, dl) = ((r0 + r2) / 2.0, (r2 - r0) / 2.0);
    let (x, t) = ((2.0 * phi).sin(), phi.tan());
    let a_out = (dl * (1.0 - t) / (sg * (1.0 + t))).atan();
    let a_in = (dl * (1.0 + t) / (sg * (1.0 - t))).atan();
    let nn = n as f64;
    let e_out = sg * sg * (1.0 + x) + dl * dl * (1.0 - x) - gjf(n, m + a_out - 8.0 * PI * nn);
    let e_in = sg * sg * (1.0 - x) + dl * dl * (1.0 + x) - gjf(n, m - a_in + 12.0 * PI * nn);
    (e_in, e_out)
}
fn sign(a: I) -> i32 {
    if a.lo > 0.0 { 1 } else if a.hi < 0.0 { -1 } else { 0 }
}
// Poincare-Miranda for form II on [ms-dm, ms+dm] x [ps-dp, ps+dp]: E_in of opposite strict signs
// on the two phi-sides, E_out of opposite strict signs on the two m-sides.
fn pm_form2(n: i64, ms: f64, ps: f64, dm: f64, dp: f64, n_m: usize, n_p: usize) -> bool {
    let (mut a0, mut b0) = (0, 0);
    for i in 0..n_m {
        let mm = piece(ms - dm, ms + dm, i, n_m);
        let a = sign(form2(n, mm, pt(ps - dp)).e_in);
        let b = sign(form2(n, mm, pt(ps + dp)).e_in);
        if a == 0 || b == 0 || a == b || (i > 0 && (a != a0 || b != b0)) {
            return false;
        }
        a0 = a;
        b0 = b;
    }
    for i in 0..n_p {
        let pp = piece(ps - dp, ps + dp, i, n_p);
        let a = sign(form2(n, pt(ms - dm), pp).e_out);
        let b = sign(form2(n, pt(ms + dm), pp).e_out);
        if a == 0 || b == 0 || a == b || (i > 0 && (a != a0 || b != b0)) {
            return false;
        }
        a0 = a;
        b0 = b;
    }
    true
}
// (G1)-(G4) of Theorem G for Proposition J with the note's choices, by subdivision of
// m in [pi/4, 8 pi n].  phi_1 <= 0.0301 and phi_2 <= 0.0452 are certified in V.
fn prop_j(n: i64) -> Result<[f64; 4], String> {
    let f1 = frac(301, 10000);
    let f2 = frac(452, 10000);
    let mlo = div(pi(), int(4)).lo;
    let mhi = mul(int(8 * n), pi()).hi;
    let np = 512usize;
    let mut mg = [f64::INFINITY; 4];
    for i in 0..np {
        let mm = piece(mlo, mhi, i, np);
        // (G1): g(m + 12 pi n - pi/2) < 0.94 g(m + phi_1); g(m + phi_1) >= g(m + 0.0301)
        let l = gj(n, sub(add(mm, mul(int(12 * n), pi())), div(pi(), int(2))));
        let r = mul(frac(94, 100), gj(n, add(mm, f1)));
        let d = sub(r, l);
        if !(d.lo > 0.0) {
            return Err(format!("(G1) UNDECIDED at piece {i}"));
        }
        mg[0] = mg[0].min(div(d, gj(n, mm)).lo);
        // (G2): g(m + 12 pi n) > 0.91 g(m - phi_2) + 2 d(m)^2; both terms increase with phi_2
        let l = gj(n, add(mm, mul(int(12 * n), pi())));
        let gm = gj(n, sub(mm, f2));
        let gp = gj(n, add(mm, f2));
        let mut dd = div(sub(sqrt(gm), sqrt(gp)), int(2));
        if dd.lo < 0.0 {
            dd.lo = 0.0;
        }
        let r = add(mul(frac(91, 100), gm), mul(int(2), mul(dd, dd)));
        let d = sub(l, r);
        if !(d.lo > 0.0) {
            return Err(format!("(G2) UNDECIDED at piece {i}"));
        }
        mg[1] = mg[1].min(div(d, gj(n, mm)).lo);
    }
    // (G3) at m_a = 8 pi n: g(m_a - 8 pi n) = g(0) = 1 < 1.06 g(m_a + phi_2)
    let ma = mul(int(8 * n), pi());
    let d = sub(mul(frac(106, 100), gj(n, add(ma, f2))), int(1));
    if !(d.lo > 0.0) {
        return Err("(G3) UNDECIDED".into());
    }
    mg[2] = d.lo;
    // (G4) at m_b = pi/4: g(m_b - 8 pi n + pi/4) > 1.09 g(m_b - phi_2); g(m_b - phi_2) <= g(pi/4 - 0.0452)
    let mb = div(pi(), int(4));
    let l = gj(n, sub(add(mb, div(pi(), int(4))), mul(int(8 * n), pi())));
    let r = mul(frac(109, 100), gj(n, sub(mb, f2)));
    let d = sub(l, r);
    if !(d.lo > 0.0) {
        return Err("(G4) UNDECIDED".into());
    }
    mg[3] = d.lo;
    Ok(mg)
}

// squared-modulus-free check that four points are the corners of a square:
// returns enclosures of P0 + P2 - P1 - P3 and of P1 - P3 - i (P0 - P2) (4 real numbers)
fn square_defect(p: [(I, I); 4]) -> [I; 4] {
    let (p0, p1, p2, p3) = (p[0], p[1], p[2], p[3]);
    [
        sub(add(p0.0, p2.0), add(p1.0, p3.0)),
        sub(add(p0.1, p2.1), add(p1.1, p3.1)),
        add(sub(p1.0, p3.0), sub(p0.1, p2.1)),
        sub(sub(p1.1, p3.1), sub(p0.0, p2.0)),
    ]
}
fn polar(r: I, u: I) -> (I, I) {
    (mul(r, cos_any(u)), mul(r, sin_any(u)))
}

fn main() {
    println!("refnonreg2: referee checks for long-shot-nonregular-arcs-2.md");
    println!("Sections V, A, B: interval arithmetic, CERTIFIED.  Sections C, D: f64, floating point, unconfirmed.");
    println!();
    println!("=== V. VALIDATION (aborts on failure) ===");
    let chk = |name: &str, a: I, x: f64, tol: f64| {
        let ok = contains(a, x) && a.hi - a.lo <= tol;
        println!("  {name} in {}  contains {x:?}: {}  width <= {tol:e}: {}", show(a), contains(a, x), a.hi - a.lo <= tol);
        assert!(ok, "validation failed: {name}");
    };
    chk("log 2", ln2(), std::f64::consts::LN_2, 1e-13);
    chk("log 10", ln_pt(10.0), std::f64::consts::LN_10, 1e-13);
    chk("log 1e6", ln_pt(1e6), 13.815510557964274, 1e-12);
    chk("log 0.001", ln_pt(0.001), -6.907755278982137, 1e-12);
    chk("log(1.01) via ratio", ln_ratio_pt(1.01, 1.0), 0.009950330853168083, 1e-15);
    chk("exp(log 2 / 2)", exp(div(ln2(), int(2))), std::f64::consts::SQRT_2, 1e-13);
    chk("sin(1)", sin_any(int(1)), 0.8414709848078965, 1e-14);
    chk("sin(100)", sin_any(int(100)), -0.5063656411097588, 1e-12);
    chk("cos(100)", cos_any(int(100)), 0.8623188722876839, 1e-12);
    chk("sin(1e6)", sin_any(int(1000000)), -0.3499935021712930, 1e-8);
    {
        let e = ln_pt(std::f64::consts::E);
        println!("  log(f64 e) in {} contains 1: {}", show(e), contains(e, 1.0));
        assert!(contains(e, 1.0));
        let s = sin_any(pi());
        println!("  sin(pi) in {} contains 0: {}", show(s), contains(s, 0.0));
        assert!(contains(s, 0.0));
        // exact identities for the spirals
        let a = gr_pt(Sp::Pow(1, 1), 100.0, 125.0);
        println!("  Pow(1,1): g(125)/g(100) in {} contains 0.8: {}", show(a), contains(a, 0.8));
        assert!(contains(a, 0.8) && a.hi - a.lo < 1e-14);
        let a = gr_pt(Sp::Pow(3, 1), 100.0, 125.0);
        println!("  Pow(3,1): g(125)/g(100) in {} contains 0.512: {}", show(a), contains(a, 0.512));
        assert!(contains(a, 0.512) && a.hi - a.lo < 1e-14);
        let a = gr_pt(Sp::Pow(1, 2), 100.0, 121.0);
        println!("  Pow(1,2): g(121)/g(100) in {} contains 10/11: {}", show(a), contains(a, 10.0 / 11.0));
        assert!(contains(a, 10.0 / 11.0) && a.hi - a.lo < 1e-14);
        // 1/loglog: loglog(e^e) = 1, so g(x)/g(m0) with x = m0^2 is loglog m0/(loglog m0 + log 2)
        let m0 = 1000.0;
        let a = gr_pt(Sp::LogLog, m0, 1.0e6);
        let ll = ln(ln_pt(m0));
        let b = div(ll, add(ll, ln2()));
        println!("  LogLog: g(1e6)/g(1e3) in {} meets loglog 1e3/(loglog 1e3 + log 2) in {}: {}", show(a), show(b), meets(a, b));
        assert!(meets(a, b) && a.hi - a.lo < 1e-13);
        // Osc at theta = 7 pi k: sin = 0 up to rounding; compare with f64
        let a = gr_pt(Sp::Osc(6, 7), 1000.0, 1100.0);
        let bf = (1000.0 + 6.0 * (1000.0f64 / 7.0).sin()) / (1100.0 + 6.0 * (1100.0f64 / 7.0).sin());
        println!("  Osc(6,7): g(1100)/g(1000) in {} contains f64 value {bf:?}: {}", show(a), contains(a, bf));
        assert!(a.hi - a.lo < 1e-13 && (bf - a.lo).abs() < 1e-13);
        // constants of Proposition J
        let s1 = sin(frac(602, 10000));
        let s2 = sin(frac(904, 10000));
        println!("  sin(0.0602) in {} >= 0.06: {} (so phi_1 <= 0.0301);  sin(0.0904) in {} >= 0.09: {} (phi_2 <= 0.0452)", show(s1), s1.lo >= 0.06, show(s2), s2.lo >= 0.09);
        assert!(s1.lo >= 0.06 && s2.lo >= 0.09);
    }
    // C1: the certified square of spiralcert (summary.txt), pattern j = 2 on g = 1/theta
    let c1_t = [
        I { lo: 111.66778234142195, hi: 111.66778235625836 }, // t3 = psi_3
        I { lo: 122.72513275990971, hi: 122.72513277474057 }, // t2 = u_2
        I { lo: 125.75406189956254, hi: 125.75406191440537 }, // t0 = u_0
        I { lo: 139.95438416472592, hi: 139.95438417956214 }, // t1 = psi_1
    ];
    let sp1 = Sp::Pow(1, 1);
    let d1 = |u: f64, m0: f64| dlg_sp(sp1, u, m0);
    let (z, _) = scan(&d1, 2, 24.0 * PI, 48.0 * PI, 0.01, 0.0, -0.4, 10);
    println!("  C1: float proposals of zeros of F_2 on [24 pi, 48 pi] with eta in [-0.4, 0]: {:?} (floating point, unconfirmed)", z);
    assert!(z.len() == 1, "expected exactly one float proposal");
    let (ms, es) = z[0];
    let c = certify_square(sp1, 2, ms, es, 0.05).expect("C1 not certified by the rectangle method");
    let p = psi_g(sp1, 2, ms, c.m, c.eta);
    println!("  C1 by the rectangle method: m in {}, eta in {}", show(c.m), show(c.eta));
    println!("     ({} pieces on each eta-side, {} on each m-side; sign of Psi_S at the left side {})", c.n_m, c.n_e, c.s_lo);
    println!("     psi_3 in {}, u_2 in {}", show(p.psi3), show(p.u2));
    println!("     u_0 in {}, psi_1 in {}", show(p.u0), show(p.psi1));
    let got = [p.psi3, p.u2, p.u0, p.psi1];
    for i in 0..4 {
        assert!(meets(got[i], c1_t[i]), "C1 parameter {i} does not meet the certified enclosure");
    }
    println!("     all four parameter enclosures meet the certified enclosures of spiralcert (t3, t2, t0, t1): true");
    let rm = I { lo: 124.2395973297, hi: 124.2395973446 };
    let re = I { lo: -0.1126635287679, hi: -0.1126634990941 };
    println!("     m meets refnonreg's [124.2395973297, 124.2395973446]: {}; eta meets [-0.1126635287679, -0.1126634990941]: {}", meets(c.m, rm), meets(c.eta, re));
    assert!(meets(c.m, rm) && meets(c.eta, re));
    // necessary condition, computed independently of form I: the four points form a square
    let corner = |u: I| polar(sqrt(recip(u)), u);
    let df = square_defect([corner(p.u0), corner(p.psi1), corner(p.u2), corner(p.psi3)]);
    let all0 = df.iter().all(|d| contains(*d, 0.0));
    let wd = df.iter().map(|d| d.hi - d.lo).fold(0.0, f64::max);
    println!("     direct check with the points Z(u): P0+P2-P1-P3 and P1-P3-i(P0-P2) contain 0: {all0} (widths <= {wd:.2e})");
    assert!(all0 && wd < 1e-4);
    // negative controls
    let dm = 0.5 * (c.m.hi - c.m.lo);
    let de = 0.5 * (c.eta.hi - c.eta.lo);
    let neg1 = eta_sides(sp1, 2, ms, ms + 0.01 - dm, ms + 0.01 + dm, es - de, es + de).is_some()
        && m_sides(sp1, 2, ms, ms + 0.01 - dm, ms + 0.01 + dm, es - de, es + de).is_some();
    println!("  negative: the same rectangle moved by 0.01 in m is certified: {neg1} (must be false)");
    assert!(!neg1);
    let neg2 = eta_sides(sp1, 2, ms, ms - dm, ms + dm, es + 0.01 - de, es + 0.01 + de).is_some();
    println!("  negative: the same rectangle moved by 0.01 in eta passes the eta-sides: {neg2} (must be false)");
    assert!(!neg2);
    let q = psi_g(sp1, 2, ms, pt(ms + 0.01), pt(es));
    println!("  negative: at (m + 0.01, eta) Psi_S/g in {} excludes 0: {}", show(q.ps), !contains(q.ps, 0.0));
    assert!(!contains(q.ps, 0.0));
    let df = square_defect([corner(add(p.u0, frac(1, 100))), corner(p.psi1), corner(p.u2), corner(p.psi3)]);
    let rej = df.iter().any(|d| !contains(*d, 0.0));
    println!("  negative: direct check with u_0 moved by 0.01 excludes 0: {rej}");
    assert!(rej);
    // wrong pattern: j = 3 has no zero in this rectangle
    let q = psi_g(sp1, 3, ms, c.m, c.eta);
    println!("  negative: pattern j = 3 on the C1 rectangle: Psi_D/g in {} excludes 0: {}", show(q.pd), !contains(q.pd, 0.0));
    assert!(!contains(q.pd, 0.0));
    println!("=== VALIDATION PASSED ===");
    println!();

    // -----------------------------------------------------------------------------------------
    println!("=== A. Squares of the type of Theorem E on seven spirals (CERTIFIED) ===");
    println!("  For each spiral and j >= 160: a rectangle R = [m-, m+] x [eta-, eta+] with eta+ <= 0 and eta- >= -0.01 >= -arcsin(1/100),");
    println!("  Psi_D < 0 on eta = eta-, Psi_D > 0 on eta = eta+, Psi_S of opposite strict signs on m = m-, m = m+ (all by interval arithmetic,");
    println!("  sides subdivided).  By Poincare-Miranda (Psi_S, Psi_D) has a zero in R; by form I of Lemma P it is a square with pattern (j, -j).");
    println!("  Also certified: with Theta = lower bound of m- - 2 pi j - pi, the pitch is <= 2.5e-6 on [Theta, oo) and");
    println!("  g(theta) <= 1.01 g(theta + W_j) on [Theta, oo), W_j = (4j+3) pi.  So the zero is a zero of F_j of the note for I = [Theta, oo).");
    println!("  The centre of R is a float proposal (first sign change of F_j found by sampling beyond the float estimate of M_0).");
    let cases: Vec<(Sp, i64, f64, f64, f64)> = vec![
        // spiral, j, scan end, step_abs, step_rel
        (Sp::Pow(1, 1), 160, 5e6, 1.0, 2e-4),
        (Sp::Pow(2, 5), 160, 5e6, 1.0, 2e-4),
        (Sp::Pow(1, 50), 160, 5e6, 1.0, 2e-4),
        (Sp::Pow(3, 1), 160, 5e7, 1.0, 2e-4),
        (Sp::LogLog, 160, 5e6, 1.0, 2e-4),
        (Sp::Osc(6, 7), 200, 4e5, 2.0, 0.0),
        (Sp::Osc(390, 400), 200, 2e6, 5.0, 0.0),
    ];
    let c0 = 2.5e-6;
    let mut n_cert = 0;
    for (sp, j, m_end, sa, sr) in cases {
        println!("  --- {}, j = {j}", sp_name(sp));
        let wj = (4 * j + 3) as f64 * PI;
        let lo0 = match sp {
            Sp::Osc(a, _) => 2.0 * a as f64 + 100.0,
            _ => 30.0,
        };
        let pf = |t: f64| match sp {
            Sp::Pow(p, q) => (p as f64 / q as f64) / (2.0 * t),
            Sp::LogLog => 0.5 / (t * t.ln() * t.ln().ln()),
            Sp::Osc(a, p) => (1.0 + a as f64 / p as f64) / (2.0 * (t - a as f64)),
        };
        let rf = |t: f64| match sp {
            Sp::Pow(p, q) => (1.0 + wj / t).powf(p as f64 / q as f64),
            Sp::LogLog => (t + wj).ln().ln() / t.ln().ln(),
            Sp::Osc(a, _) => (t + wj + a as f64) / (t - a as f64),
        };
        let th_f = first_below(&pf, c0, lo0).max(first_below(&rf, 1.01, lo0));
        let m_0 = th_f * 1.0000001 + 2.0 * PI * j as f64 + PI + 1.0;
        let d = |u: f64, m0: f64| dlg_sp(sp, u, m0);
        let f0 = ff(&d, j, m_0, -0.01);
        let (z, _) = scan(&d, j, m_0, m_end, sa, sr, -0.01, 3);
        println!("      float: Theta about {th_f:.1}, M_0 about {m_0:.1}, F_j(M_0)/g = {:?}, sign changes of F_j at m = {:?} (floating point, unconfirmed)", f0, z.iter().map(|x| x.0).collect::<Vec<_>>());
        if z.is_empty() {
            println!("      UNDECIDED: no float proposal");
            continue;
        }
        let (ms, es) = z[0];
        let cap = (es.abs() * 0.5).min(0.01 + es - 1e-9).max(0.0);
        match certify_square(sp, j, ms, es, cap) {
            None => println!("      UNDECIDED: no rectangle certified around m = {ms}, eta = {es}"),
            Some(c) => {
                let p = psi_g(sp, j, ms, c.m, c.eta);
                let eta_ok = c.eta.hi <= 0.0 && c.eta.lo >= -0.01;
                // Theta: a point not above the smallest parameter of any (m, eta) in R, minus the window
                let th = sub(sub(pt(c.m.lo), mul(int(2 * j), pi())), pi()).lo;
                let pu = pitch_ub(sp, th);
                let ru = ratio_ub(sp, th, mul(int(4 * j + 3), pi()));
                let h1 = pu.hi <= c0;
                let h2 = ru.hi <= 1.01;
                println!("      CERTIFIED rectangle: m in {}, eta in {}", show(c.m), show(c.eta));
                println!("        signs: Psi_D < 0 below, > 0 above ({} pieces per side); Psi_S {} at m-, {} at m+ ({} pieces per side)", c.n_m, if c.s_lo > 0 { "> 0" } else { "< 0" }, if c.s_lo > 0 { "< 0" } else { "> 0" }, c.n_e);
                println!("        parameters: psi_3 in [{:.3}, {:.3}], u_2 in [{:.3}, {:.3}], u_0 in [{:.3}, {:.3}], psi_1 in [{:.3}, {:.3}]", p.psi3.lo, p.psi3.hi, p.u2.lo, p.u2.hi, p.u0.lo, p.u0.hi, p.psi1.lo, p.psi1.hi);
                println!("        eta-range inside [-0.01, 0]: {eta_ok};  Theta = {th:.3} <= psi_3: {};  pitch on [Theta, oo) <= {:.6e} <= 2.5e-6: {h1};  sup g(th)/g(th+W_j) on [Theta, oo) <= {:.9} <= 1.01: {h2}", th <= p.psi3.lo, pu.hi, ru.hi);
                if eta_ok && h1 && h2 && th <= p.psi3.lo && j >= 160 {
                    n_cert += 1;
                    println!("        => a square with pattern ({j}, -{j}) EXISTS on this spiral, with the four parameters in the ranges above, and it is a zero of F_{j}.");
                } else {
                    println!("        => a square with pattern ({j}, -{j}) exists (rectangle certified), but the hypotheses of Theorem E were NOT all certified here.");
                }
            }
        }
    }
    println!("  squares certified together with the hypotheses: {n_cert} of 7");
    println!();

    // -----------------------------------------------------------------------------------------
    println!("=== B. Proposition J (CERTIFIED) ===");
    let mut all = true;
    let mut worst = [f64::INFINITY; 4];
    for n in 1..=200i64 {
        match prop_j(n) {
            Ok(mg) => {
                for i in 0..4 {
                    worst[i] = worst[i].min(mg[i]);
                }
                if n <= 2 || n == 200 {
                    println!("  n = {n}: (G1)-(G4) hold; lower bounds of the margins (rhs - lhs or lhs - rhs, (G1),(G2) relative to g(m)): {:.5}, {:.5}, {:.5}, {:.5}", mg[0], mg[1], mg[2], mg[3]);
                }
            }
            Err(e) => {
                all = false;
                println!("  n = {n}: {e}");
            }
        }
    }
    println!("  n = 1..=200: all four hypotheses of Theorem G certified: {all}; least margins {:.5}, {:.5}, {:.5}, {:.5}", worst[0], worst[1], worst[2], worst[3]);
    println!("  (the perturbation claim needs each margin ratio above e^0.004; see the report for the hand computation)");
    // the square for n = 1: float proposal, then a certified rectangle for form II
    {
        let n = 1i64;
        let phi_of = |m: f64| {
            let (mut a, mut b) = (0.02f64, 0.06f64);
            for _ in 0..70 {
                let c = 0.5 * (a + b);
                if form2_f(n, m, c).0 > 0.0 { a = c } else { b = c }
            }
            0.5 * (a + b)
        };
        let (mut a, mut b) = (PI / 4.0, 8.0 * PI);
        let fa = form2_f(n, a, phi_of(a)).1;
        for _ in 0..70 {
            let c = 0.5 * (a + b);
            if (form2_f(n, c, phi_of(c)).1 > 0.0) == (fa > 0.0) { a = c } else { b = c }
        }
        let ms = 0.5 * (a + b);
        let ps = phi_of(ms);
        println!("  n = 1, float proposal: m = {ms:.9}, phi = {ps:.9} (floating point, unconfirmed)");
        let mut done = false;
        'outer: for &dm in &[1e-6, 1e-5, 1e-4, 1e-3, 1e-2] {
            for &ratio in &[1e-4, 3e-4, 1e-3, 3e-3] {
                let dp = dm * ratio;
                for &n_m in &[256usize, 4096, 65536] {
                    if pm_form2(n, ms, ps, dm, dp, n_m, 64) {
                        let mb = I { lo: ms - dm, hi: ms + dm };
                        let pb = I { lo: ps - dp, hi: ps + dp };
                        let f = form2(n, mb, pb);
                        println!("  CERTIFIED rectangle (form II, a = 4, b = 6): m in {}, phi in {}", show(mb), show(pb));
                        println!("    E_in of opposite strict signs on the phi-sides ({n_m} pieces), E_out of opposite strict signs on the m-sides (64 pieces)");
                        println!("    parameters: psi_out in {}, u_2 in {}", show(f.psi_out), show(f.u2));
                        println!("                u_0 in {}, psi_in in {}", show(f.u0), show(f.psi_in));
                        let x1 = sin(mul(int(2), pb));
                        println!("    psi_out < 0 < u_2 (corners on both sides of the junction): {};  sin 2 phi in {} inside (0.06, 0.09): {};  m inside [pi/4, 8 pi]: {}", f.psi_out.hi < 0.0 && f.u2.lo > 0.0, show(x1), x1.lo > 0.06 && x1.hi < 0.09, mb.lo > 0.79 && mb.hi < 25.13);
                        let corner = |u: I| polar(sqrt(gj(n, u)), u);
                        let df = square_defect([corner(f.u0), corner(f.psi_in), corner(f.u2), corner(f.psi_out)]);
                        let all0 = df.iter().all(|d| contains(*d, 0.0));
                        let wd = df.iter().map(|d| d.hi - d.lo).fold(0.0, f64::max);
                        println!("    direct check with the points Z(u) (necessary condition, independent of form II): defects contain 0: {all0} (widths <= {wd:.2e})");
                        let df = square_defect([corner(add(f.u0, frac(1, 100))), corner(f.psi_in), corner(f.u2), corner(f.psi_out)]);
                        println!("    negative: with u_0 moved by 0.01 the direct check excludes 0: {}", df.iter().any(|d| !contains(*d, 0.0)));
                        let side = {
                            let (p0, p1) = (corner(f.u0), corner(f.psi_in));
                            let (dx, dy) = (sub(p0.0, p1.0), sub(p0.1, p1.1));
                            sqrt(add(mul(dx, dx), mul(dy, dy)))
                        };
                        println!("    side in {}", show(side));
                        println!("    turns of the inner spiral used: (psi_in - 0)/(2 pi) <= {:.4}; kappa T^2 <= {:.5} < 1/(4 pi) = 0.07957: {}", f.psi_in.hi / (2.0 * PI), 0.001 * (f.psi_in.hi / (2.0 * PI)).powi(2) * 1.000001, 0.001 * (f.psi_in.hi / (2.0 * PI)).powi(2) * 1.000001 < 0.07957);
                        done = true;
                        break 'outer;
                    }
                }
            }
        }
        if !done {
            println!("  UNDECIDED: no rectangle certified for the n = 1 square");
        }
    }
    println!();

    // -----------------------------------------------------------------------------------------
    println!("=== C. Sign changes of F_j beyond M_0 on further spirals (floating point, unconfirmed; proposals only) ===");
    println!("  Theorem E predicts at least one sign change beyond M_0 for every j >= 160.  Sampling can miss pairs of zeros.");
    type D = Box<dyn Fn(f64, f64) -> f64>;
    type U = Box<dyn Fn(f64) -> f64>;
    let fl: Vec<(&str, D, U, Box<dyn Fn(f64, f64) -> f64>, f64, f64)> = vec![
        // name, dlg, pitch bound, ratio bound (theta, W), start of the bisection, relative scan length
        ("g = 1/theta", Box::new(|u, m| -((u - m) / m).ln_1p()), Box::new(|t| 0.5 / t), Box::new(|t, w| 1.0 + w / t), 30.0, 1000.0),
        ("g = theta^(-1/50)", Box::new(|u, m| -0.02 * ((u - m) / m).ln_1p()), Box::new(|t| 0.01 / t), Box::new(|t, w| (1.0 + w / t).powf(0.02)), 30.0, 1000.0),
        ("g = theta^(-20)", Box::new(|u, m| -20.0 * ((u - m) / m).ln_1p()), Box::new(|t| 10.0 / t), Box::new(|t, w| (1.0 + w / t).powf(20.0)), 30.0, 1000.0),
        ("g = 1/log log theta", Box::new(|u, m| dlg_sp(Sp::LogLog, u, m)), Box::new(|t| 0.5 / (t * t.ln() * t.ln().ln())), Box::new(|t, w| (t + w).ln().ln() / t.ln().ln()), 30.0, 1000.0),
        ("g = 1/log log log theta", Box::new(|u, m| {
            let l0 = m.ln();
            let a = ((u - m) / m).ln_1p() / l0;
            let b = a.ln_1p() / l0.ln();
            let c = b.ln_1p() / l0.ln().ln();
            -c.ln_1p()
        }), Box::new(|t| 0.5 / (t * t.ln() * t.ln().ln() * t.ln().ln().ln())), Box::new(|t, w| (t + w).ln().ln().ln() / t.ln().ln().ln()), 3000.0, 1000.0),
        ("g = exp(-sqrt theta) (regular)", Box::new(|u, m| -(u - m) / (u.sqrt() + m.sqrt())), Box::new(|t| 0.25 / t.sqrt()), Box::new(|t, w| ((t + w).sqrt() - t.sqrt()).exp()), 30.0, 1000.0),
        ("g = theta^(-1) exp(-0.9 sin log theta) (pitch times theta oscillates in [0.05, 0.95])", Box::new(|u, m| {
            let d = ((u - m) / m).ln_1p();
            -d - 0.9 * 2.0 * (m.ln() + d / 2.0).cos() * (d / 2.0).sin()
        }), Box::new(|t| 0.95 / t), Box::new(|t, w| (1.0 + w / t).powf(1.9)), 30.0, 1000.0),
        ("g = theta^(-1) exp(-0.99 sin(40 log theta)/40) (pitch times theta oscillates in [0.005, 0.995], 40 times faster)", Box::new(|u, m| {
            let d = ((u - m) / m).ln_1p();
            -d - 0.99 / 40.0 * 2.0 * (40.0 * (m.ln() + d / 2.0)).cos() * (20.0 * d).sin()
        }), Box::new(|t| 0.995 / t), Box::new(|t, w| (1.0 + w / t).powf(1.99)), 30.0, 100.0),
    ];
    for (name, d, pu, ru, lo0, rel) in &fl {
        for &j in &[160i64, 400] {
            let wj = (4 * j + 3) as f64 * PI;
            let th = first_below(&|t| pu(t), c0, *lo0).max(first_below(&|t| ru(t, wj), 1.01, *lo0));
            let m_0 = th * 1.000001 + 2.0 * PI * j as f64 + PI + 1.0;
            let f0 = ff(d.as_ref(), j, m_0, -0.01);
            let (z, def) = scan(d.as_ref(), j, m_0, m_0 * rel, 1.0, 2e-4, -0.01, 6);
            println!("  {name}, j = {j}: Theta ~ {th:.4e}, F_j(M_0)/g = {:.3e}; sign changes up to {rel} M_0 at m = {:?}{}  (floating point, unconfirmed)", f0.unwrap_or(f64::NAN), z.iter().map(|x| (x.0 * 1000.0).round() / 1000.0).collect::<Vec<_>>(), if def { "" } else { " [eta_j undefined somewhere: scan stopped]" });
        }
    }
    println!();

    // -----------------------------------------------------------------------------------------
    println!("=== D. Stress test of the identity of Proposition 3.3 at small j (floating point, unconfirmed) ===");
    println!("  g = exp(-2 K), K' = kappa = c sin^2(pi x/w) on [k P, k P + w], 0 elsewhere (kappa is C^1, g is C^2, g' <= 0 with flat stretches;");
    println!("  a term 1e-7 is added to kappa to make g strictly decreasing).  (H1): kappa <= 0.0099 + 1e-7 <= 0.01.  (H2): the drop of log g over any window W_j is");
    println!("  at most (number of bumps meeting a window) * c w + 2e-7 W_j, chosen <= log 1.01.  R' = int_M^M' F_j - (B_j(M') - B_j(M)).");
    for &(j, per_frac, wbump) in &[(1i64, 1.02f64, 0.9f64), (1, 1.02, 0.3), (1, 0.34, 0.9), (2, 1.02, 0.9), (2, 0.26, 0.5), (3, 1.02, 0.9), (5, 0.51, 0.9), (1, 0.11, 0.9)] {
        let wj = (4 * j + 3) as f64 * PI;
        let per = wj * per_frac;
        let nb = if per > wj { 1.0 } else { (wj / per).floor() + 1.0 };
        let c = (0.0099f64).min((1.01f64.ln() - 2e-7 * wj) * 0.999 / (nb * wbump));
        let kk = move |x: f64| -> f64 {
            let k = (x / per).floor();
            let r = x - k * per;
            let sb = |y: f64| y / 2.0 - wbump / (4.0 * PI) * (2.0 * PI * y / wbump).sin();
            k * c * wbump / 2.0 + c * sb(r.min(wbump)) + 1e-7 * x
        };
        let d = move |u: f64, m: f64| -2.0 * (kk(u) - kk(m));
        // sampled check of (H2)
        let mut h2 = 0.0f64;
        let mut x = 0.0;
        while x < 3.0 * per {
            h2 = h2.max((-d(x + wj, x)).exp());
            x += 0.01;
        }
        let np = (per / 0.004).round() as usize;
        let hgrid = per / np as f64; // the period is a whole number of steps
        let base = 0.0;
        let span = 2.0 * (2.0 * PI * j as f64 + 2.0 * PI) + 6.0 * per + 10.0;
        let ng = (span / hgrid) as usize;
        // cumulative integral of g/g(base) on the grid (Simpson on half steps)
        let gg = |x: f64| d(x, base).exp();
        let mut cum = vec![0.0f64; ng + 1];
        for i in 0..ng {
            let a = base + i as f64 * hgrid;
            cum[i + 1] = cum[i] + hgrid / 6.0 * (gg(a) + 4.0 * gg(a + hgrid / 2.0) + gg(a + hgrid));
        }
        let big = |x: f64| -> f64 {
            let i = ((x - base) / hgrid).floor() as usize;
            let a = base + i as f64 * hgrid;
            let hh = x - a;
            cum[i] + hh / 6.0 * (gg(a) + 4.0 * gg(a + hh / 2.0) + gg(x))
        };
        let tj = 2.0 * PI * j as f64;
        let bj = |m: f64| (big(m - PI / 2.0) - big(m - tj)) - (big(m + PI + tj) - big(m + PI / 2.0));
        let m_first = tj + PI + 1.0;
        let nm = ((6.0 * per) / hgrid) as usize;
        let fv: Vec<f64> = (0..=nm).map(|i| {
            let m = m_first + i as f64 * hgrid;
            ff(&d, j, m, -0.0100002).map(|v| v * gg(m)).unwrap_or(f64::NAN)
        }).collect();
        let fmid: Vec<f64> = (0..nm).map(|i| {
            let m = m_first + (i as f64 + 0.5) * hgrid;
            ff(&d, j, m, -0.0100002).map(|v| v * gg(m)).unwrap_or(f64::NAN)
        }).collect();
        let mut cf = vec![0.0f64; nm + 1];
        for i in 0..nm {
            cf[i + 1] = cf[i] + hgrid / 6.0 * (fv[i] + 4.0 * fmid[i] + fv[i + 1]);
        }
        let undefined = fv.iter().chain(fmid.iter()).any(|v| v.is_nan());
        let stride = 25usize;
        let mut worst = 0.0f64;
        let mut worst_at = (0.0, 0.0);
        let mut fmax = 0.0f64;
        let mut i = 0;
        while i <= nm {
            let m = m_first + i as f64 * hgrid;
            let ga = gg(m - tj - PI);
            fmax = fmax.max(fv[i].abs() / gg(m));
            let b_m = bj(m);
            let mut k = i + stride;
            while k <= nm {
                let m2 = m_first + k as f64 * hgrid;
                let r = (cf[k] - cf[i]) - (bj(m2) - b_m);
                if (r / ga).abs() > worst {
                    worst = (r / ga).abs();
                    worst_at = (m, m2);
                }
                k += stride;
            }
            i += stride;
        }
        // g(theta + P) = q g(theta), so R'(M + P, M' + P) = q R'(M, M'): the remainder over [M, oo) is at most
        // sup over one more period plus (sup of the one-period remainder) / (1 - q).
        let qq = d(per, 0.0).exp();
        let mut one = 0.0f64;
        let mut i = 0;
        while i + np <= nm {
            let m = m_first + i as f64 * hgrid;
            let r = (cf[i + np] - cf[i]) - (bj(m + per) - bj(m));
            one = one.max((r / gg(m - tj - PI)).abs());
            i += stride;
        }
        let total = worst + one / (1.0 - qq);
        println!("  j = {j}, period {per:.3} = {per_frac} W_j, bump width {wbump}, c = {c:.5}: sampled sup g(th)/g(th+W_j) = {h2:.6} (<= 1.01: {}), eta_j defined everywhere: {}, max |F_j|/g = {fmax:.3e},", h2 <= 1.01, !undefined);
        println!("      max |R'|/g(M - 2 pi j - pi) over sampled M < M' = {worst:.3e} at (M, M') = ({:.2}, {:.2});  bound of Proposition 3.3: 1.6e-2: {}  (floating point, unconfirmed)", worst_at.0, worst_at.1, if worst <= 0.016 { "consistent" } else { "VIOLATED" });
        println!("      one-period remainder max |R'(M, M+P)|/g_a = {one:.3e}, q = {qq:.6}; by self-similarity sup over all M' <= {total:.3e} (bound 1.6e-2: {})  (floating point, unconfirmed)", if total <= 0.016 { "consistent" } else { "VIOLATED" });
    }
}
