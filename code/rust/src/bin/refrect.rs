// refrect: certificates for inscribed RECTANGLES on monotone spirals r^2 = g(theta), note
// drafts/monotone-spirals-rectangles.md of the notes repository (Lemma R, Theorem HR,
// Proposition WR, Lemma VG, Theorems MR and TR).
//
// A rectangle with diagonal angle phi is four points P_j = r(t_j) e^(i t_j) with
//     P0 + P2 = P1 + P3,   P3 - P1 = e^(i phi) (P2 - P0).
// (The same four points, relabelled cyclically, satisfy the system for pi - phi: as a set of
// four points the rectangle has the two diagonal angles phi and pi - phi.)
// Form II of the note, for pi/2 <= phi < pi: t0 = m + beta, t2 = m - beta (one diagonal along a
// turn, 0 < beta < pi/4), t3 = psi_out about a turns out, t1 = psi_in about b turns in, with
//     A_F = 2 pi a - pi/4 - phi/2,  B_F = 2 pi b + pi/4,
//     A_S = 2 pi a + pi/4,          B_S = 2 pi b + phi/2 - pi,
//     cliff at v:  (S r(v) - C r(v + pi/2))^2 >= g(v + 2 pi b + phi/2 - pi/2),
//     C = cos(phi/2), S = sin(phi/2).
// For phi = pi/2 this is form II, Theorem H and Proposition W of the paper (squares).
//
// What is certified here, by interval arithmetic only:
//   (1) the hypotheses of Proposition WR (constants (q, h, delta0), (W1), (W2), the choices
//       a, b, f, s of its proof) and of Theorem HR (f in F, s in S, s >= f + pi/2, no cliff);
//   (2) a rectangle of the predicted type: Krawczyk test on the four parameters, then pattern,
//       window, distinctness, and an independent check of the shape (right angle, side ratio);
//   (3) the constants used in the note;
//   (4) without any theorem (certified existence only): rectangles of the other chirality
//       (phi < pi/2, runs X) and of form I, with both diagonals across turns (runs Y).
// Floats propose (f64 bisection and Newton); nothing found in floating point is reported as a
// result. What the intervals cannot decide is printed as UNDECIDED.
//
// Interval arithmetic, the spirals and the level finder are copied from refmono.rs (same
// repository); the Krawczyk test is the same with the system above.

use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug)]
struct I {
    lo: f64,
    hi: f64,
}

fn chk(x: I) -> I {
    assert!(x.lo.is_finite() && x.hi.is_finite() && x.lo <= x.hi, "interval failure {:?}", x);
    x
}
impl I {
    fn p(x: f64) -> I {
        I { lo: x, hi: x }
    }
    fn new(lo: f64, hi: f64) -> I {
        chk(I { lo, hi })
    }
    fn mid(self) -> f64 {
        0.5 * self.lo + 0.5 * self.hi
    }
    fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    fn width(self) -> f64 {
        self.hi - self.lo
    }
    fn contains(self, x: f64) -> bool {
        self.lo <= x && x <= self.hi
    }
    fn excludes0(self) -> bool {
        self.lo > 0.0 || self.hi < 0.0
    }
    fn hull(self, o: I) -> I {
        I::new(self.lo.min(o.lo), self.hi.max(o.hi))
    }
    fn isqrt(self) -> I {
        assert!(self.lo >= 0.0);
        I::new(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }
}
impl Add for I {
    type Output = I;
    fn add(self, o: I) -> I {
        chk(I { lo: (self.lo + o.lo).next_down(), hi: (self.hi + o.hi).next_up() })
    }
}
impl Sub for I {
    type Output = I;
    fn sub(self, o: I) -> I {
        chk(I { lo: (self.lo - o.hi).next_down(), hi: (self.hi - o.lo).next_up() })
    }
}
impl Neg for I {
    type Output = I;
    fn neg(self) -> I {
        I { lo: -self.hi, hi: -self.lo }
    }
}
impl Mul for I {
    type Output = I;
    fn mul(self, o: I) -> I {
        let ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let mn = ps.iter().cloned().fold(f64::INFINITY, f64::min);
        let mx = ps.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        chk(I { lo: mn.next_down(), hi: mx.next_up() })
    }
}
impl Div for I {
    type Output = I;
    fn div(self, o: I) -> I {
        assert!(o.excludes0(), "division by interval containing 0");
        let r = I { lo: (1.0 / o.hi).next_down(), hi: (1.0 / o.lo).next_up() };
        self * chk(r)
    }
}

const PI_I: I = I { lo: std::f64::consts::PI, hi: 3.1415926535897936 }; // next_up(PI)

fn pt_sin_cos(x: f64) -> (I, I) {
    // range reduction y = x - 2 pi k, enclosed
    let k = (x / (2.0 * std::f64::consts::PI)).round();
    let y = I::p(x) - I::p(k) * (I::p(2.0) * PI_I);
    assert!(y.mag() < 3.3);
    let y2 = y * y;
    // sin
    let mut term = y;
    let mut s = y;
    let n = 30;
    for j in 1..=n {
        term = term * (-y2) / I::p(((2 * j) * (2 * j + 1)) as f64);
        s = s + term;
    }
    let rem = (term * y2 / I::p(((2 * n + 2) * (2 * n + 3)) as f64)).mag().next_up();
    let s = s + I::new(-rem, rem);
    let mut term = I::p(1.0);
    let mut c = term;
    for j in 1..=n {
        term = term * (-y2) / I::p(((2 * j - 1) * (2 * j)) as f64);
        c = c + term;
    }
    let rem = (term * y2 / I::p(((2 * n + 1) * (2 * n + 2)) as f64)).mag().next_up();
    let c = c + I::new(-rem, rem);
    (clamp1(s), clamp1(c))
}
fn clamp1(x: I) -> I {
    I::new(x.lo.max(-1.0), x.hi.min(1.0))
}
fn i_sin_cos(x: I) -> (I, I) {
    let m = x.mid();
    let r = (m - x.lo).next_up().max((x.hi - m).next_up());
    let (s, c) = pt_sin_cos(m);
    let w = I::new(-r, r);
    (clamp1(s + w), clamp1(c + w))
}
fn pt_exp(x: f64) -> I {
    let mut s = x;
    let mut m = 0;
    while s.abs() > 0.5 {
        s *= 0.5; // exact (no underflow in our range)
        m += 1;
    }
    let si = I::p(s);
    let mut term = I::p(1.0);
    let mut sum = term;
    let n = 25;
    for j in 1..=n {
        term = term * si / I::p(j as f64);
        sum = sum + term;
    }
    // Lagrange remainder e^xi s^(n+1)/(n+1)!, e^xi <= e^0.5 < 2
    let rem = (I::p(2.0) * term * si / I::p((n + 1) as f64)).mag().next_up();
    let mut e = sum + I::new(-rem, rem);
    for _ in 0..m {
        e = e * e;
    }
    I::new(e.lo.max(0.0), e.hi)
}
fn i_exp(x: I) -> I {
    I::new(pt_exp(x.lo).lo, pt_exp(x.hi).hi)
}

// ---------------------------------------------------------------- the spirals r^2 = g(theta)
#[derive(Clone)]
enum G {
    Recip,                // g = 1/theta, theta > 0
    Pw(Vec<(f64, f64)>),  // -log g = piecewise linear through the breakpoints (theta_k, y_k),
                          // first and last piece extended linearly; all breakpoints exact f64
}
impl G {
    fn pw(bp: Vec<(f64, f64)>) -> G {
        assert!(bp.len() >= 2);
        for w in bp.windows(2) {
            assert!(w[0].0 < w[1].0 && w[0].1 < w[1].1, "breakpoints must increase strictly: {:?}", w);
        }
        G::Pw(bp)
    }
    fn dom_min(&self) -> f64 {
        match self {
            G::Recip => 0.5,
            G::Pw(_) => -1e6,
        }
    }
    fn piece(&self, t: f64) -> usize {
        match self {
            G::Pw(bp) => {
                let n = bp.len();
                let mut k = 0;
                for j in 0..n {
                    if bp[j].0 <= t {
                        k = j;
                    }
                }
                k.min(n - 2)
            }
            _ => 0,
        }
    }
    fn slope(&self, k: usize) -> I {
        match self {
            G::Pw(bp) => (I::p(bp[k + 1].1) - I::p(bp[k].1)) / (I::p(bp[k + 1].0) - I::p(bp[k].0)),
            _ => unreachable!(),
        }
    }
    // enclosure of g at the f64 point t
    fn g_pt(&self, t: f64) -> I {
        assert!(t.is_finite() && t >= self.dom_min(), "argument {} outside the domain", t);
        match self {
            G::Recip => I::p(1.0) / I::p(t),
            G::Pw(bp) => {
                let k = self.piece(t);
                let y = I::p(bp[k].1) + self.slope(k) * (I::p(t) - I::p(bp[k].0));
                i_exp(-y)
            }
        }
    }
    // enclosure of g over an interval, by monotonicity
    fn g(&self, x: I) -> I {
        I::new(self.g_pt(x.hi).lo, self.g_pt(x.lo).hi)
    }
    fn r(&self, x: I) -> I {
        self.g(x).isqrt()
    }
    fn gf(&self, t: f64) -> f64 {
        self.g_pt(t).mid()
    }
    // r and r' over a box on which g is smooth (None if the box meets a kink)
    fn rd(&self, x: I) -> Option<(I, I)> {
        match self {
            G::Recip => {
                if x.lo < self.dom_min() {
                    return None;
                }
                let r = self.r(x);
                Some((r, -(r / (I::p(2.0) * x))))
            }
            G::Pw(bp) => {
                let n = bp.len();
                for j in 1..n - 1 {
                    if x.lo <= bp[j].0 && bp[j].0 <= x.hi {
                        return None;
                    }
                }
                let k = self.piece(x.lo);
                assert!(k == self.piece(x.hi));
                let r = self.r(x);
                Some((r, -(self.slope(k) / I::p(2.0) * r)))
            }
        }
    }
    // certified enclosure [t1, t2] of the point where g = target, searching from `start`
    // in direction dir (-1: backwards, target > g(start); +1: forwards, target < g(start))
    fn level(&self, target: I, start: f64, dir: f64) -> Option<(f64, f64)> {
        let mut d = 1e-3;
        let mut far;
        loop {
            far = (start + dir * d).max(self.dom_min());
            let gv = self.g_pt(far);
            if (dir < 0.0 && gv.lo > target.hi) || (dir > 0.0 && gv.hi < target.lo) {
                break;
            }
            if d > 1e7 || (dir < 0.0 && far == self.dom_min()) {
                return None;
            }
            d *= 2.0;
        }
        let (mut lo, mut hi) = if dir < 0.0 { (far, start) } else { (start, far) };
        for _ in 0..200 {
            let mid = 0.5 * (lo + hi);
            if self.gf(mid) > target.mid() {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let t = 0.5 * (lo + hi);
        let mut e = 1e-15 * t.abs().max(1.0);
        for _ in 0..40 {
            let (a, b) = (t - e, t + e);
            if a >= self.dom_min() && self.g_pt(a).lo > target.hi && self.g_pt(b).hi < target.lo {
                return Some((a, b));
            }
            e *= 2.0;
        }
        None
    }
}

fn sc(x: I) -> (I, I) {
    i_sin_cos(x)
}
fn fmt(x: I) -> String {
    format!("[{}, {}]", x.lo, x.hi)
}
fn pi() -> I {
    PI_I
}
fn pim(num: f64, den: f64) -> I {
    I::p(num) * pi() / I::p(den)
}

// ---------------------------------------------------------------- the diagonal angle phi
#[derive(Clone, Copy)]
struct Ang {
    num: f64,
    den: f64,
    phi: I,  // phi = num pi / den
    half: I, // phi/2
    cw: I,   // cos phi
    sw: I,   // sin phi
    c: I,    // C = cos(phi/2)
    s: I,    // S = sin(phi/2)
}
fn ang(num: f64, den: f64) -> Ang {
    let phi = pim(num, den);
    let half = phi / I::p(2.0);
    let (sw, cw) = i_sin_cos(phi);
    let (s, c) = i_sin_cos(half);
    Ang { num, den, phi, half, cw, sw, c, s }
}
type P2 = (I, I);
// residual of the rectangle system at four points of the plane:
// (P0 + P2 - P1 - P3, (P3 - P1) - e^(i phi) (P2 - P0)), real and imaginary parts
fn resid(p: &[P2; 4], an: &Ang) -> [I; 4] {
    let dx = p[2].0 - p[0].0;
    let dy = p[2].1 - p[0].1;
    [
        p[0].0 - p[1].0 + p[2].0 - p[3].0,
        p[0].1 - p[1].1 + p[2].1 - p[3].1,
        (p[3].0 - p[1].0) - (an.cw * dx - an.sw * dy),
        (p[3].1 - p[1].1) - (an.sw * dx + an.cw * dy),
    ]
}
// the rectangle system on the spiral and its Jacobian (columns: d/dt0 .. d/dt3)
fn sys(g: &G, an: &Ang, u: &[I; 4]) -> Option<([I; 4], [[I; 4]; 4])> {
    let mut p = [(I::p(0.0), I::p(0.0)); 4];
    let mut d = [(I::p(0.0), I::p(0.0)); 4];
    for j in 0..4 {
        let (r, rp) = g.rd(u[j])?;
        let (s, c) = sc(u[j]);
        p[j] = (r * c, r * s);
        d[j] = (rp * c - r * s, rp * s + r * c);
    }
    let f = resid(&p, an);
    let (cw, sw) = (an.cw, an.sw);
    let j = [
        [d[0].0, -d[1].0, d[2].0, -d[3].0],
        [d[0].1, -d[1].1, d[2].1, -d[3].1],
        [cw * d[0].0 - sw * d[0].1, -d[1].0, -(cw * d[2].0 - sw * d[2].1), d[3].0],
        [sw * d[0].0 + cw * d[0].1, -d[1].1, -(sw * d[2].0 + cw * d[2].1), d[3].1],
    ];
    Some((f, j))
}
fn pt4(u: &[f64; 4]) -> [I; 4] {
    std::array::from_fn(|i| I::p(u[i]))
}
fn inv4(a: [[f64; 4]; 4]) -> Option<[[f64; 4]; 4]> {
    let mut m = [[0.0; 8]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = a[i][j];
        }
        m[i][4 + i] = 1.0;
    }
    for c in 0..4 {
        let mut piv = c;
        for r in c..4 {
            if m[r][c].abs() > m[piv][c].abs() {
                piv = r;
            }
        }
        if !(m[piv][c].abs() > 1e-300) {
            return None;
        }
        m.swap(c, piv);
        let d = m[c][c];
        for k in 0..8 {
            m[c][k] /= d;
        }
        for r in 0..4 {
            if r != c {
                let f = m[r][c];
                for k in 0..8 {
                    m[r][k] -= f * m[c][k];
                }
            }
        }
    }
    let mut out = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            out[i][j] = m[i][4 + j];
        }
    }
    Some(out)
}
fn mids(j: &[[I; 4]; 4]) -> [[f64; 4]; 4] {
    std::array::from_fn(|i| std::array::from_fn(|k| j[i][k].mid()))
}
// f64 Newton (proposes only)
fn newton(g: &G, an: &Ang, mut u: [f64; 4]) -> Option<[f64; 4]> {
    for _ in 0..80 {
        let (f, j) = sys(g, an, &pt4(&u))?;
        let y = inv4(mids(&j))?;
        let mut mx = 0.0f64;
        let mut dlt = [0.0; 4];
        for i in 0..4 {
            for k in 0..4 {
                dlt[i] -= y[i][k] * f[k].mid();
            }
            mx = mx.max(dlt[i].abs());
        }
        if !mx.is_finite() {
            return None;
        }
        let damp = if mx > 0.05 { 0.05 / mx } else { 1.0 };
        for i in 0..4 {
            u[i] += damp * dlt[i];
        }
        if mx < 1e-15 * (1.0 + u.iter().fold(0.0f64, |a, &x| a.max(x.abs()))) {
            break;
        }
    }
    Some(u)
}
struct Cert {
    k: [I; 4],
    rad: f64,
}
// Krawczyk: K(X) = m - Y F(m) + (I - Y J(X)) (X - m); K(X) inside the interior of X proves
// exactly one zero of F in X (and it lies in K(X)).
fn krawczyk(g: &G, an: &Ang, m: [f64; 4], rad: f64) -> Option<Cert> {
    let x: [I; 4] = std::array::from_fn(|i| I::new((m[i] - rad).next_down(), (m[i] + rad).next_up()));
    let mi = pt4(&m);
    let (fm, jm) = sys(g, an, &mi)?;
    let (_, jx) = sys(g, an, &x)?;
    let y = inv4(mids(&jm))?;
    let mut k = [I::p(0.0); 4];
    for i in 0..4 {
        let mut acc = I::p(m[i]);
        for j in 0..4 {
            acc = acc - I::p(y[i][j]) * fm[j];
        }
        for j in 0..4 {
            let mut cij = I::p(if i == j { 1.0 } else { 0.0 });
            for l in 0..4 {
                cij = cij - I::p(y[i][l]) * jx[l][j];
            }
            acc = acc + cij * (x[j] - mi[j]);
        }
        k[i] = acc;
    }
    for i in 0..4 {
        if !(k[i].lo > x[i].lo && k[i].hi < x[i].hi) {
            return None;
        }
    }
    Some(Cert { k, rad })
}
fn certify(g: &G, an: &Ang, u: [f64; 4]) -> Option<Cert> {
    let mut r = 1e-13;
    while r < 2e-5 {
        if let Some(c) = krawczyk(g, an, u, r) {
            return Some(c);
        }
        r *= 10.0f64.sqrt();
    }
    None
}

// ---------------------------------------------------------------- form II (f64, proposes only)
// returns (E_in, S_0, psi_in, psi_out) at (m, beta) for the pattern (a, b)
fn form2(g: &G, an: &Ang, m: f64, beta: f64, a: f64, b: f64) -> (f64, f64, f64, f64) {
    let tp = 2.0 * std::f64::consts::PI;
    let (c, s, half) = (an.c.mid(), an.s.mid(), an.half.mid());
    let r0 = g.gf(m + beta).sqrt();
    let r2 = g.gf(m - beta).sqrt();
    let (s2, c2) = (2.0 * beta).sin_cos();
    let c2 = c2.max(0.0);
    let bin = (c * r0 - s * r2 * s2, -(s * r2 * c2));
    let bout = (c * r2 + s * r0 * s2, -(s * r0 * c2));
    let arg_in = if bin.1 == 0.0 && bin.0 < 0.0 { -std::f64::consts::PI } else { bin.1.atan2(bin.0) };
    let psi_in = m + tp * b + half + beta + arg_in;
    let psi_out = m - tp * a + half - beta + bout.1.atan2(bout.0);
    let e_in = bin.0 * bin.0 + bin.1 * bin.1 - g.gf(psi_in);
    let e_out = bout.0 * bout.0 + bout.1 * bout.1 - g.gf(psi_out);
    (e_in, e_in + e_out, psi_in, psi_out)
}
fn beta_of(g: &G, an: &Ang, m: f64, a: f64, b: f64) -> f64 {
    let (mut lo, mut hi) = (0.0, std::f64::consts::FRAC_PI_4);
    for _ in 0..70 {
        let mid = 0.5 * (lo + hi);
        if form2(g, an, m, mid, a, b).0 > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

struct Tally {
    certified: usize,
    undecided: usize,
}
fn verdict(t: &mut Tally, name: &str, ok: bool, detail: String) -> bool {
    if ok {
        t.certified += 1;
    } else {
        t.undecided += 1;
    }
    println!("  {:<62} {}  {}", name, if ok { "certified" } else { "UNDECIDED" }, detail);
    ok
}
// no cliff on [c1, c2]: (S r(v) - C r(v + pi/2))^2 < g(v + 2 pi b + phi/2 - pi/2), for
// pi/2 <= phi < pi (then S >= C and the bracket is >= 0). Adaptive subdivision, each piece
// decided through monotonicity of g. Returns (pieces, minimal certified margin) or None.
fn nocliff(g: &G, an: &Ang, c1: f64, c2: f64, b: f64) -> Option<(usize, f64)> {
    assert!(an.s.lo >= an.c.hi || an.num * 2.0 == an.den, "nocliff needs phi >= pi/2");
    let mut stack = vec![(c1, c2)];
    let mut pieces = 0usize;
    let mut minm = f64::INFINITY;
    while let Some((x, y)) = stack.pop() {
        let rx = g.r(I::p(x));
        let ry = g.r(I::p(y) + pim(1.0, 2.0));
        let dhi = (I::p(an.s.hi) * I::p(rx.hi) - I::p(an.c.lo) * I::p(ry.lo)).hi.max(0.0);
        let lhs = (dhi * dhi).next_up();
        let rhs = g.g(I::p(y) + I::p(2.0 * b) * pi() + an.half - pim(1.0, 2.0)).lo;
        if lhs < rhs {
            pieces += 1;
            minm = minm.min(rhs - lhs);
        } else if y - x < 1e-9 {
            return None;
        } else {
            let mid = 0.5 * (x + y);
            stack.push((x, mid));
            stack.push((mid, y));
        }
    }
    Some((pieces, minm))
}

fn pt(g: &G, x: I) -> P2 {
    let r = g.r(x);
    let (s, c) = sc(x);
    (r * c, r * s)
}
// float proposal on the grid of m in [m1, m2], then Newton and Krawczyk
fn find_rect(g: &G, an: &Ang, af: f64, bf: f64, m1: f64, m2: f64, n: usize) -> Option<Cert> {
    let h = |m: f64| {
        let be = beta_of(g, an, m, af, bf);
        form2(g, an, m, be, af, bf).1
    };
    let hl = h(m1);
    let hr = h(m2);
    println!(
        "  floating point, unconfirmed: S_0 on the curve E_in = 0 at the left / right end of the m-range: {:.3e} / {:.3e}",
        hl, hr
    );
    let mut prev = (m1, hl);
    let mut cands = 0usize;
    let mut found: Option<Cert> = None;
    for i in 1..=n {
        let m = m1 + (m2 - m1) * (i as f64) / (n as f64);
        let hv = h(m);
        if prev.1 * hv <= 0.0 {
            let (mut lo, mut hi, flo) = (prev.0, m, prev.1);
            for _ in 0..70 {
                let mid = 0.5 * (lo + hi);
                if h(mid) * flo > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            let mm = 0.5 * (lo + hi);
            let be = beta_of(g, an, mm, af, bf);
            let (_, _, psi_in, psi_out) = form2(g, an, mm, be, af, bf);
            cands += 1;
            if found.is_none() {
                if let Some(un) = newton(g, an, [mm + be, psi_in, mm - be, psi_out]) {
                    if let Some(c) = certify(g, an, un) {
                        found = Some(c);
                    }
                }
            }
        }
        prev = (m, hv);
    }
    println!("  float sign changes on a grid of {} values of m: {} (floating point, unconfirmed)", n + 1, cands);
    found
}
// checks on a certified solution: distinct parameters, non-degenerate, shape (independent of
// the system: right angle at P1 and side ratio |P0 P1| / |P1 P2| = tan(phi/2))
fn shape(t: &mut Tally, g: &G, an: &Ang, k: &[I; 4], gt: I) {
    let mut dis = true;
    for i in 0..4 {
        for j in 0..i {
            if !(k[i].hi < k[j].lo || k[j].hi < k[i].lo) {
                dis = false;
            }
        }
    }
    verdict(t, "four parameters pairwise distinct", dis, String::new());
    let p: [P2; 4] = std::array::from_fn(|j| pt(g, k[j]));
    let v01 = (p[1].0 - p[0].0, p[1].1 - p[0].1);
    let v12 = (p[2].0 - p[1].0, p[2].1 - p[1].1);
    let l01 = v01.0 * v01.0 + v01.1 * v01.1;
    let l12 = v12.0 * v12.0 + v12.1 * v12.1;
    verdict(
        t,
        "both sides > 0 (non-degenerate)",
        l01.lo > 0.0 && l12.lo > 0.0,
        format!("|P0P1|^2/g in {}, |P1P2|^2/g in {}", fmt(l01 / gt), fmt(l12 / gt)),
    );
    if l01.lo > 0.0 && l12.lo > 0.0 {
        let dot = (v01.0 * v12.0 + v01.1 * v12.1) / (l01 * l12).isqrt();
        let ratio = (l01 / l12).isqrt();
        let tn = an.s / an.c;
        let ok = dot.contains(0.0) && dot.width() < 1e-4 && ratio.hi >= tn.lo && tn.hi >= ratio.lo && ratio.width() < 1e-4 * tn.hi;
        verdict(
            t,
            "shape: cos(angle at P1) encloses 0, |P0P1|/|P1P2| meets tan(phi/2)",
            ok,
            format!("cos in {}, ratio in {}, tan(phi/2) in {}", fmt(dot), fmt(ratio), fmt(tn)),
        );
    }
}

// Theorem HR at the f64 points fp < sp for the pattern (a, b), then the rectangle.
// win: the window of Proposition WR, if any. Returns the certified parameter boxes.
fn hr_and_rect(g: &G, an: &Ang, a: usize, b: usize, fp: f64, sp: f64, gt: I, win: Option<(f64, f64)>, t: &mut Tally) -> Option<[I; 4]> {
    let (af, bf) = (a as f64, b as f64);
    let a_f = I::p(2.0 * af) * pi() - pim(1.0, 4.0) - an.half;
    let b_f = I::p(2.0 * bf) * pi() + pim(1.0, 4.0);
    let a_s = I::p(2.0 * af) * pi() + pim(1.0, 4.0);
    let b_s = I::p(2.0 * bf) * pi() + an.half - pi();
    println!("  Theorem HR is checked at the f64 points f = {}, s = {} with (a, b) = ({}, {}):", fp, sp, a, b);
    let fm = g.g(I::p(fp) - a_f) + g.g(I::p(fp) + b_f) - I::p(2.0) * g.g_pt(fp);
    verdict(t, "f in F: g(f - A_F) + g(f + B_F) - 2 g(f) > 0", fm.lo > 0.0, format!("value/g in {}", fmt(fm / gt)));
    let sm = I::p(2.0) * g.g_pt(sp) - g.g(I::p(sp) - a_s) - g.g(I::p(sp) + b_s);
    verdict(t, "s in S: 2 g(s) - g(s - A_S) - g(s + B_S) > 0", sm.lo > 0.0, format!("value/g in {}", fmt(sm / gt)));
    verdict(t, "s >= f + pi/2", sp >= (I::p(fp) + pim(1.0, 2.0)).hi, String::new());
    let c2 = (I::p(sp) - pim(1.0, 2.0)).hi;
    match nocliff(g, an, fp, c2, bf) {
        Some((pieces, minm)) => {
            verdict(t, "no cliff in [f, s - pi/2]", true, format!("{} pieces, least margin/g >= {:.3e}", pieces, minm / gt.hi));
        }
        None => {
            verdict(t, "no cliff in [f, s - pi/2]", false, String::new());
        }
    }
    let hyp_ok = t.undecided == 0;
    println!(
        "  hypotheses: {} certified, {} undecided{}",
        t.certified,
        t.undecided,
        if hyp_ok { "  => Theorem HR applies; now the rectangle itself:" } else { "" }
    );
    let (m1, m2) = (fp + std::f64::consts::FRAC_PI_4, sp - std::f64::consts::FRAC_PI_4);
    let Some(c) = find_rect(g, an, af, bf, m1, m2, 4000) else {
        println!("  NO RECTANGLE CERTIFIED (undecided: the float search or the Krawczyk test failed)");
        t.undecided += 1;
        return None;
    };
    let k = c.k;
    println!("  CERTIFIED RECTANGLE (Krawczyk, box radius {:.1e}): exactly one solution of", c.rad);
    println!("  P0 + P2 = P1 + P3, P3 - P1 = e^(i phi) (P2 - P0), phi = {} pi/{}, P_j = r(t_j) e^(i t_j), with", an.num, an.den);
    let names = ["t0 = m + beta", "t1 = psi_in  ", "t2 = m - beta", "t3 = psi_out "];
    for j in 0..4 {
        println!("    {} in {}   g(t)/g in {}", names[j], fmt(k[j]), fmt(g.g(k[j]) / gt));
    }
    shape(t, g, an, &k, gt);
    let m = (k[0] + k[2]) / I::p(2.0);
    let be = (k[0] - k[2]) / I::p(2.0);
    verdict(t, "m in (f + pi/4, s - pi/4)", m.lo > (I::p(fp) + pim(1.0, 4.0)).hi && m.hi < (I::p(sp) - pim(1.0, 4.0)).lo, format!("m in {}", fmt(m)));
    verdict(t, "beta in (0, pi/4)", be.lo > 0.0 && be.hi < pim(1.0, 4.0).lo, format!("beta in {}", fmt(be)));
    let dout = k[3] - (m - I::p(2.0 * af) * pi());
    verdict(t, "psi_out - (m - 2 pi a) in [0, phi/2)", dout.lo >= 0.0 && dout.hi < an.half.lo, format!("in {}", fmt(dout)));
    let din = (m + I::p(2.0 * bf) * pi()) - k[1];
    verdict(t, "(m + 2 pi b) - psi_in in [0, 3 pi/4 - phi/2]", din.lo >= 0.0 && din.hi <= (pim(3.0, 4.0) - an.half).lo, format!("in {}", fmt(din)));
    if let Some((wl, wh)) = win {
        verdict(
            t,
            "all parameters in [u - phi/2, z + 3 pi/4 - phi/2] (Prop. WR)",
            k.iter().all(|x| x.lo >= wl && x.hi <= wh),
            format!("window contains [{}, {}]", wl, wh),
        );
    }
    Some(k)
}

fn rat(n: f64, d: f64) -> I {
    I::p(n) / I::p(d)
}
// constants of Proposition WR: (S - C x)^2 < delta0, 1 + delta0 < 2/q, h + delta0 > 2, x = q^(-1/2)
fn wr_constants(t: &mut Tally, an: &Ang, q: I, h: I, d0: I) {
    let x = (I::p(1.0) / q).isqrt();
    let top = an.s - an.c * x;
    let top2 = top * top;
    verdict(t, "(P1) (S - C x)^2 < delta0, x = q^(-1/2)", top.lo > 0.0 && top2.hi < d0.lo, format!("(S - C x)^2 in {}, delta0 in {}", fmt(top2), fmt(d0)));
    verdict(t, "(P2) 1 + delta0 < 2/q", (I::p(1.0) + d0).hi < (I::p(2.0) / q).lo, format!("2/q - 1 in {}", fmt(I::p(2.0) / q - I::p(1.0))));
    verdict(t, "(P3) h + delta0 > 2", (h + d0).lo > 2.0, format!("h + delta0 in {}", fmt(h + d0)));
}
// Is there L with (W1), (W2) at theta, i.e. g(theta + P + 19 pi/4 + phi/2) >= g(theta)/q,
// P = theta - u, g(u) = h g(theta)?  Some(true) / Some(false) certified, None undecided.
fn w_applies(g: &G, an: &Ang, q: I, h: I, theta: f64) -> Option<bool> {
    let gt = g.g_pt(theta);
    let (ul, uh) = g.level(h * gt, theta, -1.0)?;
    let p = I::new(theta - uh, theta - ul) + I::new(-1e-12, 1e-12);
    let end = I::p(theta) + p + pim(19.0, 4.0) + an.half;
    let v = g.g(end) * q;
    if v.lo >= gt.hi {
        Some(true)
    } else if v.hi < gt.lo {
        Some(false)
    } else {
        None
    }
}

// Follow Proposition WR at (theta, L) with the constants (q, h, delta0) and certify the
// rectangle. Returns (all certified, a, b, parameter boxes).
fn run_w(name: &str, g: &G, an: &Ang, qr: (f64, f64), hr: (f64, f64), dr: (f64, f64), theta: f64, l: f64) -> (bool, usize, usize, Option<[I; 4]>) {
    println!("\n=== {} ===", name);
    println!("  phi = {} pi/{}, q = {}/{}, h = {}/{}, delta0 = {}/{}, theta = {}, L = {}", an.num, an.den, qr.0, qr.1, hr.0, hr.1, dr.0, dr.1, theta, l);
    let mut t = Tally { certified: 0, undecided: 0 };
    let (q, h, d0) = (rat(qr.0, qr.1), rat(hr.0, hr.1), rat(dr.0, dr.1));
    wr_constants(&mut t, an, q, h, d0);
    let gt = g.g_pt(theta);
    let Some((ul, uh)) = g.level(h * gt, theta, -1.0) else {
        println!("  UNDECIDED: could not enclose u");
        return (false, 0, 0, None);
    };
    let u = I::new(ul, uh);
    let p = I::p(theta) - u;
    println!("  g(theta) in {}", fmt(gt));
    println!("  u (g(u) = h g(theta)) in {};  P = theta - u in {}", fmt(u), fmt(p));
    let gl = g.g(I::p(theta) + I::p(l));
    verdict(&mut t, "(W1) g(theta + L) >= g(theta)/q", (gl * q).lo >= gt.hi, format!("g(theta+L)/g(theta) in {}", fmt(gl / gt)));
    let need = p + pim(19.0, 4.0) + an.half;
    verdict(&mut t, "(W2) L >= P + 19 pi/4 + phi/2", l >= need.hi, format!("P + 19 pi/4 + phi/2 in {}", fmt(need)));
    if l < need.lo {
        println!("  (W2) is certified FALSE for this L: Proposition WR does not apply at (theta, L)");
        return (false, 0, 0, None);
    }
    let mut a = 1usize;
    let a_f = loop {
        let v = I::p(2.0 * a as f64) * pi() - pim(1.0, 4.0) - an.half;
        if v.lo >= p.hi {
            break Some(v);
        }
        if v.hi < p.lo {
            a += 1;
            if a > 100000 {
                break None;
            }
            continue;
        }
        break None;
    };
    let Some(a_f) = a_f else {
        println!("  UNDECIDED: least a with A_F >= P not decided");
        return (false, 0, 0, None);
    };
    println!("  a = {} (least integer >= 1 with 2 pi a - pi/4 - phi/2 >= P: certified), A_F in {}", a, fmt(a_f));
    let a_s = I::p(2.0 * a as f64) * pi() + pim(1.0, 4.0);
    let f = u + a_f;
    verdict(&mut t, "f = u + A_F >= theta", f.lo >= theta, format!("f in {}", fmt(f)));
    verdict(&mut t, "f < theta + 2 pi", f.hi < (I::p(theta) + pim(2.0, 1.0)).lo, String::new());
    let Some((zl, zh)) = g.level(d0 * gt, theta, 1.0) else {
        println!("  UNDECIDED: could not enclose z");
        return (false, a, 0, None);
    };
    let z = I::new(zl, zh);
    println!("  z (g(z) = delta0 g(theta)) in {}", fmt(z));
    verdict(&mut t, "z > theta + L", z.lo > (I::p(theta) + I::p(l)).hi, String::new());
    // s in [theta + A_S + pi/4, theta + A_S + 9 pi/4), s + B_S = z, B_S = 2 pi b + phi/2 - pi
    let wlo = I::p(theta) + a_s + pim(1.0, 4.0);
    let bf = ((z.mid() + std::f64::consts::PI - an.half.mid() - wlo.mid()) / (2.0 * std::f64::consts::PI)).floor();
    let b = bf as usize;
    let b_s = I::p(2.0 * bf) * pi() + an.half - pi();
    let s = z - b_s;
    println!("  b = {}, B_S in {}, s = z - B_S in {}", b, fmt(b_s), fmt(s));
    verdict(
        &mut t,
        "s in [theta + A_S + pi/4, theta + A_S + 9 pi/4), b >= 1 integer",
        s.lo >= wlo.hi && s.hi < (wlo + pim(2.0, 1.0)).lo && bf >= 1.0,
        format!("theta + A_S + pi/4 in {}", fmt(wlo)),
    );
    verdict(&mut t, "s <= theta + L (proof of WR)", s.hi <= (I::p(theta) + I::p(l)).lo, String::new());
    let wl = (I::p(uh) - an.half).hi;
    let wh = (I::p(zl) + pim(3.0, 4.0) - an.half).lo;
    let k = hr_and_rect(g, an, a, b, f.mid(), s.mid(), gt, Some((wl, wh)), &mut t);
    println!("  total: {} certified, {} undecided", t.certified, t.undecided);
    (t.undecided == 0 && k.is_some(), a, b, k)
}
// Theorem HR directly at given (a, b, f, s)
fn run_h(name: &str, g: &G, an: &Ang, a: usize, b: usize, fp: f64, sp: f64) -> bool {
    println!("\n=== {} ===", name);
    println!("  phi = {} pi/{}", an.num, an.den);
    let mut t = Tally { certified: 0, undecided: 0 };
    let gt = g.g_pt(fp);
    println!("  normalisation: g = g(f) in {}", fmt(gt));
    let k = hr_and_rect(g, an, a, b, fp, sp, gt, None, &mut t);
    println!("  total: {} certified, {} undecided", t.certified, t.undecided);
    t.undecided == 0 && k.is_some()
}
// No theorem: float search in a given range of m for the pattern (a, b), then Krawczyk and the
// shape checks. Used for the other chirality (phi < pi/2), where the note proves nothing.
fn run_free(name: &str, g: &G, an: &Ang, a: usize, b: usize, m1: f64, m2: f64) -> bool {
    println!("\n=== {} ===", name);
    println!("  phi = {} pi/{}, pattern (a, b) = ({}, {}), m searched in [{}, {}]; no hypothesis is checked", an.num, an.den, a, b, m1, m2);
    let mut t = Tally { certified: 0, undecided: 0 };
    let gt = g.g_pt(m1);
    let Some(c) = find_rect(g, an, a as f64, b as f64, m1, m2, 4000) else {
        println!("  NO RECTANGLE CERTIFIED (undecided)");
        return false;
    };
    let k = c.k;
    println!("  CERTIFIED RECTANGLE (Krawczyk, box radius {:.1e}): exactly one solution of", c.rad);
    println!("  P0 + P2 = P1 + P3, P3 - P1 = e^(i phi) (P2 - P0), phi = {} pi/{}, with", an.num, an.den);
    let names = ["t0 = m + beta", "t1 = psi_in  ", "t2 = m - beta", "t3 = psi_out "];
    for j in 0..4 {
        println!("    {} in {}   g(t)/g(m1) in {}", names[j], fmt(k[j]), fmt(g.g(k[j]) / gt));
    }
    shape(&mut t, g, an, &k, gt);
    let m = (k[0] + k[2]) / I::p(2.0);
    let be = (k[0] - k[2]) / I::p(2.0);
    verdict(&mut t, "beta in (0, pi/4)", be.lo > 0.0 && be.hi < pim(1.0, 4.0).lo, format!("beta in {}", fmt(be)));
    println!("    psi_out - (m - 2 pi a) in {}", fmt(k[3] - (m - I::p(2.0 * a as f64) * pi())));
    println!("    psi_in - (m + 2 pi b) in {}", fmt(k[1] - (m + I::p(2.0 * b as f64) * pi())));
    println!("  total: {} certified, {} undecided", t.certified, t.undecided);
    t.undecided == 0
}

// ---------------------------------------------------------------- form I (no theorem)
// "Both diagonals across turns": t0 = m + (pi + eta)/2, t2 = m - (pi + eta)/2 (the diagonal
// P0 P2 passes near the centre of the spiral), t1 = psi_1 near m + pi/2 + phi + 2 pi j,
// t3 = psi_3 near m - pi/2 + phi - 2 pi j. The rectangle contains the centre of the spiral.
// f64 proposal: (E1, E3, psi1, psi3) at (m, eta), E_k = |P_k|^2 - g(psi_k).
fn form1(g: &G, an: &Ang, m: f64, eta: f64, j: f64) -> (f64, f64, f64, f64) {
    let pi_ = std::f64::consts::PI;
    let (c, s, half) = (an.c.mid(), an.s.mid(), an.half.mid());
    let beta = 0.5 * (pi_ + eta);
    let r0 = g.gf(m + beta).sqrt();
    let r2 = g.gf(m - beta).sqrt();
    let (s2, c2) = (2.0 * beta).sin_cos();
    // P1 = e^(i (m + phi/2 + beta)) B_in, P3 = e^(i (m + phi/2 - beta)) B_out
    let bin = (c * r0 - s * r2 * s2, -(s * r2 * c2));
    let bout = (c * r2 + s * r0 * s2, -(s * r0 * c2));
    let wrap = |x: f64| x - 2.0 * pi_ * (x / (2.0 * pi_)).round();
    let phi = 2.0 * half;
    let a1 = pi_ / 2.0 + phi + wrap(half + beta + bin.1.atan2(bin.0) - (pi_ / 2.0 + phi));
    let a3 = -pi_ / 2.0 + phi + wrap(half - beta + bout.1.atan2(bout.0) - (-pi_ / 2.0 + phi));
    let psi1 = m + 2.0 * pi_ * j + a1;
    let psi3 = m - 2.0 * pi_ * j + a3;
    (bin.0 * bin.0 + bin.1 * bin.1 - g.gf(psi1), bout.0 * bout.0 + bout.1 * bout.1 - g.gf(psi3), psi1, psi3)
}
fn run_form1(name: &str, g: &G, an: &Ang, j: usize, m1: f64, m2: f64) -> bool {
    println!("\n=== {} ===", name);
    println!("  phi = {} pi/{}, pattern (j, -j) with j = {}, m searched in [{}, {}]; no hypothesis is checked", an.num, an.den, j, m1, m2);
    let jf = j as f64;
    // eta(m): a zero of E1 - E3 in [-1, 1] nearest to 0 (f64)
    let eta_of = |m: f64| -> Option<f64> {
        let d = |e: f64| {
            let v = form1(g, an, m, e, jf);
            v.0 - v.1
        };
        let n = 400;
        let mut best: Option<f64> = None;
        let mut pe = -1.0;
        let mut pv = d(pe);
        for i in 1..=n {
            let e = -1.0 + 2.0 * (i as f64) / (n as f64);
            let v = d(e);
            if pv * v <= 0.0 {
                let (mut lo, mut hi, flo) = (pe, e, pv);
                for _ in 0..60 {
                    let mid = 0.5 * (lo + hi);
                    if d(mid) * flo > 0.0 {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                let r = 0.5 * (lo + hi);
                if best.map_or(true, |b: f64| r.abs() < b.abs()) {
                    best = Some(r);
                }
            }
            pe = e;
            pv = v;
        }
        best
    };
    let h = |m: f64| eta_of(m).map(|e| {
        let v = form1(g, an, m, e, jf);
        (v.0 + v.1, e)
    });
    let grid = 2000;
    let mut prev: Option<(f64, f64)> = h(m1).map(|v| (m1, v.0));
    let mut cands = 0usize;
    let mut found: Option<Cert> = None;
    for i in 1..=grid {
        let m = m1 + (m2 - m1) * (i as f64) / (grid as f64);
        let cur = h(m);
        if let (Some((pm, pv)), Some((hv, _))) = (prev, cur) {
            if pv * hv <= 0.0 {
                let (mut lo, mut hi, flo) = (pm, m, pv);
                for _ in 0..50 {
                    let mid = 0.5 * (lo + hi);
                    match h(mid) {
                        Some((v, _)) if v * flo > 0.0 => lo = mid,
                        _ => hi = mid,
                    }
                }
                let mm = 0.5 * (lo + hi);
                if let Some((_, e)) = h(mm) {
                    let (_, _, psi1, psi3) = form1(g, an, mm, e, jf);
                    let be = 0.5 * (std::f64::consts::PI + e);
                    cands += 1;
                    if found.is_none() {
                        if let Some(un) = newton(g, an, [mm + be, psi1, mm - be, psi3]) {
                            if let Some(c) = certify(g, an, un) {
                                found = Some(c);
                            }
                        }
                    }
                }
            }
        }
        prev = cur.map(|v| (m, v.0));
    }
    println!("  float sign changes of E1 + E3 on the curve E1 = E3, grid of {} values of m: {} (floating point, unconfirmed)", grid + 1, cands);
    let Some(c) = found else {
        println!("  NO RECTANGLE CERTIFIED (undecided)");
        return false;
    };
    let k = c.k;
    let mut t = Tally { certified: 0, undecided: 0 };
    let gt = g.g(k[0]);
    println!("  CERTIFIED RECTANGLE (Krawczyk, box radius {:.1e}): exactly one solution of", c.rad);
    println!("  P0 + P2 = P1 + P3, P3 - P1 = e^(i phi) (P2 - P0), phi = {} pi/{}, with", an.num, an.den);
    for i in 0..4 {
        println!("    t{} in {}   g(t)/g(t0) in {}", i, fmt(k[i]), fmt(g.g(k[i]) / gt));
    }
    shape(&mut t, g, an, &k, gt);
    let m = (k[0] + k[2]) / I::p(2.0);
    let eta = k[0] - k[2] - pi();
    verdict(&mut t, "|t0 - t2 - pi| < 1 (diagonal P0P2 across the centre)", eta.lo > -1.0 && eta.hi < 1.0, format!("eta = t0 - t2 - pi in {}", fmt(eta)));
    let tw = I::p(2.0 * jf) * pi();
    let d1 = k[1] - (m + pim(1.0, 2.0) + an.phi + tw);
    let d3 = k[3] - (m - pim(1.0, 2.0) + an.phi - tw);
    verdict(
        &mut t,
        "t1, t3 within 1 of m + pi/2 + phi + 2 pi j, m - pi/2 + phi - 2 pi j",
        d1.lo > -1.0 && d1.hi < 1.0 && d3.lo > -1.0 && d3.hi < 1.0,
        format!("offsets in {} and {}", fmt(d1), fmt(d3)),
    );
    verdict(&mut t, "order t3 < t2 < t0 < t1 (four different turns)", k[3].hi < k[2].lo && k[2].hi < k[0].lo && k[0].hi < k[1].lo, String::new());
    println!("  total: {} certified, {} undecided", t.certified, t.undecided);
    t.undecided == 0
}

// staircase: flats of lengths len0 * growth^k (rounded to 1/8) on which -log g rises by flat_dy,
// risers of width riser_w on which it rises by drop_y. Returns the spiral and the flat starts.
fn stair(drop_y: f64, riser_w: f64, len0: f64, growth: f64, flat_dy: f64, n: i32) -> (G, Vec<f64>) {
    let mut bp = vec![(-10.0, -drop_y - 0.3)];
    let (mut tt, mut yy) = (0.0f64, 0.0f64);
    bp.push((-riser_w, -drop_y));
    let mut starts = vec![];
    for kk in 0..n {
        starts.push(tt);
        bp.push((tt, yy));
        let len = (len0 * growth.powi(kk) * 8.0).round() / 8.0;
        tt += len;
        yy += flat_dy;
        bp.push((tt, yy));
        tt += riser_w;
        yy += drop_y;
    }
    bp.push((tt, yy));
    (G::pw(bp), starts)
}

fn validate() {
    println!("=== VALIDATION (aborts on failure) ===");
    assert!(PI_I.hi == std::f64::consts::PI.next_up());
    let known = |name: &str, x: I, lit: f64| {
        let ok = x.lo <= lit.next_up() && x.hi >= lit.next_down() && x.width() < 1e-12;
        println!("  {} enclosure {} known {} : {}", name, fmt(x), lit, if ok { "ok" } else { "FAIL" });
        assert!(ok);
    };
    known("sin(1)", pt_sin_cos(1.0).0, 0.84147098480789650665);
    known("cos(1)", pt_sin_cos(1.0).1, 0.54030230586813971740);
    known("sin(100)", pt_sin_cos(100.0).0, -0.50636564110975879366);
    known("exp(1)", pt_exp(1.0), 2.7182818284590452354);
    known("exp(-10)", pt_exp(-10.0), 4.5399929762484851536e-5);
    let a3 = ang(1.0, 3.0);
    known("cos(pi/3)", a3.cw, 0.5);
    known("sin(pi/3)", a3.sw, 0.86602540378443864676);
    known("cos(pi/6)", a3.c, 0.86602540378443864676);
    let lg = G::pw(vec![(0.0, 0.0), (1.0, 0.5)]); // g = e^(-theta/2)
    known("pw log spiral g(3) = e^(-1.5)", lg.g_pt(3.0), 0.22313016014842982893);
    known("recip g(8) = 1/8", G::Recip.g_pt(8.0), 0.125);
    let kink = G::pw(vec![(-1.0, -1.0), (0.0, 0.0), (1.0, 3.0)]);
    assert!(kink.rd(I::new(-0.1, 0.1)).is_none() && kink.rd(I::new(0.1, 0.2)).is_some());
    println!("  derivative refused on a box containing a kink, given on a smooth box: ok");
    let (a, b) = G::Recip.level(I::p(2.0) * G::Recip.g_pt(60.0), 60.0, -1.0).unwrap();
    assert!(a < 30.0 && 30.0 < b && b - a < 1e-10);
    println!("  level: 1/theta, u for theta = 60, h = 2 in [{}, {}] contains 30: ok", a, b);

    // (A) the residual on exact rectangles in the plane (no spiral): corners c + h, c + w h,
    // c - h, c - w h with w = e^(i phi) must give residual 0; exchanged P1, P3 must not.
    for &(n, d) in &[(1.0, 2.0), (1.0, 3.0), (2.0, 3.0), (1.0, 8.0), (7.0, 8.0)] {
        let an = ang(n, d);
        let (cx, cy, hx, hy) = (I::p(0.3), I::p(-0.2), I::p(1.0), I::p(0.5));
        let wh = (an.cw * hx - an.sw * hy, an.sw * hx + an.cw * hy);
        let p = [(cx + hx, cy + hy), (cx + wh.0, cy + wh.1), (cx - hx, cy - hy), (cx - wh.0, cy - wh.1)];
        let f = resid(&p, &an);
        let ok = f.iter().all(|x| x.contains(0.0) && x.width() < 1e-12);
        let q = [p[0], p[3], p[2], p[1]];
        let f2 = resid(&q, &an);
        let bad = f2.iter().any(|x| x.excludes0());
        // side ratio |P0P1|/|P1P2| = tan(phi/2)
        let l01 = (p[1].0 - p[0].0) * (p[1].0 - p[0].0) + (p[1].1 - p[0].1) * (p[1].1 - p[0].1);
        let l12 = (p[2].0 - p[1].0) * (p[2].0 - p[1].0) + (p[2].1 - p[1].1) * (p[2].1 - p[1].1);
        let ratio = (l01 / l12).isqrt();
        let tn = an.s / an.c;
        let rok = ratio.hi >= tn.lo && tn.hi >= ratio.lo && ratio.width() < 1e-12;
        println!(
            "  exact rectangle, phi = {} pi/{}: residual encloses 0: {}; with P1, P3 exchanged it excludes 0: {}; side ratio = tan(phi/2): {}",
            n,
            d,
            ok,
            if n * 2.0 == d { "n/a (square: the exchange is the clockwise square)".to_string() } else { bad.to_string() },
            rok
        );
        assert!(ok && rok && (bad || n * 2.0 == d));
        if n * 2.0 == d {
            assert!(f2.iter().any(|x| x.excludes0()), "clockwise square must not be a zero");
        }
    }
    // (B) phi = pi/2: the system reproduces the certified square E1 of refmono.txt (g = 1/theta)
    let a2 = ang(1.0, 2.0);
    let refb = [
        (78.09891058705857, 78.09891058737931),
        (1478.6018482787838, 1478.6018482791085),
        (76.85316088028446, 76.85316088060587),
        (39.777583024362364, 39.77758302468279),
    ];
    let st: [f64; 4] = std::array::from_fn(|j| 0.5 * (refb[j].0 + refb[j].1));
    let u = newton(&G::Recip, &a2, st).expect("newton");
    let c = certify(&G::Recip, &a2, u).expect("refmono square E1: certification FAILED");
    for j in 0..4 {
        let ok = c.k[j].lo <= refb[j].1 && refb[j].0 <= c.k[j].hi;
        println!("  refmono E1 square, t{} in {} meets the refmono enclosure [{}, {}]: {}", j, fmt(c.k[j]), refb[j].0, refb[j].1, ok);
        assert!(ok);
    }
    let mut bad = u;
    bad[0] += 0.01;
    assert!(krawczyk(&G::Recip, &a2, bad, 5e-9).is_none());
    println!("  NEGATIVE 1: box of radius 5e-9 around that square with t0 moved by 0.01: rejected (correct)");
    assert!(krawczyk(&G::Recip, &a3, u, 5e-9).is_none());
    println!("  NEGATIVE 2: the same box tested for phi = pi/3: rejected (correct, it is a square)");
    let sw = [u[0], u[3], u[2], u[1]];
    assert!(krawczyk(&G::Recip, &a2, sw, 5e-9).is_none());
    println!("  NEGATIVE 3: same square with the opposite orientation: rejected (correct)");
    // (C) the no-cliff routine at phi = pi/2 is the one of refmono: same three controls
    let cl = G::pw(vec![(-1.0, -0.001), (0.0, 0.0), (0.5, 6.0), (100.0, 6.1)]);
    assert!(nocliff(&cl, &a2, -0.2, 0.0, 1.0).is_none());
    println!("  NEGATIVE 4: no-cliff test (phi = pi/2) on an interval containing a cliff: not certified (correct)");
    assert!(nocliff(&lg, &a2, 0.0, 5.0, 1.0).is_some());
    println!("  POSITIVE: no-cliff test (phi = pi/2) on e^(-theta/2), b = 1, [0, 5]: certified (pencil: (1 - e^(-pi/8))^2/2 = 0.0526 < e^(-7 pi/8) = 0.0640)");
    assert!(nocliff(&G::pw(vec![(0.0, 0.0), (1.0, 0.6)]), &a2, 0.0, 5.0, 1.0).is_none());
    println!("  NEGATIVE 5: no-cliff test (phi = pi/2) on e^(-0.6 theta), b = 1: not certified (pencil: 0.0705 > 0.0370)");
    // (D) the whole pipeline at phi = pi/2 with the constants of the paper (q, h, delta0) =
    // (48/25, 2, 1/25) on g = 1/theta, theta = 60, L = 55 must give (a, b) = (6, 223) and the same square
    println!("  --- pipeline at phi = pi/2 (must reproduce refmono E1: a = 6, b = 223, the same square) ---");
    let (ok, a, b, k) = run_w("VALIDATION RUN: phi = pi/2, g = 1/theta (refmono E1)", &G::Recip, &a2, (48.0, 25.0), (2.0, 1.0), (1.0, 25.0), 60.0, 55.0);
    assert!(ok && a == 6 && b == 223, "pipeline at phi = pi/2 failed: ok {} a {} b {}", ok, a, b);
    let k = k.unwrap();
    for j in 0..4 {
        assert!(k[j].lo <= refb[j].1 && refb[j].0 <= k[j].hi);
    }
    println!("\n  pipeline at phi = pi/2: all certified, (a, b) = (6, 223), the four boxes meet the refmono enclosures: ok");
    // (E) Proposition WR never applies on a logarithmic spiral when q < h
    for &rate in &[0.01, 0.2, 2.0] {
        let g = G::pw(vec![(0.0, 0.0), (1.0, rate)]);
        for i in 0..100 {
            let r = w_applies(&g, &ang(2.0, 3.0), rat(3.0, 2.0), rat(9.0, 5.0), (-20.0 + i as f64 * 0.5) / rate.max(1.0));
            assert!(r == Some(false), "logarithmic spiral: WR must not apply");
        }
        println!("  NEGATIVE: logarithmic spiral g = e^(-{} theta), (q, h) = (3/2, 9/5): (W1), (W2) certified impossible at 100 of 100 points", rate);
    }
    // on 1/theta with (q, h) = (3/2, 9/5), phi = 2 pi/3: Lambda_q - P = theta/18, threshold 18 (19 pi/4 + pi/3) = 287.46
    let a23 = ang(2.0, 3.0);
    assert!(w_applies(&G::Recip, &a23, rat(3.0, 2.0), rat(9.0, 5.0), 287.0) == Some(false));
    assert!(w_applies(&G::Recip, &a23, rat(3.0, 2.0), rat(9.0, 5.0), 288.0) == Some(true));
    println!("  WR on 1/theta, phi = 2 pi/3, (q, h) = (3/2, 9/5): certified false at theta = 287, true at 288 (exact threshold 18 (19 pi/4 + pi/3) = 287.46): ok");
    println!("=== VALIDATION PASSED ===");
}

// lower bound for q^c + h^(-c) - 2 from a < log q (checked: e^a < q) and b > log h (checked: e^b > h)
fn dval(name: &str, q: I, h: I, a: f64, b: f64, c: I) -> f64 {
    assert!(pt_exp(a).hi < q.lo && pt_exp(b).lo > h.hi, "log brackets wrong");
    let v = i_exp(I::p(a) * c) + i_exp(-(I::p(b) * c)) - I::p(2.0);
    println!("  {}: e^{} < q, e^{} > h, hence q^c + h^(-c) - 2 >= {} > 0: {}", name, a, b, v.lo, v.lo > 0.0);
    assert!(v.lo > 0.0);
    v.lo
}
fn constants() {
    println!("\n=== CONSTANTS of the note (interval arithmetic) ===");
    let mut t = Tally { certified: 0, undecided: 0 };
    println!("  squares, phi = pi/2, (q, h, delta0) = (48/25, 1961/1000, 1/25):");
    wr_constants(&mut t, &ang(1.0, 2.0), rat(48.0, 25.0), rat(1961.0, 1000.0), rat(1.0, 25.0));
    dval("  c = 1/20", rat(48.0, 25.0), rat(1961.0, 1000.0), 0.65232, 0.6735, rat(1.0, 20.0));
    println!("  phi = 2 pi/3, (q, h, delta0) = (3/2, 9/5, 27/100); c = 1: q + 1/h = 3/2 + 5/9 = 37/18 > 2 (exact)");
    wr_constants(&mut t, &ang(2.0, 3.0), rat(3.0, 2.0), rat(9.0, 5.0), rat(27.0, 100.0));
    println!("  phi = 4 pi/5 (144 degrees), (q, h, delta0) = (27/20, 153/100, 19/40); c = 1: q + 1/h = 27/20 + 100/153 = 6131/3060 > 2 (exact)");
    wr_constants(&mut t, &ang(4.0, 5.0), rat(27.0, 20.0), rat(153.0, 100.0), rat(19.0, 40.0));
    assert!(6131 > 2 * 3060 && 37 > 36);
    println!("  phi = 7 pi/8, (q, h, delta0) = (6/5, 34/25, 131/200):");
    wr_constants(&mut t, &ang(7.0, 8.0), rat(6.0, 5.0), rat(34.0, 25.0), rat(131.0, 200.0));
    dval("  c = 9/4", rat(6.0, 5.0), rat(34.0, 25.0), 0.1823, 0.3076, rat(9.0, 4.0));
    assert!(t.undecided == 0);
    // the threshold phi_+ = 2 arctan(sqrt 3 + sqrt 10 / 2) of c = 1: tau(phi) = 2 sin phi/(3 - cos phi)
    // against sqrt 3 / 6, at phi = 0.8133 pi and 0.8135 pi
    let s36 = I::p(3.0).isqrt() / I::p(6.0);
    let tau = |n: f64| {
        let a = ang(n, 10000.0);
        I::p(2.0) * a.sw / (I::p(3.0) - a.cw)
    };
    let (t1, t2) = (tau(8133.0), tau(8135.0));
    println!("  tau(0.8133 pi) in {} > sqrt(3)/6 in {} > tau(0.8135 pi) in {}: {}", fmt(t1), fmt(s36), fmt(t2), t1.lo > s36.hi && s36.lo > t2.hi);
    assert!(t1.lo > s36.hi && s36.lo > t2.hi);
    println!("  (so 0.8133 pi < phi_+ < 0.8135 pi, i.e. 146.39 < phi_+ < 146.43 degrees; acute angle pi - phi_+ between 33.57 and 33.61 degrees)");
    // tan(phi_+/2) = sqrt 3 + sqrt 10/2 solves 2 sqrt3 t^2 - 12 t + sqrt 3 = 0
    let tt = I::p(3.0).isqrt() + I::p(10.0).isqrt() / I::p(2.0);
    let qv = I::p(2.0) * I::p(3.0).isqrt() * tt * tt - I::p(12.0) * tt + I::p(3.0).isqrt();
    println!("  2 sqrt3 t^2 - 12 t + sqrt3 at t = sqrt3 + sqrt10/2 in {} (encloses 0: {})", fmt(qv), qv.contains(0.0));
    assert!(qv.contains(0.0) && qv.width() < 1e-12);
}

fn main() {
    validate();
    constants();
    let mut all = true;
    let a23 = ang(2.0, 3.0);
    let a78 = ang(7.0, 8.0);

    // R1: phi = 2 pi/3 (the rectangle with acute diagonal angle pi/3) on g = 1/theta, by Proposition WR
    all &= run_w("R1: phi = 2 pi/3 on g = 1/theta, Proposition WR", &G::Recip, &a23, (3.0, 2.0), (9.0, 5.0), (27.0, 100.0), 300.0, 149.5).0;

    // R2: phi = 2 pi/3 on a staircase: drops by e^0.6 = 1.822 within 1/4 radian, flats of lengths
    // 24 * 1.85^k on which g falls by e^0.05
    let (s23, st23) = stair(0.6, 0.25, 24.0, 1.85, 0.05, 9);
    println!("\n  R2 staircase: flats start at {:?}", &st23[..5]);
    all &= run_w("R2: phi = 2 pi/3 on a staircase (drops by 1.822), theta = start of flat 1, Proposition WR", &s23, &a23, (3.0, 2.0), (9.0, 5.0), (27.0, 100.0), st23[1], 44.0).0;

    // R3: thin, phi = 7 pi/8 (acute diagonal angle pi/8) on g = 1/theta. Proposition WR cannot apply
    // there for any admissible constants (note, section 6); Theorem HR is applied directly.
    all &= run_h("R3: phi = 7 pi/8 on g = 1/theta, Theorem HR directly, (a, b) = (3, 4), f = 60, s = 260", &G::Recip, &a78, 3, 4, 60.0, 260.0);

    // R4: thin, phi = 7 pi/8 on a staircase: drops by e^0.32 = 1.377, flats of lengths 24 * 1.5^k
    // on which g falls by e^0.02
    let (s78, st78) = stair(0.32, 0.25, 24.0, 1.5, 0.02, 12);
    println!("\n  R4 staircase: flats start at {:?}", &st78[..5]);
    all &= run_w("R4: phi = 7 pi/8 on a staircase (drops by 1.377), theta = start of flat 1, Proposition WR", &s78, &a78, (6.0, 5.0), (34.0, 25.0), (131.0, 200.0), st78[1], 35.5).0;

    println!("\n=== SUMMARY of the runs by a theorem of the note ===");
    println!("  R1-R4 fully certified: {}", all);

    // The other chirality (labelled phi < pi/2: the inner corner leans forward). No theorem.
    println!("\n=== OTHER CHIRALITY (no theorem in the note; certified existence only) ===");
    let mut free = true;
    free &= run_free("X1: phi = pi/3 on g = 1/theta", &G::Recip, &ang(1.0, 3.0), 3, 4, 60.0, 400.0);
    free &= run_free("X2: phi = pi/8 on g = 1/theta", &G::Recip, &ang(1.0, 8.0), 3, 4, 60.0, 400.0);
    println!("\n  X1, X2 certified: {}", free);

    // Another corner pattern (both diagonals across turns: form I, pattern (j, -j)). No theorem.
    println!("\n=== OTHER PATTERN: form I, both diagonals across turns (no theorem in the note; certified existence only) ===");
    let mut f1 = true;
    f1 &= run_form1("Y0: phi = pi/2 on g = 1/theta, j = 2 (control: Theorem A of the paper gives a square with m in [24 pi, 48 pi])", &G::Recip, &ang(1.0, 2.0), 2, 20.0, 400.0);
    f1 &= run_form1("Y1: phi = pi/3 on g = 1/theta, j = 2", &G::Recip, &ang(1.0, 3.0), 2, 20.0, 400.0);
    f1 &= run_form1("Y2: phi = 7 pi/8 (acute diagonal angle pi/8) on g = 1/theta, j = 2", &G::Recip, &ang(7.0, 8.0), 2, 20.0, 400.0);
    println!("\n  Y0-Y2 certified: {}", f1);
}
