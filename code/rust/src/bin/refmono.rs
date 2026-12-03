// refmono: referee's certificates for Theorem M (monotone spirals with divergent area integral
// have inscribed squares near the centre), notes drafts/monotone-spirals-referee-and-closure.md
// (Proposition W, Lemma V) and drafts/long-shot-monotone-spirals.md (Theorem H) of the notes repo.
//
// What is certified here, by interval arithmetic only:
//   (1) for explicit spirals r^2 = g(theta) and an explicit theta, L: the hypotheses (W1), (W2)
//       of Proposition W, the choices a, b, f, s of its proof, the hypotheses of Theorem H for
//       (a, b, f, s) (f in F, s in S, s >= f + pi/2, no cliff in [f, s - pi/2]);
//   (2) an inscribed square of the type Theorem H predicts: Krawczyk test on the four parameters
//       for the system P0 + P2 = P1 + P3, P3 - P1 = i (P2 - P0), then the pattern and the window;
//   (3) where Proposition W applies and where it certainly does not (scans), logarithmic spirals
//       as negative control (it must never apply there);
//   (4) the constants of Proposition W and Theorem M+.
// Floats propose (f64 bisection and Newton); nothing found in floating point is reported as a
// result. Every inequality printed as "certified" was decided on interval enclosures; what the
// intervals cannot decide is printed as UNDECIDED.
//
// Interval arithmetic: copied from spiralcert.rs (same repository): every elementary operation in
// round-to-nearest f64, widened by next_down / next_up; sin, cos, exp by Taylor series with
// Lagrange remainder. g is evaluated on intervals through its monotonicity:
// g([lo, hi]) = [g(hi).lo, g(lo).hi].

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
// the square system: F(t0..t3) = 0 iff P0 + P2 = P1 + P3 and P3 - P1 = i (P2 - P0)
fn sys(g: &G, u: &[I; 4]) -> Option<([I; 4], [[I; 4]; 4])> {
    let mut p = [(I::p(0.0), I::p(0.0)); 4];
    let mut d = [(I::p(0.0), I::p(0.0)); 4];
    for j in 0..4 {
        let (r, rp) = g.rd(u[j])?;
        let (s, c) = sc(u[j]);
        p[j] = (r * c, r * s);
        d[j] = (rp * c - r * s, rp * s + r * c);
    }
    let f = [
        p[0].0 - p[1].0 + p[2].0 - p[3].0,
        p[0].1 - p[1].1 + p[2].1 - p[3].1,
        -(p[2].1 - p[0].1) - (p[3].0 - p[1].0),
        (p[2].0 - p[0].0) - (p[3].1 - p[1].1),
    ];
    let z = I::p(0.0);
    // columns: derivative with respect to t0, t1, t2, t3
    let j = [
        [d[0].0, -d[1].0, d[2].0, -d[3].0],
        [d[0].1, -d[1].1, d[2].1, -d[3].1],
        [d[0].1, d[1].0, -d[2].1, -d[3].0],
        [-d[0].0, d[1].1, d[2].0, -d[3].1],
    ];
    let _ = z;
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
fn newton(g: &G, mut u: [f64; 4]) -> Option<[f64; 4]> {
    for _ in 0..60 {
        let (f, j) = sys(g, &pt4(&u))?;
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
fn krawczyk(g: &G, m: [f64; 4], rad: f64) -> Option<Cert> {
    let x: [I; 4] = std::array::from_fn(|i| I::new((m[i] - rad).next_down(), (m[i] + rad).next_up()));
    let mi = pt4(&m);
    let (fm, jm) = sys(g, &mi)?;
    let (_, jx) = sys(g, &x)?;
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
fn certify(g: &G, u: [f64; 4]) -> Option<Cert> {
    let mut r = 1e-12;
    while r < 2e-5 {
        if let Some(c) = krawczyk(g, u, r) {
            return Some(c);
        }
        r *= 10.0f64.sqrt();
    }
    None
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

// ---------------------------------------------------------------- form II (f64, proposes only)
// returns (E_in, S_0, psi_in, psi_out) at (m, phi) for the pattern (a, b)
fn form2(g: &G, m: f64, phi: f64, a: f64, b: f64) -> (f64, f64, f64, f64) {
    let tp = 2.0 * std::f64::consts::PI;
    let r0 = g.gf(m + phi).sqrt();
    let r2 = g.gf(m - phi).sqrt();
    let sg = 0.5 * (r0 + r2);
    let dl = 0.5 * (r2 - r0);
    let x = (2.0 * phi).sin();
    let (s, c) = phi.sin_cos();
    let a_out = (dl * (c - s)).atan2(sg * (c + s));
    let a_in = (dl * (c + s)).atan2((sg * (c - s)).max(0.0));
    let psi_out = m + a_out - tp * a;
    let psi_in = m - a_in + tp * b;
    let e_out = sg * sg * (1.0 + x) + dl * dl * (1.0 - x) - g.gf(psi_out);
    let e_in = sg * sg * (1.0 - x) + dl * dl * (1.0 + x) - g.gf(psi_in);
    (e_in, e_in + e_out, psi_in, psi_out)
}
fn phi_of(g: &G, m: f64, a: f64, b: f64) -> f64 {
    let (mut lo, mut hi) = (0.0, std::f64::consts::FRAC_PI_4);
    for _ in 0..70 {
        let mid = 0.5 * (lo + hi);
        if form2(g, m, mid, a, b).0 > 0.0 {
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
    println!("  {:<58} {}  {}", name, if ok { "certified" } else { "UNDECIDED" }, detail);
    ok
}
// no cliff on [c1, c2]: (r(c) - r(c + pi/2))^2 < 2 g(c + 2 pi b - pi/4); adaptive subdivision,
// each piece decided through monotonicity of g. Returns (pieces, minimal certified margin
// 2 g(..) - (..)^2 over the pieces) or None if some piece of width < 1e-9 is undecided.
fn nocliff(g: &G, c1: f64, c2: f64, b: f64) -> Option<(usize, f64)> {
    let mut stack = vec![(c1, c2)];
    let mut pieces = 0usize;
    let mut minm = f64::INFINITY;
    while let Some((x, y)) = stack.pop() {
        let rx = g.r(I::p(x));
        let ry = g.r(I::p(y) + pim(1.0, 2.0));
        let dhi = (rx.hi - ry.lo).next_up().max(0.0);
        let lhs = (dhi * dhi).next_up();
        let rhs = (I::p(2.0) * g.g(I::p(y) + I::p(2.0 * b) * pi() - pim(1.0, 4.0))).lo;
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

// Is Lambda_q(theta) >= P(theta) + 7 pi (q = 48/25)? Some(true) / Some(false) certified, None undecided.
fn w_applies(g: &G, theta: f64) -> Option<bool> {
    let gt = g.g_pt(theta);
    let (ul, uh) = g.level(I::p(2.0) * gt, theta, -1.0)?;
    let p = I::new(theta - uh, theta - ul) + I::new(-1e-12, 1e-12); // P(theta), widened for the f64 subtraction
    let end = I::p(theta) + p + pim(7.0, 1.0);
    let q = I::p(48.0) / I::p(25.0);
    // g(theta + P + 7 pi) >= g(theta)/q  iff  Lambda_q >= P + 7 pi
    let v = g.g(end) * q;
    if v.lo >= gt.hi {
        Some(true)
    } else if v.hi < gt.lo {
        Some(false)
    } else {
        None
    }
}
fn scan(name: &str, g: &G, from: f64, to: f64, n: usize) {
    let (mut yes, mut no, mut und) = (0usize, 0usize, 0usize);
    let mut runs: Vec<(f64, f64)> = vec![];
    let mut open: Option<f64> = None;
    let mut last = from;
    for i in 0..=n {
        let th = from + (to - from) * (i as f64) / (n as f64);
        let r = w_applies(g, th);
        match r {
            Some(true) => {
                yes += 1;
                if open.is_none() {
                    open = Some(th);
                }
                last = th;
            }
            _ => {
                if r == Some(false) { no += 1 } else { und += 1 }
                if let Some(o) = open.take() {
                    runs.push((o, last));
                }
            }
        }
    }
    if let Some(o) = open.take() {
        runs.push((o, last));
    }
    println!(
        "  scan {}: theta in [{}, {}], {} grid points: Lambda_q >= P + 7 pi certified at {}, certified false at {}, undecided {}",
        name, from, to, n + 1, yes, no, und
    );
    if !runs.is_empty() {
        let s: Vec<String> = runs.iter().take(12).map(|(a, b)| format!("[{:.3}, {:.3}]", a, b)).collect();
        println!("    grid runs where it holds{}: {}", if runs.len() > 12 { " (first 12)" } else { "" }, s.join(" "));
    }
}

// Follow Proposition W at (theta, L) and certify the square. Returns true iff everything was certified.
fn run_w(name: &str, g: &G, theta: f64, l: f64) -> bool {
    println!("\n=== {} ===", name);
    println!("  theta = {}, L = {}", theta, l);
    let mut t = Tally { certified: 0, undecided: 0 };
    let gt = g.g_pt(theta);
    let q = I::p(48.0) / I::p(25.0);
    // u, P
    let Some((ul, uh)) = g.level(I::p(2.0) * gt, theta, -1.0) else {
        println!("  UNDECIDED: could not enclose u");
        return false;
    };
    let u = I::new(ul, uh);
    let p = I::p(theta) - u;
    println!("  g(theta) in {}", fmt(gt));
    println!("  u (g(u) = 2 g(theta)) in {};  P(theta) in {}", fmt(u), fmt(p));
    // W1, W2
    let gl = g.g(I::p(theta) + I::p(l));
    verdict(&mut t, "(W1) g(theta + L) >= (25/48) g(theta)", (gl * q).lo >= gt.hi, format!("g(theta+L)/g(theta) in {}", fmt(gl / gt)));
    let need = p + pim(7.0, 1.0);
    verdict(&mut t, "(W2) L >= P(theta) + 7 pi", l >= need.hi, format!("P + 7 pi in {}", fmt(need)));
    if l < need.lo {
        println!("  (W2) is certified FALSE for this L: Proposition W does not apply at (theta, L)");
        return false;
    }
    // a
    let mut a = 1usize;
    let ap = loop {
        let ap = I::p(2.0 * a as f64) * pi() - pim(1.0, 2.0);
        if ap.lo >= p.hi {
            break Some(ap);
        }
        if ap.hi < p.lo {
            a += 1;
            if a > 100000 {
                break None;
            }
            continue;
        }
        break None;
    };
    let Some(ap) = ap else {
        println!("  UNDECIDED: least a with A_P >= P not decided");
        return false;
    };
    println!("  a = {} (least integer >= 1 with 2 pi a - pi/2 >= P: certified), A_P in {}", a, fmt(ap));
    let an = ap + pim(3.0, 4.0);
    let f = u + ap;
    verdict(&mut t, "f = u + A_P >= theta", f.lo >= theta, format!("f in {}", fmt(f)));
    verdict(&mut t, "f < theta + 2 pi", f.hi < (I::p(theta) + pim(2.0, 1.0)).lo, String::new());
    // z
    let Some((zl, zh)) = g.level(gt / I::p(25.0), theta, 1.0) else {
        println!("  UNDECIDED: could not enclose z");
        return false;
    };
    let z = I::new(zl, zh);
    println!("  z (g(z) = g(theta)/25) in {}", fmt(z));
    verdict(&mut t, "z > theta + L", z.lo > (I::p(theta) + I::p(l)).hi, String::new());
    // b and s
    let wlo = I::p(theta) + an;
    let bf = ((z.mid() + 0.75 * std::f64::consts::PI - wlo.mid()) / (2.0 * std::f64::consts::PI)).floor();
    let b = bf as usize;
    let bn = I::p(2.0 * bf) * pi() - pim(3.0, 4.0);
    let bp = I::p(2.0 * bf) * pi() + pim(1.0, 4.0);
    let s = z - bn;
    println!("  b = {}, B_N in {}, s = z - B_N in {}", b, fmt(bn), fmt(s));
    verdict(
        &mut t,
        "s in [theta + A_N, theta + A_N + 2 pi), b >= 2 integer",
        s.lo >= wlo.hi && s.hi < (wlo + pim(2.0, 1.0)).lo && b >= 2,
        format!("theta + A_N in {}", fmt(wlo)),
    );
    verdict(&mut t, "s <= theta + L - 9 pi/4 (proof of W)", s.hi <= (I::p(theta) + I::p(l) - pim(9.0, 4.0)).lo, String::new());
    // Theorem H at the f64 points fp, sp
    let fp = f.mid();
    let sp = s.mid();
    println!("  Theorem H is checked at the f64 points f = {}, s = {} with (a, b) = ({}, {}):", fp, sp, a, b);
    let gf_ = g.g_pt(fp);
    let fm = g.g(I::p(fp) - ap) + g.g(I::p(fp) + bp) - I::p(2.0) * gf_;
    verdict(&mut t, "f in F: g(f - A_P) + g(f + B_P) - 2 g(f) > 0", fm.lo > 0.0, format!("value/g(theta) in {}", fmt(fm / gt)));
    let sm = I::p(2.0) * g.g_pt(sp) - g.g(I::p(sp) - an) - g.g(I::p(sp) + bn);
    verdict(&mut t, "s in S: 2 g(s) - g(s - A_N) - g(s + B_N) > 0", sm.lo > 0.0, format!("value/g(theta) in {}", fmt(sm / gt)));
    verdict(&mut t, "s >= f + pi/2", sp >= (I::p(fp) + pim(1.0, 2.0)).hi, String::new());
    let c2 = (I::p(sp) - pim(1.0, 2.0)).hi; // slightly beyond s - pi/2
    match nocliff(g, fp, c2, bf) {
        Some((pieces, minm)) => {
            verdict(
                &mut t,
                "no cliff in [f, s - pi/2]",
                true,
                format!("{} pieces, least margin/g(theta) >= {:.3e}", pieces, minm / gt.hi),
            );
        }
        None => {
            verdict(&mut t, "no cliff in [f, s - pi/2]", false, String::new());
        }
    }
    let hyp_ok = t.undecided == 0;
    println!(
        "  hypotheses: {} certified, {} undecided{}",
        t.certified,
        t.undecided,
        if hyp_ok { "  => Theorem H applies (if it is a theorem); now the square itself:" } else { "" }
    );
    // float proposal: zeros of m -> S_0(m, phi(m)) on a grid of Q
    let (af, m1, m2) = (a as f64, fp + std::f64::consts::FRAC_PI_4, sp - std::f64::consts::FRAC_PI_4);
    let n = 600;
    let h = |m: f64| {
        let ph = phi_of(g, m, af, bf);
        form2(g, m, ph, af, bf).1
    };
    let hl = h(m1);
    let hr = h(m2);
    println!(
        "  floating point, unconfirmed: S_0 on the curve E_in = 0 at the left / right side of Q: {:.3e} / {:.3e} (Theorem H predicts - / +)",
        hl, hr
    );
    let mut prev = (m1, hl);
    let mut cands = 0usize;
    let mut found: Option<(Cert, [f64; 4])> = None;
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
            let ph = phi_of(g, mm, af, bf);
            let (_, _, psi_in, psi_out) = form2(g, mm, ph, af, bf);
            cands += 1;
            if found.is_none() {
                if let Some(un) = newton(g, [mm + ph, psi_in, mm - ph, psi_out]) {
                    if let Some(c) = certify(g, un) {
                        found = Some((c, un));
                    }
                }
            }
        }
        prev = (m, hv);
    }
    println!("  float sign changes on a grid of {} values of m: {} (floating point, unconfirmed)", n + 1, cands);
    let Some((c, _)) = found else {
        println!("  NO SQUARE CERTIFIED (undecided: the float search or the Krawczyk test failed)");
        return false;
    };
    let k = c.k;
    println!("  CERTIFIED SQUARE (Krawczyk, box radius {:.1e}): exactly one solution of", c.rad);
    println!("  P0 + P2 = P1 + P3, P3 - P1 = i (P2 - P0), P_j = r(t_j) e^(i t_j), with");
    let names = ["t0 = m + phi ", "t1 = psi_in  ", "t2 = m - phi ", "t3 = psi_out "];
    for j in 0..4 {
        println!("    {} in {}   g(t)/g(theta) in {}", names[j], fmt(k[j]), fmt(g.g(k[j]) / gt));
    }
    let mut t2 = Tally { certified: 0, undecided: 0 };
    let mut dis = true;
    for i in 0..4 {
        for j in 0..i {
            if !(k[i].hi < k[j].lo || k[j].hi < k[i].lo) {
                dis = false;
            }
        }
    }
    verdict(&mut t2, "four parameters pairwise distinct", dis, String::new());
    // side length
    let pt = |x: I| {
        let r = g.r(x);
        let (s, c) = sc(x);
        (r * c, r * s)
    };
    let (p0, p1, p2) = (pt(k[0]), pt(k[1]), pt(k[2]));
    let d2 = |a: (I, I), b: (I, I)| (a.0 - b.0) * (a.0 - b.0) + (a.1 - b.1) * (a.1 - b.1);
    let side2 = d2(p0, p1);
    let diag2 = d2(p0, p2);
    verdict(&mut t2, "side^2 > 0 (non-degenerate)", side2.lo > 0.0, format!("side^2/g(theta) in {}, diagonal^2/g(theta) in {}", fmt(side2 / gt), fmt(diag2 / gt)));
    let m = (k[0] + k[2]) / I::p(2.0);
    let ph = (k[0] - k[2]) / I::p(2.0);
    verdict(&mut t2, "m in (f + pi/4, s - pi/4)", m.lo > (I::p(fp) + pim(1.0, 4.0)).hi && m.hi < (I::p(sp) - pim(1.0, 4.0)).lo, format!("m in {}", fmt(m)));
    verdict(&mut t2, "phi in (0, pi/4)", ph.lo > 0.0 && ph.hi < pim(1.0, 4.0).lo, format!("phi in {}", fmt(ph)));
    let dout = k[3] - (m - I::p(2.0 * af) * pi());
    verdict(&mut t2, "psi_out - (m - 2 pi a) in [0, pi/4)", dout.lo >= 0.0 && dout.hi < pim(1.0, 4.0).lo, format!("in {}", fmt(dout)));
    let din = (m + I::p(2.0 * bf) * pi()) - k[1];
    verdict(&mut t2, "(m + 2 pi b) - psi_in in [0, pi/2]", din.lo >= 0.0 && din.hi <= pim(1.0, 2.0).lo, format!("in {}", fmt(din)));
    let wl = (I::p(uh) - pim(1.0, 4.0)).hi;
    let wh = (I::p(zl) + pim(1.0, 2.0)).lo;
    verdict(
        &mut t2,
        "all parameters in [u - pi/4, z + pi/2] (Proposition W)",
        k.iter().all(|x| x.lo >= wl && x.hi <= wh),
        format!("window contains [{}, {}]", wl, wh),
    );
    println!("  square: {} certified, {} undecided", t2.certified, t2.undecided);
    hyp_ok && t2.undecided == 0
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
    // g evaluators against closed forms
    let lg = G::pw(vec![(0.0, 0.0), (1.0, 0.5)]); // g = e^(-theta/2)
    known("pw log spiral g(3) = e^(-1.5)", lg.g_pt(3.0), 0.22313016014842982893);
    known("pw log spiral g(-2) = e", lg.g_pt(-2.0), 2.7182818284590452354);
    let kink = G::pw(vec![(-1.0, -1.0), (0.0, 0.0), (1.0, 3.0)]);
    known("pw kink g(0.5) = e^(-1.5)", kink.g_pt(0.5), 0.22313016014842982893);
    known("pw kink g(-0.5) = e^(0.5)", kink.g_pt(-0.5), 1.6487212707001281468);
    known("recip g(8) = 1/8", G::Recip.g_pt(8.0), 0.125);
    assert!(kink.rd(I::new(-0.1, 0.1)).is_none() && kink.rd(I::new(0.1, 0.2)).is_some());
    println!("  derivative refused on a box containing a kink, given on a smooth box: ok");
    // level finder: g = 1/theta, g(u) = 2 g(60) at u = 30 exactly; g = e^(-theta/2): halving time 2 log 2
    let (a, b) = G::Recip.level(I::p(2.0) * G::Recip.g_pt(60.0), 60.0, -1.0).unwrap();
    println!("  level: 1/theta, u for theta = 60 in [{}, {}] contains 30: {}", a, b, a < 30.0 && 30.0 < b);
    assert!(a < 30.0 && 30.0 < b && b - a < 1e-10);
    let (a, b) = lg.level(lg.g_pt(0.0) / I::p(2.0), 0.0, 1.0).unwrap();
    let l2 = 2.0 * std::f64::consts::LN_2;
    println!("  level: e^(-theta/2), halving point in [{}, {}] contains 2 log 2 = {}: {}", a, b, l2, a < l2 && l2 < b);
    assert!(a < l2 && l2 < b && b - a < 1e-10);
    // Known certified square on r = theta^(-1/2): spiralcert_2000.txt, CERTIFIED square #1
    // (there with the opposite orientation: its P1 and P3 are exchanged here).
    let st = [11.7684431302, 6.9046645705, 8.2075592753, 16.1336433855];
    let u = newton(&G::Recip, st).expect("newton");
    let c = certify(&G::Recip, u).expect("known square on 1/theta: certification FAILED");
    let refb = [
        (11.768443130196589, 11.76844313022049),
        (6.904664570510866, 6.90466457053499),
        (8.207559275265355, 8.207559275290016),
        (16.133643385508467, 16.13364338553326),
    ];
    for j in 0..4 {
        let ok = c.k[j].lo <= refb[j].1 && refb[j].0 <= c.k[j].hi;
        println!("  known square on 1/theta, t{} in {} meets the spiralcert enclosure [{}, {}]: {}", j, fmt(c.k[j]), refb[j].0, refb[j].1, ok);
        assert!(ok);
    }
    // negative cases for the Krawczyk test
    let mut bad = u;
    bad[0] += 0.01;
    assert!(krawczyk(&G::Recip, bad, 5e-9).is_none());
    println!("  NEGATIVE 1: box of radius 5e-9 around the solution with t0 moved by 0.01: rejected (correct)");
    let sw = [u[0], u[3], u[2], u[1]];
    assert!(krawczyk(&G::Recip, sw, 5e-9).is_none());
    println!("  NEGATIVE 2: same square with the opposite orientation (not a zero of this system): rejected (correct)");
    // no-cliff routine: a function with a real cliff must not pass; a logarithmic spiral must
    let cl = G::pw(vec![(-1.0, -0.001), (0.0, 0.0), (0.5, 6.0), (100.0, 6.1)]);
    // c = -0.1: r(c) ~ 1, r(c + pi/2) ~ e^(-3), g(c + 2 pi - pi/4) ~ e^(-6): (1 - 0.05)^2 > 2 e^(-6): a cliff
    assert!(nocliff(&cl, -0.2, 0.0, 1.0).is_none());
    println!("  NEGATIVE 3: no-cliff test on an interval containing a cliff: not certified (correct)");
    assert!(nocliff(&lg, 0.0, 5.0, 1.0).is_some());
    println!("  POSITIVE: no-cliff test on e^(-theta/2), b = 1, [0, 5]: certified (pencil: (1 - e^(-pi/8))^2 = 0.105 < 2 e^(-7 pi/8) = 0.128)");
    assert!(nocliff(&G::pw(vec![(0.0, 0.0), (1.0, 0.6)]), 0.0, 5.0, 1.0).is_none());
    println!("  NEGATIVE 4: no-cliff test on e^(-0.6 theta), b = 1: not certified (pencil: 0.141 > 0.074, every point is a cliff)");
    // W never applies on a logarithmic spiral: Lambda_q = log q / rate < log 2 / rate = P.
    for &rate in &[0.001, 0.01, 0.2, 2.0, 20.0] {
        let g = G::pw(vec![(0.0, 0.0), (1.0, rate)]);
        let mut no = 0;
        for i in 0..200 {
            let r = w_applies(&g, (-50.0 + i as f64 * 0.5) / rate.max(1.0));
            assert!(r == Some(false), "logarithmic spiral: W must not apply");
            no += 1;
        }
        println!("  NEGATIVE: logarithmic spiral g = e^(-{} theta): Lambda_q >= P + 7 pi certified false at {} of 200 points", rate, no);
    }
    // W-applies on 1/theta: Lambda_q - P - 7 pi = 0.42 theta - 7 pi, sign change at theta = 52.36
    assert!(w_applies(&G::Recip, 52.0) == Some(false) && w_applies(&G::Recip, 52.7) == Some(true));
    println!("  W on 1/theta: certified false at theta = 52, certified true at theta = 52.7 (exact threshold 7 pi/0.42 = 52.36): ok");
    println!("=== VALIDATION PASSED ===");
}

fn constants() {
    println!("\n=== CONSTANTS of Proposition W and Theorem M+ (interval / integer arithmetic) ===");
    println!("  1 + 1/25 < 2 * 25/48  iff  26 * 24 = {} < 25 * 25 = {}: {}", 26 * 24, 25 * 25, 26 * 24 < 25 * 25);
    assert!(26 * 24 < 25 * 25);
    let x = I::p(5.0) / (I::p(4.0) * I::p(3.0).isqrt()); // sqrt(25/48)
    let cl = (I::p(1.0) - x) * (I::p(1.0) - x);
    println!("  (1 - sqrt(25/48))^2 in {} < 2/25 = 0.08: {}", fmt(cl), cl.hi < 0.08);
    assert!(cl.hi < 0.08);
    let quad = I::p(3.0) * x * x + I::p(2.0) * x - I::p(3.0);
    println!("  3 x^2 + 2 x - 3 at x = sqrt(25/48) in {} > 0: {}", fmt(quad), quad.lo > 0.0);
    assert!(quad.lo > 0.0);
    // phi(c) = (48/25)^c + 2^(-c) - 2 at c = 1/10 (> 0) and c = 9/100 (< 0)
    let e1 = pt_exp(0.65232);
    let e2 = pt_exp(-0.69315);
    assert!(e1.hi < 1.92 && e2.hi < 0.5);
    let lo = pt_exp(0.065232) + pt_exp(-0.069315) - I::p(2.0);
    println!("  e^0.65232 < 48/25 and e^-0.69315 < 1/2, hence 1.92^(1/10) + 2^(-1/10) - 2 >= {} > 0: {}", lo.lo, lo.lo > 0.0);
    assert!(lo.lo > 0.0);
    let e3 = pt_exp(0.65233);
    let e4 = pt_exp(-0.69314);
    assert!(e3.lo > 1.92 && e4.lo > 0.5);
    let hi = i_exp(I::p(0.65233) * I::p(9.0) / I::p(100.0)) + i_exp(-(I::p(0.69314) * I::p(9.0) / I::p(100.0))) - I::p(2.0);
    println!("  e^0.65233 > 48/25 and e^-0.69314 > 1/2, hence 1.92^(9/100) + 2^(-9/100) - 2 <= {} < 0: {}", hi.hi, hi.hi < 0.0);
    assert!(hi.hi < 0.0);
    println!("  (so Lemma V with q = 48/25 gives nothing for c = 9/100: 1/10 is close to the limit of this q)");
}

fn main() {
    validate();
    constants();
    let mut all = true;

    // E1: g = 1/theta
    all &= run_w("E1: g = 1/theta (divergent, the standard example)", &G::Recip, 60.0, 55.0);
    scan("E1", &G::Recip, 10.0, 200.0, 380);

    // E2: both margins of Proposition W nearly exhausted: the whole fall by the factor ~1.92 inside
    // the quarter turn before s, flat before, the fall to 1/25 immediately after the stretch.
    let e2 = G::pw(vec![(-10.0, -3.5), (0.0, 0.0), (7.0, 0.0002), (7.25, 0.6521), (24.5, 0.6523), (24.75, 5.0)]);
    all &= run_w("E2: tight margins (fall by 1.9197 within a quarter turn just before s; L - P - 7 pi small)", &e2, 0.0, 24.4);
    scan("E2", &e2, -9.0, 24.0, 660);

    // E3: abrupt drops by the factor e^6.9 = 992 within 1/64 radian, flats between
    let e3 = G::pw(vec![(-60.0, -6.92), (-0.015625, -6.9), (0.0, 0.0), (40.0, 0.01), (40.015625, 6.91), (100.0, 6.93)]);
    all &= run_w("E3: staircase, drops by the factor 992 within 1/64 radian, flat of 40 radians", &e3, 0.0, 39.0);
    scan("E3", &e3, -50.0, 39.0, 890);
    all &= run_w("E3b: the same spiral, theta = 8 inside the flat (P about 8, a = 2)", &e3, 8.0, 31.0);

    // E4: staircase at many scales: every drop is by the factor e^0.668 = 1.9503 (between 1.92 and 2)
    // within a quarter radian; flats of lengths 20 * 1.95^k (so that the area integral of the
    // infinite continuation would diverge: each flat carries about the same area).
    let mut bp = vec![(-10.0, -0.3)];
    let (mut tt, mut yy) = (0.0f64, 0.0f64);
    let mut starts = vec![];
    for kk in 0..10 {
        starts.push(tt);
        bp.push((tt, yy));
        let len = (20.0 * 1.95f64.powi(kk) * 8.0).round() / 8.0;
        tt += len;
        yy += 0.001;
        bp.push((tt, yy));
        tt += 0.25;
        yy += 0.668;
    }
    bp.push((tt, yy));
    let e4 = G::pw(bp);
    println!("\n  E4 flats start at {:?}", &starts[..6]);
    all &= run_w("E4: staircase with drops by 1.9503 at all scales, theta at the start of the flat k = 2", &e4, starts[2], (20.0f64 * 1.95 * 1.95 * 8.0).round() / 8.0 + 0.125);
    all &= run_w("E4b: the same spiral, theta at the start of the flat k = 3", &e4, starts[3], (20.0f64 * 1.95f64.powi(3) * 8.0).round() / 8.0 + 0.125);
    scan("E4", &e4, 0.0, starts[5], 2000);

    // E5: staircase with drops by the factor e^0.7 = 2.014 (just above 2) and e^0.64 = 1.896 (just
    // below 1.92) alternating, flats growing by the factor 2
    let mut bp = vec![(-10.0, -0.3)];
    let (mut tt, mut yy) = (0.0f64, 0.0f64);
    let mut starts5 = vec![];
    for kk in 0..9 {
        starts5.push(tt);
        bp.push((tt, yy));
        tt += 16.0 * 2.0f64.powi(kk);
        yy += 0.0005;
        bp.push((tt, yy));
        tt += 0.0625;
        yy += if kk % 2 == 0 { 0.7 } else { 0.64 };
    }
    bp.push((tt, yy));
    let e5 = G::pw(bp);
    println!("\n  E5 flats start at {:?}", &starts5[..6]);
    scan("E5", &e5, 0.0, starts5[5], 2000);
    all &= run_w("E5: drops alternately by 2.014 and 1.896 within 1/16 radian, flats doubling; theta = start of flat 2 + 1", &e5, starts5[2] + 1.0, 62.0);
    all &= run_w("E5b: the same, theta = start of flat 3 + 1 (the drop behind is by 1.896 < 2)", &e5, starts5[3] + 1.0, 126.0);

    println!("\n=== SUMMARY ===");
    println!("  all runs fully certified: {}", all);
}
