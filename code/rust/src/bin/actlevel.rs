// actlevel: certified enclosures of the LOCAL ACTION of inscribed squares on power spirals
// r = theta^(-alpha) (alpha = 1/2: not Liouville regular; alpha = 1: regular; alpha = 1/4: not regular).
// Note: drafts/moonshot-action-levels.md. (the author's working notes, not part of this repository)
//
// Local action of a square with corners P0, P1, P2, P3 (cyclic order around the square) at parameters
// t0..t3 on the arc r^2 = g(theta):   U = (1/2) int_{t0}^{t1} g + (1/2) int_{t2}^{t3} g
// (sum of the two swept areas; independent of the base point because P1 - P0 = -(P3 - P2)).
// The other labelling of the same square has local action -U.
//   alpha = 1/2: U = (1/2) log(t1 t3 / (t0 t2)) = (1/2) log((t1 + t3)/(t0 + t2)) = log|sigma^2-1|/|sigma^2+1|,
//                sigma = centre / half-diagonal (the second and third forms hold for true rectangles only);
//   alpha = 1:   U = (1/2) (1/t0 - 1/t1 + 1/t2 - 1/t3);
//   alpha = 1/4: U = sqrt(t1) - sqrt(t0) + sqrt(t3) - sqrt(t2).
//
// The interval arithmetic, the square system and the Krawczyk test are COPIED from spiralcert.rs
// (same repository); added here: interval log (atanh series with remainder), complex interval
// division, the curves theta^(-1) and theta^(-1/4), the shape-seeded search, the action enclosures.
// Floats propose (f64 Newton); only Krawczyk-certified boxes are reported as certified.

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
// pi - PI (PI the f64 nearest to pi) = 1.2246467991473531772...e-16; the f64 nearest to it is
// 1.2246467991473532e-16 (which is above it), so the difference lies between that f64 and its lower neighbour.
const PI_LO_I: I = I { lo: 1.2246467991473530e-16, hi: 1.2246467991473534e-16 };

fn pt_sin_cos(x: f64) -> (I, I) {
    // range reduction y = x - 2 pi k, enclosed. CHANGED against spiralcert.rs (there: one f64 enclosure
    // of pi, which costs about ulp(x) of width): here pi = PI + PI_LO with PI_LO in PI_LO_I, the product
    // p = k * (2 PI) is split exactly into p + e by a fused multiply-add (e = fma(k, 2 PI, -p) is the exact
    // rounding error of the product), so y = (x - p) - e - 2 k PI_LO with only tiny interval widenings.
    let c2 = 2.0 * std::f64::consts::PI; // exact doubling
    let k = (x / c2).round();
    let p = k * c2;
    let e = k.mul_add(c2, -p);
    let y = ((I::p(x) - I::p(p)) - I::p(e)) - I::p(2.0 * k) * PI_LO_I;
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

// ---------- generic numbers: f64 for the search, I for certification ----------
trait Num: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self> + Neg<Output = Self> {
    fn c(x: f64) -> Self;
    fn rng(lo: f64, hi: f64) -> Self; // a constant known to lie in [lo, hi]
    fn sc(self) -> (Self, Self);
    fn ex(self) -> Self;
    fn sq(self) -> Self;
    fn pi() -> Self;
}
impl Num for f64 {
    fn c(x: f64) -> f64 { x }
    fn rng(lo: f64, hi: f64) -> f64 { 0.5 * (lo + hi) }
    fn sc(self) -> (f64, f64) { (self.sin(), self.cos()) }
    fn ex(self) -> f64 { self.exp() }
    fn sq(self) -> f64 { self.sqrt() }
    fn pi() -> f64 { std::f64::consts::PI }
}
impl Num for I {
    fn c(x: f64) -> I { I::p(x) }
    fn rng(lo: f64, hi: f64) -> I { I::new(lo, hi) }
    fn sc(self) -> (I, I) { i_sin_cos(self) }
    fn ex(self) -> I { i_exp(self) }
    fn sq(self) -> I { self.isqrt() }
    fn pi() -> I { PI_I }
}

#[derive(Clone, Copy, Debug)]
enum Curve {
    Ellipse,        // (2 cos t, sin t)
    Power,          // t^(-1/2) (cos t, sin t)
    PowOne,         // t^(-1) (cos t, sin t)
    PowQuarter,     // t^(-1/4) (cos t, sin t)
    Coil(f64),      // (1/2 - t/(8 pi N)) (cos t, sin t), 0 <= t <= 2 pi N
    Log(f64, f64),  // e^(-a t) (cos t, sin t), a in [lo, hi]
}
// point and derivative
fn curve<T: Num>(cv: Curve, t: T) -> ((T, T), (T, T)) {
    let (s, c) = t.sc();
    match cv {
        Curve::Ellipse => ((T::c(2.0) * c, s), (-(T::c(2.0) * s), c)),
        _ => {
            let (r, rp) = match cv {
                Curve::Power => {
                    let r = T::c(1.0) / t.sq();
                    (r, -(r / (T::c(2.0) * t)))
                }
                Curve::PowOne => {
                    let r = T::c(1.0) / t;
                    (r, -(r / t))
                }
                Curve::PowQuarter => {
                    let r = T::c(1.0) / t.sq().sq();
                    (r, -(r / (T::c(4.0) * t)))
                }
                Curve::Coil(n) => {
                    let d = T::c(8.0 * n) * T::pi();
                    (T::c(0.5) - t / d, -(T::c(1.0) / d))
                }
                Curve::Log(lo, hi) => {
                    let a = T::rng(lo, hi);
                    let r = (-(a * t)).ex();
                    (r, -(a * r))
                }
                Curve::Ellipse => unreachable!(),
            };
            ((r * c, r * s), (rp * c - r * s, rp * s + r * c))
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Prob {
    Std(Curve, f64),  // unknowns t0..t3; orientation s
    LogA(f64),        // log spiral, t0 = 0, unknowns t1, t2, t3, a; orientation s
}
type P2<T> = (T, T);
fn pts<T: Num>(pb: Prob, u: &[T; 4]) -> ([P2<T>; 4], [[P2<T>; 4]; 4]) {
    let z = (T::c(0.0), T::c(0.0));
    let mut p = [z; 4];
    let mut d = [[z; 4]; 4]; // d[j][k] = dP_j / du_k
    match pb {
        Prob::Std(cv, _) => {
            for j in 0..4 {
                let (pp, dp) = curve(cv, u[j]);
                p[j] = pp;
                d[j][j] = dp;
            }
        }
        Prob::LogA(_) => {
            let a = u[3];
            p[0] = (T::c(1.0), T::c(0.0));
            for j in 1..4 {
                let t = u[j - 1];
                let (s, c) = t.sc();
                let r = (-(a * t)).ex();
                p[j] = (r * c, r * s);
                d[j][j - 1] = (-(a * r) * c - r * s, -(a * r) * s + r * c);
                d[j][3] = (-(t * r * c), -(t * r * s));
            }
        }
    }
    (p, d)
}
fn sgn(pb: Prob) -> f64 {
    match pb {
        Prob::Std(_, s) => s,
        Prob::LogA(s) => s,
    }
}
// L: 4 x 8 constant matrix, F = L * (x0,y0,...,x3,y3)
fn lmat(s: f64) -> [[f64; 8]; 4] {
    [
        [1., 0., -1., 0., 1., 0., -1., 0.],
        [0., 1., 0., -1., 0., 1., 0., -1.],
        [0., s, 1., 0., 0., -s, -1., 0.],
        [-s, 0., 0., 1., s, 0., 0., -1.],
    ]
}
fn lapply<T: Num>(l: &[[f64; 8]; 4], v: &[T; 8]) -> [T; 4] {
    let mut f = [T::c(0.0); 4];
    for i in 0..4 {
        let mut acc = T::c(0.0);
        for k in 0..8 {
            if l[i][k] != 0.0 {
                acc = acc + T::c(l[i][k]) * v[k];
            }
        }
        f[i] = acc;
    }
    f
}
fn fval<T: Num>(pb: Prob, u: &[T; 4]) -> [T; 4] {
    let (p, _) = pts(pb, u);
    let v = [p[0].0, p[0].1, p[1].0, p[1].1, p[2].0, p[2].1, p[3].0, p[3].1];
    lapply(&lmat(sgn(pb)), &v)
}
fn jac<T: Num>(pb: Prob, u: &[T; 4]) -> [[T; 4]; 4] {
    let (_, d) = pts(pb, u);
    let l = lmat(sgn(pb));
    let mut j = [[T::c(0.0); 4]; 4];
    for k in 0..4 {
        let v = [d[0][k].0, d[0][k].1, d[1][k].0, d[1][k].1, d[2][k].0, d[2][k].1, d[3][k].0, d[3][k].1];
        let col = lapply(&l, &v);
        for i in 0..4 {
            j[i][k] = col[i];
        }
    }
    j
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
        if m[piv][c].abs() < 1e-300 {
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

fn newton(pb: Prob, mut u: [f64; 4], scale: f64) -> Option<[f64; 4]> {
    for it in 0..100 {
        let f = fval(pb, &u);
        let n = f.iter().map(|x| x * x).sum::<f64>().sqrt();
        if !n.is_finite() {
            return None;
        }
        let y = inv4(jac(pb, &u))?;
        let mut d = [0.0; 4];
        for i in 0..4 {
            for k in 0..4 {
                d[i] -= y[i][k] * f[k];
            }
        }
        let mx = d.iter().fold(0.0f64, |a, &x| a.max(x.abs()));
        let damp = if mx > 0.3 { 0.3 / mx } else { 1.0 };
        for i in 0..4 {
            u[i] += damp * d[i];
        }
        if mx < 1e-14 * (1.0 + u.iter().fold(0.0f64, |a, &x| a.max(x.abs()))) && it > 2 {
            break;
        }
    }
    let f = fval(pb, &u);
    let n = f.iter().map(|x| x * x).sum::<f64>().sqrt();
    if n < 1e-12 * scale { Some(u) } else { None }
}

fn det3(m: [[I; 3]; 3]) -> I {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn det4(m: [[I; 4]; 4]) -> I {
    let mut acc = I::p(0.0);
    for c in 0..4 {
        let mut sub = [[I::p(0.0); 3]; 3];
        for i in 1..4 {
            let mut jj = 0;
            for j in 0..4 {
                if j != c {
                    sub[i - 1][jj] = m[i][j];
                    jj += 1;
                }
            }
        }
        let t = m[0][c] * det3(sub);
        acc = if c % 2 == 0 { acc + t } else { acc - t };
    }
    acc
}

struct Cert {
    k: [I; 4],     // Krawczyk image, contains the unique zero
    x: [I; 4],     // the box
    det: I,        // det J over the box
}
// Krawczyk test on the box m +- rad (rad per coordinate)
fn krawczyk(pb: Prob, m: [f64; 4], rad: [f64; 4]) -> Option<Cert> {
    let x: [I; 4] = std::array::from_fn(|i| I::new((m[i] - rad[i]).next_down(), (m[i] + rad[i]).next_up()));
    let mi: [I; 4] = std::array::from_fn(|i| I::p(m[i]));
    let fm = fval(pb, &mi);
    let jx = jac(pb, &x);
    let jm = jac(pb, &m);
    let y = inv4(jm)?;
    let mut k = [I::p(0.0); 4];
    for i in 0..4 {
        let mut acc = I::p(m[i]);
        for j in 0..4 {
            acc = acc - I::p(y[i][j]) * fm[j];
        }
        for j in 0..4 {
            // C_ij = delta_ij - sum_l Y_il J_lj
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
    let det = det4(jx);
    Some(Cert { k, x, det })
}

fn fmt(x: I) -> String {
    format!("[{}, {}]", x.lo, x.hi)
}
fn sides(cv: Curve, t: &[I; 4]) -> ([I; 4], [I; 2]) {
    let p: Vec<(I, I)> = t.iter().map(|&s| curve(cv, s).0).collect();
    let d = |a: (I, I), b: (I, I)| {
        let dx = a.0 - b.0;
        let dy = a.1 - b.1;
        let q = dx * dx + dy * dy;
        I::new(q.lo.max(0.0), q.hi).isqrt()
    };
    ([d(p[0], p[1]), d(p[1], p[2]), d(p[2], p[3]), d(p[3], p[0])], [d(p[0], p[2]), d(p[1], p[3])])
}
fn disjoint(t: &[I; 4]) -> bool {
    for i in 0..4 {
        for j in 0..i {
            if !(t[i].hi < t[j].lo || t[j].hi < t[i].lo) {
                return false;
            }
        }
    }
    true
}

// certify a float proposal for a Std problem; returns the certificate and the radius used
fn certify(pb: Prob, u: [f64; 4]) -> Option<(Cert, f64)> {
    for &r in &[5e-9, 5e-8, 5e-7, 5e-6, 5e-5] {
        if let Some(c) = krawczyk(pb, u, [r; 4]) {
            if c.det.excludes0() {
                return Some((c, r));
            }
        }
    }
    None
}

// =====================================================================================
// Added for actlevel (everything above this line is copied from spiralcert.rs, with the
// two curves PowOne and PowQuarter added to the enum and to curve()).
// =====================================================================================

fn key(u: &[f64; 4]) -> Vec<i64> {
    let mut s: Vec<i64> = u.iter().map(|x| (x * 1e5).round() as i64).collect();
    s.sort();
    s
}

// atanh(z) = sum z^(2k+1)/(2k+1), |z| <= 0.35; remainder after k = n is at most
// |z|^(2n+3) / ((2n+3)(1 - z^2)) <= |z|^(2n+3) (the denominator exceeds 1).
fn atanh_series(z: I) -> I {
    assert!(z.mag() <= 0.35);
    let z2 = z * z;
    let z2 = I::new(z2.lo.max(0.0), z2.hi);
    let n = 40;
    let mut pw = z;
    let mut sum = z;
    for k in 1..=n {
        pw = pw * z2;
        sum = sum + pw / I::p((2 * k + 1) as f64);
    }
    let rem = (pw * z2).mag().next_up();
    sum + I::new(-rem, rem)
}
fn ln2() -> I {
    I::p(2.0) * atanh_series(I::p(1.0) / I::p(3.0))
}
// log of a positive f64, enclosed: x = m 2^e with m in [sqrt(1/2), sqrt 2) (scaling by 2 is exact),
// log x = e log 2 + 2 atanh((m - 1)/(m + 1)), |(m-1)/(m+1)| <= 0.1716.
fn pt_log(x: f64) -> I {
    assert!(x.is_finite() && x > 1e-300 && x < 1e300);
    let mut m = x;
    let mut e = 0i32;
    while m >= std::f64::consts::SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    while m < std::f64::consts::FRAC_1_SQRT_2 {
        m *= 2.0;
        e -= 1;
    }
    let z = (I::p(m) - I::p(1.0)) / (I::p(m) + I::p(1.0));
    I::p(e as f64) * ln2() + I::p(2.0) * atanh_series(z)
}
fn i_log(x: I) -> I {
    assert!(x.lo > 0.0);
    I::new(pt_log(x.lo).lo, pt_log(x.hi).hi)
}

type Cx = (I, I);
fn cmul(a: Cx, b: Cx) -> Cx {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn cabs2(a: Cx) -> I {
    let q = a.0 * a.0 + a.1 * a.1;
    I::new(q.lo.max(0.0), q.hi)
}
fn cdiv(a: Cx, b: Cx) -> Cx {
    let n = cabs2(b);
    let num = cmul(a, (b.0, -b.1));
    (num.0 / n, num.1 / n)
}
fn meet(a: I, b: I) -> bool {
    !(a.hi < b.lo || b.hi < a.lo)
}

// local action U of the labelling P0 P1 P2 P3 (cyclic order around the square)
fn action(cv: Curve, t: &[I; 4]) -> I {
    match cv {
        Curve::Power => I::p(0.5) * (i_log(t[1]) - i_log(t[0]) + i_log(t[3]) - i_log(t[2])),
        Curve::PowOne => I::p(0.5) * (I::p(1.0) / t[0] - I::p(1.0) / t[1] + I::p(1.0) / t[2] - I::p(1.0) / t[3]),
        Curve::PowQuarter => t[1].isqrt() - t[0].isqrt() + t[3].isqrt() - t[2].isqrt(),
        _ => panic!("no action formula for this curve"),
    }
}
// alpha = 1/2 only, valid for true rectangles (British flag identity): U = (1/2) log((t1+t3)/(t0+t2))
fn action_sum(t: &[I; 4]) -> I {
    I::p(0.5) * i_log((t[1] + t[3]) / (t[0] + t[2]))
}
// shape sigma = centre / half-diagonal, from the corners P0, P2
fn shape(cv: Curve, t: &[I; 4]) -> Cx {
    let p0 = curve(cv, t[0]).0;
    let p2 = curve(cv, t[2]).0;
    let c = ((p0.0 + p2.0) * I::p(0.5), (p0.1 + p2.1) * I::p(0.5));
    let h = ((p0.0 - p2.0) * I::p(0.5), (p0.1 - p2.1) * I::p(0.5));
    cdiv(c, h)
}
// alpha = 1/2 only, valid for true squares: U = log(|sigma^2 - 1| / |sigma^2 + 1|)
fn action_sigma(s: Cx) -> I {
    let s2 = cmul(s, s);
    let one = I::p(1.0);
    I::p(0.5) * i_log(cabs2((s2.0 - one, s2.1)) / cabs2((s2.0 + one, s2.1)))
}
fn u_of_sigma_f(x: f64, y: f64) -> f64 {
    let (a, b) = (x * x - y * y, 2.0 * x * y);
    0.5 * (((a - 1.0) * (a - 1.0) + b * b) / ((a + 1.0) * (a + 1.0) + b * b)).ln()
}

// f64 Newton polish with a relative acceptance test (the Krawczyk test decides afterwards)
fn polish(pb: Prob, mut u: [f64; 4], scale: f64) -> Option<[f64; 4]> {
    let u0 = u;
    for _ in 0..40 {
        let f = fval(pb, &u);
        let y = inv4(jac(pb, &u))?;
        let mut d = [0.0; 4];
        for i in 0..4 {
            for k in 0..4 {
                d[i] -= y[i][k] * f[k];
            }
        }
        let mx = d.iter().fold(0.0f64, |a, &x| a.max(x.abs()));
        if !mx.is_finite() {
            return None;
        }
        let damp = if mx > 0.3 { 0.3 / mx } else { 1.0 };
        for i in 0..4 {
            u[i] += damp * d[i];
        }
    }
    let f = fval(pb, &u);
    let n = f.iter().map(|x| x * x).sum::<f64>().sqrt();
    let tm = u.iter().fold(0.0f64, |a, &x| a.max(x.abs()));
    let moved = (0..4).fold(0.0f64, |a, i| a.max((u[i] - u0[i]).abs()));
    if n < 1e-15 * scale * (10.0 + tm) * 100.0 && moved < 1.0 && u.iter().all(|&x| x > 0.5) { Some(u) } else { None }
}

// Shape seed (f64, proposes only). Unknowns (R, phi, sigma = x + iy); corners
// P_k = h (sigma + i^k), h = R^(-1/2) e^(i phi), must be Z(t_k) with t_k = (R / N_k)^beta,
// N_k = |sigma + i^k|^2, beta = 1/(2 alpha):  G_k = (R/N_k)^beta - phi - arg(sigma + i^k) in 2 pi Z.
fn shape_seed(beta: f64, sig0: (f64, f64), r0: f64) -> Option<([f64; 4], (f64, f64), f64)> {
    let un = [(1.0, 0.0), (0.0, 1.0), (-1.0, 0.0), (0.0, -1.0)];
    let tp = 2.0 * std::f64::consts::PI;
    let (mut r, mut ph, mut x, mut y) = (r0, 0.0f64, sig0.0, sig0.1);
    let mut ok = false;
    for _ in 0..80 {
        let mut res = [0.0; 4];
        let mut j = [[0.0; 4]; 4];
        for k in 0..4 {
            let (ax, ay) = (x + un[k].0, y + un[k].1);
            let n = ax * ax + ay * ay;
            let tb = (r / n).powf(beta);
            let g = tb - ph - ay.atan2(ax);
            res[k] = g - tp * (g / tp).round();
            j[k][0] = beta * tb / r;
            j[k][1] = -1.0;
            j[k][2] = beta * tb * (-2.0 * ax / n) + ay / n;
            j[k][3] = beta * tb * (-2.0 * ay / n) - ax / n;
        }
        let nr = res.iter().fold(0.0f64, |a, &v| a.max(v.abs()));
        if nr < 1e-10 {
            ok = true;
            break;
        }
        let yv = inv4(j)?;
        let mut d = [0.0; 4];
        for i in 0..4 {
            for k in 0..4 {
                d[i] -= yv[i][k] * res[k];
            }
        }
        let lim = (d[0].abs() / (0.05 * r)).max(d[2].abs() / 0.02).max(d[3].abs() / 0.02);
        let damp = if lim > 1.0 { 1.0 / lim } else { 1.0 };
        r += damp * d[0];
        ph += damp * d[1];
        x += damp * d[2];
        y += damp * d[3];
        if !(r > 0.0) {
            return None;
        }
    }
    if !ok {
        return None;
    }
    let mut t = [0.0; 4];
    for k in 0..4 {
        let (ax, ay) = (x + un[k].0, y + un[k].1);
        t[k] = (r / (ax * ax + ay * ay)).powf(beta);
    }
    Some((t, (x, y), r))
}

fn validate2() {
    println!("=== VALIDATION (aborts on failure) ===");
    let known = |name: &str, x: I, lit: f64, tol: f64| {
        let ok = x.lo <= lit.next_up() && x.hi >= lit.next_down() && x.width() < tol;
        println!("  {} enclosure {} known {} : {}", name, fmt(x), lit, if ok { "ok" } else { "FAIL" });
        assert!(ok);
    };
    known("sin(1)", pt_sin_cos(1.0).0, 0.84147098480789650665, 1e-13);
    known("cos(1)", pt_sin_cos(1.0).1, 0.54030230586813971740, 1e-13);
    known("sin(100)", pt_sin_cos(100.0).0, -0.50636564110975879366, 1e-13);
    known("sin(1e6)", pt_sin_cos(1e6).0, -0.34999350217129295212, 1e-13);
    known("cos(1e6)", pt_sin_cos(1e6).1, 0.93675212753314478700, 1e-13);
    {
        let (lo, hi) = (PI_LO_I.lo, PI_LO_I.hi);
        let mid = 1.2246467991473532e-16f64;
        println!("  PI_LO enclosure [{:e}, {:e}] contains the f64 {:e} and its lower neighbour: {}", lo, hi, mid, lo <= mid.next_down() && hi >= mid);
        assert!(lo <= mid.next_down() && hi >= mid && hi - lo < 1e-30);
        for &x in &[2000.0, 1234.5678, 987654.321, 3.0e7] {
            let (s, c) = pt_sin_cos(x);
            let q = s * s + c * c;
            println!("  sin^2+cos^2 at {} = {} contains 1: {}; sin enclosure width {:.1e}; meets libm sin within 1 ulp: {}", x, fmt(q), q.contains(1.0), s.width(), s.lo <= x.sin().next_up() && s.hi >= x.sin().next_down());
            assert!(q.contains(1.0) && s.width() < 1e-13 && s.lo <= x.sin().next_up() && s.hi >= x.sin().next_down());
        }
    }
    known("log(2)", ln2(), 0.69314718055994530942, 1e-13);
    known("log(2) by pt_log", pt_log(2.0), 0.69314718055994530942, 1e-13);
    known("log(10)", pt_log(10.0), 2.30258509299404568402, 1e-13);
    known("log(1/3)", i_log(I::p(1.0) / I::p(3.0)), -1.09861228866810969140, 1e-13);
    known("log(1e6)", pt_log(1e6), 13.81551055796427410410, 1e-12);
    let l1 = pt_log(1.0);
    println!("  log(1) = [{:e}, {:e}] contains 0: {}", l1.lo, l1.hi, l1.contains(0.0));
    assert!(l1.contains(0.0) && l1.width() < 1e-13);
    for &x in &[0.37, 5.5, 1234.5] {
        let e = i_exp(pt_log(x));
        println!("  exp(log({})) = {} contains {}: {}", x, fmt(e), x, e.contains(x));
        assert!(e.contains(x) && e.width() < 1e-9 * x);
    }
    // the action formulas at exact arguments
    let tt = |a: f64, b: f64, c: f64, d: f64| [I::p(a), I::p(b), I::p(c), I::p(d)];
    let a1 = action(Curve::Power, &tt(1.0, 2.0, 4.0, 2.0));
    let a2 = action(Curve::Power, &tt(1.0, 2.0, 1.0, 2.0));
    println!("  action formula, alpha = 1/2: t = (1,2,4,2) gives {} (exact value 0); t = (1,2,1,2) gives {} (exact value log 2)", fmt(a1), fmt(a2));
    assert!(a1.contains(0.0) && a1.width() < 1e-13 && a2.contains(0.6931471805599453) && a2.width() < 1e-13);
    let a3 = action(Curve::PowOne, &tt(1.0, 2.0, 4.0, 8.0));
    let a4 = action(Curve::PowQuarter, &tt(1.0, 4.0, 9.0, 25.0));
    println!("  action formula, alpha = 1: t = (1,2,4,8) gives {} (exact 5/16 = 0.3125); alpha = 1/4: t = (1,4,9,25) gives {} (exact 3)", fmt(a3), fmt(a4));
    assert!(a3.contains(0.3125) && a3.width() < 1e-14 && a4.contains(3.0) && a4.width() < 1e-13);
    // action_sigma at sigma = 1/2: |1/4 - 1| / |1/4 + 1| = 3/5
    let as_ = action_sigma((I::p(0.5), I::p(0.0)));
    let l35 = i_log(I::p(3.0) / I::p(5.0));
    println!("  action_sigma(1/2) = {} against log(3/5) = {}: {}", fmt(as_), fmt(l35), meet(as_, l35));
    assert!(meet(as_, l35) && as_.width() < 1e-13);
    // ellipse: known exact square (copied test)
    let a2e = 2.0f64.atan();
    let pi = std::f64::consts::PI;
    let pb = Prob::Std(Curve::Ellipse, 1.0);
    let u = newton(pb, [a2e + 0.01, pi - a2e - 0.02, pi + a2e + 0.01, 2.0 * pi - a2e], 1.0).expect("ellipse newton");
    let (c, _) = certify(pb, u).expect("ellipse certification FAILED");
    let (sd, _) = sides(Curve::Ellipse, &c.k);
    let s2 = sd[0] * sd[0];
    println!("  ellipse (2 cos t, sin t): Krawczyk certifies; side^2 in {} contains 16/5: {}", fmt(s2), s2.contains(3.2));
    assert!(s2.contains(3.2));
    // ellipse: shape sigma must be 0 (the square is centred) : enclosure contains 0
    let sg = shape(Curve::Ellipse, &c.k);
    println!("  ellipse square: shape sigma in {} + i {} contains 0: {}", fmt(sg.0), fmt(sg.1), sg.0.contains(0.0) && sg.1.contains(0.0));
    assert!(sg.0.contains(0.0) && sg.1.contains(0.0));
    // spiral: C1; three expressions of the action must meet; negative cases
    let sp = Prob::Std(Curve::Power, 1.0);
    let g = newton(sp, [125.754062, 139.954384, 122.725133, 111.667782], 0.1).expect("spiral newton");
    let (c1, _) = certify(sp, g).expect("C1 certification FAILED");
    let (u1, u2, u3) = (action(Curve::Power, &c1.k), action_sum(&c1.k), action_sigma(shape(Curve::Power, &c1.k)));
    println!("  C1 (certified square on theta^(-1/2)): U by primitive {}", fmt(u1));
    println!("     U by the sum formula {} ; U by the shape formula {} ; all three meet: {}", fmt(u2), fmt(u3), meet(u1, u2) && meet(u1, u3) && meet(u2, u3));
    assert!(meet(u1, u2) && meet(u1, u3) && meet(u2, u3));
    let mut bad = g;
    bad[0] += 0.01;
    let xb: [I; 4] = std::array::from_fn(|i| I::new(bad[i] - 5e-9, bad[i] + 5e-9));
    let kb = krawczyk(sp, bad, [5e-9; 4]);
    let (b1, b2) = (action(Curve::Power, &xb), action_sum(&xb));
    println!(
        "  NEGATIVE case: t0 moved by 0.01 (not a square): Krawczyk {}; primitive {} and sum formula {} are disjoint: {}",
        if kb.is_some() { "CERTIFIED (WRONG)" } else { "rejects (correct)" }, fmt(b1), fmt(b2), !meet(b1, b2)
    );
    assert!(kb.is_none() && !meet(b1, b2));
    let kb3 = krawczyk(Prob::Std(Curve::Power, -1.0), g, [5e-9; 4]);
    println!("  NEGATIVE case: opposite orientation: Krawczyk {}", if kb3.is_some() { "CERTIFIED (WRONG)" } else { "rejects (correct)" });
    assert!(kb3.is_none());
    println!("=== VALIDATION PASSED ===\n");
}

struct Sq {
    t: [I; 4],
    u: I,
    det: I,
}
// certify and enclose the action; for alpha = 1/2 also check the three expressions
fn cert_action(cv: Curve, u: [f64; 4]) -> Option<Sq> {
    let pb = Prob::Std(cv, 1.0);
    let (c, _) = certify(pb, u)?;
    if !(disjoint(&c.k) && c.k.iter().all(|x| x.lo > 0.0)) {
        return None;
    }
    let a = action(cv, &c.k);
    if let Curve::Power = cv {
        let (a2, a3) = (action_sum(&c.k), action_sigma(shape(cv, &c.k)));
        assert!(meet(a, a2) && meet(a, a3) && meet(a2, a3), "action expressions disagree on a certified square");
    }
    Some(Sq { t: c.k, u: a, det: c.det })
}

fn main() {
    validate2();
    let pi = std::f64::consts::PI;
    let args: Vec<String> = std::env::args().collect();
    let tmax: f64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(2000.0);

    // ---------------- A: the pattern-seeded squares of spiralcert, with actions ----------------
    println!("=== A. theta^(-1/2): the pattern-seeded search of spiralcert.rs repeated (max parameter <= {}), Krawczyk, action enclosures ===", tmax);
    println!("U = local action of the labelling P0 P1 P2 P3 (P0, P2 on the seed diagonal 'al', P1, P3 on 'be'); the other labelling has -U.");
    let mut found: Vec<([f64; 4], f64, (i32, i32, i32))> = vec![];
    let mut keys = std::collections::HashSet::new();
    for be in (3..200).step_by(2) {
        for al in (1..be).step_by(2) {
            for k in (1..60).step_by(2) {
                let k = -(k as i32);
                let th = pi * ((al * al - be * be) as f64) / (2.0 * k as f64);
                if th < 3.0 || th > tmax + 40.0 {
                    continue;
                }
                let (aa, bb) = (pi * al as f64, pi * be as f64);
                let (ma, mb) = (th + pi * k as f64 / 4.0, th - pi * k as f64 / 4.0);
                let t0 = [ma + aa / 2.0, mb + bb / 2.0, ma - aa / 2.0, mb - bb / 2.0];
                for &s in &[1.0, -1.0] {
                    for step in -20..=20 {
                        let sh = step as f64 * 0.1;
                        let tt = [t0[0] + sh, t0[1] + sh, t0[2] + sh, t0[3] + sh];
                        if let Some(u) = newton(Prob::Std(Curve::Power, s), tt, th.powf(-0.5)) {
                            let mut ts = u;
                            ts.sort_by(|x, y| x.partial_cmp(y).unwrap());
                            if ts[0] > 1.0 && ts[3] <= tmax && (ts[1] - ts[0]).min(ts[2] - ts[1]).min(ts[3] - ts[2]) > 1e-3 {
                                if keys.insert(key(&u)) {
                                    found.push((u, s, (al, be, k)));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    found.sort_by(|a, b| {
        let ma = a.0.iter().cloned().fold(0.0, f64::max);
        let mb = b.0.iter().cloned().fold(0.0, f64::max);
        ma.partial_cmp(&mb).unwrap()
    });
    println!("distinct float candidates {} (floating point, unconfirmed until certified below)", found.len());
    let (mut ncert, mut nfail) = (0usize, 0usize);
    let mut rows: Vec<((i32, i32, i32), [I; 4], I, f64, Cx)> = vec![];
    for (u, s, pat) in found.iter() {
        let pb = Prob::Std(Curve::Power, *s);
        match certify(pb, *u) {
            Some((c, _)) if disjoint(&c.k) && c.k.iter().all(|x| x.lo > 0.0) => {
                ncert += 1;
                let a = action(Curve::Power, &c.k);
                let (a2, a3) = (action_sum(&c.k), action_sigma(shape(Curve::Power, &c.k)));
                assert!(meet(a, a2) && meet(a, a3) && meet(a2, a3), "action expressions disagree on a certified square");
                let (sd, _) = sides(Curve::Power, &c.k);
                let tm = (c.k[0].mid() + c.k[1].mid() + c.k[2].mid() + c.k[3].mid()) / 4.0;
                rows.push((*pat, c.k, a, sd[0].mid() * tm.sqrt(), shape(Curve::Power, &c.k)));
            }
            _ => nfail += 1,
        }
    }
    println!("certified {} (three action expressions checked to meet on every one), not certified {}", ncert, nfail);
    let amax = rows.iter().map(|r| r.2.mag()).fold(0.0f64, f64::max);
    let nonzero = rows.iter().filter(|r| r.2.excludes0()).count();
    // upper bounds are printed rounded UP at 6 decimals (ceil, plus one unit in the last place)
    let up6 = |x: f64| ((x * 1e6).ceil() + 1.0) / 1e6;
    println!("DISPLAY: interval end points below are printed rounded to nearest at the decimals shown (last printed decimal not guaranteed); the bounds on |U| in this block are rounded up.");
    println!("CERTIFIED: every one of the {} certified squares has |U| <= {:.6}; {} of them have U != 0 proved (enclosure excludes 0)", ncert, up6(amax), nonzero);
    for &th in &[0.3, 0.2, 0.1, 0.05, 0.02, 0.01] {
        let n = rows.iter().filter(|r| r.2.mag() < th).count();
        println!("  certified |U| < {}: {} of {}", th, n, ncert);
    }
    let tmaxof = |t: &[I; 4]| t.iter().map(|x| x.hi).fold(0.0f64, f64::max);
    for &lim in &[100.0, 500.0, 1000.0] {
        let m = rows.iter().filter(|r| t_min(&r.1) >= lim).map(|r| r.2.mag()).fold(0.0f64, f64::max);
        let n = rows.iter().filter(|r| t_min(&r.1) >= lim).count();
        println!("  squares with all parameters >= {}: {} ; certified: |U| <= {:.6} for all of them", lim, n, up6(m));
    }
    let fam = |name: &str, f: &dyn Fn((i32, i32, i32)) -> bool, maxrows: usize| {
        println!("  family {}:", name);
        let mut n = 0;
        for r in rows.iter().filter(|r| f(r.0)) {
            n += 1;
            if n <= maxrows {
                println!(
                    "    seed {:?}  t = {:.4} {:.4} {:.4} {:.4}  U in [{:.9}, {:.9}]  sigma in [{:.6}, {:.6}] + i [{:.6}, {:.6}]  side*sqrt(tmean) {:.4} (float)",
                    r.0, r.1[0].mid(), r.1[1].mid(), r.1[2].mid(), r.1[3].mid(), r.2.lo, r.2.hi, r.4.0.lo, r.4.0.hi, r.4.1.lo, r.4.1.hi, r.3
                );
            }
        }
        println!("    ({} certified members in this seed family; first {} shown)", n, n.min(maxrows));
    };
    fam("(1, be, -1), be = 3, 5, ..., 17 (be = 4j + 1 is the pattern (j, -j) of Theorem A)", &|p| p.0 == 1 && p.2 == -1 && p.1 <= 17, 40);
    fam("(al, al + 2, -3) (cluster side*sqrt(tmean) near 0.80)", &|p| p.1 == p.0 + 2 && p.2 == -3, 60);
    fam("(al, al + 4, -5) (cluster near 1.04)", &|p| p.1 == p.0 + 4 && p.2 == -5, 60);
    fam("(al, al + 6, -7) (cluster near 1.55)", &|p| p.1 == p.0 + 6 && p.2 == -7, 60);
    println!("  the ten certified squares with the largest certified |U| lower bound:");
    let mut byu: Vec<usize> = (0..rows.len()).collect();
    let lowabs = |x: I| if x.lo > 0.0 { x.lo } else if x.hi < 0.0 { -x.hi } else { 0.0 };
    byu.sort_by(|&a, &b| lowabs(rows[b].2).partial_cmp(&lowabs(rows[a].2)).unwrap());
    for &i in byu.iter().take(10) {
        let r = &rows[i];
        println!("    seed {:?}  t = {:.4} {:.4} {:.4} {:.4}  U in [{:.9}, {:.9}]", r.0, r.1[0].mid(), r.1[1].mid(), r.1[2].mid(), r.1[3].mid(), r.2.lo, r.2.hi);
    }
    let _ = tmaxof;
    println!();

    // ---------------- B: Theorem A, pattern (j, -j) ----------------
    println!("=== B. theta^(-1/2), Theorem A squares, pattern (j, -j): certified U against the proved formula ===");
    println!("proved: U_j = (1/2) log(1 + (pi + tau)/(2m)), |tau| <= 0.0162, 6 pi j^2 <= m <= 12 pi j^2 (j >= 2); here m := (t0 + t2)/2");
    for j in 1..=14 {
        let jf = j as f64;
        let l = 2.0 * pi * jf + pi / 2.0;
        let m0 = (l * l + l * (l * l - pi * pi).sqrt()) / pi - pi / 2.0;
        let mut done = false;
        'scan: for step in -40..=40 {
            let m = m0 + 0.25 * step as f64;
            let eta = -((4.0 * pi * jf + pi) * m / (2.0 * (m + pi + 2.0 * pi * jf) * (m - 2.0 * pi * jf))).asin();
            let seed = [m + (pi + eta) / 2.0, m + pi + 2.0 * pi * jf, m - (pi + eta) / 2.0, m - 2.0 * pi * jf];
            let pb = Prob::Std(Curve::Power, 1.0);
            if let Some(u) = polish(pb, seed, m.powf(-0.5)) {
                let mm = 0.5 * (u[0] + u[2]);
                let (o1, o3) = (u[1] - mm - pi - 2.0 * pi * jf, mm - 2.0 * pi * jf - u[3]);
                if !(o1.abs() < 0.05 && o3.abs() < 0.05 && (u[0] - u[2] - pi).abs() < 0.8 / jf + 1e-9) {
                    continue;
                }
                match cert_action(Curve::Power, u) {
                    Some(sq) => {
                        let mi = (sq.t[0] + sq.t[2]) * I::p(0.5);
                        let lo = I::p(0.5) * i_log(I::p(1.0) + (PI_I - I::p(0.0162)) / (I::p(2.0) * mi));
                        let hi = I::p(0.5) * i_log(I::p(1.0) + (PI_I + I::p(0.0162)) / (I::p(2.0) * mi));
                        let inq = mi.lo >= 6.0 * PI_I.hi * jf * jf && mi.hi <= 12.0 * PI_I.lo * jf * jf;
                        let inside = sq.u.lo >= lo.lo && sq.u.hi <= hi.hi;
                        println!(
                            "  j = {:2}: CERTIFIED t = {} {} {} {}",
                            j, fmt(sq.t[0]), fmt(sq.t[1]), fmt(sq.t[2]), fmt(sq.t[3])
                        );
                        println!(
                            "          U in [{:.12}, {:.12}]; proved bracket [{:.12}, {:.12}] contains it: {}; m in [6 pi j^2, 12 pi j^2] proved: {}; U*m in [{:.6}, {:.6}] (pi/4 = 0.785398)",
                            sq.u.lo, sq.u.hi, lo.lo, hi.hi, inside, inq, (sq.u * mi).lo, (sq.u * mi).hi
                        );
                        assert!(inside);
                    }
                    None => println!("  j = {:2}: float candidate {:?} NOT certified (undecided)", j, u),
                }
                done = true;
                break 'scan;
            }
        }
        if !done {
            println!("  j = {:2}: no float candidate found by this seed (undecided; says nothing about existence)", j);
        }
    }
    println!();

    // ---------------- C: generic shapes ----------------
    let shapes: [(f64, f64); 8] = [(0.5, 0.2), (0.2, 0.6), (0.85, 0.05), (0.05, 0.81), (1.6, 0.3), (0.3, 1.7), (0.1, 0.35), (2.5, 1.0)];
    let run_shapes = |cv: Curve, beta: f64, name: &str, r0s: &[f64]| {
        println!("=== {} ===", name);
        for &sg in shapes.iter() {
            let ulim = u_of_sigma_f(sg.0, sg.1);
            match cv {
                Curve::Power => println!("  target shape sigma_0 = {} + {} i ; proved limit of U: u(sigma_0) = log|sigma_0^2 - 1|/|sigma_0^2 + 1| = {:.9} (f64 evaluation of the exact expression)", sg.0, sg.1, ulim),
                _ => println!("  target shape sigma_0 = {} + {} i", sg.0, sg.1),
            }
            for &r0 in r0s {
                // the seed iteration is tried from R_0 (1 + 0.003 i), i = 0..39, until it converges (floats propose)
                let pb = Prob::Std(cv, 1.0);
                let mut cand = None;
                for i in 0..40 {
                    if let Some(seed) = shape_seed(beta, sg, r0 * (1.0 + 0.003 * i as f64)) {
                        if (seed.1.0 - sg.0).abs() + (seed.1.1 - sg.1).abs() > 0.25 {
                            continue;
                        }
                        if let Some(u) = polish(pb, seed.0, seed.2.powf(-0.5)) {
                            cand = Some(u);
                            break;
                        }
                    }
                }
                let u = match cand {
                    Some(u) => u,
                    None => {
                        println!("    R_0 = {:e}: no float candidate from this seed (undecided)", r0);
                        continue;
                    }
                };
                match cert_action(cv, u) {
                    Some(sq) => {
                        let s = shape(cv, &sq.t);
                        let tmin = t_min(&sq.t);
                        let extra = match cv {
                            Curve::Power => format!("U - u(sigma_0) = {:+.3e} (float difference)", sq.u.mid() - ulim),
                            Curve::PowOne => format!("proved bound |U| <= 1/t_min = {:.6e}: holds: {}", 1.0 / tmin, sq.u.mag() <= 1.0 / tmin),
                            _ => format!("U / sqrt(t_max) = {:.6} (float)", sq.u.mid() / sq.t.iter().map(|x| x.hi).fold(0.0f64, f64::max).sqrt()),
                        };
                        println!(
                            "    R_0 = {:e}: CERTIFIED t = {:.6} {:.6} {:.6} {:.6} (box widths <= {:.1e}), det J in [{:.3e}, {:.3e}]",
                            r0, sq.t[0].mid(), sq.t[1].mid(), sq.t[2].mid(), sq.t[3].mid(),
                            sq.t.iter().map(|x| x.width()).fold(0.0f64, f64::max), sq.det.lo, sq.det.hi
                        );
                        println!(
                            "        sigma in [{:.9}, {:.9}] + i [{:.9}, {:.9}];  U in [{:.12}, {:.12}];  {}",
                            s.0.lo, s.0.hi, s.1.lo, s.1.hi, sq.u.lo, sq.u.hi, extra
                        );
                    }
                    None => println!("    R_0 = {:e}: float candidate {:?} NOT certified (undecided)", r0, u),
                }
            }
        }
        println!();
    };
    run_shapes(Curve::Power, 1.0, "C. theta^(-1/2) (NOT Liouville regular): squares of prescribed shape sigma_0, scale R_0 -> infinity; U must tend to u(sigma_0)", &[30.0, 300.0, 3e3, 3e4, 3e5, 3e6]);
    run_shapes(Curve::PowOne, 0.5, "D. theta^(-1) (Liouville regular): squares of prescribed shape; U must tend to 0, |U| <= 1/t_min", &[1e2, 1e4, 1e6, 1e8, 1e10]);
    run_shapes(Curve::PowQuarter, 2.0, "E. theta^(-1/4) (NOT Liouville regular): squares of prescribed shape; U = R (a1 - a0 + a3 - a2) grows without bound", &[10.0, 30.0, 100.0, 300.0, 1000.0]);
}
fn t_min(t: &[I; 4]) -> f64 {
    t.iter().map(|x| x.lo).fold(f64::INFINITY, f64::min)
}
