// spiralcert: certified inscribed squares on spirals (Krawczyk test, interval arithmetic).
//
// Interval arithmetic is implemented here: every elementary operation (+, -, *, /, sqrt) is
// performed in round-to-nearest f64 and the result is widened by next_down / next_up, which
// encloses the exact result (IEEE 754: error <= 1/2 ulp). sin, cos are enclosed by Taylor series
// with Lagrange remainder after range reduction x - 2 pi k with an interval enclosure of pi
// ([PI, next_up(PI)], PI = f64 nearest, which is below pi). exp by halving, Taylor with
// remainder, and repeated squaring. Interval arguments of sin/cos are handled by the mean value
// theorem (|sin'| <= 1) around an f64 centre.
//
// The system: corners P0, P1, P2, P3 in cyclic order around the square (diagonals P0P2, P1P3):
//   F0 = x0 - x1 + x2 - x3, F1 = y0 - y1 + y2 - y3              (parallelogram)
//   F2 = -s (y2 - y0) - (x3 - x1), F3 = s (x2 - x0) - (y3 - y1)  (P3 - P1 = s * i * (P2 - P0))
// with s = +1 or -1 (orientation). Krawczyk: K(X) = m - Y F(m) + (I - Y J(X)) (X - m) with Y an
// f64 approximate inverse of J(m); K(X) in the interior of X proves that F has exactly one zero
// in X and that every matrix in J(X) is non-singular (Krawczyk 1969, Moore 1977, Rump).
//
// Floats propose (f64 Newton search); only Krawczyk-certified boxes are reported as certified.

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

fn report_std(cv: Curve, pb: Prob, c: &Cert, r: f64, out: &mut String) {
    let t = c.k;
    let (sd, dg) = sides(cv, &t);
    let mut ord: Vec<usize> = (0..4).collect();
    ord.sort_by(|&a, &b| t[a].lo.partial_cmp(&t[b].lo).unwrap());
    out.push_str(&format!("  orientation s = {}, box radius {:e}; corners P0..P3 in cyclic order around the square\n", sgn(pb), r));
    for j in 0..4 {
        out.push_str(&format!(
            "  t{} in {}  (turn floor(t/2pi) = {})\n",
            j,
            fmt(t[j]),
            (t[j].mid() / (2.0 * std::f64::consts::PI)).floor()
        ));
    }
    out.push_str(&format!("  order along the curve (increasing parameter): P{} P{} P{} P{}\n", ord[0], ord[1], ord[2], ord[3]));
    out.push_str(&format!("  side |P1-P0| in {}\n", fmt(sd[0])));
    out.push_str(&format!(
        "  other sides {} {} {}; diagonals {} {}\n",
        fmt(sd[1]), fmt(sd[2]), fmt(sd[3]), fmt(dg[0]), fmt(dg[1])
    ));
    out.push_str(&format!("  det J over the box in {}\n", fmt(c.det)));
}

fn validate() {
    println!("=== VALIDATION (aborts on failure) ===");
    assert!(PI_I.hi == std::f64::consts::PI.next_up() && (PI_I.lo as f64) < 3.14159265358979323847 + 1.0);
    let known = |name: &str, x: I, lit: f64| {
        let ok = x.lo <= lit.next_up() && x.hi >= lit.next_down() && x.width() < 1e-13;
        println!("  {} enclosure {} known {} : {}", name, fmt(x), lit, if ok { "ok" } else { "FAIL" });
        assert!(ok);
    };
    known("sin(1)", pt_sin_cos(1.0).0, 0.84147098480789650665);
    known("cos(1)", pt_sin_cos(1.0).1, 0.54030230586813971740);
    known("sin(100)", pt_sin_cos(100.0).0, -0.50636564110975879366);
    known("exp(1)", pt_exp(1.0), 2.7182818284590452354);
    known("exp(-10)", pt_exp(-10.0), 4.5399929762484851536e-5);
    let (s, _) = i_sin_cos(PI_I);
    println!("  sin([pi]) = {} contains 0: {}", fmt(s), s.contains(0.0));
    assert!(s.contains(0.0) && s.width() < 1e-12);
    for &x in &[2000.0, 1234.5678, -77.7] {
        let (s, c) = pt_sin_cos(x);
        let q = s * s + c * c;
        println!("  sin^2+cos^2 at {} = {} contains 1: {}", x, fmt(q), q.contains(1.0));
        assert!(q.contains(1.0));
    }
    // Ellipse x = 2 cos t, y = sin t: unique inscribed square, corners (+-2/sqrt5, +-2/sqrt5),
    // t = atan 2, pi - atan 2, pi + atan 2, 2 pi - atan 2; side 4/sqrt5, side^2 = 16/5.
    let a2 = 2.0f64.atan();
    let pi = std::f64::consts::PI;
    let pb = Prob::Std(Curve::Ellipse, 1.0);
    let u = newton(pb, [a2 + 0.01, pi - a2 - 0.02, pi + a2 + 0.01, 2.0 * pi - a2], 1.0).expect("ellipse newton");
    let (c, r) = certify(pb, u).expect("ellipse certification FAILED");
    let mut o = String::new();
    report_std(Curve::Ellipse, pb, &c, r, &mut o);
    print!("  ellipse (2 cos t, sin t), certified:\n{}", o);
    let (sd, _) = sides(Curve::Ellipse, &c.k);
    let s2 = sd[0] * sd[0];
    let five_c2 = {
        let (_, cc) = i_sin_cos(c.k[0]);
        I::p(5.0) * cc * cc
    };
    let ok = s2.contains(3.2) && five_c2.contains(1.0) && i_sin_cos(c.k[0]).0.lo > 0.0 && i_sin_cos(c.k[0]).1.lo > 0.0;
    println!(
        "  exact check: side^2 in {} contains 16/5: {}; 5 cos^2 t0 in {} contains 1: {}; t0 in first quadrant: {}",
        fmt(s2), s2.contains(3.2), fmt(five_c2), five_c2.contains(1.0), ok
    );
    assert!(ok);
    // uniqueness on the ellipse: also the other orientation gives the same square relabelled; not needed.
    // Negative cases on the spiral
    let sp = Prob::Std(Curve::Power, 1.0);
    let good = [125.754062, 139.954384, 122.725133, 111.667782];
    let g = newton(sp, good, 0.1).expect("spiral newton");
    let mut bad = g;
    bad[0] += 0.01;
    let kb = krawczyk(sp, bad, [5e-9; 4]);
    let xb: [I; 4] = std::array::from_fn(|i| I::new(bad[i] - 5e-9, bad[i] + 5e-9));
    let fb = fval(sp, &xb);
    let excl = fb.iter().any(|f| f.excludes0());
    println!(
        "  NEGATIVE case 1: box of radius 5e-9 around the spiral solution with t0 moved by 0.01: Krawczyk {}; F over the box {} excludes 0 (proves no zero): {}",
        if kb.is_some() { "CERTIFIED (WRONG)" } else { "rejects (correct)" },
        fb.iter().map(|f| fmt(*f)).collect::<Vec<_>>().join(" "),
        excl
    );
    assert!(kb.is_none() && excl);
    let start = [125.754062, 139.954384, 122.725133, 111.667782];
    let kb2 = krawczyk(sp, start, [5e-9; 4]);
    println!(
        "  NEGATIVE case 2: unpolished 6-decimal start (not a zero to 5e-9): Krawczyk {}",
        if kb2.is_some() { "CERTIFIED (WRONG)" } else { "rejects (correct)" }
    );
    assert!(kb2.is_none());
    let kb3 = krawczyk(Prob::Std(Curve::Power, -1.0), g, [5e-9; 4]);
    println!(
        "  NEGATIVE case 3: same parameters, opposite orientation s = -1 (not a zero): Krawczyk {}",
        if kb3.is_some() { "CERTIFIED (WRONG)" } else { "rejects (correct)" }
    );
    assert!(kb3.is_none());
    println!("=== VALIDATION PASSED ===\n");
}

fn key(u: &[f64; 4]) -> Vec<i64> {
    let mut s: Vec<i64> = u.iter().map(|x| (x * 1e5).round() as i64).collect();
    s.sort();
    s
}

fn main() {
    validate();
    let pi = std::f64::consts::PI;
    let args: Vec<String> = std::env::args().collect();
    let tmax: f64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(2000.0);

    // ---------------- C1: the square of the note ----------------
    {
        println!("=== C1: the square of synthesis-barriers 5.4 on r = theta^(-1/2), pattern (1, 9, -1) ===");
        let pb = Prob::Std(Curve::Power, 1.0);
        let u = newton(pb, [125.754062, 139.954384, 122.725133, 111.667782], 0.1).expect("C1 newton");
        let (c, r) = certify(pb, u).expect("C1 certification failed");
        assert!(disjoint(&c.k) && c.k.iter().all(|x| x.lo > 0.0));
        let mut o = String::new();
        report_std(Curve::Power, pb, &c, r, &mut o);
        println!("CERTIFIED (Krawczyk, proved enclosure):\n{}", o);
    }
    // ---------------- C1 + task 2: spiral r = t^(-1/2) ----------------
    println!("=== SPIRAL r = theta^(-1/2): float search (proposes), Krawczyk (certifies), max parameter <= {} ===", tmax);
    let mut found: Vec<([f64; 4], f64, (i32, i32, i32))> = vec![];
    let mut keys = std::collections::HashSet::new();
    let mut patterns = 0;
    for be in (3..200).step_by(2) {
        for al in (1..be).step_by(2) {
            for k in (1..60).step_by(2) {
                let k = -(k as i32);
                let th = pi * ((al * al - be * be) as f64) / (2.0 * k as f64);
                if th < 3.0 || th > tmax + 40.0 {
                    continue;
                }
                patterns += 1;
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
    println!("patterns tried {}, distinct float candidates {} (floating point, unconfirmed until certified below)", patterns, found.len());
    let mut ncert = 0;
    let mut nfail = 0;
    let mut table = String::new();
    for (idx, (u, s, pat)) in found.iter().enumerate() {
        let pb = Prob::Std(Curve::Power, *s);
        match certify(pb, *u) {
            Some((c, r)) => {
                ncert += 1;
                let (sd, _) = sides(Curve::Power, &c.k);
                let mut ts: Vec<f64> = c.k.iter().map(|x| x.mid()).collect();
                ts.sort_by(|a, b| a.partial_cmp(b).unwrap());
                let turns: Vec<i64> = ts.iter().map(|x| (x / (2.0 * pi)).floor() as i64).collect();
                table.push_str(&format!(
                    "{:4} seed pattern {:?}  t sorted {:.6} {:.6} {:.6} {:.6}  turns {:?}  side {:.9}  side*sqrt(tmax) {:.5}  side*sqrt(tmean) {:.5}\n",
                    ncert, pat, ts[0], ts[1], ts[2], ts[3], turns, sd[0].mid(), sd[0].mid() * ts[3].sqrt(),
                    sd[0].mid() * ((ts[0] + ts[1] + ts[2] + ts[3]) / 4.0).sqrt()
                ));
                if ncert <= 10 {
                    let mut o = String::new();
                    report_std(Curve::Power, pb, &c, r, &mut o);
                    println!("CERTIFIED square #{} (seed pattern {:?}):\n{}", ncert, pat, o);
                    assert!(disjoint(&c.k) && c.k.iter().all(|x| x.lo > 0.0));
                }
            }
            None => {
                nfail += 1;
                println!("candidate {} (float) NOT certified: {:?}", idx, u);
            }
        }
    }
    println!("all certified squares, by largest parameter (mid-points of the certified enclosures, rounded for display):\n{}", table);
    println!("spiral: {} certified, {} float candidates failed certification\n", ncert, nfail);

    // ---------------- task 3: Archimedean coil ----------------
    let nn = 20.0;
    let cv = Curve::Coil(nn);
    println!("=== COIL r = 1/2 - theta/(8 pi N), N = 20, 0 <= theta <= 40 pi (definition as stated in the note) ===");
    let tdom = 40.0 * pi;
    let mut cf: Vec<([f64; 4], f64)> = vec![];
    let mut ck = std::collections::HashSet::new();
    for be in (1..60).step_by(2) {
        for al in (1..60).step_by(2) {
            if al == be { continue; }
            for k in (-9..=9).step_by(2) {
                let ar = ((al * al - be * be) as f64) / (32.0 * nn * k as f64);
                if !(ar > 0.25 && ar < 0.5) { continue; }
                let th = (0.5 - ar) * 8.0 * pi * nn;
                let (aa, bb) = (pi * al as f64, pi * be as f64);
                let (ma, mb) = (th + pi * k as f64 / 4.0, th - pi * k as f64 / 4.0);
                let t0 = [ma + aa / 2.0, mb + bb / 2.0, ma - aa / 2.0, mb - bb / 2.0];
                for &s in &[1.0, -1.0] {
                    for step in -15..=15 {
                        let sh = step as f64 * 0.1;
                        let tt = [t0[0] + sh, t0[1] + sh, t0[2] + sh, t0[3] + sh];
                        if let Some(u) = newton(Prob::Std(cv, s), tt, 0.3) {
                            let mut ts = u;
                            ts.sort_by(|x, y| x.partial_cmp(y).unwrap());
                            if ts[0] > 1e-6 && ts[3] < tdom - 1e-6 && (ts[1] - ts[0]).min(ts[2] - ts[1]).min(ts[3] - ts[2]) > 1e-3 {
                                if ck.insert(key(&u)) {
                                    cf.push((u, s));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("distinct float candidates on the coil: {}", cf.len());
    let (mut cc, mut cfl) = (0, 0);
    for (u, s) in &cf {
        let pb = Prob::Std(cv, *s);
        match certify(pb, *u) {
            Some((c, r)) => {
                let inside = c.k.iter().all(|x| x.lo > 0.0 && x.hi < 40.0 * PI_I.lo) && disjoint(&c.k);
                if !inside { println!("certified zero but domain/distinctness not proved: {:?}", u); cfl += 1; continue; }
                cc += 1;
                if cc <= 5 {
                    let mut o = String::new();
                    report_std(cv, pb, &c, r, &mut o);
                    println!("CERTIFIED coil square #{}:\n{}", cc, o);
                }
            }
            None => { cfl += 1; println!("coil candidate (float) NOT certified: {:?}", u); }
        }
    }
    println!("coil: {} certified, {} float candidates failed certification\n", cc, cfl);

    // ---------------- task 4: logarithmic spirals ----------------
    println!("=== LOGARITHMIC SPIRALS r = e^(-a theta) ===");
    println!("Note: theta -> theta + c maps the spiral to itself by a spiral similarity, so squares, if any,");
    println!("come in continuous one-parameter families and the system with a fixed a is not isolated.");
    println!("We fix t0 = 0 and solve for (t1, t2, t3, a): isolated resonant values a* carry a family each.");
    let mut lf: Vec<([f64; 4], f64)> = vec![];
    let mut lk = std::collections::HashSet::new();
    for be in (1..40).step_by(2) {
        for al in (1..40).step_by(2) {
            if al == be { continue; }
            for k in (-15..=15).step_by(2) {
                let d = (be * be - al * al) as f64;
                let a0 = 2.0 * (-(k as f64)) / (pi * d);
                if !(a0 > 0.02 && a0 < 0.4) { continue; }
                let (aa, bb) = (pi * al as f64, pi * be as f64);
                let (ma, mb) = (pi * k as f64 / 4.0, -pi * k as f64 / 4.0);
                let t = [ma + aa / 2.0, mb + bb / 2.0, ma - aa / 2.0, mb - bb / 2.0];
                let sh = t[0];
                for &s in &[1.0, -1.0] {
                    for da in [-0.2, 0.0, 0.2] {
                        let st = [t[1] - sh, t[2] - sh, t[3] - sh, a0 * (1.0 + da)];
                        if let Some(u) = newton(Prob::LogA(s), st, 1e-3) {
                            if u[3] > 0.0 && u[3] < 1.0 {
                                let kk: Vec<i64> = u.iter().map(|x| (x * 1e6).round() as i64).collect();
                                if lk.insert(kk) { lf.push((u, s)); }
                            }
                        }
                    }
                }
            }
        }
    }
    let mut avals: Vec<(I, [I; 4], f64)> = vec![];
    let mut lfail = 0;
    for (u, s) in &lf {
        let pb = Prob::LogA(*s);
        let mut ok = None;
        for &r in &[1e-9, 1e-8, 1e-7] {
            if let Some(c) = krawczyk(pb, *u, [r; 4]) { if c.det.excludes0() { ok = Some(c); break; } }
        }
        match ok {
            Some(c) => {
                let t = [I::p(0.0), c.k[0], c.k[1], c.k[2]];
                if disjoint(&t) && c.k[3].lo > 0.0 { avals.push((c.k[3], c.k, *s)); } else { lfail += 1; }
            }
            None => { lfail += 1; }
        }
    }
    avals.sort_by(|a, b| a.0.lo.partial_cmp(&b.0.lo).unwrap());
    let mut distinct_a: Vec<I> = vec![];
    for (a, k, s) in &avals {
        if distinct_a.iter().any(|b| !(b.hi < a.lo || a.hi < b.lo)) { continue; }
        distinct_a.push(*a);
        let cvv = Curve::Log(a.lo, a.hi);
        let t4 = [I::p(0.0), k[0], k[1], k[2]];
        // side at a = the certified box is evaluated with a as an interval: an enclosure valid for the true a*
        let (sd, _) = sides(cvv, &t4);
        println!(
            "  certified resonant a* in {}  (s = {}), t1..t3 in {} {} {}, side (t0 = 0) in {}",
            fmt(*a), s, fmt(k[0]), fmt(k[1]), fmt(k[2]), fmt(sd[0])
        );
    }
    println!("log spirals: {} float candidates, {} certified ({} distinct a*), {} failed certification", lf.len(), avals.len(), distinct_a.len(), lfail);
    for &a in &[0.05, 0.1, 0.2] {
        let hit = distinct_a.iter().any(|b| b.contains(a));
        println!("  a = {}: contained in a certified resonant box: {}", a, hit);
    }
}
