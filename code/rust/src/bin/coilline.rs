// coilline: certified computations for drafts/beads-dividing-line-and-rectangles.md (the author's working notes, not part of this repository).
// The same file is the library of beadrect.rs (included there with #[path]).
//
// Build:  cargo build --release --bin coilline --bin beadrect     (from code/rust)
// Run:    coilline validate | thin | kfam K [excl]
//
// OBJECT. Limit-circle coils: arm A = { r(p) e^{ip} }, r(p)^2 = 1 + x(p), x(p) = exp(-L(p)), L increasing;
// optionally the second arm B = -A ("double"). "x of a point z" means |z|^2 - 1. Laws:
//   Sinh{c,k}: L = 2k sinh(cp)     Geo{a}: L = a p     Pow{s}: L = p^s (p > 0)     DExp{c}: L = exp(cp).
// Shapes: rectangles with angle phi between the diagonals (phi = pi/2: squares).
//
// WHAT IS CERTIFIED (interval arithmetic, outward rounding; every statement is printed with its hypotheses):
//  (K) existence of a rectangle with four corners on the arms: Krawczyk on the 4x4 system
//      Q1(a,b) = corner 3, Q2(a,b) = corner 4 in the four arm parameters (unique zero in a box);
//  (X) exclusion: branch and bound on (pa, pb), a = A(pa) the outermost corner with x(a) >= XD,
//      b = A(pb) or B(pb), pa <= pb <= PE, (a,b) a side (ratio tau or 1/tau, either orientation) or a
//      diagonal (either orientation); a box is discarded only if
//        (G) Q1 or Q2 is certainly not on the explicit arms [PFAR, PE], not in F = {0 <= x <= EPSF}, or
//            has x > x(a); or
//        (D) near pa = pb on arm A: every point within FAC*diam of the piece of A (FAC = 1/sin(phi_s/2),
//            the largest ratio diagonal/side) lies above F and off every other strand, and the tangent
//            directions of A over that neighbourhood lie in a cone of opening < pi/2 (three corners of a
//            rectangle contain two perpendicular chords);
//      boxes that reach the minimal width are reported UNDECIDED;
//  (T) the hypotheses (Q'), (S'), (L') of the thin-zone theorem of the note (point evaluations);
//  (E) the hypotheses (E-), (E+) of the existence theorem of the note (point evaluations).
// FLOAT (labelled, proposes only): grid + Newton search for rectangles; first-order predictions.
// The interval kernel (I, exp, sin, cos, atan, Krawczyk, tests G and D) is adapted from beads_cert.rs.

use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

#[derive(Clone, Copy, Debug)]
pub struct I {
    pub lo: f64,
    pub hi: f64,
}
fn chk(x: I) -> I {
    assert!(x.lo.is_finite() && x.hi.is_finite() && x.lo <= x.hi, "interval failure {:?}", x);
    x
}
impl I {
    pub fn p(x: f64) -> I {
        I { lo: x, hi: x }
    }
    pub fn new(lo: f64, hi: f64) -> I {
        chk(I { lo, hi })
    }
    pub fn mid(self) -> f64 {
        0.5 * self.lo + 0.5 * self.hi
    }
    pub fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    pub fn width(self) -> f64 {
        self.hi - self.lo
    }
    pub fn isqrt(self) -> I {
        assert!(self.lo >= 0.0);
        I::new(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }
    pub fn sqr(self) -> I {
        if self.lo >= 0.0 {
            I::new((self.lo * self.lo).next_down().max(0.0), (self.hi * self.hi).next_up())
        } else if self.hi <= 0.0 {
            I::new((self.hi * self.hi).next_down().max(0.0), (self.lo * self.lo).next_up())
        } else {
            let m = self.mag();
            I::new(0.0, (m * m).next_up())
        }
    }
    pub fn inside(self, o: I) -> bool {
        self.lo > o.lo && self.hi < o.hi
    }
    pub fn disjoint(self, o: I) -> bool {
        self.hi < o.lo || o.hi < self.lo
    }
    pub fn hull(self, o: I) -> I {
        I::new(self.lo.min(o.lo), self.hi.max(o.hi))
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
        assert!(o.lo > 0.0 || o.hi < 0.0, "division by interval containing 0");
        let r = I { lo: (1.0 / o.hi).next_down(), hi: (1.0 / o.lo).next_up() };
        self * chk(r)
    }
}
pub const PI_I: I = I { lo: std::f64::consts::PI, hi: 3.1415926535897936 }; // next_up(PI); pi lies between
pub const LN2_I: I = I { lo: 0.693147180559, hi: 0.693147180560 }; // validated in validate_elem
pub const LN5_I: I = I { lo: 1.609437912434, hi: 1.609437912435 }; // validated in validate_elem

pub fn pt_sin_cos(x: f64) -> (I, I) {
    let k = (x / (2.0 * std::f64::consts::PI)).round();
    let y = I::p(x) - I::p(k) * (I::p(2.0) * PI_I);
    assert!(y.mag() < 3.3);
    let y2 = y * y;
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
// sin and cos are 1-Lipschitz: enclosure at the midpoint widened by the radius
pub fn i_sin_cos(x: I) -> (I, I) {
    let m = x.mid();
    let r = (m - x.lo).next_up().max((x.hi - m).next_up());
    let (s, c) = pt_sin_cos(m);
    let w = I::new(-r, r);
    (clamp1(s + w), clamp1(c + w))
}
pub fn pt_exp(x: f64) -> I {
    if x < -745.0 {
        return I::new(0.0, 5e-324_f64.max(1e-320));
    }
    let mut s = x;
    let mut m = 0;
    while s.abs() > 0.5 {
        s *= 0.5;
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
    let rem = (I::p(2.0) * term * si / I::p((n + 1) as f64)).mag().next_up();
    let mut e = sum + I::new(-rem, rem);
    for _ in 0..m {
        e = e * e;
    }
    I::new(e.lo.max(0.0), e.hi)
}
pub fn i_exp(x: I) -> I {
    I::new(pt_exp(x.lo).lo, pt_exp(x.hi).hi)
}
pub fn pt_sinh(x: I) -> I {
    (i_exp(x) - i_exp(-x)) * I::p(0.5)
}
pub fn i_cosh(x: I) -> I {
    let f = |t: f64| (pt_exp(t) + pt_exp(-t)) * I::p(0.5);
    let (a, b) = (f(x.lo), f(x.hi));
    let hi = a.hi.max(b.hi);
    let lo = if x.lo <= 0.0 && x.hi >= 0.0 { 1.0 } else { a.lo.min(b.lo).max(1.0) };
    I::new(lo, hi)
}
// ln of a positive number: the float value widened, then verified with the certified exp
pub fn ln_thin(y: f64) -> I {
    assert!(y > 0.0 && y.is_finite());
    let g = y.ln();
    let e = 1e-13 * (1.0 + g.abs());
    let (lo, hi) = (g - e, g + e);
    assert!(pt_exp(lo).hi < y && y < pt_exp(hi).lo, "ln enclosure failed for {}", y);
    I::new(lo, hi)
}
pub fn atan_thin(t: I) -> I {
    if t.lo > 1.0 {
        return PI_I * I::p(0.5) - atan_thin(I::p(1.0) / t);
    }
    if t.hi < -1.0 {
        return -(PI_I * I::p(0.5)) - atan_thin(I::p(1.0) / t);
    }
    let mut u = t;
    for _ in 0..3 {
        u = u / (I::p(1.0) + (I::p(1.0) + u.sqr()).isqrt());
    }
    assert!(u.mag() < 0.25);
    let u2 = u.sqr();
    let mut pw = u;
    let mut s = u;
    let n = 24;
    for j in 1..=n {
        pw = pw * u2;
        let term = pw / I::p((2 * j + 1) as f64);
        s = if j % 2 == 1 { s - term } else { s + term };
    }
    let rem = ((pw * u2).mag() / ((2 * n + 3) as f64)).next_up();
    (s + I::new(-rem, rem)) * I::p(8.0)
}
pub fn i_atan(t: I) -> I {
    I::new(atan_thin(I::p(t.lo)).lo, atan_thin(I::p(t.hi)).hi)
}

// ---------------------------------------------------------------- first-order automatic differentiation over intervals
#[derive(Clone, Copy)]
pub struct D {
    pub v: I,
    pub d: [I; 4],
}
impl D {
    pub fn cst(v: I) -> D {
        D { v, d: [I::p(0.0); 4] }
    }
    pub fn var(v: I, i: usize) -> D {
        let mut d = [I::p(0.0); 4];
        d[i] = I::p(1.0);
        D { v, d }
    }
    fn map(self, v: I, f: I) -> D {
        D { v, d: [self.d[0] * f, self.d[1] * f, self.d[2] * f, self.d[3] * f] }
    }
}
impl Add for D {
    type Output = D;
    fn add(self, o: D) -> D {
        D { v: self.v + o.v, d: [self.d[0] + o.d[0], self.d[1] + o.d[1], self.d[2] + o.d[2], self.d[3] + o.d[3]] }
    }
}
impl Sub for D {
    type Output = D;
    fn sub(self, o: D) -> D {
        D { v: self.v - o.v, d: [self.d[0] - o.d[0], self.d[1] - o.d[1], self.d[2] - o.d[2], self.d[3] - o.d[3]] }
    }
}
impl Neg for D {
    type Output = D;
    fn neg(self) -> D {
        D { v: -self.v, d: [-self.d[0], -self.d[1], -self.d[2], -self.d[3]] }
    }
}
impl Mul for D {
    type Output = D;
    fn mul(self, o: D) -> D {
        let mut d = [I::p(0.0); 4];
        for i in 0..4 {
            d[i] = self.d[i] * o.v + self.v * o.d[i];
        }
        D { v: self.v * o.v, d }
    }
}
pub trait Ar: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self> {
    fn k(c: I) -> Self;
}
impl Ar for I {
    fn k(c: I) -> I {
        c
    }
}
impl Ar for D {
    fn k(c: I) -> D {
        D::cst(c)
    }
}
impl Ar for f64 {
    fn k(c: I) -> f64 {
        c.mid()
    }
}

// ---------------------------------------------------------------- laws
#[derive(Clone, Copy, Debug)]
pub enum Law {
    Sinh { c: f64, k: f64 },
    Geo { a: I },
    Pow { s: f64 },
    DExp { c: f64 },
}
impl Law {
    pub fn name(&self) -> String {
        match *self {
            Law::Sinh { c, k } => format!("x = exp(-2k sinh(c p)), c = {}, k = {}", c, k),
            Law::Geo { a } => format!("x = exp(-a p), a in [{:.15}, {:.15}] (ratio per turn {:.6})", a.lo, a.hi, (-2.0 * std::f64::consts::PI * a.mid()).exp()),
            Law::Pow { s } => format!("x = exp(-p^s), s = {}", s),
            Law::DExp { c } => format!("x = exp(-exp(c p)), c = {}", c),
        }
    }
    // L at a point; L is increasing on the domain (Pow: p > 0)
    pub fn l_pt(&self, p: f64) -> I {
        match *self {
            Law::Sinh { c, k } => I::p(2.0 * k) * pt_sinh(I::p(c) * I::p(p)),
            Law::Geo { a } => a * I::p(p),
            Law::Pow { s } => {
                assert!(p > 0.0);
                i_exp(I::p(s) * ln_thin(p))
            }
            Law::DExp { c } => i_exp(I::p(c) * I::p(p)),
        }
    }
    pub fn l_rng(&self, p: I) -> I {
        I::new(self.l_pt(p.lo).lo, self.l_pt(p.hi).hi)
    }
    // Lambda = L' = -x'/x over an interval
    pub fn lam_rng(&self, p: I) -> I {
        match *self {
            Law::Sinh { c, k } => I::p(2.0 * k * c) * i_cosh(I::p(c) * p),
            Law::Geo { a } => a,
            Law::Pow { s } => {
                assert!(p.lo > 0.0 && s >= 1.0);
                let f = |t: f64| I::p(s) * i_exp(I::p(s - 1.0) * ln_thin(t));
                I::new(f(p.lo).lo, f(p.hi).hi)
            }
            Law::DExp { c } => I::p(c) * i_exp(I::p(c) * p),
        }
    }
    pub fn x_pt(&self, p: f64) -> I {
        i_exp(-self.l_pt(p))
    }
    pub fn x_rng(&self, p: I) -> I {
        I::new(self.x_pt(p.hi).lo, self.x_pt(p.lo).hi)
    }
    // floating point versions (FLOAT)
    pub fn lf(&self, p: f64) -> f64 {
        match *self {
            Law::Sinh { c, k } => 2.0 * k * (c * p).sinh(),
            Law::Geo { a } => a.mid() * p,
            Law::Pow { s } => p.powf(s),
            Law::DExp { c } => (c * p).exp(),
        }
    }
    pub fn lamf(&self, p: f64) -> f64 {
        match *self {
            Law::Sinh { c, k } => 2.0 * k * c * (c * p).cosh(),
            Law::Geo { a } => a.mid(),
            Law::Pow { s } => s * p.powf(s - 1.0),
            Law::DExp { c } => c * (c * p).exp(),
        }
    }
    pub fn xf(&self, p: f64) -> f64 {
        (-self.lf(p)).exp()
    }
    // float: p with L(p) = l (bisection on [lo, hi])
    pub fn p_of_l(&self, l: f64, mut lo: f64, mut hi: f64) -> f64 {
        for _ in 0..200 {
            let m = 0.5 * (lo + hi);
            if self.lf(m) < l {
                lo = m;
            } else {
                hi = m;
            }
        }
        0.5 * (lo + hi)
    }
}

#[derive(Clone, Copy)]
pub struct Model {
    pub law: Law,
    pub double: bool,
    pub pfar: f64, // explicit arms: pfar <= p <= pe
    pub pe: f64,
    pub plaw: f64, // the law is valid for p >= plaw
    pub epsf: f64, // upper bound of x(pe): F = { 0 <= x <= epsf }
}
impl Model {
    pub fn new(law: Law, double: bool, pfar: f64, pe: f64, plaw: f64) -> Model {
        let mut m = Model { law, double, pfar, pe, plaw, epsf: 0.0 };
        m.epsf = law.x_pt(pe).hi;
        m
    }
    pub fn pt(&self, sgn: f64, p: I) -> (I, I) {
        let r = (I::p(1.0) + self.law.x_rng(p)).isqrt();
        let (s, c) = i_sin_cos(p);
        (I::p(sgn) * r * c, I::p(sgn) * r * s)
    }
    pub fn ptf(&self, sgn: f64, p: f64) -> (f64, f64) {
        let r = (1.0 + self.law.xf(p)).sqrt();
        (sgn * r * p.cos(), sgn * r * p.sin())
    }
    // AD point: variable index i
    pub fn ptd(&self, sgn: f64, p: I, i: usize) -> (D, D) {
        let x = self.law.x_rng(p);
        let xp = -(self.law.lam_rng(p) * x);
        let r = (I::p(1.0) + x).isqrt();
        let rp = xp / (I::p(2.0) * r);
        let (s, c) = i_sin_cos(p);
        let g = I::p(sgn);
        let pv = D::var(p, i);
        (pv.map(g * r * c, g * (rp * c - r * s)), pv.map(g * r * s, g * (rp * s + r * c)))
    }
    pub fn slope(&self, p: I) -> I {
        let lam = self.law.lam_rng(p);
        let x = self.law.x_rng(p);
        let f = |t: f64| I::p(t) / (I::p(1.0) + I::p(t));
        lam * I::new(f(x.lo).lo, f(x.hi).hi) * I::p(0.5)
    }
}

// ---------------------------------------------------------------- shapes and patterns
#[derive(Clone, Copy, Debug)]
pub enum Pat {
    Side { tau: I, left: bool },
    Diag { cs: I, sn: I },
}
impl Pat {
    pub fn name(&self) -> String {
        match *self {
            Pat::Side { tau, left } => format!("side, other side = {:.6} x |ab|, Q {} of a->b", tau.mid(), if left { "left" } else { "right" }),
            Pat::Diag { cs, sn } => format!("diagonal, Q1 = centre + rotation by {:.6} of (a - centre)", sn.mid().atan2(cs.mid())),
        }
    }
}
pub struct Shape {
    pub name: String,
    pub phi_s: I, // the angle between the diagonals that is <= pi/2
    pub pats: Vec<Pat>,
    pub fac: f64, // upper bound of 1/sin(phi_s/2) = largest ratio diagonal / side
}
// num/den * pi, 0 < num/den <= 1/2
pub fn shape(num: u32, den: u32) -> Shape {
    assert!(2 * num <= den && num > 0);
    let phi = PI_I * I::p(num as f64) / I::p(den as f64);
    let (sh, ch) = i_sin_cos(phi * I::p(0.5));
    let fac = (I::p(1.0) / sh).hi;
    if 2 * num == den {
        return Shape {
            name: "square (phi = pi/2)".into(),
            phi_s: phi,
            pats: vec![Pat::Side { tau: I::p(1.0), left: true }, Pat::Side { tau: I::p(1.0), left: false }, Pat::Diag { cs: I::p(0.0), sn: I::p(1.0) }],
            fac: 1.41422,
        };
    }
    let (s, c) = i_sin_cos(phi);
    let t = sh / ch;
    let ti = ch / sh;
    Shape {
        name: format!("rectangle, phi = {}pi/{} (and its supplement), side ratio tan(phi/2) = {:.6}", if num == 1 { "".to_string() } else { num.to_string() }, den, t.mid()),
        phi_s: phi,
        pats: vec![
            Pat::Side { tau: t, left: true },
            Pat::Side { tau: t, left: false },
            Pat::Side { tau: ti, left: true },
            Pat::Side { tau: ti, left: false },
            Pat::Diag { cs: c, sn: s },
            Pat::Diag { cs: c, sn: -s },
        ],
        fac,
    }
}
pub fn others<T: Ar>(a: (T, T), b: (T, T), pat: &Pat) -> ((T, T), (T, T)) {
    match *pat {
        Pat::Side { tau, left } => {
            let (dx, dy) = (b.0 - a.0, b.1 - a.1);
            let t = T::k(tau);
            let (jx, jy) = if left { (-dy, dx) } else { (dy, -dx) };
            ((a.0 + t * jx, a.1 + t * jy), (b.0 + t * jx, b.1 + t * jy))
        }
        Pat::Diag { cs, sn } => {
            let h = T::k(I::p(0.5));
            let (mx, my) = ((a.0 + b.0) * h, (a.1 + b.1) * h);
            let (hx, hy) = ((a.0 - b.0) * h, (a.1 - b.1) * h);
            let (c, s) = (T::k(cs), T::k(sn));
            let (rx, ry) = (c * hx - s * hy, s * hx + c * hy);
            ((mx + rx, my + ry), (mx - rx, my - ry))
        }
    }
}

// ---------------------------------------------------------------- exclusion tests
pub fn x_of(q: (I, I)) -> I {
    q.0.sqr() + q.1.sqr() - I::p(1.0)
}
pub fn angle_rng(q: (I, I)) -> Option<I> {
    let th = q.1.mid().atan2(q.0.mid());
    let (s, c) = pt_sin_cos(th);
    let xr = q.0 * c + q.1 * s;
    let yr = q.1 * c - q.0 * s;
    if xr.lo <= 0.0 {
        return None;
    }
    let lo = if yr.lo < 0.0 { yr.lo / xr.lo } else { yr.lo / xr.hi };
    let hi = if yr.hi > 0.0 { yr.hi / xr.lo } else { yr.hi / xr.hi };
    let (lo, hi) = (lo.next_down(), hi.next_up());
    Some(I::p(th) + I::new(atan_thin(I::p(lo)).lo, atan_thin(I::p(hi)).hi))
}
fn jrange(m: &Model) -> (i32, i32) {
    // parameters p = th + 2 pi j (+ pi), th in about [-3.2, 3.2] (+ box width), p in [pfar, pe]
    let tp = 2.0 * std::f64::consts::PI;
    (((m.pfar - 8.0) / tp).floor() as i32, ((m.pe + 8.0) / tp).ceil() as i32)
}
fn strand_possible(m: &Model, sgn: f64, j: i32, th: I, xq: I) -> bool {
    let mut p = th + I::p(2.0 * j as f64) * PI_I;
    if sgn < 0.0 {
        p = p + PI_I;
    }
    if p.hi < m.pfar || p.lo > m.pe {
        return false;
    }
    let pc = I::new(p.lo.max(m.pfar), p.hi.min(m.pe));
    !m.law.x_rng(pc).disjoint(xq)
}
// false = certainly not a point of the explicit arms or of F with x <= xa_hi
pub fn feasible(m: &Model, q: (I, I), xa_hi: f64) -> bool {
    let xq = x_of(q);
    if xq.lo > xa_hi || xq.hi < 0.0 {
        return false;
    }
    if xq.lo <= m.epsf {
        return true;
    }
    let th = match angle_rng(q) {
        Some(t) => t,
        None => return true,
    };
    if th.width() > 3.0 {
        return true;
    }
    let (j0, j1) = jrange(m);
    for &sgn in &[1.0, -1.0] {
        if sgn < 0.0 && !m.double {
            continue;
        }
        for j in j0..=j1 {
            if strand_possible(m, sgn, j, th, xq) {
                return true;
            }
        }
    }
    false
}
pub fn discard_general(m: &Model, sb: f64, pat: &Pat, pa: I, pb: I) -> bool {
    let a = m.pt(1.0, pa);
    let b = m.pt(sb, pb);
    let xa_hi = m.law.x_pt(pa.lo).hi;
    let (q1, q2) = others(a, b, pat);
    !feasible(m, q1, xa_hi) || !feasible(m, q2, xa_hi)
}
// test (D); only for b on arm A. fac >= largest ratio (distance from a to another corner) / |a - b|
pub fn discard_disc(m: &Model, pa: I, pb: I, fac: f64) -> bool {
    let h = pa.hull(pb);
    if h.width() > 0.3 {
        return false;
    }
    let xr = m.law.x_rng(h);
    let r = (I::p(1.0) + xr).isqrt();
    let (rmin, rmax) = (r.lo, r.hi);
    let d = (I::p(rmax) * I::p(h.width().next_up()) + I::p(rmax) - I::p(rmin)).hi;
    let delta = (I::p(fac) * I::p(d)).hi;
    if !(delta < 0.5 * rmin) {
        return false;
    }
    let iota = (I::p(1.5708) * I::p(delta) / I::p(rmin)).hi; // asin t <= (pi/2) t
    let th = I::new((h.lo - iota).next_down(), (h.hi + iota).next_up());
    if th.lo < m.plaw || th.width() > 1.0 {
        return false;
    }
    let xn = I::new(((I::p(rmin) - I::p(delta)).sqr() - I::p(1.0)).lo, ((I::p(rmax) + I::p(delta)).sqr() - I::p(1.0)).hi);
    if !(xn.lo > m.epsf) {
        return false;
    }
    let (j0, j1) = jrange(m);
    for &sgn in &[1.0, -1.0] {
        if sgn < 0.0 && !m.double {
            continue;
        }
        for j in j0..=j1 {
            if sgn > 0.0 && j == 0 {
                continue;
            }
            if strand_possible(m, sgn, j, th, xn) {
                return false;
            }
        }
    }
    let sl = m.slope(th);
    let at = i_atan(sl);
    let cone = (I::p(th.width().next_up()) + I::p(at.hi) - I::p(at.lo)).hi;
    cone < 1.5707
}

#[derive(Default)]
pub struct Stats {
    pub general: u64,
    pub disc: u64,
    pub outside: u64,
    pub undecided: Vec<(I, I)>,
    pub maxdepth: u32,
}
pub fn bnb(m: &Model, sb: f64, pat: &Pat, fac: f64, ia: I, ib: I, minw: f64, st: &mut Stats) {
    let mut stack = vec![(ia, ib, 0u32)];
    while let Some((pa, pb, dep)) = stack.pop() {
        if dep > st.maxdepth {
            st.maxdepth = dep;
        }
        if pb.hi < pa.lo {
            st.outside += 1;
            continue;
        }
        if sb > 0.0 && discard_disc(m, pa, pb, fac) {
            st.disc += 1;
            continue;
        }
        if discard_general(m, sb, pat, pa, pb) {
            st.general += 1;
            continue;
        }
        if pa.width().max(pb.width()) < minw {
            st.undecided.push((pa, pb));
            if st.undecided.len() > 3000 {
                return;
            }
            continue;
        }
        if pa.width() >= pb.width() {
            let c = pa.mid();
            stack.push((I::new(pa.lo, c), pb, dep + 1));
            stack.push((I::new(c, pa.hi), pb, dep + 1));
        } else {
            let c = pb.mid();
            stack.push((pa, I::new(pb.lo, c), dep + 1));
            stack.push((pa, I::new(c, pb.hi), dep + 1));
        }
    }
}
// the whole region pa in [pfar, pd], pb in [pa, pe]; returns (undecided count, sample of undecided boxes)
pub fn run_excl(m: &Model, sh: &Shape, pd: f64, minw: f64) -> (u64, Vec<(f64, usize, I, I)>) {
    let m = *m;
    let und = AtomicU64::new(0);
    let nslab = 16;
    let mut jobs = Vec::new();
    for &sb in &[1.0, -1.0] {
        if sb < 0.0 && !m.double {
            continue;
        }
        for pi in 0..sh.pats.len() {
            for s in 0..nslab {
                let lo = m.pfar + (pd - m.pfar) * s as f64 / nslab as f64;
                let hi = m.pfar + (pd - m.pfar) * (s + 1) as f64 / nslab as f64;
                jobs.push((sb, pi, lo, hi));
            }
        }
    }
    let jobs = Mutex::new(jobs);
    let res = Mutex::new(std::collections::BTreeMap::<(i32, usize), (u64, u64, u64, u64, u32)>::new());
    let samples = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..4 {
            sc.spawn(|| loop {
                let job = jobs.lock().unwrap().pop();
                let (sb, pi, lo, hi) = match job {
                    Some(j) => j,
                    None => break,
                };
                let mut st = Stats::default();
                bnb(&m, sb, &sh.pats[pi], sh.fac, I::new(lo, hi), I::new(m.pfar, m.pe), minw, &mut st);
                und.fetch_add(st.undecided.len() as u64, Ordering::SeqCst);
                let mut r = res.lock().unwrap();
                let e = r.entry((-(sb as i32), pi)).or_insert((0, 0, 0, 0, 0));
                e.0 += st.general;
                e.1 += st.disc;
                e.2 += st.outside;
                e.3 += st.undecided.len() as u64;
                e.4 = e.4.max(st.maxdepth);
                let mut t = samples.lock().unwrap();
                let n = st.undecided.len();
                for (i, (pa, pb)) in st.undecided.iter().enumerate() {
                    if i < 3 || i + 3 >= n || i % 500 == 0 {
                        t.push((sb, pi, *pa, *pb));
                    }
                }
            });
        }
    });
    let r = res.lock().unwrap();
    for (&(sbn, pi), v) in r.iter() {
        println!("  a on A, b on {}, {}: discarded by (G) {}, by (D) {}, outside pb >= pa {}, UNDECIDED {}, max depth {}", if sbn < 0 { "A" } else { "B" }, sh.pats[pi].name(), v.0, v.1, v.2, v.3, v.4);
    }
    let s = samples.lock().unwrap().clone();
    (und.load(Ordering::SeqCst), s)
}

// ---------------------------------------------------------------- Krawczyk
// unknowns p[0..4]; corner i = sg[i] * A(p[i]); corners 0, 1 = a, b; corner 2 = Q1, corner 3 = Q2
pub fn sys(m: &Model, sg: [f64; 4], pat: &Pat, p: [I; 4]) -> ([I; 4], [[I; 4]; 4]) {
    let a = m.ptd(sg[0], p[0], 0);
    let b = m.ptd(sg[1], p[1], 1);
    let c3 = m.ptd(sg[2], p[2], 2);
    let c4 = m.ptd(sg[3], p[3], 3);
    let (q1, q2) = others(a, b, pat);
    let f = [q1.0 - c3.0, q1.1 - c3.1, q2.0 - c4.0, q2.1 - c4.1];
    ([f[0].v, f[1].v, f[2].v, f[3].v], [f[0].d, f[1].d, f[2].d, f[3].d])
}
fn inv4(a: [[f64; 4]; 4]) -> Option<[[f64; 4]; 4]> {
    let mut m = [[0.0f64; 8]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = a[i][j];
        }
        m[i][4 + i] = 1.0;
    }
    for col in 0..4 {
        let mut piv = col;
        for r in col..4 {
            if m[r][col].abs() > m[piv][col].abs() {
                piv = r;
            }
        }
        m.swap(col, piv);
        let d = m[col][col];
        if d == 0.0 || !d.is_finite() {
            return None;
        }
        for j in 0..8 {
            m[col][j] /= d;
        }
        for r in 0..4 {
            if r != col {
                let f = m[r][col];
                for j in 0..8 {
                    m[r][j] -= f * m[col][j];
                }
            }
        }
    }
    let mut o = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            o[i][j] = m[i][4 + j];
            if !o[i][j].is_finite() {
                return None;
            }
        }
    }
    Some(o)
}
fn pts(p: [f64; 4]) -> [I; 4] {
    [I::p(p[0]), I::p(p[1]), I::p(p[2]), I::p(p[3])]
}
// FLOAT Newton (interval evaluation at points, midpoints used); None if it leaves the domain or stalls
pub fn newton4(m: &Model, sg: [f64; 4], pat: &Pat, p0: [f64; 4], maxstep: f64) -> Option<([f64; 4], f64)> {
    let mut p = p0;
    let mut res = f64::INFINITY;
    for _ in 0..80 {
        for i in 0..4 {
            if !p[i].is_finite() || p[i] < m.plaw.max(-50.0) || p[i] > 500.0 {
                return None;
            }
            if let Law::Pow { .. } = m.law {
                if p[i] <= 0.01 {
                    return None;
                }
            }
        }
        let (f, j) = sys(m, sg, pat, pts(p));
        res = f.iter().map(|t| t.mid().abs()).fold(0.0, f64::max);
        let mut jm = [[0.0; 4]; 4];
        for i in 0..4 {
            for l in 0..4 {
                jm[i][l] = j[i][l].mid();
            }
        }
        let y = inv4(jm)?;
        let mut st = [0.0; 4];
        let mut big = 0.0f64;
        for i in 0..4 {
            for l in 0..4 {
                st[i] += y[i][l] * f[l].mid();
            }
            big = big.max(st[i].abs());
        }
        let sc = if big > maxstep { maxstep / big } else { 1.0 };
        for i in 0..4 {
            p[i] -= sc * st[i];
        }
        if big < 1e-15 {
            break;
        }
    }
    Some((p, res))
}
// the box if Krawczyk proves a unique zero of the system inside it
pub fn krawczyk_at(m: &Model, sg: [f64; 4], pat: &Pat, p: [f64; 4], rad: f64) -> Option<[I; 4]> {
    let pm = pts(p);
    let bx = [I::new(p[0] - rad, p[0] + rad), I::new(p[1] - rad, p[1] + rad), I::new(p[2] - rad, p[2] + rad), I::new(p[3] - rad, p[3] + rad)];
    let (fm, jmid) = sys(m, sg, pat, pm);
    let (_, jb) = sys(m, sg, pat, bx);
    let mut jm = [[0.0; 4]; 4];
    for i in 0..4 {
        for l in 0..4 {
            jm[i][l] = jmid[i][l].mid();
        }
    }
    let y = inv4(jm)?;
    let mut out = [I::p(0.0); 4];
    for i in 0..4 {
        let mut acc = pm[i];
        for l in 0..4 {
            acc = acc - I::p(y[i][l]) * fm[l];
        }
        for l in 0..4 {
            let mut e = if i == l { I::p(1.0) } else { I::p(0.0) };
            for q in 0..4 {
                e = e - I::p(y[i][q]) * jb[q][l];
            }
            acc = acc + e * (bx[l] - pm[l]);
        }
        out[i] = acc;
    }
    for i in 0..4 {
        if !out[i].inside(bx[i]) {
            return None;
        }
    }
    Some(out)
}
pub fn krawczyk(m: &Model, sg: [f64; 4], pat: &Pat, p0: [f64; 4]) -> Option<[I; 4]> {
    let (p, _) = newton4(m, sg, pat, p0, 0.05)?;
    // the smallest radius that succeeds is reported (each success is a complete proof by itself)
    let mut best: Option<[I; 4]> = None;
    for e in 5..=14 {
        match krawczyk_at(m, sg, pat, p, 10f64.powi(-e)) {
            Some(b) => best = Some(b),
            None => {
                if best.is_some() {
                    break;
                }
            }
        }
    }
    let b = best?;
    // the four corners are distinct: either different arms or disjoint parameter boxes
    for i in 0..4 {
        for l in 0..i {
            if sg[i] == sg[l] && !b[i].disjoint(b[l]) {
                return None;
            }
        }
    }
    Some(b)
}

// ---------------------------------------------------------------- FLOAT search (proposes only)
#[derive(Clone, Copy, Debug)]
pub struct Cand {
    pub pi: usize,
    pub sg: [f64; 4],
    pub p: [f64; 4],
}
fn sysf(m: &Model, sg: [f64; 4], pat: &Pat, p: [f64; 4]) -> [f64; 4] {
    let a = m.ptf(sg[0], p[0]);
    let b = m.ptf(sg[1], p[1]);
    let c3 = m.ptf(sg[2], p[2]);
    let c4 = m.ptf(sg[3], p[3]);
    let (q1, q2) = others(a, b, pat);
    [q1.0 - c3.0, q1.1 - c3.1, q2.0 - c4.0, q2.1 - c4.1]
}
// grid over pa in [pa_lo, pa_hi], pb in [pa - h, pb_hi], step h; strands with parameter up to pb_hi
pub fn float_search(m: &Model, pats: &[Pat], pa_lo: f64, pa_hi: f64, pb_hi: f64, h: f64) -> Vec<Cand> {
    let pi_ = std::f64::consts::PI;
    let step = if m.double { pi_ } else { 2.0 * pi_ };
    let na = ((pa_hi - pa_lo) / h).ceil() as usize;
    let nb = ((pb_hi - pa_lo) / h).ceil() as usize;
    let mlo = ((pa_lo - 1.0 - pi_) / step).floor() as i32;
    let mhi = ((pb_hi + pi_) / step).ceil() as i32;
    let mut jobs = Vec::new();
    for &sb in &[1.0, -1.0] {
        if sb < 0.0 && !m.double {
            continue;
        }
        for pi in 0..pats.len() {
            jobs.push((sb, pi));
        }
    }
    let jobs = Mutex::new(jobs);
    let out = Mutex::new(Vec::<Cand>::new());
    let m = *m;
    std::thread::scope(|sc| {
        for _ in 0..4 {
            sc.spawn(|| loop {
                let job = jobs.lock().unwrap().pop();
                let (sb, pi) = match job {
                    Some(j) => j,
                    None => break,
                };
                let pat = &pats[pi];
                let node = |i: usize, j: usize| -> [f64; 4] {
                    let a = m.ptf(1.0, pa_lo + i as f64 * h);
                    let b = m.ptf(sb, pa_lo + j as f64 * h);
                    let (q1, q2) = others(a, b, pat);
                    [q1.1.atan2(q1.0), q1.0 * q1.0 + q1.1 * q1.1 - 1.0, q2.1.atan2(q2.0), q2.0 * q2.0 + q2.1 * q2.1 - 1.0]
                };
                let mut found = Vec::new();
                let mut prev: Vec<[f64; 4]> = (0..=nb).map(|j| node(0, j)).collect();
                for i in 0..na {
                    let cur: Vec<[f64; 4]> = (0..=nb).map(|j| node(i + 1, j)).collect();
                    let jstart = if i > 1 { i - 1 } else { 0 };
                    for j in jstart..nb {
                        let nd = [prev[j], prev[j + 1], cur[j], cur[j + 1]];
                        // candidates of strands for Q (offset 0) -> list of m with a sign change
                        let mut lists: [Vec<(i32, f64)>; 2] = [Vec::new(), Vec::new()];
                        let mut ok = true;
                        for (w, off) in [(0usize, 0usize), (1, 2)] {
                            let t0 = nd[0][off];
                            let mut th = [t0; 4];
                            for q in 1..4 {
                                let mut t = nd[q][off];
                                while t - t0 > pi_ {
                                    t -= 2.0 * pi_;
                                }
                                while t0 - t > pi_ {
                                    t += 2.0 * pi_;
                                }
                                th[q] = t;
                            }
                            let spread = th.iter().cloned().fold(f64::NEG_INFINITY, f64::max) - th.iter().cloned().fold(f64::INFINITY, f64::min);
                            if spread > 1.0 {
                                ok = false;
                                break;
                            }
                            for mm in mlo..=mhi {
                                let mut pos = false;
                                let mut neg = false;
                                let mut valid = true;
                                for q in 0..4 {
                                    let par = th[q] + step * mm as f64;
                                    if par < pa_lo - 1.0 || par > pb_hi + 0.5 {
                                        valid = false;
                                        break;
                                    }
                                    if let Law::Pow { .. } = m.law {
                                        if par <= 0.05 {
                                            valid = false;
                                            break;
                                        }
                                    }
                                    let e = nd[q][off + 1] - m.law.xf(par);
                                    if e > 0.0 {
                                        pos = true;
                                    } else {
                                        neg = true;
                                    }
                                }
                                if valid && pos && neg {
                                    lists[w].push((mm, 0.25 * (th[0] + th[1] + th[2] + th[3]) + step * mm as f64));
                                }
                            }
                            if lists[w].is_empty() {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            continue;
                        }
                        for &(m1, q1) in &lists[0] {
                            for &(m2, q2) in &lists[1] {
                                let sgm = |mm: i32| if m.double && mm.rem_euclid(2) == 1 { -1.0 } else { 1.0 };
                                let sg = [1.0, sb, sgm(m1), sgm(m2)];
                                let p0 = [pa_lo + (i as f64 + 0.5) * h, pa_lo + (j as f64 + 0.5) * h, q1, q2];
                                if let Some((p, res)) = newton4(&m, sg, pat, p0, 2.0 * h) {
                                    if res < 1e-11 && (p[0] - p0[0]).abs() < 8.0 * h && (p[1] - p0[1]).abs() < 8.0 * h {
                                        let a = m.ptf(sg[0], p[0]);
                                        let b = m.ptf(sg[1], p[1]);
                                        let d = ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
                                        let r2 = sysf(&m, sg, pat, p).iter().map(|t| t.abs()).fold(0.0, f64::max);
                                        if d > 1e-7 && r2 < 1e-10 {
                                            found.push(Cand { pi, sg, p });
                                        }
                                    }
                                }
                            }
                        }
                    }
                    prev = cur;
                }
                out.lock().unwrap().extend(found);
            });
        }
    });
    // remove repetitions of the same description
    let mut v = out.into_inner().unwrap();
    v.sort_by(|x, y| (x.pi, x.sg[1] as i32, x.p[0], x.p[1]).partial_cmp(&(y.pi, y.sg[1] as i32, y.p[0], y.p[1])).unwrap());
    let mut u: Vec<Cand> = Vec::new();
    for c in v {
        if !u.iter().any(|d| d.pi == c.pi && d.sg == c.sg && (0..4).all(|i| (d.p[i] - c.p[i]).abs() < 1e-6)) {
            u.push(c);
        }
    }
    u
}
// key identifying the rectangle itself (set of corners), for counting distinct rectangles
pub fn corner_key(c: &Cand) -> Vec<(i32, i64)> {
    let mut k: Vec<(i32, i64)> = (0..4).map(|i| (c.sg[i] as i32, (c.p[i] * 1e5).round() as i64)).collect();
    k.sort();
    k
}

// ---------------------------------------------------------------- thin zone: hypotheses of the non-existence theorem (T)
// Theorem (note, section 3). Law with L convex on [p_lo, inf), Lambda = L' nondecreasing, Lambda x nonincreasing,
// M(p) = L(p + T - om) - 2 L(p) + ln Lambda(p) nondecreasing (pencil, per law; the sufficient conditions are asserted
// below). With X = upper bound of x(p_lo), eta = 2 asin(e/(1-e)), e = X/(4 kappa), kappa = sin(phi_s/2), om >= eta:
//  (Q') Lambda(p_lo) (phi_s - eta) > ln 2
//  (S') eta + atan(Lambda(p_lo) X / 2) < pi/2
//  (L') rho = exp(-(L(p_lo + T - om) - L(p_lo))), cw = ((1 - rho)/tmax - sqrt(1+X) rho) / (2 (1 + X)) > 0, u = Lambda(p_lo) X < 2,
//       Lambda(p_lo) cw (1 - u/2) exp(L(p_lo + T - om) - 2 L(p_lo)) > 1.
//       (cw is a lower bound of w_*(p)/x(p) for all p >= p_lo: with x_+ <= rho x,
//        w_*/x >= ((1 - rho)/tmax - sqrt(1+x) rho) / (2 (1 + x)), and for 0 < x <= X the numerator decreases in x
//        and is positive at x = X, while 1/(1 + x) decreases; so the value at x = X is the minimum.)
// Returns true if all hold (then: no rectangle of the shape with corners on the arms and outermost corner x <= x(p_lo)).
pub fn thin_check(law: &Law, double: bool, sh: &Shape, xstar: f64, bead_cap: bool) -> bool {
    let t = if double { PI_I } else { PI_I * I::p(2.0) };
    // p_lo: certified x(p_lo) >= xstar
    let pf = law.p_of_l(-xstar.ln(), 0.0, 200.0);
    let p_lo = pf - 1e-9 * (1.0 + pf.abs());
    let x_lo = law.x_pt(p_lo);
    if !(x_lo.lo >= xstar) || !(p_lo >= 0.0) {
        println!("    thin check: could not place p_lo; UNDECIDED");
        return false;
    }
    let xh = I::p(x_lo.hi);
    let (kap, ch) = i_sin_cos(sh.phi_s * I::p(0.5));
    let tmax = ch / kap;
    let e = xh / (I::p(4.0) * kap);
    if !(e.hi < 0.25) {
        println!("    thin check: X too large for this shape; UNDECIDED");
        return false;
    }
    let y = e / (I::p(1.0) - e);
    let eta = (I::p(2.0) * y / (I::p(1.0) - y.sqr()).isqrt()).hi; // 2 asin y <= 2 y / sqrt(1 - y^2)
    let om = if bead_cap { (I::p(eta) + I::p(0.13) * xh).hi } else { eta };
    let a = t - I::p(om);
    // pencil conditions for the monotonicity of M and of Lambda x
    let mono = match *law {
        Law::Sinh { c, k } => k >= 0.25 && c > 0.0 && i_cosh(I::p(c) * a).lo >= 2.0,
        Law::DExp { c } => c > 0.0 && i_exp(I::p(c) * a).lo >= 2.0 && law.l_pt(p_lo).lo >= 1.0,
        _ => false,
    };
    if !mono {
        println!("    thin check: the monotonicity conditions of the theorem are not available for this law (cosh(c(T-om)) >= 2 resp. exp(c(T-om)) >= 2 fails): NOT APPLICABLE");
        return false;
    }
    let lam = law.lam_rng(I::p(p_lo));
    let q = lam * (sh.phi_s - I::p(eta));
    let okq = q.lo > LN2_I.hi;
    let s = I::p(eta) + i_atan(lam * xh * I::p(0.5));
    let oks = s.hi < (PI_I * I::p(0.5)).lo;
    let l0 = law.l_pt(p_lo);
    let l1 = law.l_rng(I::p(p_lo) + a);
    let rho = i_exp(-(l1 - l0));
    let one = I::p(1.0);
    let cw = ((one - rho) / tmax - (one + xh).isqrt() * rho) / (I::p(2.0) * (one + xh));
    let u = lam * xh;
    let ex = l1 - I::p(2.0) * l0;
    let exl = ex.lo.min(60.0);
    let okl = cw.lo > 0.0 && u.hi < 2.0 && (I::p(lam.lo) * I::p(cw.lo) * (one - u * I::p(0.5)) * pt_exp(exl)).lo > 1.0;
    println!("    thin zone x <= {} ({}; T = {}; {}): p_lo = {:.9}, x(p_lo) in [{:.6e}, {:.6e}], eta = {:.6}, om = {:.6}, Lambda(p_lo) in [{:.6}, {:.6}]", xstar, sh.name, if double { "pi" } else { "2 pi" }, if bead_cap { "bead version with cap, om = eta + 0.13 X" } else { "arms only, om = eta" }, p_lo, x_lo.lo, x_lo.hi, eta, om, lam.lo, lam.hi);
    println!("      (Q') Lambda (phi_s - eta) >= {:.6} > ln 2: {}", q.lo, okq);
    println!("      (S') eta + atan(Lambda X / 2) <= {:.6} < pi/2: {}", s.hi, oks);
    println!("      (L') rho <= {:.3e}, cw >= {:.6}, u <= {:.6}, L(p_lo + T - om) - 2 L(p_lo) >= {:.6}, product >= {:.6e} > 1: {}", rho.hi, cw.lo, u.hi, ex.lo, if okl || cw.lo > 0.0 { (I::p(lam.lo) * I::p(cw.lo.max(0.0)) * (one - u * I::p(0.5)) * pt_exp(exl)).lo } else { 0.0 }, okl);
    let ok = okq && oks && okl;
    println!("      => {}", if ok { "CERTIFIED: hypotheses (Q), (S), (L*) hold for all p >= p_lo" } else { "NOT certified (nothing is claimed)" });
    ok
}

// ---------------------------------------------------------------- thin zone: existence (Theorem E of the note)
// first-order quantity (FLOAT): Phi(p) = ln D_{k,k'}(p), D = Lambda x (x - x_k) / (2 (x_k - x_k'))
pub fn phi_first_order(law: &Law, t: f64, k: u32, k2: u32, p: f64) -> f64 {
    let l0 = law.lf(p);
    let lk = law.lf(p + k as f64 * t);
    let lk2 = law.lf(p + k2 as f64 * t);
    (law.lamf(p) / 2.0).ln() - 2.0 * l0 + (-(-(lk - l0)).exp()).ln_1p() + lk - (-(-(lk2 - lk)).exp()).ln_1p()
}
// (E-) at p: x(p) - x(p + W-) > x(p + kT - 0.01 x0) - x(p + k'T + 0.52 x0), W- = (x0 - x(p + kT - 0.01 x0)) / (2 (1 + x0)).
// Certified sufficient form for laws with Lambda nondecreasing: x0 u (1 - u/2) > rhs, u = Lambda(p) W-.
pub fn e_minus(law: &Law, t: I, k: u32, k2: u32, p: f64) -> bool {
    let x0 = law.x_pt(p);
    let arg1 = I::p(p) + I::p(k as f64) * t - I::p(0.01) * x0;
    let xk = I::p(law.x_pt(arg1.lo).hi);
    let arg2 = I::p(p) + I::p(k2 as f64) * t + I::p(0.52) * x0;
    let xk2 = I::p(law.x_pt(arg2.hi).lo);
    let wm = (x0 - xk) / (I::p(2.0) * (I::p(1.0) + x0));
    if !(wm.lo > 0.0) {
        return false;
    }
    let u = I::p(law.lam_rng(I::p(p)).lo) * I::p(wm.lo);
    if !(u.hi < 1.0) {
        return false;
    }
    let lhs = I::p(x0.lo) * u * (I::p(1.0) - u * I::p(0.5));
    lhs.lo > (xk - xk2).hi
}
// (E+) at p: x(p) - x(p + W+) < x(p + kT) - x(p + k'T), W+ = 0.5077 (x0 - x(p + kT)).
// Certified sufficient form: x0 Lambda(p + W+) W+ < rhs.
pub fn e_plus(law: &Law, t: I, k: u32, k2: u32, p: f64) -> bool {
    let x0 = law.x_pt(p);
    let a1 = I::p(p) + I::p(k as f64) * t;
    let a2 = I::p(p) + I::p(k2 as f64) * t;
    let xk = I::new(law.x_pt(a1.hi).lo, law.x_pt(a1.lo).hi);
    let xk2 = I::new(law.x_pt(a2.hi).lo, law.x_pt(a2.lo).hi);
    let wp = I::p(0.5077) * (x0 - xk);
    if !(wp.lo > 0.0) {
        return false;
    }
    let lam = law.lam_rng(I::new(p, (I::p(p) + wp).hi));
    let lhs = I::p(x0.hi) * I::p(lam.hi) * I::p(wp.hi);
    lhs.hi < (xk - xk2).lo
}
// general requirement of Theorem E at the left end p1: x(p1) <= 0.01 and |x'| = Lambda x <= 0.01 on [p1, inf)
// (certified at p1; "nonincreasing Lambda x beyond p1" is pencil per law and asserted here by a sufficient condition)
pub fn e_thin(law: &Law, p1: f64) -> bool {
    let x = law.x_pt(p1);
    let lam = law.lam_rng(I::p(p1));
    let mono = match *law {
        Law::Geo { .. } => true,
        Law::Pow { s } => s >= 1.0 && p1 >= 1.0, // (ln Lambda x)' = (s-1)/p - s p^(s-1) <= 0 for p >= 1
        Law::DExp { c } => c > 0.0 && p1 >= 0.0, // c - c exp(cp) <= 0
        Law::Sinh { k, .. } => k >= 0.25 && p1 >= 0.0,
    };
    mono && x.hi <= 0.01 && (lam * x).hi <= 0.01
}
// FLOAT: the reduced one-parameter function of Theorem E. Returns (G, w, theta3, theta2).
pub fn side_g(law: &Law, t: f64, k: u32, k2: u32, p: f64) -> Option<(f64, f64, f64, f64)> {
    let x0 = law.xf(p);
    let r0 = (1.0 + x0).sqrt();
    let geo = |w: f64| {
        let x1 = law.xf(p + w);
        let r1 = (1.0 + x1).sqrt();
        let x3 = 2.0 * (1.0 + x0) + x1 - 2.0 * r0 * r1 * (w.sin() + w.cos());
        let th3 = p - ((r0 - r1 * w.cos()) / (r0 - r1 * w.sin())).atan();
        let th2 = p + (r1 * (w.sin() + w.cos()) - r0).atan2(r1 * (w.cos() - w.sin()));
        (x1, x3, th3, th2)
    };
    let f = |w: f64| {
        let (_, x3, th3, _) = geo(w);
        x3 - law.xf(th3 + k as f64 * t)
    };
    let (mut lo, mut hi) = (0.0, x0.min(0.5));
    if !(f(lo) > 0.0 && f(hi) < 0.0) {
        return None;
    }
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if f(mid) > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let w = 0.5 * (lo + hi);
    let (x1, x3, th3, th2) = geo(w);
    let x2 = x3 - (x0 - x1);
    Some((x2 - law.xf(th2 + k2 as f64 * t), w, th3, th2))
}

pub fn validate_elem() {
    let e1 = pt_exp(1.0);
    assert!(e1.lo <= 2.718281828459045 && 2.7182818284590455 <= e1.hi && e1.width() < 1e-13);
    let a1 = atan_thin(I::p(1.0)) * I::p(4.0);
    assert!(a1.lo <= PI_I.lo && PI_I.hi <= a1.hi && a1.width() < 1e-13);
    let a3 = (atan_thin(I::p(0.5)) + atan_thin(I::p(1.0) / I::p(3.0))) * I::p(4.0);
    assert!(a3.lo <= PI_I.lo && PI_I.hi <= a3.hi && a3.width() < 1e-13);
    let (s, c) = pt_sin_cos(1.0);
    assert!(s.lo <= 0.8414709848078965 && 0.8414709848078966 <= s.hi && c.lo <= 0.5403023058681397 && 0.5403023058681398 <= c.hi);
    let sh = pt_sinh(I::p(1.0));
    assert!(sh.lo <= 1.1752011936438014 && 1.1752011936438016 <= sh.hi && sh.width() < 1e-13);
    let ch = i_cosh(I::new(-1.0, 0.5));
    assert!(ch.lo == 1.0 && ch.hi >= 1.5430806348152437 && ch.hi < 1.54308063482);
    assert!(pt_exp(LN2_I.lo).hi < 2.0 && 2.0 < pt_exp(LN2_I.hi).lo, "ln 2 enclosure");
    assert!(pt_exp(LN5_I.lo).hi < 5.0 && 5.0 < pt_exp(LN5_I.hi).lo, "ln 5 enclosure");
    let l10 = ln_thin(10.0);
    assert!(l10.lo <= 2.302585092994045 && 2.302585092994046 <= l10.hi);
    let ar = angle_rng((I::new(-1.01, -0.99), I::new(-0.01, 0.01))).unwrap();
    assert!(ar.width() < 0.05);
    // AD against a difference quotient: d/dp of the point of the Sinh arm
    let m = Model::new(Law::Sinh { c: 0.5, k: 0.5 }, true, -2.5, 7.0, -1.0e9);
    let (px, py) = m.ptd(1.0, I::p(0.3), 0);
    let h = 1e-6;
    let (f1, f0) = (m.ptf(1.0, 0.3 + h), m.ptf(1.0, 0.3 - h));
    assert!(((f1.0 - f0.0) / (2.0 * h) - px.d[0].mid()).abs() < 1e-8 && ((f1.1 - f0.1) / (2.0 * h) - py.d[0].mid()).abs() < 1e-8);
    // shapes: tan(pi/8) = sqrt2 - 1, tan(pi/6) = 1/sqrt3
    if let Pat::Side { tau, .. } = shape(1, 4).pats[0] {
        assert!(tau.lo <= 2f64.sqrt() - 1.0 + 1e-15 && tau.hi >= 2f64.sqrt() - 1.0 - 1e-15 && tau.width() < 1e-12);
    }
    if let Pat::Side { tau, .. } = shape(1, 3).pats[0] {
        assert!((tau.mid() - 1.0 / 3f64.sqrt()).abs() < 1e-12);
    }
    // the rectangle patterns produce rectangles of the right shape (float): diagonals equal, angle between them phi
    for (num, den) in [(1u32, 2u32), (1, 3), (1, 4), (1, 8)] {
        let sh = shape(num, den);
        let phi = std::f64::consts::PI * num as f64 / den as f64;
        for pat in &sh.pats {
            let (a, b) = ((0.3, -0.2), (1.1, 0.7));
            let (q1, q2) = others::<f64>(a, b, pat);
            let pts4 = [a, b, q1, q2];
            let cx = pts4.iter().map(|t| t.0).sum::<f64>() / 4.0;
            let cy = pts4.iter().map(|t| t.1).sum::<f64>() / 4.0;
            let rr: Vec<f64> = pts4.iter().map(|t| ((t.0 - cx).powi(2) + (t.1 - cy).powi(2)).sqrt()).collect();
            assert!(rr.iter().all(|r| (r - rr[0]).abs() < 1e-12), "pattern is not a rectangle");
            let mut angs: Vec<f64> = pts4.iter().map(|t| (t.1 - cy).atan2(t.0 - cx)).collect();
            angs.sort_by(|x, y| x.partial_cmp(y).unwrap());
            let g1 = angs[1] - angs[0];
            let g2 = angs[2] - angs[1];
            assert!((g1 + g2 - std::f64::consts::PI).abs() < 1e-12 && ((g1 - phi).abs() < 1e-12 || (g2 - phi).abs() < 1e-12), "pattern has the wrong shape");
        }
    }
    println!("  V1 passed: exp, atan (pi two ways), sin, cos, sinh, cosh range, ln 2, ln 5, ln 10, angle range across the cut, AD derivative against a difference quotient, tan(pi/8), tan(pi/6), every pattern of every shape is a rectangle with the stated diagonal angle");
}

// control square of beads_cert / refbeads (c = k = 1/2): must be re-certified, with the same digits
pub fn validate_control() -> (Model, [I; 4]) {
    let m = Model::new(Law::Sinh { c: 0.5, k: 0.5 }, true, -2.5, 7.0, -1.0e9);
    let sq = shape(1, 2);
    let sg = [1.0, 1.0, -1.0, 1.0];
    let bx = krawczyk(&m, sg, &sq.pats[0], [-0.242062769, 0.040690612, 2.7986, 6.3297]).expect("V2 FAILED: Krawczyk did not certify the control square");
    let known = [-0.2421817279, 0.0405783655, 2.7985733248, 6.3296708425];
    for i in 0..4 {
        assert!(bx[i].lo <= known[i] + 6e-11 && known[i] - 6e-11 <= bx[i].hi && bx[i].width() < 1e-8, "V2 FAILED: control square differs from the refereed one");
    }
    println!("  V2 passed: Krawczyk re-certifies the refereed control square (c = k = 1/2): A({:.10}), A({:.10}), B({:.10}), A({:.10}) (same ten digits as beads_cert.txt and refbeads.txt)", bx[0].mid(), bx[1].mid(), bx[2].mid(), bx[3].mid());
    for e in 1..=10 {
        let w = 10f64.powi(-e);
        for &(fa, fb) in &[(0.5, 0.5), (0.1, 0.9), (0.93, 0.07), (0.31, 0.77)] {
            let pa = I::new(bx[0].lo - fa * w, bx[0].hi + (1.0 - fa) * w);
            let pb = I::new(bx[1].lo - fb * w, bx[1].hi + (1.0 - fb) * w);
            assert!(!discard_general(&m, 1.0, &sq.pats[0], pa, pb), "V2 FAILED: (G) discarded a box containing a certified square");
            assert!(!discard_disc(&m, pa, pb, sq.fac), "V2 FAILED: (D) discarded a box containing a certified square");
        }
    }
    println!("  V2 passed: 40 boxes of widths 1e-1 .. 1e-10 containing it are not discarded by (G) or (D)");
    (m, bx)
}

// certify the candidates; print; returns the certified ones with a outermost and x(a) >= xd
pub fn certify_list(m: &Model, sh: &Shape, cands: &[Cand], xd: f64, test_boxes: bool) -> Vec<(Cand, [I; 4])> {
    let mut good = Vec::new();
    let mut keys: Vec<Vec<(i32, i64)>> = Vec::new();
    let mut nfail = 0;
    for c in cands {
        let pat = &sh.pats[c.pi];
        match krawczyk(m, c.sg, pat, c.p) {
            Some(bx) => {
                let xa = m.law.x_rng(bx[0]);
                let outer = (1..4).all(|i| m.law.x_rng(bx[i]).hi < xa.lo);
                if !outer || xa.lo < xd || bx[0].lo < m.pfar {
                    continue;
                }
                let cc = Cand { pi: c.pi, sg: c.sg, p: [bx[0].mid(), bx[1].mid(), bx[2].mid(), bx[3].mid()] };
                let key = corner_key(&cc);
                let new = !keys.contains(&key);
                if new {
                    keys.push(key);
                }
                let arm = |s: f64| if s > 0.0 { "A" } else { "B" };
                println!("    CERTIFIED (Krawczyk){}: {}; a = A({:.10}), b = {}({:.10}), Q1 = {}({:.10}), Q2 = {}({:.10}); box radius <= {:.1e}; heights x = {:.6e}, {:.6e}, {:.6e}, {:.6e}", if new { " NEW RECTANGLE" } else { " (same rectangle, other description)" }, pat.name(), bx[0].mid(), arm(c.sg[1]), bx[1].mid(), arm(c.sg[2]), bx[2].mid(), arm(c.sg[3]), bx[3].mid(), bx.iter().map(|b| b.width()).fold(0.0, f64::max), xa.lo, m.law.x_rng(bx[1]).lo, m.law.x_rng(bx[2]).lo, m.law.x_rng(bx[3]).lo);
                if test_boxes && bx[1].hi <= m.pe {
                    for e in 1..=10 {
                        let w = 10f64.powi(-e);
                        for &(fa, fb) in &[(0.5, 0.5), (0.1, 0.9), (0.93, 0.07)] {
                            let pa = I::new(bx[0].lo - fa * w, bx[0].hi + (1.0 - fa) * w);
                            let pb = I::new(bx[1].lo - fb * w, bx[1].hi + (1.0 - fb) * w);
                            assert!(!discard_general(m, c.sg[1], pat, pa, pb), "VALIDATION FAILED: (G) discarded a box containing a certified rectangle");
                            if c.sg[1] > 0.0 {
                                assert!(!discard_disc(m, pa, pb, sh.fac), "VALIDATION FAILED: (D) discarded a box containing a certified rectangle");
                            }
                        }
                    }
                }
                good.push((cc, bx));
            }
            None => nfail += 1,
        }
    }
    println!("    {} float candidates; {} certified descriptions with a outermost, x(a) >= {} and pa >= {:.4}; {} distinct rectangles; {} candidates not certified (FLOAT, unconfirmed, nothing claimed about them)", cands.len(), good.len(), xd, m.pfar, keys.len(), nfail);
    good
}

// model of the k-family: double coil, c = 1/2, disc radius 5.4143, thresholds as in the refereed computation
pub fn kfam_model(k: f64) -> (Model, f64, f64) {
    let law = Law::Sinh { c: 0.5, k };
    // pfar: r(pfar) > 5.4143, i.e. x > 28.3147
    let pf = law.p_of_l(-(5.4143f64 * 5.4143 - 1.0).ln(), -60.0, 0.0);
    let pfar = ((pf - 0.002) * 1000.0).floor() / 1000.0;
    assert!((I::p(1.0) + law.x_pt(pfar)).isqrt().lo > 5.4143);
    let pdf = law.p_of_l(-(0.01f64).ln(), 0.0, 60.0);
    let pd = ((pdf + 0.001) * 1000.0).ceil() / 1000.0;
    assert!(law.x_pt(pd).hi < 0.01);
    let pef = law.p_of_l(17.04, 0.0, 60.0);
    let pe = ((pef + 0.001) * 1000.0).ceil() / 1000.0;
    let m = Model::new(law, true, pfar, pe, -1.0e9);
    assert!(m.epsf < 4.01e-8);
    (m, pd, pef)
}

fn cmd_validate() {
    println!("VALIDATION (coilline)");
    validate_elem();
    let (m, bx) = validate_control();
    let sq = shape(1, 2);
    let mut st = Stats::default();
    bnb(&m, 1.0, &sq.pats[0], sq.fac, I::new(-0.5, 0.0), I::new(-0.2, 0.3), 1e-7, &mut st);
    assert!(st.undecided.iter().any(|(pa, pb)| !pa.disjoint(bx[0]) && !pb.disjoint(bx[1])), "V2 FAILED: no undecided box meets the certified square");
    println!("  V2 passed: branch and bound on the window pa in [-0.5, 0], pb in [-0.2, 0.3] ends with {} UNDECIDED boxes, one of which meets the certified square ({} discarded by (G), {} by (D))", st.undecided.len(), st.general, st.disc);
    // V3: float search re-finds the control squares, all certified
    let (mk, pd, _) = kfam_model(0.5);
    let pes = mk.law.p_of_l(27.0, 0.0, 60.0);
    let cands = float_search(&mk, &sq.pats, mk.pfar, pd, pes, 0.004);
    println!("  V3: FLOAT search on the control (k = 1/2), pa in [{}, {}], strands up to p = {:.3}:", mk.pfar, pd, pes);
    let good = certify_list(&mk, &sq, &cands, 0.01, true);
    assert!(good.iter().any(|(c, _)| (c.p[0] + 0.2421817279).abs() < 1e-8), "V3 FAILED: the search does not find the refereed control square");
    println!("  V3 passed: the search finds the refereed control square; every certified description survives the box tests");
    // V4: the refereed exclusion (k = 4) is reproduced
    let (m4, pd4, _) = kfam_model(4.0);
    println!("  V4: exclusion for k = 4 on pa in [{}, {}], explicit arms up to {}, F = [0, {:.4e}] (refereed: all discarded, 0 undecided)", m4.pfar, pd4, m4.pe, m4.epsf);
    let (u, _) = run_excl(&m4, &sq, pd4, 1e-9);
    assert!(u == 0, "V4 FAILED: the refereed exclusion is not reproduced");
    println!("  V4 passed: 0 undecided");
    // V5: non-vacuity
    assert!(discard_general(&m4, 1.0, &sq.pats[0], I::new(-0.5, -0.49), I::new(0.5, 0.51)));
    assert!(discard_disc(&m4, I::new(0.2, 0.2001), I::new(0.2001, 0.2002), sq.fac));
    assert!(!discard_disc(&m4, I::new(2.0, 2.0001), I::new(2.0001, 2.0002), sq.fac));
    println!("  V5 passed: (G) and (D) discard boxes away from all squares; (D) refuses next to the thin annulus");
    println!("VALIDATION PASSED");
}

// existence in the thin zone for one law: Theorem E brackets (CERT of hypotheses) and Krawczyk where double precision allows
fn thin_exist(law: Law, double: bool, pairs: &[(u32, u32)], pmin: f64, pmax: f64) {
    let tf = if double { std::f64::consts::PI } else { 2.0 * std::f64::consts::PI };
    let t = if double { PI_I } else { PI_I * I::p(2.0) };
    println!();
    println!("LAW {} ; {} (strands every T = {})", law.name(), if double { "double arm A, B = -A" } else { "single arm" }, if double { "pi" } else { "2 pi" });
    let m = Model::new(law, double, pmin, pmax + 400.0, pmin - 1.0);
    let sq = shape(1, 2);
    for &(k, k2) in pairs {
        // FLOAT: sign changes of the first-order function Phi on a grid
        let n = 40000;
        let mut roots = Vec::new();
        let mut prev = phi_first_order(&law, tf, k, k2, pmin);
        for i in 1..=n {
            let p = pmin + (pmax - pmin) * i as f64 / n as f64;
            let cur = phi_first_order(&law, tf, k, k2, p);
            if prev.is_finite() && cur.is_finite() && (prev > 0.0) != (cur > 0.0) {
                let (mut lo, mut hi) = (p - (pmax - pmin) / n as f64, p);
                let slo = phi_first_order(&law, tf, k, k2, lo) > 0.0;
                for _ in 0..100 {
                    let mid = 0.5 * (lo + hi);
                    if (phi_first_order(&law, tf, k, k2, mid) > 0.0) == slo {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                roots.push((0.5 * (lo + hi), slo));
            }
            prev = cur;
        }
        if roots.is_empty() {
            println!("  strands ({}, {}): FLOAT: the first-order function D - 1 has no sign change for p in [{}, {}] (sign of ln D at the ends: {:+.3e}, {:+.3e}); nothing certified, nothing claimed", k, k2, pmin, pmax, phi_first_order(&law, tf, k, k2, pmin), phi_first_order(&law, tf, k, k2, pmax));
            continue;
        }
        for &(p0, dpos_left) in &roots {
            let x0 = law.xf(p0);
            print!("  strands ({}, {}): FLOAT first-order prediction p = {:.6}, x = {:.4e}. ", k, k2, p0, x0);
            // Theorem E bracket
            let mut cert = None;
            if dpos_left {
                for e in 0..40 {
                    let dl = 1e-4 * 1.5f64.powi(e);
                    // move in units of the height: p1 with x about (1 + ..) x0
                    let (p1, p2) = (p0 - dl, p0 + dl);
                    if p1 <= pmin - 1.0 {
                        break;
                    }
                    if e_thin(&law, p1) && e_minus(&law, t, k, k2, p1) && e_plus(&law, t, k, k2, p2) {
                        cert = Some((p1, p2));
                        break;
                    }
                }
            } else {
                for e in 0..40 {
                    let dl = 1e-4 * 1.5f64.powi(e);
                    let (p1, p2) = (p0 - dl, p0 + dl);
                    if p1 <= pmin - 1.0 {
                        break;
                    }
                    if e_thin(&law, p1) && e_plus(&law, t, k, k2, p1) && e_minus(&law, t, k, k2, p2) {
                        cert = Some((p1, p2));
                        break;
                    }
                }
            }
            match cert {
                Some((p1, p2)) => print!("THEOREM E, hypotheses CERTIFIED at p1 = {:.6}, p2 = {:.6} (x(p1) <= {:.4e}, x(p2) >= {:.4e}): a square exists with its top side on the arm between them. ", p1, p2, law.x_pt(p1).hi, law.x_pt(p2).lo),
                None => print!("Theorem E: hypotheses NOT certified near the prediction (nothing claimed by this route). "),
            }
            // direct Krawczyk
            let mut done = false;
            // FLOAT: zero of the reduced function G near p0
            let span = (1.0f64).min(0.5 * (pmax - pmin));
            let ng = 4000;
            let mut pv: Option<(f64, f64)> = None;
            let mut best: Option<f64> = None;
            for i in 0..=ng {
                let p = p0 - span + 2.0 * span * i as f64 / ng as f64;
                if let Some((g, _, _, _)) = side_g(&law, tf, k, k2, p) {
                    if let Some((pp, gp)) = pv {
                        if (gp > 0.0) != (g > 0.0) {
                            let (mut lo, mut hi) = (pp, p);
                            for _ in 0..100 {
                                let mid = 0.5 * (lo + hi);
                                match side_g(&law, tf, k, k2, mid) {
                                    Some((gm, _, _, _)) => {
                                        if (gm > 0.0) == (gp > 0.0) {
                                            lo = mid;
                                        } else {
                                            hi = mid;
                                        }
                                    }
                                    None => break,
                                }
                            }
                            let r = 0.5 * (lo + hi);
                            if best.map_or(true, |b: f64| (r - p0).abs() < (b - p0).abs()) {
                                best = Some(r);
                            }
                        }
                    }
                    pv = Some((p, g));
                } else {
                    pv = None;
                }
            }
            if let Some(pr) = best {
                if let Some((_, w, th3, th2)) = side_g(&law, tf, k, k2, pr) {
                    let sgk = |kk: u32| if double && kk % 2 == 1 { -1.0 } else { 1.0 };
                    let sg = [1.0, 1.0, sgk(k), sgk(k2)];
                    let start = [pr, pr + w, th3 + k as f64 * tf, th2 + k2 as f64 * tf];
                    if let Some(bx) = krawczyk(&m, sg, &sq.pats[0], start) {
                        let xs: Vec<f64> = bx.iter().map(|b| law.x_rng(*b).lo).collect();
                        let outer = (1..4).all(|i| law.x_rng(bx[i]).hi < law.x_rng(bx[0]).lo);
                        print!("KRAWCZYK CERTIFIED square: parameters {:.10}, {:.10}, {:.10}, {:.10} (box widths <= {:.1e}), heights {:.6e}, {:.6e}, {:.6e}, {:.6e}; first corner outermost: {}", bx[0].mid(), bx[1].mid(), bx[2].mid(), bx[3].mid(), bx.iter().map(|b| b.width()).fold(0.0, f64::max), xs[0], xs[1], xs[2], xs[3], outer);
                        if let Some((p1, p2)) = cert {
                            let inside = bx[0].lo > p1 && bx[0].hi < p2;
                            print!("; inside the Theorem E bracket: {}", inside);
                            assert!(inside, "VALIDATION FAILED: Krawczyk square outside the Theorem E bracket");
                        }
                        done = true;
                    }
                }
            }
            if !done {
                print!("Krawczyk in double precision: NOT certified (too deep or ill-conditioned; nothing claimed by this route)");
            }
            println!();
        }
    }
}

// squares nearly inscribed in the limit circle (single arm): corner j at parameter beta + j pi/2 + 2 pi n_j (n_0 = 0).
// FLOAT: sign changes of the first-order British flag sum S(beta); then Krawczyk on the full 4x4 system.
fn near_inscribed(law: Law, n: [u32; 3], bmin: f64, bmax: f64) {
    let pi_ = std::f64::consts::PI;
    let off = [pi_ / 2.0 + 2.0 * pi_ * n[0] as f64, pi_ + 2.0 * pi_ * n[1] as f64, 1.5 * pi_ + 2.0 * pi_ * n[2] as f64];
    let s = |b: f64| law.xf(b) + law.xf(b + off[1]) - law.xf(b + off[0]) - law.xf(b + off[2]);
    let m = Model::new(law, false, bmin - 1.0, bmax + 60.0, bmin - 2.0);
    let pat = Pat::Diag { cs: I::p(0.0), sn: I::p(1.0) };
    let nn = 20000;
    let mut prev = s(bmin);
    let mut any = false;
    for i in 1..=nn {
        let b = bmin + (bmax - bmin) * i as f64 / nn as f64;
        let cur = s(b);
        if (prev > 0.0) != (cur > 0.0) {
            let (mut lo, mut hi) = (b - (bmax - bmin) / nn as f64, b);
            let slo = s(lo) > 0.0;
            for _ in 0..100 {
                let mid = 0.5 * (lo + hi);
                if (s(mid) > 0.0) == slo {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            let b0 = 0.5 * (lo + hi);
            any = true;
            print!("  turns (n1, n2, n3) = ({}, {}, {}): FLOAT first-order root beta = {:.6}, x = {:.4e}, quarter-turn ratio x(beta + pi/2)/x(beta) = {:.4}. ", n[0], n[1], n[2], b0, law.xf(b0), law.xf(b0 + pi_ / 2.0) / law.xf(b0));
            // corners 0, 2 = a, b (diagonal); Q1 = corner 1, Q2 = corner 3
            match krawczyk(&m, [1.0; 4], &pat, [b0, b0 + off[1], b0 + off[0], b0 + off[2]]) {
                Some(bx) => {
                    let xs: Vec<I> = bx.iter().map(|t| law.x_rng(*t)).collect();
                    println!("KRAWCZYK CERTIFIED square nearly inscribed in the limit circle: parameters (corner 0, corner 2, corner 1, corner 3) = {:.10}, {:.10}, {:.10}, {:.10} (box widths <= {:.1e}); heights {:.6e}, {:.6e}, {:.6e}, {:.6e}; all heights <= {:.4e}", bx[0].mid(), bx[1].mid(), bx[2].mid(), bx[3].mid(), bx.iter().map(|t| t.width()).fold(0.0, f64::max), xs[0].lo, xs[1].lo, xs[2].lo, xs[3].lo, xs.iter().map(|t| t.hi).fold(0.0, f64::max));
                }
                None => println!("Krawczyk: NOT certified (nothing claimed)"),
            }
        }
        prev = cur;
    }
    if !any {
        println!("  turns (n1, n2, n3) = ({}, {}, {}): FLOAT: the first-order sum has no sign change for beta in [{}, {}]", n[0], n[1], n[2], bmin, bmax);
    }
}

fn cmd_thin() {
    println!("VALIDATION (coilline thin)");
    validate_elem();
    validate_control();
    println!("  (the Krawczyk squares printed below are also a validation of Theorem E: the program aborts if a certified square lies outside a certified bracket)");
    println!("VALIDATION PASSED");
    println!();
    println!("PART 1. EXISTENCE in the thin zone (squares with a side on the arm, the two other corners k and k' strands further in)");
    // exact laws: a = the double nearest to ln 2 / (2 pi), resp. to ln 400 / (2 pi) (ratio per turn 1/2, 1/400 up to 1e-15)
    let a_half = I::p(std::f64::consts::LN_2 / (2.0 * std::f64::consts::PI));
    let a_400 = I::p(400f64.ln() / (2.0 * std::f64::consts::PI));
    let seq: Vec<(u32, u32)> = (4..=40).step_by(2).map(|k| (k, k + 1)).collect();
    thin_exist(Law::Geo { a: a_half }, false, &seq, 5.0, 400.0);
    thin_exist(Law::Geo { a: a_400 }, false, &[(1, 2), (1, 3), (2, 3), (3, 4), (6, 7)], 3.0, 60.0);
    let seq2: Vec<(u32, u32)> = (8..=40).step_by(4).map(|k| (k, k + 1)).collect();
    thin_exist(Law::Geo { a: a_half }, true, &seq2, 5.0, 400.0);
    for &s in &[1.1, 1.25, 1.5, 2.0, 3.0] {
        thin_exist(Law::Pow { s }, false, &[(1, 2), (2, 3), (3, 4)], 1.5, 80.0);
        thin_exist(Law::Pow { s }, true, &[(1, 2), (2, 3), (3, 4)], 1.5, 80.0);
    }
    for &c in &[0.02, 0.05, 0.1, 0.109, 0.2] {
        thin_exist(Law::DExp { c }, false, &[(1, 2), (2, 3), (3, 4), (5, 6), (10, 11)], 0.0, (700f64.ln() / c).min(400.0));
    }
    thin_exist(Law::DExp { c: 0.1 }, true, &[(1, 2), (2, 3), (3, 4), (5, 6)], 0.0, 65.0);
    println!();
    println!("PART 2. NON-EXISTENCE in the thin zone x <= 0.01: hypotheses of the thin-zone theorem (squares)");
    let sq = shape(1, 2);
    for &c in &[0.2, 0.5, 1.0] {
        println!("  LAW {} ; single arm", Law::DExp { c }.name());
        thin_check(&Law::DExp { c }, false, &sq, 0.01, false);
    }
    for &c in &[0.1, 0.2, 0.25, 0.5] {
        println!("  LAW {} ; double arm", Law::DExp { c }.name());
        thin_check(&Law::DExp { c }, true, &sq, 0.01, false);
    }
    for &k in &[0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 8.0] {
        println!("  LAW {} ; double arm", Law::Sinh { c: 0.5, k }.name());
        thin_check(&Law::Sinh { c: 0.5, k }, true, &sq, 0.01, false);
    }
    for &(c, k) in &[(0.25, 2.0), (0.3, 2.0), (0.45, 2.0)] {
        println!("  LAW {} ; double arm", Law::Sinh { c, k }.name());
        thin_check(&Law::Sinh { c, k }, true, &sq, 0.01, false);
    }
    println!();
    println!("PART 3. Squares NEARLY INSCRIBED in the limit circle (corners a quarter turn apart), single arm");
    for &c in &[0.03, 0.05] {
        let law = Law::DExp { c };
        println!("  LAW {}", law.name());
        let b0 = (0.2f64.ln().abs().ln() / c).max(0.0); // x = 0.2
        let b1 = 20f64.ln() / c; // x = exp(-20)
        for n in [[0u32, 1, 0], [0, 2, 0], [0, 1, 1], [1, 1, 0], [0, 0, 0]] {
            near_inscribed(law, n, b0, b1);
        }
    }
    let a_half = I::p(std::f64::consts::LN_2 / (2.0 * std::f64::consts::PI));
    println!("  LAW {} (scale invariant: the first-order sum has a constant sign)", Law::Geo { a: a_half }.name());
    for n in [[0u32, 1, 0], [0, 0, 0], [0, 1, 1]] {
        near_inscribed(Law::Geo { a: a_half }, n, 10.0, 150.0);
    }
}

fn cmd_kfam(k: f64, force_excl: bool) {
    println!("VALIDATION (coilline kfam)");
    validate_elem();
    validate_control();
    println!("VALIDATION PASSED");
    println!();
    let (m, pd, _) = kfam_model(k);
    let sq = shape(1, 2);
    println!("K-FAMILY: double coil {}; outermost corner a = A(pa) with |a| <= 5.4143 and x(a) >= 0.01, i.e. pa in [{}, {}]; explicit arms up to PE = {}; F = [0 <= x <= {:.4e}]", m.law.name(), m.pfar, pd, m.pe, m.epsf);
    println!("  thin zone (x <= 0.01) for this k:");
    thin_check(&m.law, true, &sq, 0.01, false);
    let pes = m.law.p_of_l(27.0, 0.0, 80.0);
    let cands = float_search(&m, &sq.pats, m.pfar, pd, pes, 0.004);
    println!("  FLOAT search (grid 0.004, strands up to p = {:.3}), then Krawczyk:", pes);
    let good = certify_list(&m, &sq, &cands, 0.01, true);
    if !good.is_empty() && !force_excl {
        println!("RESULT k = {}: SQUARES EXIST (Krawczyk certified, outermost corner in the outer zone x >= 0.01, inside the disc of radius 5.4143).", k);
        return;
    }
    println!("  exclusion (branch and bound, minimal width 1e-9):");
    let (u, samples) = run_excl(&m, &sq, pd, 1e-9);
    if u == 0 {
        println!("RESULT k = {}: CERTIFIED: no square with a = A(pa), pa in [{}, {}] (x(a) >= 0.01, |a| <= 5.4143), b on the explicit arms with pa <= pb <= {}, the other corners on the explicit arms or in F with x <= x(a). All boxes discarded.", k, m.pfar, pd, m.pe);
    } else {
        println!("RESULT k = {}: UNDECIDED ({} boxes not discarded). Nothing is claimed. Sample:", k, u);
        for (sb, pi, pa, pb) in samples.iter().take(12) {
            println!("    b on {} ({}): pa in [{:.9}, {:.9}], pb in [{:.9}, {:.9}]", if *sb > 0.0 { "A" } else { "B" }, sq.pats[*pi].name(), pa.lo, pa.hi, pb.lo, pb.hi);
        }
    }
}

#[allow(dead_code)]
fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("validate") => cmd_validate(),
        Some("thin") => cmd_thin(),
        Some("kfam") => {
            let k: f64 = args[2].parse().expect("k");
            cmd_kfam(k, args.get(3).map_or(false, |s| s == "excl"));
        }
        _ => println!("usage: coilline validate | thin | kfam K [excl]"),
    }
}
