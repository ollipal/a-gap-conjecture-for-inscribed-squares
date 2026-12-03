// beads_cert: certified computations for drafts/beads-candidate-decision.md (the author's working notes, not part of this repository).
//
// Standalone (no dependencies). Build and run from code/:
//   rustc -O -o /tmp/beads_cert rust/src/bin/beads_cert.rs && /tmp/beads_cert > results/beads/beads_cert.txt
// (4 threads; or cargo build --release --bin beads_cert).
//
// OBJECT. The model bead, radius 1, centre 0, parameters c, k:
//   arm A = { r(p) e^{ip} },  r(p)^2 = 1 + x(p),  x(p) = exp(-2 k sinh(c p)),   arm B = -A.
// "x of a point z" means |z|^2 - 1. x(p) is strictly decreasing.
// The part of the bead that the program knows explicitly is E = { A(p), B(p) : PFAR <= p <= PE };
// everything else of the bead that lies in the disc |z| <= 5.42 (the deeper turns of both arms and
// the hairpin cap) lies in the thin annulus F = { 0 <= x <= EPSF }, EPSF >= x(PE) (note, section 3).
//
// STATEMENT CERTIFIED (for c = 1/2, k = 4, PFAR = -0.82, PE = 3, XD = 0.01):
//   there is no square with corners a, b, Q1, Q2 such that
//     a = A(pa) with x(a) >= XD and PFAR <= pa,   b = A(pb) or B(pb) with pa <= pb <= PE,
//     Q1 and Q2 in (E or F) with x(Q) <= x(a),
//   where (a, b) is a side (either orientation) or a diagonal.
// By the note (section 5) this covers every square on the bead whose outermost corner has x > XD.
//
// METHOD. Branch and bound on (pa, pb). A box is discarded only if
//   (G) interval enclosures of Q1 or of Q2 prove that the point is not in E, not in F, or has
//       x(Q) > x(a); or
//   (D) "disc test" (b on arm A, pa and pb close): the piece A(H), H = hull(pa, pb), has diameter
//       <= D; every point within sqrt2 D of it has polar angle in an interval Theta and x in an
//       interval XN; XN lies above F and misses every strand of E over Theta except A itself over
//       Theta; and the tangent directions of A over Theta lie in a cone of opening < pi/2. Then a
//       third corner (it is within sqrt2 |a - b| of a) would lie on that piece of A, which is a
//       strictly monotone graph in a rotated frame and contains no three corners of a square.
// Boxes that reach the minimal width are reported as UNDECIDED; nothing is guessed.
// Interval arithmetic: every f64 operation rounded to nearest and widened by next_down/next_up;
// sin, cos, exp as in twoscale.rs (copied); atan by argument halving and the alternating series.
// VALIDATION (printed first; the program aborts if it fails):
//   V1 enclosures of elementary functions against known values;
//   V2 on the bead c = 1/2, k = 1/2 (where squares exist): a Krawczyk-certified square with four
//      corners on the arms; the discard tests must not discard any box containing it, and the
//      branch and bound on a window around it must end with UNDECIDED boxes;
//   V3 the discard tests do discard a box that is far from every square (non-vacuity).

use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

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
    fn isqrt(self) -> I {
        assert!(self.lo >= 0.0);
        I::new(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }
    fn sqr(self) -> I {
        if self.lo >= 0.0 {
            I::new((self.lo * self.lo).next_down().max(0.0), (self.hi * self.hi).next_up())
        } else if self.hi <= 0.0 {
            I::new((self.hi * self.hi).next_down().max(0.0), (self.lo * self.lo).next_up())
        } else {
            let m = self.mag();
            I::new(0.0, (m * m).next_up())
        }
    }
    fn inside(self, o: I) -> bool {
        self.lo > o.lo && self.hi < o.hi
    }
    fn disjoint(self, o: I) -> bool {
        self.hi < o.lo || o.hi < self.lo
    }
    fn hull(self, o: I) -> I {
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
const PI_I: I = I { lo: std::f64::consts::PI, hi: 3.1415926535897936 }; // next_up(PI); pi lies between

fn pt_sin_cos(x: f64) -> (I, I) {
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
fn i_exp(x: I) -> I {
    I::new(pt_exp(x.lo).lo, pt_exp(x.hi).hi)
}
// sinh, cosh of an interval (sinh increasing; cosh even, increasing on [0, inf))
fn pt_sinh(x: I) -> I {
    (i_exp(x) - i_exp(-x)) * I::p(0.5)
}
fn i_sinh(x: I) -> I {
    I::new(pt_sinh(I::p(x.lo)).lo, pt_sinh(I::p(x.hi)).hi)
}
fn i_cosh(x: I) -> I {
    let f = |t: f64| (pt_exp(t) + pt_exp(-t)) * I::p(0.5);
    let (a, b) = (f(x.lo), f(x.hi));
    let hi = a.hi.max(b.hi);
    let lo = if x.lo <= 0.0 && x.hi >= 0.0 { 1.0 } else { a.lo.min(b.lo).max(1.0) };
    I::new(lo, hi)
}
// atan of a point interval t (thin): reduce |t| <= 1 by atan t = pi/2 - atan(1/t), then twice
// atan t = 2 atan( t / (1 + sqrt(1 + t^2)) ), then the alternating series with remainder.
fn atan_thin(t: I) -> I {
    if t.lo > 1.0 {
        return PI_I * I::p(0.5) - atan_thin(I::p(1.0) / t);
    }
    if t.hi < -1.0 {
        return -(PI_I * I::p(0.5)) - atan_thin(I::p(1.0) / t);
    }
    // here |t| <= 1 up to the width of t (t is thin); the series below only needs |u| < 1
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
fn i_atan(t: I) -> I {
    I::new(atan_thin(I::p(t.lo)).lo, atan_thin(I::p(t.hi)).hi)
}

// ---------------------------------------------------------------- the model bead
#[derive(Clone, Copy)]
struct Model {
    c: f64,
    k: f64,
    pfar: f64, // explicit arms: pfar <= p <= pe
    pe: f64,
    plaw: f64, // the law x(p) is valid for p >= plaw (junction with the leg)
    epsf: f64, // upper bound of x(pe): F = { 0 <= x <= epsf }
}
impl Model {
    fn new(c: f64, k: f64, pfar: f64, pe: f64, plaw: f64) -> Model {
        let mut m = Model { c, k, pfar, pe, plaw, epsf: 0.0 };
        m.epsf = m.x_pt(pe).hi;
        m
    }
    fn x_pt(&self, p: f64) -> I {
        i_exp(-(I::p(2.0 * self.k) * pt_sinh(I::p(self.c) * I::p(p))))
    }
    // range of x over the parameter interval p (x decreasing)
    fn x_rng(&self, p: I) -> I {
        I::new(self.x_pt(p.hi).lo, self.x_pt(p.lo).hi)
    }
    // enclosure of the points sgn * A(p), p in the interval
    fn pt(&self, sgn: f64, p: I) -> (I, I) {
        let r = (I::p(1.0) + self.x_rng(p)).isqrt();
        let (s, c) = i_sin_cos(p);
        (I::p(sgn) * r * c, I::p(sgn) * r * s)
    }
    // slope |r'|/r = Lambda x / (2 (1 + x)), Lambda = 2 k c cosh(c p), over the interval p
    fn slope(&self, p: I) -> I {
        let lam = I::p(2.0 * self.k * self.c) * i_cosh(I::p(self.c) * p);
        let x = self.x_rng(p);
        let f = |t: f64| I::p(t) / (I::p(1.0) + I::p(t));
        lam * I::new(f(x.lo).lo, f(x.hi).hi) * I::p(0.5)
    }
}

fn x_of(q: (I, I)) -> I {
    q.0.sqr() + q.1.sqr() - I::p(1.0)
}
// polar angle range of the rectangle q (None if not decidable)
fn angle_rng(q: (I, I)) -> Option<I> {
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
// can the strand (arm sgn, turn j) over the polar angles th contain a point with x in xq?
fn strand_possible(m: &Model, sgn: f64, j: i32, th: I, xq: I) -> bool {
    let mut p = th + I::p(2.0 * j as f64) * PI_I;
    if sgn < 0.0 {
        p = p + PI_I;
    }
    if p.hi < m.pfar || p.lo > m.pe {
        return false;
    }
    let pc = I::new(p.lo.max(m.pfar), p.hi.min(m.pe));
    !m.x_rng(pc).disjoint(xq)
}
// false = certainly not a point of E or F with x <= xa_hi
fn feasible(m: &Model, q: (I, I), xa_hi: f64) -> bool {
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
    for &sgn in &[1.0, -1.0] {
        for j in -2..=2 {
            if strand_possible(m, sgn, j, th, xq) {
                return true;
            }
        }
    }
    false
}
// other two corners; rel 0: side, left of a->b; 1: side, right; 2: diagonal
fn others(a: (I, I), b: (I, I), rel: usize) -> ((I, I), (I, I)) {
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    match rel {
        0 => ((a.0 - dy, a.1 + dx), (b.0 - dy, b.1 + dx)),
        1 => ((a.0 + dy, a.1 - dx), (b.0 + dy, b.1 - dx)),
        _ => {
            let h = I::p(0.5);
            let (mx, my) = ((a.0 + b.0) * h, (a.1 + b.1) * h);
            ((mx - dy * h, my + dx * h), (mx + dy * h, my - dx * h))
        }
    }
}
// test (G)
fn discard_general(m: &Model, sb: f64, rel: usize, pa: I, pb: I) -> bool {
    let a = m.pt(1.0, pa);
    let b = m.pt(sb, pb);
    let xa_hi = m.x_pt(pa.lo).hi;
    let (q1, q2) = others(a, b, rel);
    !feasible(m, q1, xa_hi) || !feasible(m, q2, xa_hi)
}
// test (D); only for b on arm A
fn discard_disc(m: &Model, pa: I, pb: I) -> bool {
    let h = pa.hull(pb);
    if h.width() > 0.3 {
        return false;
    }
    let xr = m.x_rng(h);
    let r = (I::p(1.0) + xr).isqrt();
    let (rmin, rmax) = (r.lo, r.hi);
    // diameter of A(H): arc at radius rmax plus radial part
    let d = (I::p(rmax) * I::p(h.width().next_up()) + I::p(rmax) - I::p(rmin)).hi;
    let delta = (I::p(1.41422) * I::p(d)).hi;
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
    for &sgn in &[1.0, -1.0] {
        for j in -2..=2 {
            if sgn > 0.0 && j == 0 {
                continue;
            }
            if strand_possible(m, sgn, j, th, xn) {
                return false;
            }
        }
    }
    // cone of tangent directions of A over th: direction = p + pi/2 + atan(slope)
    let sl = m.slope(th);
    let at = i_atan(sl);
    let cone = (I::p(th.width().next_up()) + I::p(at.hi) - I::p(at.lo)).hi;
    cone < 1.5707
}

#[derive(Default)]
struct Stats {
    general: u64,
    disc: u64,
    outside: u64,
    undecided: Vec<(I, I)>,
    maxdepth: u32,
}
// branch and bound over pa in ia, pb in ib (pb >= pa), b on arm sb
fn bnb(m: &Model, sb: f64, rel: usize, ia: I, ib: I, minw: f64, st: &mut Stats) {
    let mut stack = vec![(ia, ib, 0u32)];
    while let Some((pa, pb, dep)) = stack.pop() {
        if dep > st.maxdepth {
            st.maxdepth = dep;
        }
        if pb.hi < pa.lo {
            st.outside += 1;
            continue;
        }
        if sb > 0.0 && discard_disc(m, pa, pb) {
            st.disc += 1;
            continue;
        }
        if discard_general(m, sb, rel, pa, pb) {
            st.general += 1;
            continue;
        }
        if pa.width().max(pb.width()) < minw {
            st.undecided.push((pa, pb));
            if st.undecided.len() > 2000 {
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

// ---------------------------------------------------------------- Krawczyk (validation V2)
// unknowns p[0..4]; corner i = sg[i] * A(p[i]); corners 0, 1 = a, b; corner 2 = Q1, corner 3 = Q2 (rel 0)
fn gam(m: &Model, sg: f64, p: I) -> ((I, I), (I, I)) {
    let x = m.x_rng(p);
    let r = (I::p(1.0) + x).isqrt();
    let (s, c) = i_sin_cos(p);
    let xp = -(I::p(2.0 * m.k * m.c) * i_cosh(I::p(m.c) * p) * x);
    let rp = xp / (I::p(2.0) * r);
    let g = I::p(sg);
    ((g * r * c, g * r * s), (g * (rp * c - r * s), g * (rp * s + r * c)))
}
fn sys(m: &Model, sg: [f64; 4], p: [I; 4]) -> ([I; 4], [[I; 4]; 4]) {
    let (a, da) = gam(m, sg[0], p[0]);
    let (b, db) = gam(m, sg[1], p[1]);
    let (c3, d3) = gam(m, sg[2], p[2]);
    let (c4, d4) = gam(m, sg[3], p[3]);
    // Q1 = a + J(b - a), Q2 = b + J(b - a), J(v) = (-vy, vx)
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    let f = [a.0 - dy - c3.0, a.1 + dx - c3.1, b.0 - dy - c4.0, b.1 + dx - c4.1];
    let z = I::p(0.0);
    // d/dp0: Q1 = (I - J) a + J b: (ax + ay, ay - ax)' ; Q2 = -J a + (I + J) b
    let j = [
        [da.0 + da.1, -db.1, -d3.0, z],
        [da.1 - da.0, db.0, -d3.1, z],
        [da.1, db.0 - db.1, z, -d4.0],
        [-da.0, db.1 + db.0, z, -d4.1],
    ];
    (f, j)
}
fn inv4(a: [[f64; 4]; 4]) -> [[f64; 4]; 4] {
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
        }
    }
    o
}
// returns the box if Krawczyk proves a unique zero inside it
fn krawczyk(m: &Model, sg: [f64; 4], p0: [f64; 4], rad: f64) -> Option<[I; 4]> {
    // float Newton
    let mut p = p0;
    for _ in 0..50 {
        let (f, j) = sys(m, sg, [I::p(p[0]), I::p(p[1]), I::p(p[2]), I::p(p[3])]);
        let mut jm = [[0.0; 4]; 4];
        for i in 0..4 {
            for l in 0..4 {
                jm[i][l] = j[i][l].mid();
            }
        }
        let y = inv4(jm);
        for i in 0..4 {
            let mut s = 0.0;
            for l in 0..4 {
                s += y[i][l] * f[l].mid();
            }
            p[i] -= s;
        }
    }
    let pm = [I::p(p[0]), I::p(p[1]), I::p(p[2]), I::p(p[3])];
    let bx = [
        I::new(p[0] - rad, p[0] + rad),
        I::new(p[1] - rad, p[1] + rad),
        I::new(p[2] - rad, p[2] + rad),
        I::new(p[3] - rad, p[3] + rad),
    ];
    let (fm, jmid) = sys(m, sg, pm);
    let (_, jb) = sys(m, sg, bx);
    let mut jm = [[0.0; 4]; 4];
    for i in 0..4 {
        for l in 0..4 {
            jm[i][l] = jmid[i][l].mid();
        }
    }
    let y = inv4(jm);
    let mut out = [I::p(0.0); 4];
    for i in 0..4 {
        // K_i = m_i - (Y f(m))_i + sum_l (delta_il - (Y J(X))_il) (X_l - m_l)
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

fn validate() {
    println!("VALIDATION");
    // V1
    let e1 = pt_exp(1.0);
    assert!(e1.lo <= 2.718281828459045 && 2.7182818284590455 <= e1.hi && e1.width() < 1e-13);
    let a1 = atan_thin(I::p(1.0)) * I::p(4.0);
    assert!(a1.lo <= PI_I.lo && PI_I.hi <= a1.hi && a1.width() < 1e-13, "{:?}", a1);
    let a2 = atan_thin(I::p(1e6));
    assert!(a2.lo <= 1.5707953267948966 && 1.5707953267948968 <= a2.hi && a2.width() < 1e-13);
    let a3 = (atan_thin(I::p(0.5)) + atan_thin(I::p(1.0) / I::p(3.0))) * I::p(4.0); // = pi (Euler)
    assert!(a3.lo <= PI_I.lo && PI_I.hi <= a3.hi && a3.width() < 1e-13);
    let a4 = atan_thin(I::p(-2.0)) + atan_thin(I::p(2.0));
    assert!(a4.lo <= 0.0 && 0.0 <= a4.hi && a4.width() < 1e-13);
    let (s, c) = pt_sin_cos(1.0);
    assert!(s.lo <= 0.8414709848078965 && 0.8414709848078966 <= s.hi && c.lo <= 0.5403023058681397 && 0.5403023058681398 <= c.hi);
    let sh = pt_sinh(I::p(1.0));
    assert!(sh.lo <= 1.1752011936438014 && 1.1752011936438016 <= sh.hi && sh.width() < 1e-13);
    let ch = i_cosh(I::new(-1.0, 0.5));
    assert!(ch.lo == 1.0 && ch.hi >= 1.5430806348152437 && ch.hi < 1.54308063482);
    let sq = I::new(-2.0, 1.0).sqr();
    assert!(sq.lo == 0.0 && sq.hi >= 4.0 && sq.hi < 4.0000001);
    let ar = angle_rng((I::new(-1.01, -0.99), I::new(-0.01, 0.01))).unwrap(); // across the cut of atan2
    assert!(ar.width() < 0.05 && ar.lo < std::f64::consts::PI && ar.hi > std::f64::consts::PI || ar.lo < -std::f64::consts::PI && ar.hi > -std::f64::consts::PI);
    println!("  V1 passed: exp(1), 4 atan(1) = pi, atan(1e6), 4(atan(1/2) + atan(1/3)) = pi, atan odd, sin(1), cos(1), sinh(1), cosh range, square range, angle range across the cut");
    // V2: the bead c = 1/2, k = 1/2 has squares
    let m = Model::new(0.5, 0.5, -2.5, 7.0, -1.0e9);
    let sg = [1.0, 1.0, -1.0, 1.0];
    let kr = krawczyk(&m, sg, [-0.242062769, 0.040690612, 2.7986, 6.3297], 1e-9);
    let bx = kr.expect("V2 FAILED: Krawczyk did not certify the test square");
    println!("  V2 Krawczyk CERTIFIED a square on the bead c=1/2, k=1/2 (unique zero of the 4x4 system in the box): a = A(p0), b = A(p1), Q1 = B(p2), Q2 = A(p3)");
    for i in 0..4 {
        println!("     p{} in [{:.12}, {:.12}]   x in [{:.6e}, {:.6e}]", i, bx[i].lo, bx[i].hi, m.x_rng(bx[i]).lo, m.x_rng(bx[i]).hi);
    }
    assert!(m.x_rng(bx[0]).lo > m.x_rng(bx[1]).hi && m.x_rng(bx[0]).lo > m.x_rng(bx[2]).hi && m.x_rng(bx[0]).lo > m.x_rng(bx[3]).hi, "a must be the outermost corner");
    let mut ntest = 0;
    for e in 1..=10 {
        let w = 10f64.powi(-e);
        for &(fa, fb) in &[(0.5, 0.5), (0.1, 0.9), (0.93, 0.07), (0.31, 0.77)] {
            let pa = I::new(bx[0].lo - fa * w, bx[0].hi + (1.0 - fa) * w);
            let pb = I::new(bx[1].lo - fb * w, bx[1].hi + (1.0 - fb) * w);
            assert!(!discard_general(&m, 1.0, 0, pa, pb), "V2 FAILED: (G) discarded a box containing a certified square");
            assert!(!discard_disc(&m, pa, pb), "V2 FAILED: (D) discarded a box containing a certified square");
            ntest += 1;
        }
    }
    // V2b: the same square given by a and each of the three other corners (all relations, both arms of b)
    let af = m.pt(1.0, bx[0]);
    let mut nb = 0;
    for bi in 1..4 {
        let bf = m.pt(sg[bi], bx[bi]);
        let rest: Vec<usize> = (1..4).filter(|&i| i != bi).collect();
        let mut rel_found = None;
        for rel in 0..3 {
            let (q1, q2) = others(af, bf, rel);
            let near = |q: (I, I), i: usize| {
                let c = m.pt(sg[i], bx[i]);
                (q.0.mid() - c.0.mid()).abs() < 1e-6 && (q.1.mid() - c.1.mid()).abs() < 1e-6
            };
            if (near(q1, rest[0]) && near(q2, rest[1])) || (near(q1, rest[1]) && near(q2, rest[0])) {
                rel_found = Some(rel);
            }
        }
        let rel = rel_found.expect("V2b FAILED: relation not found");
        for e in 1..=10 {
            let w = 10f64.powi(-e);
            for &(fa, fb) in &[(0.5, 0.5), (0.1, 0.9), (0.93, 0.07)] {
                let pa = I::new(bx[0].lo - fa * w, bx[0].hi + (1.0 - fa) * w);
                let pb = I::new(bx[bi].lo - fb * w, bx[bi].hi + (1.0 - fb) * w);
                assert!(!discard_general(&m, sg[bi], rel, pa, pb), "V2b FAILED: (G) discarded a box containing a certified square");
                if sg[bi] > 0.0 {
                    assert!(!discard_disc(&m, pa, pb), "V2b FAILED: (D)");
                }
                nb += 1;
            }
        }
        println!("  V2b: b = corner p{} (arm {}), relation {}: 30 boxes containing the certified square not discarded", bi, if sg[bi] > 0.0 { "A" } else { "B" }, rel);
    }
    assert!(nb == 90);
    let mut st = Stats::default();
    bnb(&m, 1.0, 0, I::new(-0.5, 0.0), I::new(-0.2, 0.3), 1e-7, &mut st);
    assert!(!st.undecided.is_empty(), "V2 FAILED: branch and bound discarded a window containing a certified square");
    let hit = st.undecided.iter().any(|(pa, pb)| pa.lo <= bx[0].lo && bx[0].hi <= pa.hi && pb.lo <= bx[1].lo && bx[1].hi <= pb.hi)
        || st.undecided.iter().any(|(pa, pb)| !pa.disjoint(bx[0]) && !pb.disjoint(bx[1]));
    assert!(hit, "V2 FAILED: no undecided box meets the certified square");
    println!("  V2 passed: {} boxes of widths 1e-1 .. 1e-10 containing the certified square were not discarded by (G) or (D); branch and bound on the window pa in [-0.5, 0], pb in [-0.2, 0.3] (side, left) ends with {} UNDECIDED boxes (width < 1e-7), one of which meets the certified square; discarded: {} by (G), {} by (D)", ntest, st.undecided.len(), st.general, st.disc);
    // V3
    let m2 = Model::new(0.5, 4.0, -0.82, 3.0, -1.0);
    assert!(discard_general(&m2, 1.0, 0, I::new(-0.5, -0.49), I::new(0.5, 0.51)), "V3 FAILED");
    assert!(discard_disc(&m2, I::new(0.2, 0.2001), I::new(0.2001, 0.2002)), "V3 FAILED (disc)");
    assert!(!discard_disc(&m2, I::new(2.0, 2.0001), I::new(2.0001, 2.0002)), "V3 FAILED (disc must refuse near F)");
    println!("  V3 passed: (G) and (D) discard boxes away from all squares; (D) refuses a box next to the thin annulus");
    println!("VALIDATION PASSED");
}

fn run(m: &Model, pd: f64, minw: f64, verbose: bool) -> u64 {
    let (pfar, pe) = (m.pfar, m.pe);
    let m = *m;
    let total = Mutex::new(Vec::<String>::new());
    let und = AtomicU64::new(0);
    // jobs: (arm of b, relation) x slabs in pa
    let nslab = 16;
    let mut jobs = Vec::new();
    for &sb in &[1.0, -1.0] {
        for rel in 0..3 {
            for s in 0..nslab {
                let lo = pfar + (pd - pfar) * s as f64 / nslab as f64;
                let hi = pfar + (pd - pfar) * (s + 1) as f64 / nslab as f64;
                jobs.push((sb, rel, lo, hi));
            }
        }
    }
    let jobs = Mutex::new(jobs);
    let res = Mutex::new(std::collections::BTreeMap::<(i32, usize), (u64, u64, u64, u64, u32)>::new());
    std::thread::scope(|sc| {
        for _ in 0..4 {
            sc.spawn(|| loop {
                let job = jobs.lock().unwrap().pop();
                let (sb, rel, lo, hi) = match job {
                    Some(j) => j,
                    None => break,
                };
                let mut st = Stats::default();
                bnb(&m, sb, rel, I::new(lo, hi), I::new(pfar, pe), minw, &mut st);
                und.fetch_add(st.undecided.len() as u64, Ordering::SeqCst);
                let mut r = res.lock().unwrap();
                let e = r.entry((sb as i32, rel)).or_insert((0, 0, 0, 0, 0));
                e.0 += st.general;
                e.1 += st.disc;
                e.2 += st.outside;
                e.3 += st.undecided.len() as u64;
                e.4 = e.4.max(st.maxdepth);
                let mut t = total.lock().unwrap();
                for (pa, pb) in st.undecided.iter().take(5) {
                    t.push(format!("  UNDECIDED b on {} rel {}: pa in [{:.10}, {:.10}] pb in [{:.10}, {:.10}]", if sb > 0.0 { "A" } else { "B" }, rel, pa.lo, pa.hi, pb.lo, pb.hi));
                }
            });
        }
    });
    let r = res.lock().unwrap();
    let names = ["side, Q left of a->b", "side, Q right of a->b", "diagonal"];
    for (&(sb, rel), v) in r.iter() {
        println!("  a on A, b on {}, {}: discarded by (G) {}, by (D) {}, outside pb >= pa {}, UNDECIDED {}, max depth {}", if sb > 0 { "A" } else { "B" }, names[rel], v.0, v.1, v.2, v.3, v.4);
    }
    for l in total.lock().unwrap().iter() {
        println!("{}", l);
    }
    und.load(Ordering::SeqCst)
}

fn main() {
    validate();
    let (c, k, pfar, pe, plaw, xd) = (0.5, 4.0, -0.82, 3.0, -1.0, 0.01);
    let m = Model::new(c, k, pfar, pe, plaw);
    println!();
    println!("MAIN RUN: c = {}, k = {}, x(p) = exp(-2k sinh(c p)); explicit arms {} <= p <= {}; F = [0 <= x <= {:.6e}] (upper bound of x(PE))", c, k, pfar, pe, m.epsf);
    // facts used by the note
    let xfar = m.x_pt(pfar);
    println!("  x(PFAR) in [{:.6}, {:.6}]: r(PFAR) >= {:.6} (the note needs r(PFAR) > sqrt2 (1 + 2 sqrt2) = 5.4143)", xfar.lo, xfar.hi, (I::p(1.0) + xfar).isqrt().lo);
    assert!((I::p(1.0) + xfar).isqrt().lo > 5.4143);
    // pd: x(pd) < xd
    let pd = 1.097;
    let xpd = m.x_pt(pd);
    println!("  x({}) in [{:.8}, {:.8}] < XD = {}: every point of an arm with x >= XD has p <= {}", pd, xpd.lo, xpd.hi, xd, pd);
    assert!(xpd.hi < xd);
    assert!(m.epsf < 1e-7);
    let u = run(&m, pd, 1e-9, true);
    // facts for the global reduction (note, section 4): outward tangent direction of A over -1 <= p <= 0
    let mut lo = f64::INFINITY;
    let mut hi = f64::NEG_INFINITY;
    let half_pi = PI_I * I::p(0.5);
    for i in 0..2000 {
        let p = I::new(-1.0 + i as f64 / 2000.0, -1.0 + (i + 1) as f64 / 2000.0);
        let d = p - half_pi + i_atan(m.slope(p));
        lo = lo.min(d.lo);
        hi = hi.max(d.hi);
    }
    let p1 = I::p(-1.0);
    let psi = p1 - half_pi + i_atan(m.slope(p1));
    let x1 = m.x_pt(-1.0);
    let r1 = (I::p(1.0) + x1).isqrt();
    let (sd, _) = i_sin_cos(p1 - psi);
    let off = r1 * sd;
    println!("  CERTIFIED cone facts: the outward tangent direction of A(p), -1 <= p <= 0, has angle in [{:.6}, {:.6}]; leg direction psi = direction at p = -1 in [{:.9}, {:.9}]; r(-1) in [{:.6}, {:.6}]; leg offset r(-1) sin(-1 - psi) in [{:.6}, {:.6}]; pi/2 > {:.6}", lo, hi, psi.lo, psi.hi, r1.lo, r1.hi, off.lo, off.hi, half_pi.lo);
    assert!(lo > -1.47 && hi < 0.0 && half_pi.lo > 1.5707);
    if u == 0 {
        println!("RESULT (CERTIFIED): no square with a = A(pa), x(a) >= {}, pa >= {}, b on E with pa <= pb <= {}, and both other corners in E or F with x <= x(a). All boxes discarded.", xd, pfar, pe);
    } else {
        println!("RESULT: UNDECIDED ({} boxes of width < 1e-9 not discarded). Nothing is claimed.", u);
    }
    // extra run with a lower threshold (not needed by the note; it shows the margin)
    let pd2 = 1.58;
    let xd2 = m.x_pt(pd2);
    println!();
    println!("EXTRA RUN, threshold x(a) >= 0.001: x({}) in [{:.8}, {:.8}] < 0.001", pd2, xd2.lo, xd2.hi);
    assert!(xd2.hi < 0.001);
    let u2 = run(&m, pd2, 1e-10, true);
    if u2 == 0 {
        println!("EXTRA RESULT (CERTIFIED): the same statement with x(a) >= 0.001. All boxes discarded.");
    } else {
        println!("EXTRA RESULT: UNDECIDED ({} boxes). Nothing is claimed for the threshold 0.001.", u2);
    }
}
