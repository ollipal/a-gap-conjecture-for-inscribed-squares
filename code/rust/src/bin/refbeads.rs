// refbeads: INDEPENDENT referee program for drafts/beads-candidate-decision.md (the author's working notes, not part of this repository),
// written from the definitions, sharing no code with beads_cert.rs.
//
// Standalone (no dependencies). Build and run from code/:
//   rustc -O -o /tmp/refbeads rust/src/bin/refbeads.rs && /tmp/refbeads > results/beads/refbeads.txt
// 4 threads.
//
// OBJECTS. A "curve" is a finite union of monotone polar arms  sgn * r(p) e^{ip},  pmin <= p <= pmax,
// with q(p) = r(p)^2 strictly decreasing, plus (optionally) the thin annulus F = { 1 <= |z|^2 <= 1 + eps }.
// Laws:  Bead(c,k): q = 1 + exp(-2k sinh(c p));   Arch(a,b): r = a - b p;   Log(kappa): q = exp(-2 kappa p);
//        Inv(n): q = p^(-n), n = 1, 2.
//
// STATEMENT TESTED (main run; c = 1/2, k = 4, arms A = +, B = -, -0.82 <= p <= 3, eps >= x(3)):
//   there is no square a, b, Q1, Q2 with a = A(pa), x(a) >= 0.01, b = A(pb) or B(pb), q(b) <= q(a),
//   (a,b) a side (Q's on either side) or a diagonal, and Q1, Q2 in (arms or F) with |Q|^2 <= |a|^2.
//
// METHOD (differs from beads_cert.rs in every component).
//   Membership of a point box Q in an arm: the radius decides the parameter (q is monotone on the whole
//   arm): P = { p : q(p) in |Q|^2 }, found by bisection with certified evaluations; then Q must lie in the
//   sector between the directions e^{i P.lo} and e^{i P.hi} (two cross products and one dot product; no
//   arctangent anywhere).
//   (GEN) a box (pa, pb) is discarded if Q1 or Q2 certainly is in no arm, not in F, or above a.
//   (DEG) near pa = pb on one arm: H = hull(pa, pb), L >= length of A(H), N = bounding box of A(H) inflated
//   by 1.41422 L (it contains every third corner). If N misses F and every other arm, and the part of the
//   same arm that can meet N (decided by the radius) has tangent directions in a cone of opening < pi/2,
//   then a, b and a third corner would be three corners of a square on an arc whose chords all lie in a
//   double cone of opening < pi/2: impossible. (For the bead the arms are cut at p = -0.82; corners
//   beyond are excluded by Lemma 4.2 of the note, which the referee checked by hand.)
//   Boxes that reach the minimal width are UNDECIDED. Nothing is guessed.
// Interval arithmetic: round to nearest, then widen by one ulp on each side (next_down / next_up).
//
// VALIDATION (printed first; the program aborts if it fails):
//   V0 elementary functions against known values; the membership test on known points;
//   V1 control bead c = k = 1/2 (squares exist): squares proposed by this program's own floating-point
//      search, each certified by Krawczyk (interval Newton) here; for each certified square and each
//      choice of b the discard tests must keep every box containing it and (first two squares) the
//      branch and bound on a window must end UNDECIDED with a box meeting it;
//   V2 the same on other monotone spirals: r = p^(-1/2), r = 1/p (squares exist: Krawczyk certified
//      here). The plain Archimedean coil r = 1 - 0.02 p and two logarithmic spirals are searched too;
//      the floating-point search proposes nothing on them (unconfirmed, no claim);
//   V3 known no-square case: logarithmic spiral e^{(i - kappa) p}, kappa = 0.079 <= 1/(4 pi), one turn
//      (spirals paper, Proposition sp:LS with T = 1): the branch and bound must discard everything.
// FURTHER SECTIONS: certified constants of the note (sections 1, 4, 5); the TIP section (an explicit
// replacement of the compactness step of section 5.4, see drafts/referee-beads.md in the notes
// repository, section 5); a FLOAT search over the patterns of section 4 of the note.
// Sections marked FLOAT are floating point, unconfirmed, and conclude nothing.
// Environment (development only; the committed output was produced with none set): REFBEADS_QUICK skips
// the window branch and bound of V1; REFBEADS_ONLY_VALIDATION stops after the validation; REFBEADS_TIP
// runs the validation and the TIP section only.

use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::Mutex;

// ------------------------------------------------------------------ intervals
#[derive(Clone, Copy, Debug)]
struct Iv {
    lo: f64,
    hi: f64,
}
fn iv(lo: f64, hi: f64) -> Iv {
    assert!(lo.is_finite() && hi.is_finite() && lo <= hi, "bad interval [{}, {}]", lo, hi);
    Iv { lo, hi }
}
fn pt(x: f64) -> Iv {
    iv(x, x)
}
fn out(lo: f64, hi: f64) -> Iv {
    iv(lo.next_down(), hi.next_up())
}
impl Iv {
    fn wid(self) -> f64 {
        (self.hi - self.lo).next_up()
    }
    fn mid(self) -> f64 {
        0.5 * self.lo + 0.5 * self.hi
    }
    fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    fn sq(self) -> Iv {
        let (a, b) = (self.lo * self.lo, self.hi * self.hi);
        if self.lo >= 0.0 {
            iv(a.next_down().max(0.0), b.next_up())
        } else if self.hi <= 0.0 {
            iv(b.next_down().max(0.0), a.next_up())
        } else {
            iv(0.0, a.max(b).next_up())
        }
    }
    fn sqrt(self) -> Iv {
        assert!(self.lo >= 0.0, "sqrt of {:?}", self);
        iv(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }
    fn hull(self, o: Iv) -> Iv {
        iv(self.lo.min(o.lo), self.hi.max(o.hi))
    }
    fn meets(self, o: Iv) -> bool {
        !(self.hi < o.lo || o.hi < self.lo)
    }
    fn within(self, o: Iv) -> bool {
        o.lo < self.lo && self.hi < o.hi
    }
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
        let mut lo = c[0];
        let mut hi = c[0];
        for &v in &c[1..] {
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        out(lo, hi)
    }
}
impl Div for Iv {
    type Output = Iv;
    fn div(self, o: Iv) -> Iv {
        assert!(o.lo > 0.0 || o.hi < 0.0, "division by {:?}", o);
        let c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi];
        let mut lo = c[0];
        let mut hi = c[0];
        for &v in &c[1..] {
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        out(lo, hi)
    }
}
// pi: the f64 constant is below pi, its successor is above
fn pi_iv() -> Iv {
    iv(std::f64::consts::PI, std::f64::consts::PI.next_up())
}
// exp at a point: halve until |s| <= 1/8, Taylor of degree 16 with Lagrange remainder, square back
fn exp_pt(x: f64) -> Iv {
    assert!(x.abs() < 600.0);
    let mut s = x;
    let mut m = 0;
    while s.abs() > 0.125 {
        s *= 0.5;
        m += 1;
    }
    let si = pt(s);
    let mut term = pt(1.0);
    let mut sum = pt(1.0);
    for j in 1..=16 {
        term = term * si / pt(j as f64);
        sum = sum + term;
    }
    // |R| <= |s|^17/17! e^{|s|} <= |term_16| (1/8)/17 * 1.14
    let rem = (term.mag() * 0.125 / 17.0 * 1.2).next_up() + f64::MIN_POSITIVE;
    let mut e = sum + iv(-rem, rem);
    for _ in 0..m {
        e = e.sq();
    }
    iv(e.lo.max(0.0), e.hi)
}
fn exp_iv(x: Iv) -> Iv {
    iv(exp_pt(x.lo).lo, exp_pt(x.hi).hi)
}
fn sinh_pt(x: f64) -> Iv {
    (exp_pt(x) - exp_pt(-x)) * pt(0.5)
}
fn sinh_iv(x: Iv) -> Iv {
    iv(sinh_pt(x.lo).lo, sinh_pt(x.hi).hi)
}
fn cosh_pt(x: f64) -> Iv {
    let c = (exp_pt(x) + exp_pt(-x)) * pt(0.5);
    iv(c.lo.max(1.0), c.hi.max(1.0))
}
fn cosh_iv(x: Iv) -> Iv {
    let (a, b) = (cosh_pt(x.lo), cosh_pt(x.hi));
    let lo = if x.lo <= 0.0 && x.hi >= 0.0 { 1.0 } else { a.lo.min(b.lo) };
    iv(lo, a.hi.max(b.hi))
}
// (sin x, cos x) at a point: reduce modulo 2 pi, divide by 8, Taylor, three doublings
fn sincos_pt(x: f64) -> (Iv, Iv) {
    let two_pi = pt(2.0) * pi_iv();
    let k = (x / (2.0 * std::f64::consts::PI)).round();
    let y = pt(x) - pt(k) * two_pi;
    assert!(y.mag() < 3.3);
    let z = y * pt(0.125);
    let z2 = z.sq();
    let zm = z.mag();
    // sin z = sum_{j<=10} (-1)^j z^(2j+1)/(2j+1)!, remainder <= |z|^23/23!
    let mut term = z;
    let mut s = z;
    for j in 1..=10 {
        term = -(term * z2) / pt(((2 * j) * (2 * j + 1)) as f64);
        s = s + term;
    }
    let rs = (term.mag() * zm * zm).next_up() + f64::MIN_POSITIVE;
    let mut s = s + iv(-rs, rs);
    let mut term = pt(1.0);
    let mut c = pt(1.0);
    for j in 1..=10 {
        term = -(term * z2) / pt(((2 * j - 1) * (2 * j)) as f64);
        c = c + term;
    }
    let rc = (term.mag() * zm * zm).next_up() + f64::MIN_POSITIVE;
    let mut c = c + iv(-rc, rc);
    for _ in 0..3 {
        let s2 = pt(2.0) * s * c;
        let c2 = pt(1.0) - pt(2.0) * s.sq();
        s = s2;
        c = c2;
    }
    (clamp1(s), clamp1(c))
}
fn clamp1(x: Iv) -> Iv {
    iv(x.lo.max(-1.0), x.hi.min(1.0))
}
// sin, cos are 1-Lipschitz
fn sincos_iv(x: Iv) -> (Iv, Iv) {
    let m = x.mid();
    let r = ((m - x.lo).max(x.hi - m)).next_up();
    let (s, c) = sincos_pt(m);
    let e = iv(-r, r);
    (clamp1(s + e), clamp1(c + e))
}

// ------------------------------------------------------------------ laws, arms, curves
#[derive(Clone, Copy, Debug)]
enum Law {
    Bead(f64, f64), // c, k
    Arch(f64, f64), // a, b
    Log(f64),       // kappa
    Inv(u32),       // q = p^(-n), n = 1 or 2 (p > 0)
}
impl Law {
    // x(p) = q - 1 for the bead
    fn bead_x_iv(c: f64, k: f64, p: Iv) -> Iv {
        // decreasing in p
        let f = |t: f64| exp_iv(-(pt(2.0) * pt(k) * sinh_iv(pt(c) * pt(t))));
        iv(f(p.hi).lo, f(p.lo).hi)
    }
    fn q_pt(&self, p: f64) -> Iv {
        self.q_iv(pt(p))
    }
    // range of q = r^2 over p (q decreasing)
    fn q_iv(&self, p: Iv) -> Iv {
        match *self {
            Law::Bead(c, k) => pt(1.0) + Law::bead_x_iv(c, k, p),
            Law::Arch(a, b) => {
                let r = pt(a) - pt(b) * p;
                assert!(r.lo > 0.0);
                r.sq()
            }
            Law::Log(kap) => {
                let f = |t: f64| exp_iv(-(pt(2.0) * pt(kap) * pt(t)));
                iv(f(p.hi).lo, f(p.lo).hi)
            }
            Law::Inv(n) => {
                assert!(p.lo > 0.0);
                if n == 1 { pt(1.0) / p } else { pt(1.0) / p.sq() }
            }
        }
    }
    // enclosure of dq/dp over p
    fn dq_iv(&self, p: Iv) -> Iv {
        match *self {
            Law::Bead(c, k) => -(pt(2.0) * pt(k) * pt(c) * cosh_iv(pt(c) * p) * Law::bead_x_iv(c, k, p)),
            Law::Arch(a, b) => -(pt(2.0) * pt(b) * (pt(a) - pt(b) * p)),
            Law::Log(kap) => -(pt(2.0) * pt(kap) * self.q_iv(p)),
            Law::Inv(n) => {
                if n == 1 { -(pt(1.0) / p.sq()) } else { -(pt(2.0) / (p.sq() * p)) }
            }
        }
    }
    fn qf(&self, p: f64) -> f64 {
        match *self {
            Law::Bead(c, k) => 1.0 + (-2.0 * k * (c * p).sinh()).exp(),
            Law::Arch(a, b) => (a - b * p) * (a - b * p),
            Law::Log(kap) => (-2.0 * kap * p).exp(),
            Law::Inv(n) => if n == 1 { 1.0 / p } else { 1.0 / (p * p) },
        }
    }
    fn dqf(&self, p: f64) -> f64 {
        match *self {
            Law::Bead(c, k) => -2.0 * k * c * (c * p).cosh() * (-2.0 * k * (c * p).sinh()).exp(),
            Law::Arch(a, b) => -2.0 * b * (a - b * p),
            Law::Log(kap) => -2.0 * kap * (-2.0 * kap * p).exp(),
            Law::Inv(n) => if n == 1 { -1.0 / (p * p) } else { -2.0 / (p * p * p) },
        }
    }
}
#[derive(Clone, Copy, Debug)]
struct Arm {
    law: Law,
    sgn: f64,
    pmin: f64,
    pmax: f64,
}
type P2 = (Iv, Iv);
impl Arm {
    fn point(&self, p: Iv) -> P2 {
        let r = self.law.q_iv(p).sqrt();
        let (s, c) = sincos_iv(p);
        let g = pt(self.sgn);
        (g * r * c, g * r * s)
    }
    fn deriv(&self, p: Iv) -> P2 {
        let r = self.law.q_iv(p).sqrt();
        let rp = self.law.dq_iv(p) / (pt(2.0) * r);
        let (s, c) = sincos_iv(p);
        let g = pt(self.sgn);
        (g * (rp * c - r * s), g * (rp * s + r * c))
    }
    // parameters p in [pmin, pmax] with q(p) possibly in qq (superset), by certified bisection
    fn inv_q(&self, qq: Iv) -> Option<Iv> {
        let above = |p: f64| self.law.q_pt(p).lo > qq.hi; // certainly q(p) > qq
        let below = |p: f64| self.law.q_pt(p).hi < qq.lo; // certainly q(p) < qq
        if above(self.pmax) || below(self.pmin) {
            return None;
        }
        let lo = if !above(self.pmin) {
            self.pmin
        } else {
            let (mut l, mut h) = (self.pmin, self.pmax);
            for _ in 0..48 {
                let m = 0.5 * (l + h);
                if above(m) {
                    l = m;
                } else {
                    h = m;
                }
            }
            l
        };
        let hi = if !below(self.pmax) {
            self.pmax
        } else {
            let (mut l, mut h) = (self.pmin, self.pmax);
            for _ in 0..48 {
                let m = 0.5 * (l + h);
                if below(m) {
                    h = m;
                } else {
                    l = m;
                }
            }
            h
        };
        if lo > hi {
            return None;
        }
        Some(iv(lo, hi))
    }
    // false = the box q certainly contains no point of this arm
    fn possible(&self, q: P2, qq: Iv) -> bool {
        let p = match self.inv_q(qq) {
            Some(p) => p,
            None => return false,
        };
        if p.wid() >= 3.0 {
            return true;
        }
        let (s1, c1) = sincos_pt(p.lo);
        let (s2, c2) = sincos_pt(p.hi);
        let g = pt(self.sgn);
        let (x, y) = (g * q.0, g * q.1);
        // a point rho e^{ip}, p in [p.lo, p.hi] (length < pi), has cross(e1, .) >= 0 and cross(., e2) >= 0
        if (c1 * y - s1 * x).hi < 0.0 {
            return false;
        }
        if (x * s2 - y * c2).hi < 0.0 {
            return false;
        }
        // and it is within pi/2 of the middle direction (needed numerically: for a narrow p the two
        // half-planes above nearly share their boundary line, and the antipodal ray is not rejected by them)
        let (sm, cm) = sincos_pt(p.mid());
        if (x * cm + y * sm).hi < 0.0 {
            return false;
        }
        true
    }
}
#[derive(Clone)]
struct Curve {
    arms: Vec<Arm>,
    feps: Option<f64>, // thin annulus 1 <= q <= 1 + feps
}
fn norm2(q: P2) -> Iv {
    q.0.sq() + q.1.sq()
}
impl Curve {
    // false = q is certainly not a point of the curve with |q|^2 <= qa_hi
    fn feasible(&self, q: P2, qa_hi: f64) -> bool {
        let qq = norm2(q);
        if qq.lo > qa_hi {
            return false;
        }
        if let Some(e) = self.feps {
            if qq.hi < 1.0 {
                return false; // inside the limit circle: no point of the bead
            }
            if qq.lo <= (1.0 + e).next_up() {
                return true;
            }
        }
        self.arms.iter().any(|a| a.possible(q, qq))
    }
}
// the two other corners. rel 0: side, Q's on the left of a->b; 1: right; 2: (a, b) a diagonal
fn rest(a: P2, b: P2, rel: usize) -> (P2, P2) {
    let d = (b.0 - a.0, b.1 - a.1);
    let h = pt(0.5);
    match rel {
        0 => ((a.0 - d.1, a.1 + d.0), (b.0 - d.1, b.1 + d.0)),
        1 => ((a.0 + d.1, a.1 - d.0), (b.0 + d.1, b.1 - d.0)),
        _ => {
            let m = ((a.0 + b.0) * h, (a.1 + b.1) * h);
            ((m.0 - d.1 * h, m.1 + d.0 * h), (m.0 + d.1 * h, m.1 - d.0 * h))
        }
    }
}
fn disc_gen(cv: &Curve, ia: usize, ib: usize, rel: usize, pa: Iv, pb: Iv) -> bool {
    let a = cv.arms[ia].point(pa);
    let b = cv.arms[ib].point(pb);
    let qa_hi = cv.arms[ia].law.q_pt(pa.lo).hi;
    let (q1, q2) = rest(a, b, rel);
    !cv.feasible(q1, qa_hi) || !cv.feasible(q2, qa_hi)
}
fn disc_deg(cv: &Curve, ia: usize, pa: Iv, pb: Iv) -> bool {
    let arm = cv.arms[ia];
    let h = pa.hull(pb);
    if h.wid() > 0.5 {
        return false;
    }
    let q = arm.law.q_iv(h);
    let r = q.sqrt();
    let rp = arm.law.dq_iv(h) / (pt(2.0) * r);
    let speed = (rp.sq() + q).sqrt();
    let len = (pt(speed.hi) * pt(h.wid())).hi; // length of A(H) >= |a - b|
    let d = (pt(1.41422) * pt(len)).hi; // > sqrt2 * len
    let c = arm.point(h);
    let e = iv(-d, d);
    let n = (c.0 + e, c.1 + e);
    let qn = norm2(n);
    if let Some(eps) = cv.feps {
        if !(qn.lo > (1.0 + eps).next_up()) {
            return false;
        }
    }
    for (j, o) in cv.arms.iter().enumerate() {
        if j != ia && o.possible(n, qn) {
            return false;
        }
    }
    let pn = match arm.inv_q(qn) {
        Some(p) => p,
        None => return false,
    };
    if pn.wid() > 1.0 {
        return false;
    }
    // tangent direction of the arm = p + pi/2 + atan(sl), sl = -q'/(2q); atan is 1-Lipschitz
    let sl = -(arm.law.dq_iv(pn) / (pt(2.0) * arm.law.q_iv(pn)));
    let cone = (pt(pn.wid()) + pt(sl.wid())).hi;
    cone < 1.5707
}
#[derive(Default, Clone)]
struct Stats {
    r#gen: u64,
    deg: u64,
    outside: u64,
    und: Vec<(Iv, Iv)>,
    depth: u32,
}
fn bnb(cv: &Curve, ia: usize, ib: usize, rel: usize, pa0: Iv, pb0: Iv, minw: f64, cap: usize, st: &mut Stats) {
    let mut stack = vec![(pa0, pb0, 0u32)];
    let (la, lb) = (cv.arms[ia].law, cv.arms[ib].law);
    while let Some((pa, pb, dep)) = stack.pop() {
        st.depth = st.depth.max(dep);
        // a is the outermost corner: q(b) <= q(a)
        if lb.q_iv(pb).lo > la.q_iv(pa).hi {
            st.outside += 1;
            continue;
        }
        if ia == ib && disc_deg(cv, ia, pa, pb) {
            st.deg += 1;
            continue;
        }
        if disc_gen(cv, ia, ib, rel, pa, pb) {
            st.r#gen += 1;
            continue;
        }
        if (pa.hi - pa.lo).max(pb.hi - pb.lo) < minw {
            st.und.push((pa, pb));
            if st.und.len() >= cap {
                return;
            }
            continue;
        }
        if pa.hi - pa.lo >= pb.hi - pb.lo {
            let m = pa.mid();
            stack.push((iv(pa.lo, m), pb, dep + 1));
            stack.push((iv(m, pa.hi), pb, dep + 1));
        } else {
            let m = pb.mid();
            stack.push((pa, iv(pb.lo, m), dep + 1));
            stack.push((pa, iv(m, pb.hi), dep + 1));
        }
    }
}
// full region: a on arm ia with pa in pa_rng, b on any arm, all relations; 4 threads
fn run_full(cv: &Curve, ia: usize, pa_rng: Iv, minw: f64, nslab: usize) -> u64 {
    let mut jobs = Vec::new();
    for ib in 0..cv.arms.len() {
        for rel in 0..3 {
            for s in 0..nslab {
                let lo = pa_rng.lo + (pa_rng.hi - pa_rng.lo) * s as f64 / nslab as f64;
                let hi = if s + 1 == nslab { pa_rng.hi } else { pa_rng.lo + (pa_rng.hi - pa_rng.lo) * (s + 1) as f64 / nslab as f64 };
                jobs.push((ib, rel, lo, hi));
            }
        }
    }
    let jobs = Mutex::new(jobs);
    let res = Mutex::new(std::collections::BTreeMap::<(usize, usize), Stats>::new());
    std::thread::scope(|sc| {
        for _ in 0..4 {
            sc.spawn(|| loop {
                let job = jobs.lock().unwrap().pop();
                let (ib, rel, lo, hi) = match job {
                    Some(j) => j,
                    None => break,
                };
                let mut st = Stats::default();
                bnb(cv, ia, ib, rel, iv(lo, hi), iv(cv.arms[ib].pmin, cv.arms[ib].pmax), minw, 1000, &mut st);
                let mut r = res.lock().unwrap();
                let e = r.entry((ib, rel)).or_default();
                e.r#gen += st.r#gen;
                e.deg += st.deg;
                e.outside += st.outside;
                e.depth = e.depth.max(st.depth);
                e.und.extend(st.und);
            });
        }
    });
    let names = ["side, Q left of a->b ", "side, Q right of a->b", "diagonal             "];
    let r = res.lock().unwrap();
    let mut und = 0u64;
    let (mut tg, mut td, mut to) = (0u64, 0u64, 0u64);
    for (&(ib, rel), st) in r.iter() {
        println!(
            "  b on arm {} ({}), {}: discarded (GEN) {:>8}, (DEG) {:>6}, b above a {:>6}, UNDECIDED {}, max depth {}",
            ib,
            if cv.arms[ib].sgn > 0.0 { "+" } else { "-" },
            names[rel],
            st.r#gen,
            st.deg,
            st.outside,
            st.und.len(),
            st.depth
        );
        for (pa, pb) in st.und.iter().take(3) {
            println!("     UNDECIDED pa in [{:.12}, {:.12}], pb in [{:.12}, {:.12}]", pa.lo, pa.hi, pb.lo, pb.hi);
        }
        und += st.und.len() as u64;
        tg += st.r#gen;
        td += st.deg;
        to += st.outside;
    }
    println!("  TOTAL: (GEN) {}, (DEG) {}, b above a {}, UNDECIDED {}", tg, td, to, und);
    und
}

// ------------------------------------------------------------------ Krawczyk on arms
// corners c0..c3 in cyclic order, c3 = c0 + sig J(c1 - c0), c2 = c1 + sig J(c1 - c0), J(v) = (-vy, vx)
fn sys(arms: &[Arm; 4], sig: f64, p: [Iv; 4]) -> ([Iv; 4], [[Iv; 4]; 4]) {
    let c: Vec<P2> = (0..4).map(|i| arms[i].point(p[i])).collect();
    let d: Vec<P2> = (0..4).map(|i| arms[i].deriv(p[i])).collect();
    let g = pt(sig);
    let v = (c[1].0 - c[0].0, c[1].1 - c[0].1);
    let jv = (-(g * v.1), g * v.0);
    let f = [c[3].0 - c[0].0 - jv.0, c[3].1 - c[0].1 - jv.1, c[2].0 - c[1].0 - jv.0, c[2].1 - c[1].1 - jv.1];
    let z = pt(0.0);
    // sig J c' = (-sig c'y, sig c'x)
    let j0 = (-(g * d[0].1), g * d[0].0);
    let j1 = (-(g * d[1].1), g * d[1].0);
    let jac = [
        [-d[0].0 + j0.0, -j1.0, z, d[3].0],
        [-d[0].1 + j0.1, -j1.1, z, d[3].1],
        [j0.0, -d[1].0 - j1.0, d[2].0, z],
        [j0.1, -d[1].1 - j1.1, d[2].1, z],
    ];
    (f, jac)
}
fn solve4(a: [[f64; 4]; 4]) -> Option<[[f64; 4]; 4]> {
    let mut m = [[0.0f64; 8]; 4];
    for i in 0..4 {
        m[i][..4].copy_from_slice(&a[i]);
        m[i][4 + i] = 1.0;
    }
    for col in 0..4 {
        let mut piv = col;
        for r in col + 1..4 {
            if m[r][col].abs() > m[piv][col].abs() {
                piv = r;
            }
        }
        if m[piv][col].abs() < 1e-300 {
            return None;
        }
        m.swap(col, piv);
        let dv = m[col][col];
        for j in 0..8 {
            m[col][j] /= dv;
        }
        for r in 0..4 {
            if r != col {
                let f = m[r][col];
                if f != 0.0 {
                    for j in 0..8 {
                        m[r][j] -= f * m[col][j];
                    }
                }
            }
        }
    }
    let mut o = [[0.0; 4]; 4];
    for i in 0..4 {
        o[i].copy_from_slice(&m[i][4..]);
    }
    Some(o)
}
// Some(box) if the Krawczyk operator maps the box of radius rad about p into its interior
fn krawczyk(arms: &[Arm; 4], sig: f64, p: [f64; 4], rad: f64) -> Option<[Iv; 4]> {
    let pm = [pt(p[0]), pt(p[1]), pt(p[2]), pt(p[3])];
    let bx = [iv(p[0] - rad, p[0] + rad), iv(p[1] - rad, p[1] + rad), iv(p[2] - rad, p[2] + rad), iv(p[3] - rad, p[3] + rad)];
    for i in 0..4 {
        if bx[i].lo < arms[i].pmin || bx[i].hi > arms[i].pmax {
            return None;
        }
    }
    let (fm, jm) = sys(arms, sig, pm);
    let (_, jb) = sys(arms, sig, bx);
    let mut a = [[0.0; 4]; 4];
    for i in 0..4 {
        for l in 0..4 {
            a[i][l] = jm[i][l].mid();
        }
    }
    let y = solve4(a)?;
    let mut k = [pt(0.0); 4];
    for i in 0..4 {
        let mut acc = pm[i];
        for l in 0..4 {
            acc = acc - pt(y[i][l]) * fm[l];
        }
        for l in 0..4 {
            let mut e = if i == l { pt(1.0) } else { pt(0.0) };
            for q in 0..4 {
                e = e - pt(y[i][q]) * jb[q][l];
            }
            acc = acc + e * (bx[l] - pm[l]);
        }
        k[i] = acc;
    }
    if (0..4).all(|i| k[i].within(bx[i])) {
        Some(k)
    } else {
        None
    }
}

// ------------------------------------------------------------------ FLOAT: pieces, search, Newton
#[derive(Clone, Copy)]
struct Geom {
    ux: f64,
    uy: f64,
    delta: f64,
    tj: f64,
}
#[derive(Clone, Copy)]
enum Kind {
    ArmK(Law),
    Tail(Geom), // leg + S-bend + axis: sgn (t u + y(t) v), t >= tj
}
#[derive(Clone, Copy)]
struct Piece {
    kind: Kind,
    sgn: f64,
    lo: f64,
    hi: f64,
    cx: f64,
    cy: f64,
    sc: f64,
    name: &'static str,
}
fn tail_y(g: &Geom, t: f64) -> (f64, f64) {
    if t <= 10.0 {
        (g.delta, 0.0)
    } else if t < 90.0 {
        let s = (t - 10.0) / 80.0;
        (g.delta * (1.0 - (3.0 * s * s - 2.0 * s * s * s)), -g.delta * (6.0 * s - 6.0 * s * s) / 80.0)
    } else {
        (0.0, 0.0)
    }
}
impl Piece {
    fn eval(&self, t: f64) -> (f64, f64, f64, f64) {
        match self.kind {
            Kind::ArmK(law) => {
                let q = law.qf(t);
                let r = q.sqrt();
                let rp = law.dqf(t) / (2.0 * r);
                let (s, c) = t.sin_cos();
                let k = self.sgn * self.sc;
                (self.cx + k * r * c, self.cy + k * r * s, k * (rp * c - r * s), k * (rp * s + r * c))
            }
            Kind::Tail(g) => {
                let (y, yp) = tail_y(&g, t);
                let k = self.sgn * self.sc;
                (self.cx + k * (t * g.ux - y * g.uy), self.cy + k * (t * g.uy + y * g.ux), k * (g.ux - yp * g.uy), k * (g.uy + yp * g.ux))
            }
        }
    }
    // approximate distance from (x, y) to the piece (an upper bound up to a moderate factor), and the parameter
    fn near(&self, x: f64, y: f64) -> (f64, f64) {
        let k = self.sgn * self.sc;
        let (wx, wy) = ((x - self.cx) / k, (y - self.cy) / k);
        match self.kind {
            Kind::ArmK(law) => {
                let rho = (wx * wx + wy * wy).sqrt();
                let th = wy.atan2(wx);
                let mut best = (f64::INFINITY, self.lo);
                for j in -3..=3 {
                    let p = th + 2.0 * std::f64::consts::PI * j as f64;
                    if p >= self.lo && p <= self.hi {
                        let d = (rho - law.qf(p).sqrt()).abs() * self.sc;
                        if d < best.0 {
                            best = (d, p);
                        }
                    }
                }
                for &p in &[self.lo, self.hi] {
                    let (ex, ey, _, _) = self.eval(p);
                    let d = ((x - ex).powi(2) + (y - ey).powi(2)).sqrt();
                    if d < best.0 {
                        best = (d, p);
                    }
                }
                best
            }
            Kind::Tail(g) => {
                let t = wx * g.ux + wy * g.uy;
                let yv = -wx * g.uy + wy * g.ux;
                let tc = t.max(self.lo).min(self.hi);
                let (yy, _) = tail_y(&g, tc);
                ((((t - tc).powi(2) + (yv - yy).powi(2)).sqrt()) * self.sc, tc)
            }
        }
    }
}
// Newton for c3 = c0 + sig J(c1 - c0), c2 = c1 + sig J(c1 - c0)
fn newton(pc: &[Piece; 4], sig: f64, p0: [f64; 4]) -> Option<([f64; 4], f64)> {
    let mut p = p0;
    let mut last = f64::INFINITY;
    for _ in 0..40 {
        let e: Vec<(f64, f64, f64, f64)> = (0..4).map(|i| pc[i].eval(p[i])).collect();
        let v = (e[1].0 - e[0].0, e[1].1 - e[0].1);
        let jv = (-sig * v.1, sig * v.0);
        let f = [e[3].0 - e[0].0 - jv.0, e[3].1 - e[0].1 - jv.1, e[2].0 - e[1].0 - jv.0, e[2].1 - e[1].1 - jv.1];
        let side = (v.0 * v.0 + v.1 * v.1).sqrt();
        let res = f.iter().map(|t| t.abs()).fold(0.0, f64::max);
        last = res / side.max(1e-300);
        if last < 1e-13 {
            break;
        }
        let j0 = (-sig * e[0].3, sig * e[0].2);
        let j1 = (-sig * e[1].3, sig * e[1].2);
        let jac = [
            [-e[0].2 + j0.0, -j1.0, 0.0, e[3].2],
            [-e[0].3 + j0.1, -j1.1, 0.0, e[3].3],
            [j0.0, -e[1].2 - j1.0, e[2].2, 0.0],
            [j0.1, -e[1].3 - j1.1, e[2].3, 0.0],
        ];
        let y = solve4(jac)?;
        for i in 0..4 {
            let mut s = 0.0;
            for l in 0..4 {
                s += y[i][l] * f[l];
            }
            p[i] -= s;
            if !p[i].is_finite() {
                return None;
            }
            // stay near the piece
            let span = pc[i].hi - pc[i].lo;
            if p[i] < pc[i].lo - 0.2 * span || p[i] > pc[i].hi + 0.2 * span {
                return None;
            }
        }
    }
    if last < 1e-11 {
        Some((p, last))
    } else {
        None
    }
}
#[derive(Clone)]
struct Sol {
    pieces: [usize; 4],
    p: [f64; 4],
    sig: f64,
    side: f64,
    pts: [(f64, f64); 4],
}
struct Sample {
    piece: usize,
    t: f64,
    x: f64,
    y: f64,
    h: f64,
}
fn make_samples(pcs: &[Piece], params: &[Vec<f64>]) -> Vec<Sample> {
    let mut v = Vec::new();
    for (i, ts) in params.iter().enumerate() {
        let pts: Vec<(f64, f64)> = ts.iter().map(|&t| { let e = pcs[i].eval(t); (e.0, e.1) }).collect();
        for j in 0..ts.len() {
            let mut h: f64 = 0.0;
            if j > 0 {
                h = h.max(((pts[j].0 - pts[j - 1].0).powi(2) + (pts[j].1 - pts[j - 1].1).powi(2)).sqrt());
            }
            if j + 1 < ts.len() {
                h = h.max(((pts[j].0 - pts[j + 1].0).powi(2) + (pts[j].1 - pts[j + 1].1).powi(2)).sqrt());
            }
            v.push(Sample { piece: i, t: ts[j], x: pts[j].0, y: pts[j].1, h });
        }
    }
    v
}
// all pairs of samples (a, b), three relations; candidates refined by Newton. FLOAT.
fn float_search(pcs: &[Piece], sm: &[Sample]) -> (Vec<Sol>, u64) {
    let n = sm.len();
    let sols = Mutex::new(Vec::<Sol>::new());
    let ncand = Mutex::new(0u64);
    let next = Mutex::new(0usize);
    std::thread::scope(|sc| {
        for _ in 0..4 {
            sc.spawn(|| {
                let mut local: Vec<Sol> = Vec::new();
                let mut cand = 0u64;
                loop {
                    let i = {
                        let mut g = next.lock().unwrap();
                        let i = *g;
                        *g += 1;
                        i
                    };
                    if i >= n {
                        break;
                    }
                    let a = &sm[i];
                    for j in 0..n {
                        if j == i {
                            continue;
                        }
                        let b = &sm[j];
                        let (dx, dy) = (b.x - a.x, b.y - a.y);
                        let dist = (dx * dx + dy * dy).sqrt();
                        let hs = a.h + b.h;
                        if dist < 6.0 * hs {
                            continue;
                        }
                        let tol = 2.5 * hs;
                        // rel 0: left of a->b (the other orientation comes with the pair (b, a)); rel 2: diagonal, only i < j
                        for rel in [0usize, 2] {
                            if rel == 2 && j < i {
                                continue;
                            }
                            let (q1, q2) = if rel == 0 {
                                ((a.x - dy, a.y + dx), (b.x - dy, b.y + dx))
                            } else {
                                let (mx, my) = (0.5 * (a.x + b.x), 0.5 * (a.y + b.y));
                                ((mx - 0.5 * dy, my + 0.5 * dx), (mx + 0.5 * dy, my - 0.5 * dx))
                            };
                            let mut ok = true;
                            let mut who = [(0usize, 0.0f64); 2];
                            for (kq, q) in [q1, q2].iter().enumerate() {
                                let mut best = (f64::INFINITY, 0usize, 0.0);
                                for (ip, pc) in pcs.iter().enumerate() {
                                    let (d, t) = pc.near(q.0, q.1);
                                    if d < best.0 {
                                        best = (d, ip, t);
                                    }
                                }
                                if best.0 > tol {
                                    ok = false;
                                    break;
                                }
                                who[kq] = (best.1, best.2);
                            }
                            if !ok {
                                continue;
                            }
                            cand += 1;
                            // cyclic order: rel 0: a, b, Q2, Q1 with sig = +1; rel 2: a, Q2, b, Q1 (Q2 = a + ..., sig = +1)
                            let (pc4, p4) = if rel == 0 {
                                ([pcs[a.piece], pcs[b.piece], pcs[who[1].0], pcs[who[0].0]], [a.t, b.t, who[1].1, who[0].1])
                            } else {
                                ([pcs[a.piece], pcs[who[1].0], pcs[b.piece], pcs[who[0].0]], [a.t, who[1].1, b.t, who[0].1])
                            };
                            let idx = if rel == 0 { [a.piece, b.piece, who[1].0, who[0].0] } else { [a.piece, who[1].0, b.piece, who[0].0] };
                            if let Some((p, _)) = newton(&pc4, 1.0, p4) {
                                let mut pts = [(0.0, 0.0); 4];
                                let mut inr = true;
                                for q in 0..4 {
                                    let e = pc4[q].eval(p[q]);
                                    pts[q] = (e.0, e.1);
                                    if p[q] < pc4[q].lo - 1e-12 || p[q] > pc4[q].hi + 1e-12 {
                                        inr = false;
                                    }
                                }
                                let side = ((pts[1].0 - pts[0].0).powi(2) + (pts[1].1 - pts[0].1).powi(2)).sqrt();
                                let scale = pc4.iter().map(|p| p.sc).fold(f64::INFINITY, f64::min);
                                if inr && side > 1e-7 * scale {
                                    local.push(Sol { pieces: idx, p, sig: 1.0, side, pts });
                                }
                            }
                        }
                    }
                }
                sols.lock().unwrap().extend(local);
                *ncand.lock().unwrap() += cand;
            });
        }
    });
    // dedupe: same set of corners
    let mut all = sols.into_inner().unwrap();
    // deterministic order (the threads finish in any order)
    all.sort_by(|a, b| (a.pieces, a.p).partial_cmp(&(b.pieces, b.p)).unwrap());
    let mut uniq: Vec<Sol> = Vec::new();
    for s in all {
        let mut key: Vec<(f64, f64)> = s.pts.to_vec();
        key.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let dup = uniq.iter().any(|u| {
            let mut k2: Vec<(f64, f64)> = u.pts.to_vec();
            k2.sort_by(|a, b| a.partial_cmp(b).unwrap());
            key.iter().zip(k2.iter()).all(|(a, b)| (a.0 - b.0).abs() < 1e-7 * s.side.max(1e-9) + 1e-12 && (a.1 - b.1).abs() < 1e-7 * s.side.max(1e-9) + 1e-12)
        });
        if !dup {
            uniq.push(s);
        }
    }
    (uniq, ncand.into_inner().unwrap())
}
fn lin(lo: f64, hi: f64, n: usize) -> Vec<f64> {
    (0..n).map(|i| lo + (hi - lo) * i as f64 / (n - 1) as f64).collect()
}
// graded samples on [lo, hi]: step = al * max(min(t, (hi - t) + fl), 1e-9) (fl = infinity: no refinement at hi)
fn graded(lo: f64, hi: f64, al: f64, fl: f64) -> Vec<f64> {
    let mut v = vec![lo];
    let mut t = lo;
    while t < hi {
        let st = al * t.max(1.0).min(hi - t + fl);
        t += st.max(1e-9);
        v.push(t.min(hi));
    }
    v
}

// ------------------------------------------------------------------ validation on a control curve
// float search on arms, Krawczyk for every proposal, then the retention tests. Returns the number certified.
fn control(name: &str, cv: &Curve, nsamp: usize, max_windows: usize) -> usize {
    let pcs: Vec<Piece> = cv.arms.iter().map(|a| Piece { kind: Kind::ArmK(a.law), sgn: a.sgn, lo: a.pmin, hi: a.pmax, cx: 0.0, cy: 0.0, sc: 1.0, name: "arm" }).collect();
    let params: Vec<Vec<f64>> = cv.arms.iter().map(|a| lin(a.pmin, a.pmax, nsamp)).collect();
    let sm = make_samples(&pcs, &params);
    let (sols, ncand) = float_search(&pcs, &sm);
    println!("  {}: FLOAT search ({} samples, {} candidates) proposes {} squares", name, sm.len(), ncand, sols.len());
    let mut ncert = 0;
    for s in sols.iter() {
        let arms = [cv.arms[s.pieces[0]], cv.arms[s.pieces[1]], cv.arms[s.pieces[2]], cv.arms[s.pieces[3]]];
        let mut cert = None;
        for &rad in &[1e-9, 1e-10, 1e-8, 1e-11] {
            if let Some(k) = krawczyk(&arms, s.sig, s.p, rad) {
                cert = Some(k);
                break;
            }
        }
        let k = match cert {
            Some(k) => k,
            None => {
                println!("    proposal p = {:?} on arms {:?}: Krawczyk did NOT certify (floating point, unconfirmed)", s.p, s.pieces);
                continue;
            }
        };
        // corners must be distinct: certified by the side enclosure
        let c0 = arms[0].point(k[0]);
        let c1 = arms[1].point(k[1]);
        let side2 = (c1.0 - c0.0).sq() + (c1.1 - c0.1).sq();
        assert!(side2.lo > 0.0);
        ncert += 1;
        println!(
            "    Krawczyk CERTIFIED square, corners (cyclic) on arms {:?}: p = [{:.10}, {:.10}, {:.10}, {:.10}], side >= {:.6}",
            s.pieces,
            k[0].mid(),
            k[1].mid(),
            k[2].mid(),
            k[3].mid(),
            side2.lo.sqrt()
        );
        // outermost corner a
        let qs: Vec<Iv> = (0..4).map(|i| arms[i].law.q_iv(k[i])).collect();
        let mut ia = 0;
        for i in 1..4 {
            if qs[i].lo > qs[ia].hi {
                ia = i;
            }
        }
        if !(0..4).all(|i| i == ia || qs[ia].lo > qs[i].hi) {
            println!("      (outermost corner not unique within the enclosure: retention test skipped)");
            continue;
        }
        for off in 1..4 {
            let ib = (ia + off) % 4;
            // relation: off 2 = diagonal; off 1: b follows a in cyclic order (sig = +1: c3 = c0 + J(c1 - c0), the Q's are on the left of a->b)
            let rel = match off {
                2 => 2,
                1 => 0,
                _ => 1,
            };
            let (aa, ab) = (s.pieces[ia], s.pieces[ib]);
            // nested boxes containing the certified enclosure
            for e in 1..=10 {
                let w = 10f64.powi(-e);
                for &(fa, fb) in &[(0.5, 0.5), (0.13, 0.91), (0.88, 0.07)] {
                    let pa = iv((k[ia].lo - fa * w).max(cv.arms[aa].pmin), (k[ia].hi + (1.0 - fa) * w).min(cv.arms[aa].pmax));
                    let pb = iv((k[ib].lo - fb * w).max(cv.arms[ab].pmin), (k[ib].hi + (1.0 - fb) * w).min(cv.arms[ab].pmax));
                    assert!(!disc_gen(cv, aa, ab, rel, pa, pb), "VALIDATION FAILED: (GEN) discarded a box containing a certified square");
                    if aa == ab {
                        assert!(!disc_deg(cv, aa, pa, pb), "VALIDATION FAILED: (DEG) discarded a box containing a certified square");
                    }
                }
            }
            if ncert <= max_windows {
                let pa = iv((k[ia].lo - 0.13).max(cv.arms[aa].pmin), (k[ia].hi + 0.11).min(cv.arms[aa].pmax));
                let pb = iv((k[ib].lo - 0.09).max(cv.arms[ab].pmin), (k[ib].hi + 0.12).min(cv.arms[ab].pmax));
                let mut st = Stats::default();
                bnb(cv, aa, ab, rel, pa, pb, 1e-6, 200000, &mut st);
                let hit = st.und.iter().any(|(x, y)| x.meets(k[ia]) && y.meets(k[ib]));
                assert!(hit, "VALIDATION FAILED: no UNDECIDED box meets the certified square");
                // how far from the square do undecided boxes reach (sharpness, information only)
                let far = st.und.iter().map(|(x, y)| (x.mid() - k[ia].mid()).abs().max((y.mid() - k[ib].mid()).abs())).fold(0.0, f64::max);
                println!(
                    "      b = corner +{} (relation {}): 30 nested boxes kept; window branch and bound: {} UNDECIDED (one meets the square; all within {:.2e} of it), discarded (GEN) {}, (DEG) {}",
                    off,
                    rel,
                    st.und.len(),
                    far,
                    st.r#gen,
                    st.deg
                );
            }
        }
    }
    ncert
}


// ------------------------------------------------------------------ the tip (note, section 5.4), explicit version
// Scaled limit curve U_0 = ray0 {eta = 0, xi <= 0} + cap {(2t(1-t), 3t^2 - 2t^3)} + ray1 {eta = 1, xi <= 0}.
// The true tip curve U_T is, in the window |xi| <= 4, within 1e-38 of U_0 for every T >= 1 (referee report);
// here every point is allowed an error TD = 1e-10 in each coordinate.
const TD: f64 = 1e-10;
fn cap_eta_pt(t: f64) -> Iv {
    let x = pt(t);
    x.sq() * (pt(3.0) - pt(2.0) * x)
}
fn cap_pt(t: Iv) -> P2 {
    let f = |x: f64| pt(2.0) * pt(x) * (pt(1.0) - pt(x));
    let mut xi = f(t.lo).hull(f(t.hi));
    if t.lo <= 0.5 && t.hi >= 0.5 {
        xi = xi.hull(pt(0.5));
    }
    (xi, iv(cap_eta_pt(t.lo).lo, cap_eta_pt(t.hi).hi)) // xi unimodal with maximum 1/2 at 1/2; eta increasing
}
fn cap_dir(t: Iv) -> P2 {
    (pt(2.0) - pt(4.0) * t, pt(6.0) * t * (pt(1.0) - t))
}
// t in [0,1] with eta(t) possibly in e
fn cap_inv_eta(e: Iv) -> Option<Iv> {
    let below = |t: f64| cap_eta_pt(t).hi < e.lo;
    let above = |t: f64| cap_eta_pt(t).lo > e.hi;
    if below(1.0) || above(0.0) {
        return None;
    }
    let lo = if !below(0.0) {
        0.0
    } else {
        let (mut l, mut h) = (0.0, 1.0);
        for _ in 0..50 {
            let m = 0.5 * (l + h);
            if below(m) {
                l = m;
            } else {
                h = m;
            }
        }
        l
    };
    let hi = if !above(1.0) {
        1.0
    } else {
        let (mut l, mut h) = (0.0, 1.0);
        for _ in 0..50 {
            let m = 0.5 * (l + h);
            if above(m) {
                h = m;
            } else {
                l = m;
            }
        }
        h
    };
    if lo > hi {
        return None;
    }
    Some(iv(lo, hi))
}
// false = the box q is certainly not within TD (in each coordinate) of a point of U_0
fn near_u0(q: P2) -> bool {
    let d = TD;
    if q.0.lo <= d {
        if q.1.lo <= d && q.1.hi >= -d {
            return true;
        }
        if q.1.lo <= 1.0 + d && q.1.hi >= 1.0 - d {
            return true;
        }
    }
    let e = q.1 + iv(-d, d);
    if let Some(t) = cap_inv_eta(e) {
        let x = cap_pt(t).0 + iv(-d, d);
        if x.meets(q.0) {
            return true;
        }
    }
    false
}
fn tip_point(piece: usize, t: Iv) -> P2 {
    let e = iv(-TD, TD);
    let p = match piece {
        0 => (t, pt(0.0)),
        1 => (t, pt(1.0)),
        _ => cap_pt(t),
    };
    (p.0 + e, p.1 + e)
}
fn tip_run() -> bool {
    println!();
    println!("TIP (note, section 5.4; interval arithmetic). Scaled limit curve U_0; every point may be off by {:e} in each coordinate.", TD);
    // T0 validation: the limit square S* = [-1,0] x [0,1] must be kept in all its descriptions
    let small = |c: f64, w: f64| iv(c - w, c + w);
    for &w in &[1e-2f64, 1e-4, 1e-6, 1e-8] {
        // a = (0,0) on the cap (t = 0), b = (0,1) on the cap (t = 1) or on ray1 (xi = 0); a = (0,1), b = (-1,1) on ray1
        for &(ta, pb, tb) in &[(0.0f64, 2usize, 1.0f64), (0.0, 1, 0.0), (1.0, 1, -1.0)] {
            let ia = iv((ta - w).max(0.0), (ta + w).min(1.0));
            let ib = if pb == 2 { iv((tb - w).max(0.0), (tb + w).min(1.0)) } else { iv(tb - w, (tb + w).min(0.0)) };
            let (a, b) = (tip_point(2, ia), tip_point(pb, ib));
            let (q1, q2) = rest(a, b, 0);
            assert!(near_u0(q1) && near_u0(q2), "TIP VALIDATION FAILED: the limit square S* was discarded");
        }
    }
    assert!(!near_u0((small(0.3, 1e-3), small(0.5, 1e-3))) && near_u0((small(0.5, 1e-3), small(0.5, 1e-3))) && !near_u0((small(-1.0, 1e-3), small(0.5, 1e-3))) && near_u0((small(-1.0, 1e-3), small(1.0, 1e-3))));
    println!("  T0 validation passed: the limit square S* = [-1,0] x [0,1] is kept in its three descriptions (12 boxes); membership test: (0.5,0.5) and (-1,1) near U_0, (0.3,0.5) and (-1,0.5) not");
    // T1 cone: any two directions of U_0 at points whose eta differ by at most 0.2835 make an angle < pi/2 (dot >= 0.2, |d| <= 2)
    let n = 2000;
    let cells: Vec<(Iv, P2)> = (0..n)
        .map(|i| {
            let t = iv(i as f64 / n as f64, (i + 1) as f64 / n as f64);
            (cap_pt(t).1, cap_dir(t))
        })
        .collect();
    let mut mind = f64::INFINITY;
    for i in 0..n {
        for j in i..n {
            if cells[j].0.lo - cells[i].0.hi <= 0.2835 {
                let d = cells[i].1 .0 * cells[j].1 .0 + cells[i].1 .1 * cells[j].1 .1;
                mind = mind.min(d.lo);
            }
        }
    }
    println!("  T1 CERTIFIED: for cap parameters t1 <= t2 with eta(t2) - eta(t1) <= 0.2835 the velocities d = (2 - 4t, 6t(1-t)) satisfy d(t1).d(t2) >= {:.4} (|d| <= 2; the rays have the directions d(0)/2, d(1)/2). So squares of side < 0.1 are excluded by the cone lemma (report).", mind);
    if !(mind >= 0.2) {
        println!("  T1 FAILED. Nothing is claimed.");
        return false;
    }
    // T2 branch and bound: a on the cap (t_a), b = the next corner counter-clockwise on ray0, ray1 or cap; Q1 = a + J(b-a), Q2 = b + J(b-a)
    let mut stray = 0u64;
    let mut near_s = 0u64;
    let (mut ng, mut nsmall, mut nlarge) = (0u64, 0u64, 0u64);
    let mut maxdev: f64 = 0.0;
    for pb in 0..3usize {
        let dom = if pb == 2 { iv(0.0, 1.0) } else { iv(-4.0, 0.0) };
        let mut stack = vec![(iv(0.0, 1.0), dom)];
        while let Some((ta, tb)) = stack.pop() {
            let (a, b) = (tip_point(2, ta), tip_point(pb, tb));
            let s2 = (b.0 - a.0).sq() + (b.1 - a.1).sq();
            if s2.hi < 0.01 {
                nsmall += 1;
                continue;
            }
            if s2.lo > 2.001 * 2.001 {
                nlarge += 1;
                continue;
            }
            let (q1, q2) = rest(a, b, 0);
            if !near_u0(q1) || !near_u0(q2) {
                ng += 1;
                continue;
            }
            if (ta.hi - ta.lo).max(tb.hi - tb.lo) < 1e-7 {
                // near S*?  I: a ~ (0,0), b ~ (0,1);  II: a ~ (0,1), b ~ (-1,1)
                let one = ta.hi <= 0.01 && ((pb == 2 && tb.lo >= 0.99) || (pb == 1 && tb.lo >= -0.01));
                let two = ta.lo >= 0.99 && pb == 1 && tb.lo >= -1.01 && tb.hi <= -0.99;
                if one || two {
                    near_s += 1;
                    let dev = if one { ta.hi.max(if pb == 2 { 1.0 - tb.lo } else { -tb.lo }) } else { (1.0 - ta.lo).max((tb.lo + 1.0).abs()).max((tb.hi + 1.0).abs()) };
                    maxdev = maxdev.max(dev);
                } else {
                    if stray < 5 {
                        println!("  UNDECIDED away from S*: t_a in [{:.9}, {:.9}], b on piece {} at [{:.9}, {:.9}]", ta.lo, ta.hi, pb, tb.lo, tb.hi);
                    }
                    stray += 1;
                }
                if stray + near_s > 3_000_000 {
                    println!("  too many undecided boxes; stopped. Nothing is claimed.");
                    return false;
                }
                continue;
            }
            if ta.hi - ta.lo >= tb.hi - tb.lo {
                let m = ta.mid();
                stack.push((iv(ta.lo, m), tb));
                stack.push((iv(m, ta.hi), tb));
            } else {
                let m = tb.mid();
                stack.push((ta, iv(tb.lo, m)));
                stack.push((ta, iv(m, tb.hi)));
            }
        }
    }
    println!("  T2 branch and bound (a on the cap, b the next corner counter-clockwise on ray0 / ray1 / cap, side in [0.1, 2.001]): discarded {} (a corner not near U_0), {} (side < 0.1, cone lemma), {} (side > 2.001); not discarded: {} boxes of width < 1e-7, all within {:.2e} (parameters) of the limit square S*; away from S*: {}", ng, nsmall, nlarge, near_s, maxdev, stray);
    if stray == 0 {
        println!("  TIP RESULT (CERTIFIED): every square with side in [0.1, 2.001], a corner within {:e} of the cap of U_0 and all corners within {:e} of U_0 has its corners within 0.02 of those of S* = [-1,0] x [0,1], the cap corner(s) near (0,0) or (0,1).", TD, TD);
        true
    } else {
        println!("  TIP RESULT: UNDECIDED ({} boxes away from S*). Nothing is claimed.", stray);
        false
    }
}

fn validate() {
    println!("VALIDATION");
    // V0
    let e1 = exp_pt(1.0);
    assert!(e1.lo <= 2.718281828459045 && 2.7182818284590455 <= e1.hi && e1.wid() < 1e-12);
    let em = exp_pt(-17.25);
    assert!(em.lo <= 3.2241867372567335e-8 && 3.224186737256734e-8 <= em.hi && em.wid() < 1e-18, "{:?}", em);
    let (s1, c1) = sincos_pt(1.0);
    assert!(s1.lo <= 0.8414709848078965 && 0.8414709848078966 <= s1.hi && s1.wid() < 1e-12);
    assert!(c1.lo <= 0.5403023058681397 && 0.5403023058681398 <= c1.hi && c1.wid() < 1e-12);
    let (s2, c2) = sincos_pt(100.0);
    assert!(s2.lo <= -0.5063656411097588 && -0.5063656411097588 <= s2.hi && s2.wid() < 1e-12);
    assert!(c2.lo <= 0.8623188722876839 && 0.8623188722876839 <= c2.hi && c2.wid() < 1e-12);
    let (s3, c3) = sincos_pt(std::f64::consts::PI);
    assert!(s3.lo <= 1.2246467991473532e-16 && 1.2246467991473532e-16 <= s3.hi && c3.lo == -1.0);
    let sh = sinh_pt(1.0);
    assert!(sh.lo <= 1.1752011936438014 && 1.1752011936438014 <= sh.hi && sh.wid() < 1e-12);
    let ch = cosh_iv(iv(-1.0, 0.5));
    assert!(ch.lo == 1.0 && ch.hi >= 1.5430806348152437 && ch.hi < 1.543080634816);
    let sq = iv(-2.0, 1.0).sq();
    assert!(sq.lo == 0.0 && sq.hi >= 4.0);
    let dv = iv(1.0, 2.0) / iv(-4.0, -2.0);
    assert!(dv.lo <= -1.0 && dv.hi >= -0.25 && dv.lo > -1.0001 && dv.hi < -0.2499);
    // inverse of q and the sector test on a known point: A(0.7) of the bead (1/2, 4)
    let arm = Arm { law: Law::Bead(0.5, 4.0), sgn: 1.0, pmin: -0.82, pmax: 3.0 };
    let z = arm.point(pt(0.7));
    let p = arm.inv_q(norm2(z)).unwrap();
    assert!(p.lo <= 0.7 && 0.7 <= p.hi && p.wid() < 1e-9, "{:?}", p);
    assert!(arm.possible(z, norm2(z)));
    let zneg = (-z.0, -z.1);
    assert!(!arm.possible(zneg, norm2(zneg)), "the antipode is not on the arm");
    let zb = arm.point(iv(0.7, 0.7 + 1e-9));
    let zbn = (-zb.0, -zb.1);
    assert!(arm.possible(zb, norm2(zb)) && !arm.possible(zbn, norm2(zbn)), "antipode of a small box");
    let far = (z.0 + pt(0.01), z.1);
    assert!(!arm.possible(far, norm2(far)), "a point 0.01 off the arm is not on the arm");
    // derivative enclosure against a difference quotient
    let d = arm.deriv(iv(0.7, 0.7001));
    let (z1, z2) = (arm.point(pt(0.7)), arm.point(pt(0.7001)));
    let dq = ((z2.0 - z1.0) / pt(0.0001), (z2.1 - z1.1) / pt(0.0001));
    assert!(d.0.meets(dq.0) && d.1.meets(dq.1) && d.0.wid() < 1e-2);
    println!("  V0 passed: exp(1), exp(-17.25), sin/cos(1), sin/cos(100), sin/cos(pi), sinh(1), cosh range, square range, division, inverse of q, sector test (point on the arm kept, antipode and a point 0.01 off rejected), derivative enclosure");
    // V1
    let bead_half = Curve {
        arms: vec![Arm { law: Law::Bead(0.5, 0.5), sgn: 1.0, pmin: -2.5, pmax: 7.0 }, Arm { law: Law::Bead(0.5, 0.5), sgn: -1.0, pmin: -2.5, pmax: 7.0 }],
        feps: None,
    };
    let n1 = control("V1 control bead c = k = 1/2, arms -2.5 <= p <= 7", &bead_half, 700, if std::env::var("REFBEADS_QUICK").is_ok() { 0 } else { 2 });
    assert!(n1 >= 1, "V1 FAILED: no certified square on the control bead");
    println!("  V1 passed: {} Krawczyk-certified squares on the control bead; none lost by (GEN), (DEG) or the branch and bound", n1);
    // V2: other monotone spirals. The plain Archimedean coil is reported, but the float search proposes nothing on it.
    let mut n2 = 0;
    let ctl: [(&str, Law, f64, f64); 5] = [
        ("Archimedean coil r = 1 - 0.02 p", Law::Arch(1.0, 0.02), 0.0, 6.0 * std::f64::consts::PI),
        ("spiral r = p^(-1/2) (the borderline spiral of Asano-Ike)", Law::Inv(1), 1.0, 40.0),
        ("hyperbolic spiral r = 1/p", Law::Inv(2), 1.0, 30.0),
        ("logarithmic spiral kappa = 0.1", Law::Log(0.1), 0.0, 25.0),
        ("logarithmic spiral kappa = 0.03", Law::Log(0.03), 0.0, 25.0),
    ];
    for &(nm0, law, pmin, pmax) in &ctl {
        let cvx = Curve { arms: vec![Arm { law, sgn: 1.0, pmin, pmax }], feps: None };
        let nm = format!("V2 {}, {} <= p <= {:.6}", nm0, pmin, pmax);
        let n = control(&nm, &cvx, 1500, if n2 == 0 { 2 } else { 0 });
        n2 += n;
    }
    assert!(n2 >= 1, "V2 FAILED: no certified square on any second control curve");
    println!("  V2 passed: {} Krawczyk-certified squares on the control spirals; none lost", n2);
    // V3
    let kap = 0.079;
    assert!((pt(kap) * pt(4.0) * pi_iv()).hi <= 1.0);
    let logsp = Curve { arms: vec![Arm { law: Law::Log(kap), sgn: 1.0, pmin: 0.0, pmax: 6.283185307179586 }], feps: None };
    println!("  V3 logarithmic spiral kappa = {} (4 pi kappa <= 1 certified), 0 <= p <= 6.283185307179586 (known: no square, sp:LS, T = 1):", kap);
    let und = run_full(&logsp, 0, iv(0.0, 6.283185307179586), 1e-9, 8);
    assert!(und == 0, "V3 FAILED: the known no-square case was not reproduced");
    let (fs, _) = {
        let pcs: Vec<Piece> = logsp.arms.iter().map(|a| Piece { kind: Kind::ArmK(a.law), sgn: a.sgn, lo: a.pmin, hi: a.pmax, cx: 0.0, cy: 0.0, sc: 1.0, name: "arm" }).collect();
        let sm = make_samples(&pcs, &[lin(0.0, 6.283185307179586, 1500)]);
        float_search(&pcs, &sm)
    };
    assert!(fs.is_empty(), "V3: the float search proposes a square on the no-square spiral");
    println!("  V3 passed: all boxes discarded on the no-square spiral; the FLOAT search proposes nothing there");
    println!("VALIDATION PASSED");
}

fn main() {
    let t0 = std::time::Instant::now();
    validate();
    println!("  (time {:.1} s)", t0.elapsed().as_secs_f64());
    if std::env::var("REFBEADS_ONLY_VALIDATION").is_ok() {
        return;
    }
    if std::env::var("REFBEADS_TIP").is_ok() {
        tip_run();
        return;
    }

    // ---------------------------------------------------------------- facts for sections 1 and 4 of the note
    println!();
    println!("CERTIFIED FACTS for the note, sections 1, 4, 5 (model c = 1/2, k = 4)");
    let law = Law::Bead(0.5, 4.0);
    let a_full = Arm { law, sgn: 1.0, pmin: -1.0, pmax: 3.0 };
    let r82 = law.q_pt(-0.82).sqrt();
    println!("  r(-0.82) in [{:.6}, {:.6}] > 5.4143 = sqrt2 (1 + 2 sqrt2) rounded up", r82.lo, r82.hi);
    assert!(r82.lo > 5.4143 && (pt(2.0).sqrt() * (pt(1.0) + pt(2.0) * pt(2.0).sqrt())).hi < 5.4143);
    let x1097 = Law::bead_x_iv(0.5, 4.0, pt(1.097));
    let x1095 = Law::bead_x_iv(0.5, 4.0, pt(1.0958));
    let x1096 = Law::bead_x_iv(0.5, 4.0, pt(1.0956));
    println!("  x(1.097) in [{:.8}, {:.8}] < 0.01 <= x(1.0956) in [{:.8}, {:.8}]", x1097.lo, x1097.hi, x1096.lo, x1096.hi);
    println!("  REMARK: x(1.0958) in [{:.8}, {:.8}] is BELOW 0.01: the note's constant \"p_0 >= 1.0958\" (section 5.2) is wrong in the last digit; correct is p_0 >= 1.0956", x1095.lo, x1095.hi);
    assert!(x1097.hi < 0.01 && x1096.lo >= 0.01 && x1095.hi < 0.01);
    // constants of 5.2 / 5.3 with p_0 >= 1.0956 (y = p_0/2 >= 0.5478)
    let lam0 = pt(4.0) * cosh_pt(0.5478);
    let ln2_hi = 0.6932f64; // > ln 2, checked on the next line
    assert!(exp_pt(ln2_hi).lo >= 2.0);
    let dp = pt(ln2_hi) / lam0;
    let lamx = pt(4.0) * cosh_pt(0.5480) * pt(0.01);
    let brk = sinh_pt(0.5478 + 1.5665) - sinh_pt(0.5478);
    let ch = cosh_pt(1.5665);
    println!("  constants of 5.2/5.3 recomputed with y >= 0.5478: ln2/Lambda(p_0) <= {:.5} (note: 0.1503); Lambda x at x = 0.01 <= {:.5} (note: 0.0462); sinh(y + a) - sinh y >= {:.4} (note: 3.50); cosh(1.5665) >= {:.4} (note: > 2.49)", dp.hi, lamx.hi, brk.lo, ch.lo);
    assert!(dp.hi <= 0.1503 && lamx.hi <= 0.0462 && brk.lo >= 3.50 && ch.lo > 2.49);
    let x3 = Law::bead_x_iv(0.5, 4.0, pt(3.0));
    println!("  x(3) in [{:.6e}, {:.6e}]", x3.lo, x3.hi);
    // leg: u = outward unit tangent at p = -1; delta = offset; cone D = directions between angle -1.4855 and 0
    let d1 = a_full.deriv(pt(-1.0));
    let nrm = (d1.0.sq() + d1.1.sq()).sqrt();
    let u = (-(d1.0 / nrm), -(d1.1 / nrm));
    let z1 = a_full.point(pt(-1.0));
    let tj = z1.0 * u.0 + z1.1 * u.1;
    let delta = z1.1 * u.0 - z1.0 * u.1; // z . v, v = i u
    let r1 = law.q_pt(-1.0).sqrt();
    println!("  r(-1) in [{:.6}, {:.6}]; u = ({:.9}, {:.9}); t_J in [{:.6}, {:.6}] > 0; delta in [{:.6}, {:.6}]", r1.lo, r1.hi, u.0.mid(), u.1.mid(), tj.lo, tj.hi, delta.lo, delta.hi);
    assert!(tj.lo > 0.0 && delta.lo > 0.0 && tj.hi < 10.0 && r1.lo > 8.1);
    let bend = (pt(delta.hi) * pt(1.5) / pt(80.0)).hi;
    println!("  largest slope of the S-bend relative to u: delta * 1.5 / 80 <= {:.6} < 0.0624", bend);
    assert!(bend < 0.0624);
    // cone D: a direction d is in D iff cross(e^{-1.4855 i}, d) >= 0 and cross(d, 1) >= 0 (opening 1.4855 < pi/2)
    let (sl, cl) = sincos_pt(-1.4855);
    let in_cone = |d: P2| (cl * d.1 - sl * d.0).lo >= 0.0 && (-d.1).lo >= 0.0;
    // (i) leg, bend, axis: the reversed velocity is u - m v, v = i u, with slope 0 <= m <= delta * 1.5 / 80.
    //     cross(e_l, u - m v) = cross(e_l, u) - m dot(e_l, u)  (e_l = e^{-1.4855 i});  y-component = u_y - m u_x
    let c0 = cl * u.1 - sl * u.0;
    let d0 = cl * u.0 + sl * u.1;
    let m_iv = iv(0.0, bend);
    assert!((c0 - m_iv * d0).lo >= 0.0 && (-(u.1 - m_iv * u.0)).lo >= 0.0, "bend directions not in the cone");
    println!("  margin at the lower edge of the cone: cross(e^(-1.4855 i), u - m v) >= {:.3e} > 0 for 0 <= m <= {:.6}", (c0 - m_iv * d0).lo, bend);
    // (ii) outward tangents -A'(p), -1 <= p <= 0
    let mut ok = true;
    for i in 0..4000 {
        let p = iv(-1.0 + i as f64 / 4000.0, -1.0 + (i + 1) as f64 / 4000.0);
        let d = a_full.deriv(p);
        ok &= in_cone((-d.0, -d.1));
    }
    assert!(ok, "whisker directions not in the cone");
    assert!(1.4855 < pi_iv().lo / 2.0);
    println!("  Lemma 4.1 inputs CERTIFIED (without arctangent): outward tangents of A(p), -1 <= p <= 0 (4000 sub-intervals), and the directions u - m v, 0 <= m <= delta * 1.5 / 80 (leg, S-bend, string), all lie in the cone of directions [-1.4855, 0]; direction 0 (the chord A(0) - B(0)) is its boundary; 1.4855 < pi/2");

    // ---------------------------------------------------------------- main run
    println!();
    let eps = x3.hi;
    let bead = Curve { arms: vec![Arm { law, sgn: 1.0, pmin: -0.82, pmax: 3.0 }, Arm { law, sgn: -1.0, pmin: -0.82, pmax: 3.0 }], feps: Some(eps) };
    println!("MAIN RUN (interval arithmetic): bead c = 1/2, k = 4; arms A (+), B (-), -0.82 <= p <= 3; F = [1 <= |z|^2 <= 1 + {:.6e}]; a = A(pa), -0.82 <= pa <= 1.097 (covers x(a) >= 0.01); b on A or B; three relations", eps);
    let t1 = std::time::Instant::now();
    let und = run_full(&bead, 0, iv(-0.82, 1.097), 1e-9, 16);
    println!("  (time {:.1} s)", t1.elapsed().as_secs_f64());
    if und == 0 {
        println!("RESULT (CERTIFIED, independent of beads_cert): no square a, b, Q1, Q2 with a = A(pa), x(a) >= 0.01, pa >= -0.82, b on an arm with p <= 3 and |b| <= |a|, Q1 and Q2 in (arms with -0.82 <= p <= 3) or F, |Q| <= |a|. All boxes discarded, none undecided.");
    } else {
        println!("RESULT: UNDECIDED ({} boxes). Nothing is claimed.", und);
    }
    println!();
    println!("EXTRA RUN: the same with -0.82 <= pa <= 1.58 (covers x(a) >= 0.001)");
    let x158 = Law::bead_x_iv(0.5, 4.0, pt(1.58));
    assert!(x158.hi < 0.001);
    let t2 = std::time::Instant::now();
    let und2 = run_full(&bead, 0, iv(-0.82, 1.58), 1e-10, 32);
    println!("  (time {:.1} s)", t2.elapsed().as_secs_f64());
    if und2 == 0 {
        println!("EXTRA RESULT (CERTIFIED): the same statement with x(a) >= 0.001 (x(1.58) <= {:.6e}). All boxes discarded.", x158.hi);
    } else {
        println!("EXTRA RESULT: UNDECIDED ({} boxes). Nothing is claimed for the threshold 0.001.", und2);
    }

    tip_run();

    // ---------------------------------------------------------------- FLOAT search over the patterns of section 4
    println!();
    println!("FLOAT SEARCH (floating point, unconfirmed; proposes, concludes nothing)");
    let g = Geom { ux: u.0.mid(), uy: u.1.mid(), delta: delta.mid(), tj: tj.mid() };
    // bead n at 0 with scale 1; bead n+1 at -199.8 u with scale 0.001; x = -200 u; beads n+2, ... are replaced by the axis
    let c2 = (-199.8 * g.ux, -199.8 * g.uy);
    let pe = 3.3;
    let pcs = vec![
        Piece { kind: Kind::ArmK(law), sgn: 1.0, lo: -1.0, hi: pe, cx: 0.0, cy: 0.0, sc: 1.0, name: "bead n arm A" },
        Piece { kind: Kind::ArmK(law), sgn: -1.0, lo: -1.0, hi: pe, cx: 0.0, cy: 0.0, sc: 1.0, name: "bead n arm B" },
        Piece { kind: Kind::Tail(g), sgn: 1.0, lo: g.tj, hi: 400.0, cx: 0.0, cy: 0.0, sc: 1.0, name: "bead n leg/bend/string (far side)" },
        Piece { kind: Kind::Tail(g), sgn: -1.0, lo: g.tj, hi: 199.71, cx: 0.0, cy: 0.0, sc: 1.0, name: "bead n leg/bend/string (towards x)" },
        Piece { kind: Kind::ArmK(law), sgn: 1.0, lo: -1.0, hi: pe, cx: c2.0, cy: c2.1, sc: 0.001, name: "bead n+1 arm A" },
        Piece { kind: Kind::ArmK(law), sgn: -1.0, lo: -1.0, hi: pe, cx: c2.0, cy: c2.1, sc: 0.001, name: "bead n+1 arm B" },
        Piece { kind: Kind::Tail(g), sgn: 1.0, lo: g.tj, hi: 90.0, cx: c2.0, cy: c2.1, sc: 0.001, name: "bead n+1 leg/bend (far side)" },
        Piece { kind: Kind::Tail(g), sgn: -1.0, lo: g.tj, hi: 200.0, cx: c2.0, cy: c2.1, sc: 0.001, name: "bead n+1 leg/bend/string to x" },
    ];
    let params = vec![
        lin(-1.0, pe, 1400),
        lin(-1.0, pe, 1400),
        graded(g.tj, 400.0, 0.006, f64::INFINITY),
        graded(g.tj, 199.71, 0.006, 0.02),
        lin(-1.0, pe, 500),
        lin(-1.0, pe, 500),
        graded(g.tj, 90.0, 0.012, f64::INFINITY),
        graded(g.tj, 200.0, 0.012, 0.5),
    ];
    let sm = make_samples(&pcs, &params);
    for (i, p) in pcs.iter().enumerate() {
        println!("  piece {}: {} ({} samples)", i, p.name, params[i].len());
    }
    let t3 = std::time::Instant::now();
    let (sols, ncand) = float_search(&pcs, &sm);
    println!("  all pairs of {} samples, relations side-left (both orders) and diagonal; pairs closer than 6 (h_a + h_b) are skipped (squares that small are not searched here); {} candidates went to Newton; time {:.1} s", sm.len(), ncand, t3.elapsed().as_secs_f64());
    if sols.is_empty() {
        println!("  FLOAT: no square proposed on bead n (arms to p = 3.3, legs, bends, string), bead n+1 (scale 1/1000) and the string to x.");
    } else {
        println!("  FLOAT: {} squares proposed (floating point, unconfirmed):", sols.len());
        for s in sols.iter().take(40) {
            println!("    pieces {:?}, parameters {:?}, side {:.6e}", s.pieces, s.p, s.side);
        }
    }
    println!("total time {:.1} s", t0.elapsed().as_secs_f64());
}
