// twoscale: certified computations for drafts/moonshot-two-scale-coils.md (the author's working notes, not part of this repository).
//
// Standalone (no dependencies). Build and run from code/:
//   rustc -O -o /tmp/twoscale rust/src/bin/twoscale.rs && /tmp/twoscale > results/twoscale/twoscale.txt   (about 40 s, one thread)
// (or cargo build --release --bin twoscale).
//
// Objects. Lambda_k = { e^{(i-k) t} } logarithmic spiral; a "piece" is 0 <= t <= 2 pi T.
//  Tri:   right isosceles triples on Lambda_k. z2 = e^{w t2} (w = i - k), z1 = z2 e^{w al},
//         z3 = z2 e^{w ga} with z1 - z2 = i (z3 - z2), i.e. e^{w al} - 1 = i (e^{w ga} - 1): two real
//         equations in (al, ga), independent of t2. The fourth corner is z4 = z2 W,
//         W = e^{w al} + e^{w ga} - 1: an exact logarithmic spiral W Lambda_k ("fourth-corner spiral").
//  Cross: intersection of a fourth-corner spiral with a target curve (unknowns t2 and the target
//         parameter).
//  Sq4:   the full square system for four corners on four given curves (as in spiralcert.rs).
// Everything reported as CERTIFIED is interval arithmetic: each f64 operation rounded to nearest
// and widened by next_down/next_up; sin, cos by Taylor series with remainder after range reduction
// with pi in [PI, next_up(PI)]; exp by halving, Taylor with remainder, squaring (code of
// spiralcert.rs, copied). Existence and local uniqueness by the Krawczyk test; non-existence by
// branch and bound (a box is discarded only if an interval enclosure of F, or of its mean value
// form, excludes 0). Whatever is not decided is printed as UNDECIDED. Lines marked
// "floating point, unconfirmed" are plain f64.
// The program validates itself first and aborts on failure.

use std::fmt::Write as _;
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
    fn excludes0(self) -> bool {
        self.lo > 0.0 || self.hi < 0.0
    }
    fn isqrt(self) -> I {
        assert!(self.lo >= 0.0);
        I::new(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }
    fn inside(self, o: I) -> bool {
        self.lo > o.lo && self.hi < o.hi
    }
    fn disjoint(self, o: I) -> bool {
        self.hi < o.lo || o.hi < self.lo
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

trait Num: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self> + Neg<Output = Self> {
    fn c(x: f64) -> Self;
    fn rng(lo: f64, hi: f64) -> Self;
    fn sc(self) -> (Self, Self);
    fn ex(self) -> Self;
    fn sq(self) -> Self;
}
impl Num for f64 {
    fn c(x: f64) -> f64 { x }
    fn rng(lo: f64, hi: f64) -> f64 { 0.5 * (lo + hi) }
    fn sc(self) -> (f64, f64) { (self.sin(), self.cos()) }
    fn ex(self) -> f64 { self.exp() }
    fn sq(self) -> f64 { self.sqrt() }
}
impl Num for I {
    fn c(x: f64) -> I { I::p(x) }
    fn rng(lo: f64, hi: f64) -> I { I::new(lo, hi) }
    fn sc(self) -> (I, I) { i_sin_cos(self) }
    fn ex(self) -> I { i_exp(self) }
    fn sq(self) -> I { self.isqrt() }
}

#[derive(Clone, Copy, Debug)]
enum Curve {
    Ellipse,                 // (2 cos t, sin t)
    Power,                   // t^(-1/2) e^{it}
    Log { k: f64, r: f64 },  // r e^{(i-k) t}
    Ray,                     // (t, 0)
}
fn curve<T: Num>(cv: Curve, t: T) -> ((T, T), (T, T)) {
    match cv {
        Curve::Ray => ((t, T::c(0.0)), (T::c(1.0), T::c(0.0))),
        Curve::Ellipse => {
            let (s, c) = t.sc();
            ((T::c(2.0) * c, s), (-(T::c(2.0) * s), c))
        }
        Curve::Power => {
            let (s, c) = t.sc();
            let r = T::c(1.0) / t.sq();
            let rp = -(r / (T::c(2.0) * t));
            ((r * c, r * s), (rp * c - r * s, rp * s + r * c))
        }
        Curve::Log { k, r } => {
            let (s, c) = t.sc();
            let rad = T::c(r) * (-(T::c(k) * t)).ex();
            let rp = -(T::c(k) * rad);
            ((rad * c, rad * s), (rp * c - rad * s, rp * s + rad * c))
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Prob {
    Sq4([Curve; 4], f64),
    Tri { klo: f64, khi: f64 },
    Cross { k: f64, wre: I, wim: I, target: Curve },
    // 2+2 reduction: (e^{w2 b} - 1) C(a) + (e^{w1 a} - 1) = 0, C(a) = e^{w1 a}(1 + i sg) - i sg, w_j = i - k_j
    Chord { k1: f64, k2: f64, sg: f64 },
    // 2+2 opposite: Dm - e^{w2 b} Dp = 0, Dm = (1+E) - i sg (1-E), Dp = (1+E) + i sg (1-E), E = e^{w1 a}
    Opp { k1: f64, k2: f64, sg: f64 },
}
fn cmul<T: Num>(a: (T, T), b: (T, T)) -> (T, T) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn cexp<T: Num>(k: f64, t: T) -> (T, T) {
    let e = (-(T::c(k) * t)).ex();
    let (s, c) = t.sc();
    (e * c, e * s)
}
// F and Jacobian
fn eval<T: Num>(pb: &Prob, u: &[T]) -> (Vec<T>, Vec<Vec<T>>) {
    match *pb {
        Prob::Tri { klo, khi } => {
            let k = T::rng(klo, khi);
            let (a, g) = (u[0], u[1]);
            let ea = (-(k * a)).ex();
            let eg = (-(k * g)).ex();
            let (sa, ca) = a.sc();
            let (sg, cg) = g.sc();
            let one = T::c(1.0);
            let f = vec![ea * ca - one + eg * sg, ea * sa - eg * cg + one];
            let j = vec![
                vec![ea * (-(k * ca) - sa), eg * (cg - k * sg)],
                vec![ea * (ca - k * sa), eg * (k * cg + sg)],
            ];
            (f, j)
        }
        Prob::Cross { k, wre, wim, target } => {
            let kk = T::c(k);
            let (wr, wi) = (T::rng(wre.lo, wre.hi), T::rng(wim.lo, wim.hi));
            let th = u[0];
            let e = (-(kk * th)).ex();
            let (s, c) = th.sc();
            let (zr, zi) = (e * c, e * s);
            let (dr, di) = (-(kk * zr) - zi, zr - kk * zi);
            let (q, dq) = curve(target, u[1]);
            let f = vec![zr * wr - zi * wi - q.0, zr * wi + zi * wr - q.1];
            let j = vec![vec![dr * wr - di * wi, -dq.0], vec![dr * wi + di * wr, -dq.1]];
            (f, j)
        }
        Prob::Chord { k1, k2, sg } => {
            let one = T::c(1.0);
            let zero = T::c(0.0);
            let ea = cexp(k1, u[0]);
            let eb = cexp(k2, u[1]);
            let w1 = (T::c(-k1), one);
            let w2 = (T::c(-k2), one);
            let ps = (one, T::c(sg));
            let c0 = cmul(ea, ps);
            let cc = (c0.0, c0.1 - T::c(sg));
            let ebm = (eb.0 - one, eb.1);
            let f0 = cmul(ebm, cc);
            let f = vec![f0.0 + ea.0 - one, f0.1 + ea.1];
            let dea = cmul(w1, ea);
            let t1 = cmul(ebm, cmul(dea, ps));
            let da = (t1.0 + dea.0, t1.1 + dea.1);
            let db = cmul(cmul(w2, eb), cc);
            let _ = zero;
            (f, vec![vec![da.0, db.0], vec![da.1, db.1]])
        }
        Prob::Opp { k1, k2, sg } => {
            let one = T::c(1.0);
            let e = cexp(k1, u[0]);
            let eb = cexp(k2, u[1]);
            let w1 = (T::c(-k1), one);
            let w2 = (T::c(-k2), one);
            let isg = (T::c(0.0), T::c(sg));
            let ope = (one + e.0, e.1);
            let ome = (one - e.0, -e.1);
            let t = cmul(isg, ome);
            let dm = (ope.0 - t.0, ope.1 - t.1);
            let dp = (ope.0 + t.0, ope.1 + t.1);
            let q = cmul(eb, dp);
            let f = vec![dm.0 - q.0, dm.1 - q.1];
            let de = cmul(w1, e);
            let x1 = cmul(de, (one, T::c(sg)));
            let x2 = cmul(eb, cmul(de, (one, T::c(-sg))));
            let da = (x1.0 - x2.0, x1.1 - x2.1);
            let y = cmul(cmul(w2, eb), dp);
            (f, vec![vec![da.0, -y.0], vec![da.1, -y.1]])
        }
        Prob::Sq4(cvs, s) => {
            let z = T::c(0.0);
            let sg = T::c(s);
            let mut p = [(z, z); 4];
            let mut d = [(z, z); 4];
            for i in 0..4 {
                let (pp, dp) = curve(cvs[i], u[i]);
                p[i] = pp;
                d[i] = dp;
            }
            // P0 + P2 = P1 + P3;  P3 - P1 = s i (P2 - P0)
            let f = vec![
                p[0].0 + p[2].0 - p[1].0 - p[3].0,
                p[0].1 + p[2].1 - p[1].1 - p[3].1,
                p[3].0 - p[1].0 + sg * (p[2].1 - p[0].1),
                p[3].1 - p[1].1 - sg * (p[2].0 - p[0].0),
            ];
            let j = vec![
                vec![d[0].0, -d[1].0, d[2].0, -d[3].0],
                vec![d[0].1, -d[1].1, d[2].1, -d[3].1],
                vec![-(sg * d[0].1), -d[1].0, sg * d[2].1, d[3].0],
                vec![sg * d[0].0, -d[1].1, -(sg * d[2].0), d[3].1],
            ];
            (f, j)
        }
    }
}
fn inv(a: &[Vec<f64>]) -> Option<Vec<Vec<f64>>> {
    let n = a.len();
    let mut m: Vec<Vec<f64>> = (0..n)
        .map(|i| {
            let mut r = a[i].clone();
            for j in 0..n {
                r.push(if i == j { 1.0 } else { 0.0 });
            }
            r
        })
        .collect();
    for c in 0..n {
        let mut p = c;
        for r in c + 1..n {
            if m[r][c].abs() > m[p][c].abs() {
                p = r;
            }
        }
        if m[p][c].abs() < 1e-300 || !m[p][c].is_finite() {
            return None;
        }
        m.swap(c, p);
        let d = m[c][c];
        for j in 0..2 * n {
            m[c][j] /= d;
        }
        for r in 0..n {
            if r != c {
                let f = m[r][c];
                if f != 0.0 {
                    for j in 0..2 * n {
                        m[r][j] -= f * m[c][j];
                    }
                }
            }
        }
    }
    let out: Vec<Vec<f64>> = m.into_iter().map(|r| r[n..].to_vec()).collect();
    if out.iter().flatten().all(|v| v.is_finite()) { Some(out) } else { None }
}
fn newton(pb: &Prob, u0: &[f64], maxstep: f64) -> Option<Vec<f64>> {
    let mut u = u0.to_vec();
    for _ in 0..60 {
        let (f, j) = eval::<f64>(pb, &u);
        let y = inv(&j)?;
        let mut nrm = 0.0f64;
        let mut st = vec![0.0; u.len()];
        for i in 0..u.len() {
            for l in 0..u.len() {
                st[i] += y[i][l] * f[l];
            }
            nrm = nrm.max(st[i].abs());
        }
        if !nrm.is_finite() {
            return None;
        }
        let sc = if nrm > maxstep { maxstep / nrm } else { 1.0 };
        for i in 0..u.len() {
            u[i] -= sc * st[i];
        }
        if nrm < 1e-14 {
            return Some(u);
        }
    }
    let (f, _) = eval::<f64>(pb, &u);
    if f.iter().all(|v| v.abs() < 1e-12) { Some(u) } else { None }
}
// Krawczyk on the box x: Some(K) with K in the interior of x => exactly one zero in x, and it lies in K.
fn krawczyk(pb: &Prob, x: &[I]) -> Option<Vec<I>> {
    let k = kraw(pb, x)?;
    if (0..x.len()).all(|i| k[i].inside(x[i])) { Some(k) } else { None }
}
// The Krawczyk image K(X). Every zero of F in X lies in K(X) (so K(X) disjoint from X proves that X has no zero).
fn kraw(pb: &Prob, x: &[I]) -> Option<Vec<I>> {
    let n = x.len();
    let m: Vec<f64> = x.iter().map(|v| v.mid()).collect();
    let mi: Vec<I> = m.iter().map(|&v| I::p(v)).collect();
    let (fm, _) = eval::<I>(pb, &mi);
    let (_, jx) = eval::<I>(pb, x);
    let (_, jm) = eval::<f64>(pb, &m);
    let y = inv(&jm)?;
    let mut k = Vec::with_capacity(n);
    for i in 0..n {
        let mut acc = I::p(m[i]);
        for j in 0..n {
            acc = acc - I::p(y[i][j]) * fm[j];
        }
        for j in 0..n {
            let mut cij = I::p(if i == j { 1.0 } else { 0.0 });
            for l in 0..n {
                cij = cij - I::p(y[i][l]) * jx[l][j];
            }
            acc = acc + cij * (x[j] - mi[j]);
        }
        k.push(acc);
    }
    Some(k)
}
fn ball(m: &[f64], r: f64) -> Vec<I> {
    m.iter().map(|&v| I::new((v - r).next_down(), (v + r).next_up())).collect()
}
fn certify(pb: &Prob, u: &[f64]) -> Option<(Vec<I>, f64)> {
    for &r in &[1e-9, 1e-10, 1e-8, 1e-11, 1e-7, 1e-12, 1e-6] {
        if let Some(k) = krawczyk(pb, &ball(u, r)) {
            return Some((k, r));
        }
    }
    None
}

// Branch and bound. roots: (K, X) with exactly one zero in X, lying in K. X may stick out of the
// start box by at most 1e-3 per coordinate (inflated boxes), so the list is a superset for the
// start box; the caller applies its own exact range conditions.
struct BB {
    roots: Vec<(Vec<I>, Vec<I>)>,
    undecided: Vec<Vec<I>>,
    boxes: usize,
}
fn bb_rec(pb: &Prob, x: Vec<I>, out: &mut BB) {
    out.boxes += 1;
    let n = x.len();
    let (f, j) = eval::<I>(pb, &x);
    if f.iter().any(|v| v.excludes0()) {
        return;
    }
    let m: Vec<I> = x.iter().map(|v| I::p(v.mid())).collect();
    let (fm, _) = eval::<I>(pb, &m);
    for i in 0..n {
        let mut acc = fm[i];
        for l in 0..n {
            acc = acc + j[i][l] * (x[l] - m[l]);
        }
        if acc.excludes0() {
            return;
        }
    }
    if let Some(k) = kraw(pb, &x) {
        if (0..n).any(|i| k[i].disjoint(x[i])) {
            return; // every zero in X lies in K(X)
        }
        if (0..n).all(|i| k[i].inside(x[i])) {
            out.roots.push((refine(pb, k), x));
            return;
        }
    }
    let (mut wi, mut wmax) = (0, 0.0);
    for i in 0..n {
        if x[i].width() > wmax {
            wmax = x[i].width();
            wi = i;
        }
    }
    if wmax < 1e-3 {
        let infl: Vec<I> = x.iter().map(|v| I::new(v.lo - v.width(), v.hi + v.width())).collect();
        if let Some(k) = krawczyk(pb, &infl) {
            out.roots.push((refine(pb, k), infl));
            return;
        }
    }
    if wmax < 1e-9 {
        out.undecided.push(x);
        return;
    }
    let mid = 0.47 * x[wi].lo + 0.53 * x[wi].hi;
    let mut a = x.clone();
    let mut b = x;
    a[wi] = I::new(a[wi].lo, mid);
    b[wi] = I::new(mid, b[wi].hi);
    bb_rec(pb, a, out);
    bb_rec(pb, b, out);
}
// The zero is in k; Krawczyk on k (if it succeeds) gives a smaller enclosure of the same zero.
fn refine(pb: &Prob, mut k: Vec<I>) -> Vec<I> {
    for _ in 0..60 {
        match krawczyk(pb, &k) {
            Some(k2) => {
                let shr = (0..k.len()).any(|i| k2[i].width() < 0.5 * k[i].width());
                k = k2;
                if !shr {
                    break;
                }
            }
            None => break,
        }
    }
    // Still wide: polish a float approximation and certify a small ball around it. If the certified enclosure
    // lies inside k, its zero is a zero in k, hence the unique zero of the original box.
    if k.iter().any(|v| v.width() > 1e-8) {
        let m: Vec<f64> = k.iter().map(|v| v.mid()).collect();
        if let Some(u) = newton(pb, &m, 0.05) {
            if let Some((k2, _)) = certify(pb, &u) {
                if (0..k.len()).all(|i| k2[i].lo >= k[i].lo && k2[i].hi <= k[i].hi) {
                    k = k2;
                }
            }
        }
    }
    k
}
// returns (BB with roots de-duplicated, number of pairs whose identity could not be decided)
fn bb(pb: &Prob, x: Vec<I>) -> (BB, usize) {
    let mut out = BB { roots: vec![], undecided: vec![], boxes: 0 };
    bb_rec(pb, x, &mut out);
    let mut keep: Vec<(Vec<I>, Vec<I>)> = vec![];
    let mut amb = 0;
    for (k, x) in out.roots.drain(..) {
        let mut dup = false;
        for (k2, x2) in keep.iter() {
            let n = k.len();
            if (0..n).all(|i| k[i].inside(x2[i])) || (0..n).all(|i| k2[i].inside(x[i])) {
                dup = true; // the unique zero of one box lies in the other box: same zero
                break;
            }
            if !(0..n).any(|i| k[i].disjoint(k2[i])) {
                amb += 1;
            }
        }
        if !dup {
            keep.push((k, x));
        }
    }
    out.roots = keep;
    (out, amb)
}

fn two_pi_t(t: f64) -> I {
    I::p(2.0) * PI_I * I::p(t)
}
#[derive(Clone, Copy)]
struct TriRoot {
    a: I,
    g: I,
    wre: I,
    wim: I,
}
fn w_of(k: I, a: I, g: I) -> (I, I) {
    let ea = i_exp(-(k * a));
    let eg = i_exp(-(k * g));
    let (sa, ca) = i_sin_cos(a);
    let (sg, cg) = i_sin_cos(g);
    (ea * ca + eg * cg - I::p(1.0), ea * sa + eg * sg)
}
// all non-trivial right isosceles triples with |al|, |ga| <= 2 pi T (superset by < 0.02)
fn tri_roots(k: f64, t: f64) -> (Vec<TriRoot>, usize, usize, usize) {
    let l = two_pi_t(t).hi;
    let pb = Prob::Tri { klo: k, khi: k };
    let (res, amb) = bb(&pb, vec![I::new(-l - 0.0123, l + 0.0171), I::new(-l - 0.0131, l + 0.0113)]);
    let mut v = vec![];
    let mut trivial = 0;
    for (kk, _) in res.roots.iter() {
        if !kk[0].excludes0() && !kk[1].excludes0() {
            trivial += 1; // (0,0) is a zero and the zero in this box is unique
            continue;
        }
        let (wre, wim) = w_of(I::p(k), kk[0], kk[1]);
        v.push(TriRoot { a: kk[0], g: kk[1], wre, wim });
    }
    assert!(trivial == 1, "trivial root found {trivial} times");
    (v, res.undecided.len(), amb, res.boxes)
}
// Is W = e^{w tau} for some tau in [lo, hi]?  true = certified NO.
fn off_spiral(k: f64, wre: I, wim: I, lo: f64, hi: f64, depth: u32) -> bool {
    let tau = I::new(lo, hi);
    let e = i_exp(-(I::p(k) * tau));
    if (e * e - (wre * wre + wim * wim)).excludes0() {
        return true;
    }
    let (s, c) = i_sin_cos(tau);
    if (e * c - wre).excludes0() || (e * s - wim).excludes0() {
        return true;
    }
    if depth > 60 || hi - lo < 1e-12 {
        return false;
    }
    let m = 0.5 * (lo + hi);
    off_spiral(k, wre, wim, lo, m, depth + 1) && off_spiral(k, wre, wim, m, hi, depth + 1)
}
// Certified: no four points of the piece (k, T turns) form a square. Returns (decided_no, triples, undecided)
fn no_square_on_piece(k: f64, t: f64) -> (bool, usize, usize) {
    let (roots, und, amb, _) = tri_roots(k, t);
    let l = two_pi_t(t).hi;
    let mut bad = und + amb;
    for r in roots.iter() {
        // all four parameters t2, t2+al, t2+ga, t2+tau must lie in one interval of length l
        let lo = 0.0f64.max(r.a.hi).max(r.g.hi) - l;
        let hi = 0.0f64.min(r.a.lo).min(r.g.lo) + l;
        if lo > hi {
            continue;
        }
        if !off_spiral(k, r.wre, r.wim, lo, hi, 0) {
            bad += 1;
        }
    }
    (bad == 0, roots.len(), bad)
}
// Squares with z1, z2, z3 on the piece (k, T) and z4 on the target with parameter in [tlo, thi].
// Returns (certified list of (t1, t2, t3, t4), undecided count).
fn three_plus_one(k: f64, t: f64, roots: &[TriRoot], target: Curve, tlo: f64, thi: f64) -> (Vec<[I; 4]>, usize) {
    let l = two_pi_t(t);
    let mut found = vec![];
    let mut und = 0;
    for r in roots {
        let lo_out = 0.0f64.max(-r.a.hi).max(-r.g.hi);
        let lo_in = 0.0f64.max(-r.a.lo).max(-r.g.lo);
        let hi_out = l.hi.min(l.hi - r.a.lo).min(l.hi - r.g.lo);
        let hi_in = l.lo.min(l.lo - r.a.hi).min(l.lo - r.g.hi);
        if hi_out < lo_out {
            continue;
        }
        let pb = Prob::Cross { k, wre: r.wre, wim: r.wim, target };
        let (res, amb) = bb(&pb, vec![I::new(lo_out - 1e-7, hi_out + 1e-7), I::new(tlo, thi)]);
        und += res.undecided.len() + amb;
        for (kk, _) in res.roots.iter() {
            let (th, tt) = (kk[0], kk[1]);
            if th.hi < lo_out || th.lo > hi_out || tt.hi < tlo || tt.lo > thi {
                continue;
            }
            if th.lo > lo_in && th.hi < hi_in && tt.lo > tlo && tt.hi < thi {
                found.push([th + r.a, th, th + r.g, tt]);
            } else {
                und += 1;
            }
        }
    }
    (found, und)
}
// A parameter range [lo, hi] known only up to rounding: out is a superset, inn a subset.
#[derive(Clone, Copy)]
struct Rg {
    out: (f64, f64),
    inn: (f64, f64),
}
fn rg_pos(t: f64) -> Rg {
    let l = two_pi_t(t);
    Rg { out: (0.0, l.hi), inn: (0.0, l.lo) }
}
fn rg_neg(t: f64) -> Rg {
    let l = two_pi_t(t);
    Rg { out: (-l.hi, 0.0), inn: (-l.lo, 0.0) }
}
// range of u such that u and u + d (d in the interval d) both lie in the range
fn shrink(r: Rg, ds: &[I]) -> Rg {
    let mut o = r;
    for d in ds {
        o.out.0 = o.out.0.max(r.out.0 - d.hi);
        o.out.1 = o.out.1.min(r.out.1 - d.lo);
        o.inn.0 = o.inn.0.max(r.inn.0 - d.lo);
        o.inn.1 = o.inn.1.min(r.inn.1 - d.hi);
    }
    o
}
// Solutions of e^{(i-ka) u} W = rb e^{(i-kb) v} with u in ru, v in rv. Returns certified (u, v) and the undecided count.
fn place(ka: f64, w: (I, I), kb: f64, rb: f64, ru: Rg, rv: Rg) -> (Vec<(I, I)>, usize) {
    if ru.out.0 > ru.out.1 || rv.out.0 > rv.out.1 {
        return (vec![], 0);
    }
    let pb = Prob::Cross { k: ka, wre: w.0, wim: w.1, target: Curve::Log { k: kb, r: rb } };
    let (res, amb) = bb(&pb, vec![I::new(ru.out.0 - 1e-7, ru.out.1 + 1e-7), I::new(rv.out.0 - 1e-7, rv.out.1 + 1e-7)]);
    let mut und = res.undecided.len() + amb;
    let mut found = vec![];
    for (kk, _) in res.roots.iter() {
        let (u, v) = (kk[0], kk[1]);
        if u.hi < ru.out.0 || u.lo > ru.out.1 || v.hi < rv.out.0 || v.lo > rv.out.1 {
            continue;
        }
        if u.lo > ru.inn.0 && u.hi < ru.inn.1 && v.lo > rv.inn.0 && v.hi < rv.inn.1 {
            found.push((u, v));
        } else {
            und += 1;
        }
    }
    (found, und)
}
// Complete enumeration of squares with two corners on A = e^{(i-ka) t} (t in ra) and two on B = rb e^{(i-kb) t} (t in rb_).
// adjacent = true: P0, P1 on A, P2, P3 on B; false: P0, P2 on A (a diagonal), P1, P3 on B.
// Returns certified squares as parameter quadruples (on A, on A, on B, on B) and the undecided count.
fn two_two(ka: f64, ra: Rg, kb: f64, rb: f64, rb_: Rg, adjacent: bool) -> (Vec<[I; 4]>, usize) {
    let la = ra.out.1 - ra.out.0;
    let lb = rb_.out.1 - rb_.out.0;
    let mut found = vec![];
    let mut und = 0;
    for &sg in &[1.0, -1.0] {
        let pb = if adjacent { Prob::Chord { k1: ka, k2: kb, sg } } else { Prob::Opp { k1: ka, k2: kb, sg } };
        let (res, amb) = bb(&pb, vec![I::new(-la - 0.0123, la + 0.0171), I::new(-lb - 0.0131, lb + 0.0113)]);
        und += res.undecided.len() + amb;
        let mut trivial = 0;
        if std::env::var("TWOSCALE_TRACE").is_ok() {
            eprintln!(" two_two adjacent={adjacent} sg={sg}: {} roots, {} undecided, {} boxes", res.roots.len(), res.undecided.len(), res.boxes);
        }
        for (kk, _) in res.roots.iter() {
            let (a, b) = (kk[0], kk[1]);
            if !a.excludes0() && !b.excludes0() {
                trivial += 1;
                continue;
            }
            let e = cexp::<I>(ka, a);
            let one = I::p(1.0);
            let w = if adjacent {
                let c0 = cmul(e, (one, I::p(sg)));
                (c0.0, c0.1 - I::p(sg))
            } else {
                let t = cmul((I::p(0.0), I::p(sg)), (one - e.0, -e.1));
                (I::p(0.5) * (one + e.0 + t.0), I::p(0.5) * (e.1 + t.1))
            };
            if std::env::var("TWOSCALE_TRACE").is_ok() {
                eprintln!("  root a {:.5} b {:.5} boxes so far", a.mid(), b.mid());
            }
            let (pl, u2) = place(ka, w, kb, rb, shrink(ra, &[a]), shrink(rb_, &[b]));
            und += u2;
            for (u, v) in pl {
                found.push([u, u + a, v, v + b]);
            }
        }
        if trivial != 1 {
            und += 1; // the trivial zero (0,0) was not isolated exactly once
        }
    }
    (found, und)
}
// three corners on the piece e^{(i-k) t}, t in rp (right angle at t2, the others at t2 + al, t2 + ga), fourth on rb e^{(i-kb) t}, t in rt
fn three_one(k: f64, rp: Rg, roots: &[TriRoot], kb: f64, rb: f64, rt: Rg) -> (Vec<[I; 4]>, usize) {
    let mut found = vec![];
    let mut und = 0;
    for r in roots {
        let (pl, u2) = place(k, (r.wre, r.wim), kb, rb, shrink(rp, &[r.a, r.g]), rt);
        und += u2;
        for (u, v) in pl {
            found.push([u + r.a, u, u + r.g, v]);
        }
    }
    (found, und)
}
// independent float search for 2+2 adjacent squares (Newton on the chord equation, position from the linear equation,
// Krawczyk on the 4-unknown system). Not exhaustive.
fn float_two_two(k1: f64, k2: f64, r: f64, t1: f64, t2: f64) -> (usize, usize, Vec<Vec<I>>) {
    let pi = std::f64::consts::PI;
    let (l1, l2) = (2.0 * pi * t1, 2.0 * pi * t2);
    let c1 = Curve::Log { k: k1, r: 1.0 };
    let c2 = Curve::Log { k: k2, r };
    let mut cert: Vec<Vec<I>> = vec![];
    let mut roots2: Vec<(f64, f64, f64)> = vec![];
    let mut cand = 0;
    for &sg in &[1.0, -1.0] {
        let pb2 = Prob::Chord { k1, k2, sg };
        for ka in -(t1.ceil() as i64)..=(t1.ceil() as i64) {
            for kb in -(t2.ceil() as i64)..=(t2.ceil() as i64) {
                for ia in 0..8 {
                    for ib in 0..8 {
                        let a0 = 2.0 * pi * (ka as f64) + (ia as f64 + 0.5) * pi / 4.0;
                        let b0 = 2.0 * pi * (kb as f64) + (ib as f64 + 0.5) * pi / 4.0;
                        let Some(ab) = newton(&pb2, &[a0, b0], 0.3) else { continue };
                        let (a, b) = (ab[0], ab[1]);
                        if a.abs() < 1e-3 || b.abs() < 1e-3 || a.abs() > l1 || b.abs() > l2 {
                            continue;
                        }
                        if roots2.iter().any(|q| (q.0 - a).abs() < 1e-7 && (q.1 - b).abs() < 1e-7 && q.2 == sg) {
                            continue;
                        }
                        roots2.push((a, b, sg));
                        let (er, ei) = ((-k1 * a).exp() * a.cos(), (-k1 * a).exp() * a.sin());
                        let (cr, ci) = (er - sg * ei, ei + sg * er - sg);
                        let (lc, ac) = (0.5 * (cr * cr + ci * ci).ln(), ci.atan2(cr));
                        if k1 == k2 {
                            continue; // similarity: no position equation
                        }
                        let nmax = (t1 + t2) as i64 + 3;
                        for n in -nmax..=nmax {
                            let t0 = (lc - r.ln() + k2 * (ac + 2.0 * pi * n as f64)) / (k1 - k2);
                            let s2 = t0 + ac + 2.0 * pi * n as f64;
                            let u = [t0, t0 + a, s2, s2 + b];
                            if !(u[0] > 0.0 && u[0] < l1 && u[1] > 0.0 && u[1] < l1 && u[2] > 0.0 && u[2] < l2 && u[3] > 0.0 && u[3] < l2) {
                                continue;
                            }
                            cand += 1;
                            for &s4 in &[1.0, -1.0] {
                                let pb = Prob::Sq4([c1, c1, c2, c2], s4);
                                let (f, _) = eval::<f64>(&pb, &u);
                                if f.iter().any(|v| v.abs() > 1e-6) {
                                    continue;
                                }
                                if let Some(uu) = newton(&pb, &u, 0.01) {
                                    if let Some((k, _)) = certify(&pb, &uu) {
                                        let (h1, h2) = (two_pi_t(t1).lo, two_pi_t(t2).lo);
                                        if k[0].lo > 0.0 && k[0].hi < h1 && k[1].lo > 0.0 && k[1].hi < h1 && k[2].lo > 0.0 && k[2].hi < h2 && k[3].lo > 0.0 && k[3].hi < h2 {
                                            cert.push(k);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (roots2.len(), cand, cert)
}
fn sh(x: I) -> String {
    format!("[{:.10}, {:.10}]", x.lo, x.hi)
}
struct Lcg(u64);
impl Lcg {
    fn f(&mut self) -> f64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

fn validate(out: &mut String) {
    let pi = std::f64::consts::PI;
    writeln!(out, "VALIDATION (the program aborts if any line fails)").unwrap();
    let (s1, c1) = pt_sin_cos(1.0);
    assert!(s1.lo <= 0.8414709848078965 && 0.8414709848078965 <= s1.hi && s1.width() < 1e-12);
    assert!(c1.lo <= 0.5403023058681398 && 0.5403023058681398 <= c1.hi && c1.width() < 1e-12);
    let e1 = pt_exp(1.0);
    assert!(e1.lo <= 2.718281828459045 && 2.718281828459045 <= e1.hi && e1.width() < 1e-12);
    let (sp, _) = i_sin_cos(PI_I);
    assert!(!sp.excludes0());
    let (s100, c100) = pt_sin_cos(100.0);
    assert!(!(s100 * s100 + c100 * c100 - I::p(1.0)).excludes0());
    writeln!(out, "  V0 sin(1), cos(1), exp(1) enclose the known values; sin(pi) contains 0; sin^2+cos^2(100) contains 1: ok").unwrap();

    // V1 ellipse (2 cos t, sin t): exact square with corners (+-2/sqrt5, +-2/sqrt5), side^2 = 16/5
    let t0 = (1.0f64 / 5.0f64.sqrt()).acos();
    let pb = Prob::Sq4([Curve::Ellipse; 4], 1.0);
    let u = newton(&pb, &[t0, pi - t0, pi + t0, 2.0 * pi - t0], 0.5).expect("ellipse newton");
    let (k, _) = certify(&pb, &u).expect("ellipse certify");
    let (p0, _) = curve(Curve::Ellipse, k[0]);
    let (p1, _) = curve(Curve::Ellipse, k[1]);
    let side2 = (p0.0 - p1.0) * (p0.0 - p1.0) + (p0.1 - p1.1) * (p0.1 - p1.1);
    assert!(side2.lo <= 3.2 && 3.2 <= side2.hi && side2.width() < 1e-6);
    let (_, c0) = i_sin_cos(k[0]);
    let five = I::p(5.0) * c0 * c0;
    assert!(five.lo <= 1.0 && 1.0 <= five.hi);
    writeln!(out, "  V1 ellipse: Krawczyk-certified square, side^2 in {} contains 16/5, 5 cos^2 t0 contains 1: ok", sh(side2)).unwrap();

    // V2 the certified square C1 of results/spiral/summary.txt on t^(-1/2) e^{it}
    let c1box = [
        (125.75406189956254, 125.75406191440537),
        (139.95438416472592, 139.95438417956214),
        (122.72513275990971, 122.72513277474057),
        (111.66778234142195, 111.66778235625836),
    ];
    let pb = Prob::Sq4([Curve::Power; 4], 1.0);
    let st: Vec<f64> = c1box.iter().map(|b| 0.5 * (b.0 + b.1)).collect();
    let u = newton(&pb, &st, 0.01).expect("C1 newton");
    let (k, _) = certify(&pb, &u).expect("C1 certify");
    for i in 0..4 {
        assert!(k[i].lo >= c1box[i].0 && k[i].hi <= c1box[i].1, "C1 enclosure not inside the quoted box");
    }
    writeln!(out, "  V2 square C1 of results/spiral/summary.txt reproduced: certified enclosures {} {} {} {} lie inside the quoted boxes: ok",
        sh(k[0]), sh(k[1]), sh(k[2]), sh(k[3])).unwrap();
    // negative: shifted start is not certified and F excludes 0 there
    let mut bad = u.clone();
    bad[0] += 0.01;
    assert!(krawczyk(&pb, &ball(&bad, 5e-9)).is_none());
    let (fb, _) = eval::<I>(&pb, &ball(&bad, 5e-9));
    assert!(fb.iter().any(|v| v.excludes0()));
    assert!(krawczyk(&Prob::Sq4([Curve::Power; 4], -1.0), &ball(&u, 5e-9)).is_none());
    writeln!(out, "  V3 negative controls: t0 moved by 0.01 is rejected and F excludes 0 on that box; wrong orientation rejected: ok").unwrap();

    // V4 exclusion routine against Proposition LS (kappa T^2 <= 1/(4 pi)): kappa = 0.01, T = 2
    let (no, ntri, bad) = no_square_on_piece(0.01, 2.0);
    assert!(no, "LS case not excluded");
    writeln!(out, "  V4 exclusion routine on a case covered by Proposition LS (kappa = 0.01, T = 2, kappa T^2 = 0.04 <= 1/(4 pi)):").unwrap();
    writeln!(out, "     {ntri} non-trivial right triples enumerated, undecided {bad}; no fourth corner on the piece: NO SQUARE, certified. Agrees with LS: ok").unwrap();
    // V5 the routine must NOT exclude at a certified resonant kappa (summary Task 4: a* in
    // [0.027057166036182575, 0.027057166036331716], T_min = 2.5128): midpoint, T = 3
    let (no, ntri, bad) = no_square_on_piece(0.5 * (0.027057166036182575 + 0.027057166036331716), 3.0);
    assert!(!no, "resonant spiral wrongly excluded");
    writeln!(out, "  V5 control at the certified resonant kappa = 0.0270571660362571 (midpoint of the enclosure in summary.txt), T = 3:").unwrap();
    writeln!(out, "     {ntri} triples, {bad} UNDECIDED (a fourth corner cannot be separated from the spiral), as it must be: ok").unwrap();
    // V6 fourth-corner identity: British flag |z4|^2 = |z1|^2 + |z3|^2 - |z2|^2 at t2 = 0 for one triple
    let (roots, _, _, _) = tri_roots(0.01, 1.0);
    let r = roots[0];
    let lhs = r.wre * r.wre + r.wim * r.wim;
    let rhs = i_exp(-(I::p(0.02) * r.a)) + i_exp(-(I::p(0.02) * r.g)) - I::p(1.0);
    assert!(!(lhs - rhs).excludes0() && (lhs - rhs).width() < 1e-6);
    // V7 the complete 2+2 enumeration against the independent float + Krawczyk search
    {
        let (k1, k2, r, t) = (0.02, 0.03, 0.7, 3.0);
        let (_, _, fl) = float_two_two(k1, k2, r, t, t);
        let (en, und) = two_two(k1, rg_pos(t), k2, r, rg_pos(t), true);
        let mut matched = 0;
        for c in fl.iter() {
            if en.iter().any(|e| (0..4).all(|i| !e[i].disjoint(c[i]))) {
                matched += 1;
            }
        }
        assert!(fl.len() > 0 && matched == fl.len() && und == 0, "V7 failed: float {} matched {} enumerated {} undecided {}", fl.len(), matched, en.len(), und);
        writeln!(out, "  V7 two pieces k1 = {k1}, k2 = {k2}, r = {r}, T = {t}: complete enumeration of 2+2 adjacent squares gives {} certified, 0 undecided;", en.len()).unwrap();
        writeln!(out, "     the independent float search + Krawczyk finds {} certified squares and every one of them is in the enumerated list: ok", fl.len()).unwrap();
        // 2+2 opposite on disjoint annuli is impossible (British flag); the enumeration must agree
        let (eo, uo) = two_two(k1, rg_pos(t), k2, r, rg_pos(t), false);
        assert!(eo.is_empty() && uo == 0, "V7b failed {} {}", eo.len(), uo);
        writeln!(out, "     2+2 opposite on the same two pieces (impossible by the British flag identity): enumeration gives 0 certified, 0 undecided: ok").unwrap();
    }
    writeln!(out, "  V6 British flag identity |W|^2 = e^(-2k al) + e^(-2k ga) - 1 holds on a certified triple: ok").unwrap();
    writeln!(out).unwrap();
}

fn main() {
    let pi = std::f64::consts::PI;
    let t_start = std::time::Instant::now();
    let mut out = String::new();
    writeln!(out, "twoscale: certified computations for moonshot-two-scale-coils.md").unwrap();
    writeln!(out).unwrap();
    validate(&mut out);
    print!("{out}");
    out.clear();

    // ---------------------------------------------------------------- A
    println!("A. Theorem B (junction square), check of the pencil proof. u = pi kappa.");
    println!("   Rectangle x in [-1.8u, -1.2u], y in [2.2u, 2.8u] for al = -5pi/2 + x, ga = -3pi/2 + y.");
    println!("   E1 = Re F, E2 = Im F of F = e^(w al) - 1 - i (e^(w ga) - 1). Claimed signs: E1 > 0 on x = -1.2u,");
    println!("   E1 < 0 on x = -1.8u, E2 < 0 on y = 2.2u, E2 > 0 on y = 2.8u; and for all (x, y) in the rectangle");
    println!("   -Re W in [1 + 3.39u, 1 + 4.6u + 8.9u^2], -Im W in [u - 2.92u^2, u + 8.8u^2]  (the bounds of the pencil proof).");
    {
        let mut klo = 1e-8f64;
        let mut n = 0usize;
        let mut ok = true;
        let mut oks = true;
        let mut okw = true;
        let half5 = I::p(2.5) * PI_I;
        let half3 = I::p(1.5) * PI_I;
        while klo < 0.01 {
            let khi = (klo * 1.0005).min(0.01);
            let kap = I::new(klo, khi);
            let u = PI_I * kap;
            let pb = Prob::Tri { klo, khi };
            let xs = [I::p(-1.2) * u, I::p(-1.8) * u];
            let ys = [I::p(2.2) * u, I::p(2.8) * u];
            let pieces = 16;
            for q in 0..pieces {
                let s = I::new(q as f64 / pieces as f64, (q + 1) as f64 / pieces as f64);
                let yv = u * (I::p(2.2) + I::p(0.6) * s);
                let xv = u * (I::p(-1.8) + I::p(0.6) * s);
                let e = |x: I, y: I| eval::<I>(&pb, &[x - half5, y - half3]).0;
                ok &= e(xs[0], yv)[0].lo > 0.0;
                ok &= e(xs[1], yv)[0].hi < 0.0;
                ok &= e(xv, ys[0])[1].hi < 0.0;
                ok &= e(xv, ys[1])[1].lo > 0.0;
            }
            let xb = I::new(xs[1].lo, xs[0].hi);
            let yb = I::new(ys[0].lo, ys[1].hi);
            let (wre, wim) = w_of(kap, xb - half5, yb - half3);
            let one = I::p(1.0);
            let u2 = u * u;
            oks &= ok;
            okw &= (-wre).lo >= (one + I::p(3.39) * u).hi && (-wre).hi <= (one + I::p(4.6) * u + I::p(8.9) * u2).lo;
            okw &= (-wim).lo >= (u - I::p(2.92) * u2).hi && (-wim).hi <= (u + I::p(8.8) * u2).lo;
            n += 1;
            klo = khi;
        }
        println!("   kappa in [1e-8, 0.01] covered by {n} intervals of ratio 1.0005, each side in 16 pieces:");
        println!("   four signs: {}", if oks { "CERTIFIED on every interval." } else { "UNDECIDED on at least one interval." });
        println!("   bounds on W over the whole rectangle (the box enclosure of W is cruder than the pencil bound, so failure here is not a refutation): {}",
            if okw { "CERTIFIED on every interval." } else { "UNDECIDED on at least one interval." });
    }
    println!();
    eprintln!("A done {:?}", t_start.elapsed());

    // ---------------------------------------------------------------- B
    println!("B. Junction squares: 2-turn piece e^((i-kappa) t), 0 <= t <= 4 pi, and the ray [1, oo) on the real axis.");
    println!("   Corners: P0 = (a, 0) on the ray, P1, P2, P3 on the piece (P2 the corner opposite to P0). Krawczyk in 4 unknowns.");
    for &k in &[0.01, 0.003, 0.001, 1e-4, 1e-5] {
        let u = pi * k;
        let tri = Prob::Tri { klo: k, khi: k };
        let ag = newton(&tri, &[-2.5 * pi - 1.5 * u, -1.5 * pi + 2.5 * u], 0.1).expect("tri newton");
        let (wr, wi) = {
            let (a, g) = (ag[0], ag[1]);
            ((-k * a).exp() * a.cos() + (-k * g).exp() * g.cos() - 1.0, (-k * a).exp() * a.sin() + (-k * g).exp() * g.sin())
        };
        let mu = wi.atan2(wr) + pi; // W = -|W| e^{i mu}
        let th2 = 3.0 * pi - mu;
        let a = (wr * wr + wi * wi).sqrt() * (-k * th2).exp();
        let lg = Curve::Log { k, r: 1.0 };
        let mut done = false;
        for &s in &[1.0, -1.0] {
            let pb = Prob::Sq4([Curve::Ray, lg, lg, lg], s);
            if let Some(uu) = newton(&pb, &[a, th2 + ag[0], th2, th2 + ag[1]], 0.01) {
                if let Some((kk, _)) = certify(&pb, &uu) {
                    let lim = i_exp(I::p(2.0) * PI_I * I::p(k));
                    let fourpi = I::p(4.0) * PI_I;
                    let inrange = kk[0].lo > 1.0 && kk[0].hi < lim.lo && (1..4).all(|i| kk[i].lo > 0.0 && kk[i].hi < fourpi.lo);
                    println!("   kappa = {k}: CERTIFIED square, s = {s}: a in {}, t1 {}, t2 {}, t3 {}", sh(kk[0]), sh(kk[1]), sh(kk[2]), sh(kk[3]));
                    println!("      1 < a < e^(2 pi kappa) = {:.10} and 0 < t1, t2, t3 < 4 pi: {}; (a - 1)/(pi kappa) = {:.4} (floating point)",
                        lim.lo, if inrange { "certified" } else { "UNDECIDED" }, (kk[0].mid() - 1.0) / u);
                    done = true;
                    break;
                }
            }
        }
        if !done {
            println!("   kappa = {k}: no certified square (UNDECIDED)");
        }
    }
    println!();

    // ---------------------------------------------------------------- C
    println!("C. Complete enumeration (branch and bound + Krawczyk) for one piece, kappa = 0.01:");
    println!("   N3 = number of non-trivial right isosceles triples (al, ga) with |al|, |ga| <= 2 pi T (up to +0.02);");
    println!("   'piece': certified absence of a square with all four corners on the piece;");
    println!("   'outer ray': squares with three corners on the piece and the fourth on the real axis at 1 < a <= 1.5;");
    println!("   'inner ray': the same with 0 <= a < e^(-2 pi kappa T). (|z4|^2 = |z1|^2+|z3|^2-|z2|^2 < 2, so a <= 1.5 loses nothing.)");
    for &t in &[1.0, 1.25, 2.0] {
        let k = 0.01;
        let (roots, und, amb, boxes) = tri_roots(k, t);
        let l = two_pi_t(t).hi;
        let (no_sq, _, bad0) = no_square_on_piece(k, t);
        let bad = if no_sq { 0 } else { bad0.max(1) };
        let _ = l;
        let (fo, uo) = three_plus_one(k, t, &roots, Curve::Ray, 1.0, 1.5);
        let inner = i_exp(-(I::p(k) * two_pi_t(t))).lo;
        let (fi, ui) = three_plus_one(k, t, &roots, Curve::Ray, 0.0, inner);
        println!("   T = {t}: N3 = {} (undecided boxes {und}, ambiguous pairs {amb}, boxes {boxes}); piece: {}; outer ray: {} certified, {uo} undecided; inner ray: {} certified, {ui} undecided",
            roots.len(), if bad == 0 && und + amb == 0 { "NO SQUARE (certified)".to_string() } else { format!("{bad} UNDECIDED") }, fo.len(), fi.len());
        for f in fo.iter().take(4) {
            println!("      outer: a {} t1 {} t2 {} t3 {}", sh(f[3]), sh(f[0]), sh(f[1]), sh(f[2]));
        }
        for f in fi.iter().take(3) {
            println!("      inner: a {} t1 {} t2 {} t3 {}", sh(f[3]), sh(f[0]), sh(f[1]), sh(f[2]));
        }
    }
    println!();
    eprintln!("C done {:?}", t_start.elapsed());

    // ---------------------------------------------------------------- D
    println!("D. How far beyond kappa T^2 <= 1/(4 pi) = 0.0796 is a piece free of squares? Certified by enumeration.");
    for &(k, t) in &[(0.01, 3.0), (0.01, 4.0), (0.01, 5.0), (0.02, 3.0), (0.05, 2.0)] {
        let (no, ntri, bad) = no_square_on_piece(k, t);
        println!("   kappa = {k}, T = {t}, kappa T^2 = {:.4}: {ntri} triples; {}", k * t * t,
            if no { "NO SQUARE on the piece (certified)".to_string() } else { format!("{bad} UNDECIDED") });
    }
    println!();
    eprintln!("D done {:?}", t_start.elapsed());

    // ---------------------------------------------------------------- F
    println!("F. Two concentric pieces: squares with two adjacent corners on each (2+2 pattern), by the exact reduction of the note:");
    println!("   outer e^((i-k1) t), 0 <= t <= 2 pi T1; inner r e^((i-k2) t), 0 <= t <= 2 pi T2. Float Newton on the chord equation in (a, b)");
    println!("   proposes, the position t0 comes from the linear equation, Krawczyk on the full 4-unknown square system certifies.");
    println!("   The float search is a grid of seeds and is NOT exhaustive: a count 0 is not a proof of absence.");
    for &(k1, k2, r, t1, t2) in &[
        (0.002, 0.003, 0.7, 20.0, 20.0),
        (0.002, 0.003, 0.5, 20.0, 20.0),
        (0.002, 0.002, 0.6, 20.0, 20.0),
        (0.0005, 0.0008, 0.6, 12.0, 12.0),
        (0.00002, 0.00003, 0.6, 12.0, 12.0),
        (0.002, 0.003, 0.35, 20.0, 20.0),
    ] {
        let (nroots, cand, cert) = float_two_two(k1, k2, r, t1, t2);
        println!("   k1 = {k1}, k2 = {k2}, r = {r}, T1 = {t1}, T2 = {t2}: {} float solutions (a, b) of the chord equation, {cand} of them with a position in range (floating point), {} CERTIFIED squares",
            nroots, cert.len());
        for c in cert.iter().take(2) {
            println!("      t0 {} t1 {} | t2 {} t3 {}", sh(c[0]), sh(c[1]), sh(c[2]), sh(c[3]));
        }
    }
    println!();
    eprintln!("F done {:?}", t_start.elapsed());
    println!("E. Pitch kink, COMPLETE certified search over all patterns. Arc = outer e^((i-ka) t), -2 pi T <= t <= 0, followed by");
    println!("   inner e^((i-kb) t), 0 <= t <= 2 pi T (one arc, corner in the pitch at t = 0). Patterns: 4+0 on either piece (enumeration");
    println!("   of triples), 3+1 both ways, 2+2 adjacent, 2+2 opposite. 'SQUARE-FREE' is printed only if every count is 0 with 0 undecided.");
    println!("   Counts are of labelled solutions: every 2+2 square is counted twice (the side or diagonal on the outer piece in");
    println!("   either direction); 3+1 squares are counted once. The number of squares is 3+1 counts + half of the 2+2 counts.");
    for &(kb, ratio, t) in &[(0.02, 1.3, 2.0), (0.02, 1.1, 2.0), (0.02, 1.5, 2.0), (0.02, 2.0, 2.0), (0.02, 3.0, 2.0), (0.02, 5.0, 2.0), (0.02, 0.9, 2.0), (0.02, 0.7, 2.0), (0.02, 0.5, 2.0), (0.01, 1.1, 2.0), (0.01, 1.3, 2.0), (0.01, 2.0, 2.0), (0.01, 0.9, 2.0), (0.01, 1.05, 3.0), (0.01, 1.1, 3.0), (0.01, 1.3, 3.0), (0.01, 2.0, 3.0), (0.01, 0.9, 3.0), (0.01, 1.02, 4.0), (0.01, 1.1, 4.0), (0.004, 0.9, 2.0), (0.004, 1.3, 2.0), (0.004, 3.0, 2.0)] {
        let ka = kb * ratio;
        let (ro, ri) = (rg_neg(t), rg_pos(t));
        let (no_a, _, bad_a) = no_square_on_piece(ka, t);
        let (no_b, _, bad_b) = no_square_on_piece(kb, t);
        let (tri_a, ua, ama, _) = tri_roots(ka, t);
        let (tri_b, ub, amb, _) = tri_roots(kb, t);
        let (f31, u31) = three_one(kb, ri, &tri_b, ka, 1.0, ro);
        let (f13, u13) = three_one(ka, ro, &tri_a, kb, 1.0, ri);
        let (fadj, uadj) = two_two(ka, ro, kb, 1.0, ri, true);
        let (fopp, uopp) = two_two(ka, ro, kb, 1.0, ri, false);
        let und = (if no_a { 0 } else { bad_a.max(1) }) + (if no_b { 0 } else { bad_b.max(1) }) + ua + ama + ub + amb + u31 + u13 + uadj + uopp;
        let nsq = f31.len() + f13.len() + (fadj.len() + fopp.len() + 1) / 2;
        println!("   kb = {kb}, ka/kb = {ratio}, T = {t}: 4+0 outer {}, 4+0 inner {}; 3 inner + 1 outer: {}; 3 outer + 1 inner: {}; 2+2 adjacent: {}; 2+2 opposite: {}; undecided {und}  =>  {}",
            if no_a { "none".to_string() } else { format!("{bad_a} undecided") }, if no_b { "none".to_string() } else { format!("{bad_b} undecided") },
            f31.len(), f13.len(), fadj.len(), fopp.len(),
            if nsq > 0 { format!("{nsq} CERTIFIED square(s)") } else if und == 0 { "SQUARE-FREE (certified)".to_string() } else { "UNDECIDED".to_string() });
        for f in f31.iter().chain(f13.iter()).take(3) {
            println!("      3+1: three at {} {} {} (right angle at the middle one), fourth at {}", sh(f[0]), sh(f[1]), sh(f[2]), sh(f[3]));
        }
        for f in fadj.iter().take(2) {
            println!("      adjacent: outer {} {} | inner {} {}", sh(f[0]), sh(f[1]), sh(f[2]), sh(f[3]));
        }
        for f in fopp.iter().take(2) {
            println!("      opposite: outer {} {} | inner {} {}", sh(f[0]), sh(f[1]), sh(f[2]), sh(f[3]));
        }
        eprintln!("E row done {:?}", t_start.elapsed());
    }
    println!();
    println!("G. Fourth-corner spirals, kappa = 0.01, T = 2: offset of W Lambda from Lambda in units of the gap between turns,");
    println!("   o = frac( (-ln|W|/kappa - arg W) / (2 pi) )  (floating point, unconfirmed; the triples themselves are certified).");
    {
        let (roots, _, _, _) = tri_roots(0.01, 2.0);
        let mut offs: Vec<(f64, f64, f64)> = roots
            .iter()
            .map(|r| {
                let (wr, wi) = (r.wre.mid(), r.wim.mid());
                let o = ((-(wr * wr + wi * wi).sqrt().ln() / 0.01 - wi.atan2(wr)) / (2.0 * pi)).rem_euclid(1.0);
                (o, r.a.mid(), r.g.mid())
            })
            .collect();
        offs.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let near0 = offs.iter().filter(|o| o.0 < 0.25 || o.0 > 0.75).count();
        println!("   {} triples; {} with offset within 1/4 of 0 (small squares between neighbouring turns), {} within 1/4 of 1/2 (large squares).",
            offs.len(), near0, offs.len() - near0);
        let line: Vec<String> = offs.iter().map(|o| format!("{:.4}", o.0)).collect();
        println!("   sorted offsets: {}", line.join(" "));
    }
}
