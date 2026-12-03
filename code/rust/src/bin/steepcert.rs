// steepcert.rs -- for drafts/oscillating-pitch.md, section 3 (Theorem S, certified part).
//
// Setting. G = { +- exp(u + i Theta(u)) : u in an interval }, Theta monotone with
// |Theta(u) - Theta(u')| <= lambda |u - u'|  (pitch |d log r / d theta| >= 1/lambda everywhere).
// chir = +1: Theta non-increasing in u (the arms turn counterclockwise inwards); chir = -1: the mirror image.
// Pair condition (necessary for two points P, P' of G with |P| >= |P'|, v = P, v' = P' seen from the centre):
//   some a in [0, t], t = lambda log(|P|/|P'|), has  X cos a - D sin a = 0,
//   X = chir * cross(v, v'),  D = dot(v, v').
// If t < pi this fails exactly when X != 0 and X cos t - D sin t has the sign of X  (note, 3.2).
// Two-sided form used when the order of the radii is not decided on a box: if t < pi/2 and
// |X| cos t > |D| sin t, the condition fails in either order.
//
// PART A (INTERVAL ARITHMETIC, certified): for lambda = LAMBDA and every position O of the centre in
// the square [-R0, R0]^2, relative to the square with corners (+-1, +-1), and both chiralities, some pair of
// corners fails its pair condition. Branch and bound; a box is discarded only when one pair fails on
// the whole box by interval enclosures. A box that is not decided at the minimal size is reported as
// UNDECIDED and the claim is then NOT made.
// PART B (INTERVAL ARITHMETIC, certified): at one rational centre O1 and lambda = LAMBDA1 all three
// consecutive pair conditions HOLD with pairwise distinct radii (so a coil exists through the corners).
//
// Outward rounding: every +,-,*,/ result is widened by one ulp on each side. exp, sin, cos are Taylor
// polynomials with explicit remainders; ln is verified through exp. Interval tool copied from
// drafts/scratch/fcl_logspiral.rs. No libm value is trusted (libm is used only for guesses that are verified).
// Validation is printed first; the known answers are: constants; the case lambda = 6/5, which is proved by
// pencil in the note (the routine must discard everything); a point where the corners fit for lambda = 9/2
// (the routine must fail to discard it).

#[derive(Clone, Copy, Debug)]
struct I { lo: f64, hi: f64 }
fn dn(x: f64) -> f64 { x.next_down() }
fn up(x: f64) -> f64 { x.next_up() }
impl I {
    fn p(x: f64) -> I { I { lo: x, hi: x } }
    fn new(lo: f64, hi: f64) -> I { assert!(lo <= hi); I { lo, hi } }
    fn add(self, o: I) -> I { I { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) } }
    fn sub(self, o: I) -> I { I { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) } }
    fn mul(self, o: I) -> I {
        let c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let mut l = c[0]; let mut h = c[0];
        for x in c { if x < l { l = x } if x > h { h = x } }
        I { lo: dn(l), hi: up(h) }
    }
    fn div(self, o: I) -> I {
        assert!(o.lo > 0.0 || o.hi < 0.0, "division by an interval containing 0");
        let c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi];
        let mut l = c[0]; let mut h = c[0];
        for x in c { if x < l { l = x } if x > h { h = x } }
        I { lo: dn(l), hi: up(h) }
    }
    fn neg(self) -> I { I { lo: -self.hi, hi: -self.lo } }
    fn sq(self) -> I {
        let m = self.mul(self);
        if self.lo <= 0.0 && self.hi >= 0.0 { I { lo: 0.0, hi: m.hi } } else { I { lo: m.lo.max(0.0), hi: m.hi } }
    }
    fn abs_hi(self) -> f64 { self.lo.abs().max(self.hi.abs()) }
    fn abs_lo(self) -> f64 { if self.lo > 0.0 { self.lo } else if self.hi < 0.0 { -self.hi } else { 0.0 } }
    fn width(self) -> f64 { self.hi - self.lo }
    fn contains(self, x: f64) -> bool { self.lo <= x && x <= self.hi }
}
fn exp_pt(t: f64) -> I {
    let mut m = 0; let mut y = t;
    while y.abs() > 0.5 { y *= 0.5; m += 1; }
    let yi = I::p(y);
    let n = 22;
    let mut term = I::p(1.0); let mut sum = I::p(1.0);
    for k in 1..=n { term = term.mul(yi).div(I::p(k as f64)); sum = sum.add(term); }
    let r = up(up(term.abs_hi() * 0.5 / ((n + 1) as f64)) * 2.0);
    let mut e = I { lo: dn(sum.lo - r), hi: up(sum.hi + r) };
    for _ in 0..m { e = e.sq(); }
    e
}
fn ln_pt(y: f64) -> I {
    assert!(y > 0.0);
    let l = y.ln();
    let d = 1e-13 * (1.0 + l.abs());
    let (a, b) = (l - d, l + d);
    assert!(exp_pt(a).hi < y && exp_pt(b).lo > y, "ln verification failed");
    I { lo: a, hi: b }
}
fn ln_i(x: I) -> I { I { lo: ln_pt(x.lo).lo, hi: ln_pt(x.hi).hi } }
fn sincos(x: I) -> (I, I) {
    let mut m = 0; let mut y = x;
    while y.abs_hi() > 0.5 { y = I { lo: y.lo * 0.5, hi: y.hi * 0.5 }; m += 1; }
    let y2 = y.sq();
    let n = 12;
    let mut ts = I::p(1.0); let mut ss = I::p(1.0);
    let mut tc = I::p(1.0); let mut sc = I::p(1.0);
    for k in 1..=n {
        let kk = k as f64;
        ts = ts.mul(y2).div(I::p((2.0 * kk) * (2.0 * kk + 1.0))).neg(); ss = ss.add(ts);
        tc = tc.mul(y2).div(I::p((2.0 * kk - 1.0) * (2.0 * kk))).neg(); sc = sc.add(tc);
    }
    let rs = up(ts.abs_hi()); let rc = up(tc.abs_hi());
    let mut s = I { lo: dn(ss.lo - rs), hi: up(ss.hi + rs) }.mul(y);
    let mut c = I { lo: dn(sc.lo - rc), hi: up(sc.hi + rc) };
    for _ in 0..m {
        let s2 = I::p(2.0).mul(s).mul(c);
        let c2 = I::p(1.0).sub(I::p(2.0).mul(s.sq()));
        s = s2; c = c2;
    }
    (s, c)
}

const CORN: [(f64, f64); 4] = [(1.0, 1.0), (-1.0, 1.0), (-1.0, -1.0), (1.0, -1.0)];
const PI_LO: f64 = 3.1415926;      // < pi
const PI_HI: f64 = 3.1415927;      // > pi
const HALFPI_LO: f64 = 1.5707963;  // < pi/2

#[derive(PartialEq, Debug, Clone, Copy)]
enum Pair { Fails, Holds, Unknown }

// Ordered pair: j is the outer corner (d_j^2 > d_k^2 certified by the caller through q.lo > 1).
// Returns Fails if the pair condition fails for every O in the box, Holds if it holds for every O.
fn ordered(x: I, d: I, q: I, lambda: f64) -> Pair {
    // t = (lambda/2) ln(d_j^2/d_k^2)
    let t = I::p(lambda).mul(I::p(0.5)).mul(ln_i(q));
    // t >= pi: the interval [0, t] contains a full half turn, so the condition holds whatever the directions are
    if t.lo > PI_HI { return Pair::Holds; }
    if !(t.hi < PI_LO) || !(t.lo >= 0.0) { return Pair::Unknown; }
    let (s, c) = sincos(t);
    let f = x.mul(c).sub(d.mul(s));
    if x.lo > 0.0 { if f.lo > 0.0 { return Pair::Fails; } if f.hi < 0.0 { return Pair::Holds; } }
    if x.hi < 0.0 { if f.hi < 0.0 { return Pair::Fails; } if f.lo > 0.0 { return Pair::Holds; } }
    Pair::Unknown
}
// Unordered pair: fails in either order if t_hi < pi/2 and |X| cos t_hi > |D| sin t_hi.
fn two_sided(x: I, d: I, q: I, lambda: f64) -> bool {
    let l = ln_i(q);
    let labs = l.abs_hi();
    let t_hi = up(up(lambda * 0.5) * labs);
    if !(t_hi < HALFPI_LO) { return false; }
    let (s, c) = sincos(I::new(0.0, t_hi));
    // cos decreasing, sin increasing on [0, pi/2]: worst case at t_hi
    let lhs = dn(x.abs_lo() * c.lo.max(0.0));
    let rhs = up(d.abs_hi() * s.hi);
    c.lo > 0.0 && lhs > rhs
}
// Does some pair fail on the whole box (ox, oy) for chirality ch?
fn box_fails(ox: I, oy: I, ch: f64, lambda: f64) -> bool {
    let mut vx = [I::p(0.0); 4]; let mut vy = [I::p(0.0); 4]; let mut d2 = [I::p(0.0); 4];
    for j in 0..4 {
        vx[j] = I::p(CORN[j].0).sub(ox); vy[j] = I::p(CORN[j].1).sub(oy);
        d2[j] = vx[j].sq().add(vy[j].sq());
    }
    for j in 0..4 { for k in 0..4 { if j != k {
        if d2[k].lo <= 0.0 || d2[j].lo <= 0.0 { continue; }
        let cross = vx[j].mul(vy[k]).sub(vy[j].mul(vx[k]));
        let x = I::p(ch).mul(cross);
        let d = vx[j].mul(vx[k]).add(vy[j].mul(vy[k]));
        let q = d2[j].div(d2[k]);
        if q.lo > 1.0 {
            if ordered(x, d, q, lambda) == Pair::Fails { return true; }
        } else if j < k && q.hi >= 1.0 {
            if two_sided(x, d, q, lambda) { return true; }
        }
    } } }
    false
}
// Branch and bound on [x0,x1] x [y0,y1]. Returns (boxes discarded, boxes undecided, smallest side used).
fn bnb(x0: f64, x1: f64, y0: f64, y1: f64, ch: f64, lambda: f64, min_side: f64) -> (u64, u64, f64) {
    let mut stack = vec![(x0, x1, y0, y1)];
    let (mut done, mut bad, mut smallest) = (0u64, 0u64, f64::INFINITY);
    while let Some((a, b, c, d)) = stack.pop() {
        if box_fails(I::new(a, b), I::new(c, d), ch, lambda) {
            done += 1; smallest = smallest.min((b - a).min(d - c)); continue;
        }
        if (b - a).max(d - c) < min_side { bad += 1; continue; }
        let (mx, my) = (0.5 * (a + b), 0.5 * (c + d));   // exact midpoints of dyadic boxes
        stack.push((a, mx, c, my)); stack.push((mx, b, c, my)); stack.push((a, mx, my, d)); stack.push((mx, b, my, d));
    }
    (done, bad, smallest)
}

fn main() {
    println!("steepcert: squares on symmetric double coils with pitch >= 1/lambda (interval arithmetic)");
    println!("== validation (every line must say ok) ==");
    let mut ok = true;
    let mut chk = |name: &str, x: I, v: f64, wmax: f64| {
        let good = x.contains(v) && x.width() <= wmax;
        println!("  {:<34} [{:.17e}, {:.17e}] contains {:.16e}: {}", name, x.lo, x.hi, v, if good { "ok" } else { "FAILED" });
        if !good { ok = false; }
    };
    chk("exp(1)", exp_pt(1.0), 2.718281828459045, 1e-13);
    chk("ln(2)", ln_pt(2.0), 0.6931471805599453, 1e-12);
    let (s1, c1) = sincos(I::p(1.0));
    chk("sin(1)", s1, 0.8414709848078965, 1e-13);
    chk("cos(1)", c1, 0.5403023058681398, 1e-13);
    let (s3, c3) = sincos(I::p(3.0));
    chk("sin(3)", s3, 0.1411200080598672, 1e-12);
    chk("cos(3)", c3, -0.9899924966004454, 1e-12);
    // pi bounds: sin(PI_LO) > 0, cos(HALFPI_LO) > 0, and sin(3.1415927) < 0, cos(1.5707964) < 0
    {
        let (sp, _) = sincos(I::p(PI_LO)); let (_, ch) = sincos(I::p(HALFPI_LO));
        let (sp2, _) = sincos(I::p(PI_HI)); let (_, ch2) = sincos(I::p(1.5707964));
        let good = sp.lo > 0.0 && ch.lo > 0.0 && sp2.hi < 0.0 && ch2.hi < 0.0;
        println!("  PI_LO < pi < 3.1415927 and HALFPI_LO < pi/2 < 1.5707964: {}", if good { "ok" } else { "FAILED" });
        if !good { ok = false; }
    }
    // pair routine on the exact logarithmic double spiral kappa = 1/2 (lambda0 = 2): P = e^{w 0.3}, P' = -e^{w 1.7},
    // w = i - kappa. The pair condition must HOLD for lambda = 2.01 and FAIL for lambda = 1.99, chirality +1.
    {
        let kap = 0.5;
        let pt = |th: f64, sg: f64| { let r = exp_pt(-kap * th); let (s, c) = sincos(I::p(th)); (I::p(sg).mul(r).mul(c), I::p(sg).mul(r).mul(s)) };
        let a = pt(0.3, 1.0); let b = pt(1.7, -1.0);
        let x = a.0.mul(b.1).sub(a.1.mul(b.0));
        let d = a.0.mul(b.0).add(a.1.mul(b.1));
        let q = a.0.sq().add(a.1.sq()).div(b.0.sq().add(b.1.sq()));
        let r1 = ordered(x, d, q, 2.01); let r2 = ordered(x, d, q, 1.99);
        let good = r1 == Pair::Holds && r2 == Pair::Fails;
        println!("  pair routine on the double log spiral kappa = 1/2: lambda 2.01 -> {:?}, lambda 1.99 -> {:?}: {}", r1, r2, if good { "ok" } else { "FAILED" });
        if !good { ok = false; }
        let r3 = ordered(x.neg(), d, q, 2.01);
        let good3 = r3 == Pair::Fails;
        println!("  same pair, wrong chirality, lambda 2.01 -> {:?} (expected Fails): {}", r3, if good3 { "ok" } else { "FAILED" });
        if !good3 { ok = false; }
    }
    // known answer 1: lambda = 6/5 is proved by pencil (note, Theorem S(a)): everything must be discarded.
    {
        let mut tot = (0u64, 0u64);
        for ch in [1.0, -1.0] { let r = bnb(-9.0, 9.0, -9.0, 9.0, ch, 1.2, 1e-6); tot.0 += r.0; tot.1 += r.1; }
        let good = tot.1 == 0;
        println!("  known answer lambda = 6/5 on [-9,9]^2, both chiralities: {} boxes discarded, {} undecided: {}", tot.0, tot.1, if good { "ok" } else { "FAILED" });
        if !good { ok = false; }
    }
    // known answer 2: at O1 the corners fit for lambda = 9/2 (certified in Part B below); a box around O1 must NOT be discarded.
    let o1 = (0.58, -1.26);
    {
        let b = I::new(o1.0 - 1e-9, o1.0 + 1e-9); let c = I::new(o1.1 - 1e-9, o1.1 + 1e-9);
        let f = box_fails(b, c, -1.0, 4.5);
        println!("  negative control: box around O1 = ({}, {}), chirality -1, lambda = 9/2 discarded: {} (expected false): {}", o1.0, o1.1, f, if !f { "ok" } else { "FAILED" });
        if f { ok = false; }
    }
    if !ok { println!("VALIDATION FAILED; nothing below may be used."); return; }
    println!("validation PASSED");

    println!("== PART A (certified): lambda = 4, O in [-9,9]^2, both chiralities ==");
    let lambda = 4.0;
    let mut all_ok = true;
    for ch in [1.0, -1.0] {
        let (done, bad, smallest) = bnb(-9.0, 9.0, -9.0, 9.0, ch, lambda, 1e-7);
        println!("  chirality {:+}: {} boxes discarded, {} UNDECIDED, smallest box side {:.3e}", ch, done, bad, smallest);
        if bad != 0 { all_ok = false; }
    }
    if all_ok {
        println!("  RESULT (CERT): for lambda = 4, every O in [-9,9]^2 and both chiralities: some pair of corners of the square (+-1,+-1) fails its pair condition.");
    } else {
        println!("  RESULT: UNDECIDED boxes remain; the claim of Part A is NOT made.");
    }
    println!("== margin (certified in the same way; not used in the note beyond the remark in 3.4) ==");
    for lam in [4.25, 4.3] {
        let mut tot = (0u64, 0u64);
        for ch in [1.0, -1.0] { let r = bnb(-9.0, 9.0, -9.0, 9.0, ch, lam, 1e-7); tot.0 += r.0; tot.1 += r.1; }
        println!("  lambda = {}: {} boxes discarded, {} undecided{}", lam, tot.0, tot.1, if tot.1 == 0 { "  (CERT: no square)" } else { "  (UNDECIDED)" });
    }

    println!("== PART B (certified): O1 = (29/50, -63/50) as binary64 numbers ({:e}, {:e}), chirality -1, lambda = 9/2 ==", o1.0, o1.1);
    {
        let ox = I::p(o1.0); let oy = I::p(o1.1); let ch = -1.0; let lam = 4.5;
        let mut v: Vec<(I, I, I, usize)> = (0..4).map(|j| { let a = I::p(CORN[j].0).sub(ox); let b = I::p(CORN[j].1).sub(oy); (a, b, a.sq().add(b.sq()), j) }).collect();
        v.sort_by(|a, b| b.2.lo.partial_cmp(&a.2.lo).unwrap());
        let mut good = true;
        for k in 0..3 {
            let (j, kk) = (v[k], v[k + 1]);
            let q = j.2.div(kk.2);
            let x = I::p(ch).mul(j.0.mul(kk.1).sub(j.1.mul(kk.0)));
            let d = j.0.mul(kk.0).add(j.1.mul(kk.1));
            let r = if q.lo > 1.0 { ordered(x, d, q, lam) } else { Pair::Unknown };
            println!("  corners {} (outer, |.|^2 in [{:.9}, {:.9}]) and {} (inner, |.|^2 in [{:.9}, {:.9}]): pair condition {:?}", j.3, j.2.lo, j.2.hi, kk.3, kk.2.lo, kk.2.hi, r);
            if r != Pair::Holds { good = false; }
        }
        if good { println!("  RESULT (CERT): the four corners have pairwise distinct radii and the three consecutive pair conditions hold for lambda = 9/2."); }
        else { println!("  RESULT: UNDECIDED; the claim of Part B is NOT made."); }
    }
}
