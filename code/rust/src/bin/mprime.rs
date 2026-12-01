//! Numerical test of the parity behind Theorem loc:Mprime of the gap paper (floating point for
//! the trapezoids, exact enumeration for the squares; an experiment, not a proof).
//!
//! Setting.  gamma: R/Z -> J a parametrised simple polygon, l: R/Z -> (0, 1/2) continuous.
//!   T = number of special trapezoids (x1,x2,x3,x4) in counter-clockwise parameter order with
//!       x4 = x1 + l(x1):  |x1x2| = |x2x3| = |x3x4| = a > b = |x4x1|, |x1x3| = |x2x4|;
//!   Q = number of cyclic inscribed squares (y1..y4) with a_i >= l(y_i) for all i, where a_i is
//!       the parameter length of the arc from y_i through the other three corners.
//! PREDICTION (generic case):   Q + T  is odd.
//!
//! Method for T.  For fixed u the pair (x1, x4) is known.  A special trapezoid is an isosceles
//! trapezoid on the base x1x4 = b, convex or with its legs crossing, so x2 lies on the conic
//! |p - x1|^2 = (b - 2 (p - x1).e)^2 (e the unit vector from x1 to x4; both sheets are kept),
//! a = |p - x1| > b, and x3 is the mirror image of x2 in the
//! perpendicular bisector of x1x4.  The intersections of the hyperbola with the arc (x1, x4) of
//! the polygon are found edge by edge (a quadratic each).  Along each continuous branch of such
//! x2, a trapezoid occurs when x3 crosses the polygon; crossings are located by the change of
//! the inside/outside flag of x3 and bisected in u down to width 1e-13; a crossing counts if x3
//! lands on the arc strictly between x2 and x4.  Branch births and deaths (tangency of the
//! hyperbola with an edge, or a = b) are classified at the finest level; anything unexplained
//! marks the case AMBIGUOUS.  Each case is run on two grids and must agree.
//!
//!   mprime run [collection file] [n random] [seed]     the main test
//!   mprime ellipse                                      base case: ellipses
use doorways::exact;
use num_bigint::BigInt;
use num_rational::BigRational;
use std::f64::consts::PI;
use std::sync::{Arc, Mutex};

type V = (f64, f64);
fn sub(a: V, b: V) -> V { (a.0 - b.0, a.1 - b.1) }
fn add(a: V, b: V) -> V { (a.0 + b.0, a.1 + b.1) }
fn mul(a: V, k: f64) -> V { (a.0 * k, a.1 * k) }
fn dot(a: V, b: V) -> f64 { a.0 * b.0 + a.1 * b.1 }
fn norm(a: V) -> f64 { dot(a, a).sqrt() }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn range(&mut self, a: f64, b: f64) -> f64 { a + (b - a) * self.next() }
}

#[derive(Clone)]
struct Poly {
    v: Vec<V>,
    cum: Vec<f64>, // cum[i] = arclength fraction at vertex i, cum[n] = 1
    diam: f64,
}
impl Poly {
    fn new(v: Vec<V>) -> Poly {
        let n = v.len();
        let mut cum = vec![0.0; n + 1];
        for i in 0..n {
            cum[i + 1] = cum[i] + norm(sub(v[(i + 1) % n], v[i]));
        }
        let l = cum[n];
        for c in cum.iter_mut() { *c /= l; }
        cum[n] = 1.0;
        let mut diam: f64 = 0.0;
        for a in &v { for b in &v { diam = diam.max(norm(sub(*a, *b))); } }
        Poly { v, cum, diam }
    }
    fn n(&self) -> usize { self.v.len() }
    /// edge index and local fraction of arclength fraction s (any real)
    fn locate(&self, s: f64) -> (usize, f64) {
        let s = s.rem_euclid(1.0);
        let n = self.n();
        let (mut lo, mut hi) = (0usize, n);
        while hi - lo > 1 {
            let m = (lo + hi) / 2;
            if self.cum[m] <= s { lo = m } else { hi = m }
        }
        let w = self.cum[lo + 1] - self.cum[lo];
        (lo, ((s - self.cum[lo]) / w).clamp(0.0, 1.0))
    }
    fn pt(&self, s: f64) -> V {
        let (i, f) = self.locate(s);
        let a = self.v[i];
        let b = self.v[(i + 1) % self.n()];
        add(a, mul(sub(b, a), f))
    }
    fn inside(&self, p: V) -> bool {
        let n = self.n();
        let mut c = false;
        for i in 0..n {
            let a = self.v[i];
            let b = self.v[(i + 1) % n];
            if (a.1 > p.1) != (b.1 > p.1) {
                let x = a.0 + (p.1 - a.1) / (b.1 - a.1) * (b.0 - a.0);
                if x > p.0 { c = !c; }
            }
        }
        c
    }
    /// nearest boundary point: (distance, arclength fraction, distance to nearest vertex)
    fn nearest(&self, p: V) -> (f64, f64, f64) {
        let n = self.n();
        let mut best = (f64::INFINITY, 0.0);
        let mut dv = f64::INFINITY;
        for i in 0..n {
            let a = self.v[i];
            let d = sub(self.v[(i + 1) % n], a);
            let t = (dot(sub(p, a), d) / dot(d, d)).clamp(0.0, 1.0);
            let q = add(a, mul(d, t));
            let dist = norm(sub(p, q));
            if dist < best.0 { best = (dist, self.cum[i] + t * (self.cum[i + 1] - self.cum[i])); }
            dv = dv.min(norm(sub(p, a)));
        }
        (best.0, best.1, dv)
    }
    fn arc_of(&self, e: usize, p: V) -> f64 {
        let a = self.v[e];
        let d = sub(self.v[(e + 1) % self.n()], a);
        let t = (dot(sub(p, a), d) / dot(d, d)).clamp(0.0, 1.0);
        self.cum[e] + t * (self.cum[e + 1] - self.cum[e])
    }
}

/// parametrisation u -> arclength fraction
#[derive(Clone, Debug)]
enum Par { Arc, Warp(f64, f64, f64), Edge }
impl Par {
    fn phi(&self, p: &Poly, u: f64) -> f64 {
        match self {
            Par::Arc => u,
            Par::Warp(c, k, ph) => u + c * ((2.0 * PI * k * u + ph).sin()) / (2.0 * PI * k),
            Par::Edge => {
                let n = p.n() as f64;
                let w = u.floor();
                let x = (u - w) * n;
                let i = (x.floor() as usize).min(p.n() - 1);
                w + p.cum[i] + (x - i as f64) * (p.cum[i + 1] - p.cum[i])
            }
        }
    }
    /// some u with phi(u) = s (s in [0,1)); result reduced to [0,1)
    fn inv(&self, p: &Poly, s: f64) -> f64 {
        match self {
            Par::Arc => s.rem_euclid(1.0),
            Par::Edge => {
                let (i, f) = p.locate(s);
                ((i as f64 + f) / p.n() as f64).rem_euclid(1.0)
            }
            Par::Warp(..) => {
                let (mut lo, mut hi) = (s - 0.5, s + 0.5);
                for _ in 0..80 {
                    let m = 0.5 * (lo + hi);
                    if self.phi(p, m) < s { lo = m } else { hi = m }
                }
                (0.5 * (lo + hi)).rem_euclid(1.0)
            }
        }
    }
}

#[derive(Clone)]
enum Loop { Const(f64), Trig(Vec<(f64, f64)>, f64), Table(Vec<f64>) }
impl Loop {
    fn l(&self, u: f64) -> f64 {
        match self {
            Loop::Const(c) => *c,
            Loop::Trig(co, scale) => {
                let mut g = 0.0;
                for (k, (a, b)) in co.iter().enumerate() {
                    let w = 2.0 * PI * (k + 1) as f64 * u;
                    g += a * w.cos() + b * w.sin();
                }
                0.25 + scale * g
            }
            Loop::Table(t) => {
                let m = t.len();
                let x = u.rem_euclid(1.0) * m as f64;
                let i = (x.floor() as usize) % m;
                let f = x - x.floor();
                t[i] * (1.0 - f) + t[(i + 1) % m] * f
            }
        }
    }
}
fn trig_loop(r: &mut Rng) -> Loop {
    let k = 1 + (r.next() * 4.0) as usize;
    let co: Vec<(f64, f64)> = (0..k).map(|_| (r.range(-1.0, 1.0), r.range(-1.0, 1.0))).collect();
    let mut mx: f64 = 1e-9;
    let tmp = Loop::Trig(co.clone(), 1.0);
    for i in 0..4000 { mx = mx.max((tmp.l(i as f64 / 4000.0) - 0.25).abs()); }
    let amp = r.range(0.3, 0.97) * 0.23;
    Loop::Trig(co, amp / mx)
}
/// smoothed first exit at radius r (arclength parametrisation), clamped into [0.02, 0.48]
fn exit_loop(p: &Poly, r: f64) -> Loop {
    let m = 2048;
    let mut raw = vec![0.0; m];
    for i in 0..m {
        let s = i as f64 / m as f64;
        let x = p.pt(s);
        let mut l = 0.45;
        let steps = 900;
        for j in 1..=steps {
            let d = 0.45 * j as f64 / steps as f64;
            if norm(sub(p.pt(s + d), x)) >= r { l = d; break; }
        }
        raw[i] = l;
    }
    let w = 20i64;
    let t: Vec<f64> = (0..m as i64).map(|i| {
        let mut a = 0.0;
        for d in -w..=w { a += raw[((i + d).rem_euclid(m as i64)) as usize]; }
        (a / (2 * w + 1) as f64).clamp(0.02, 0.48)
    }).collect();
    Loop::Table(t)
}

#[derive(Clone, Debug)]
struct Cand { s2: f64, a: f64, b: f64, x2: V, x3: V, inside: bool }

struct Ctx<'a> { p: &'a Poly, par: &'a Par, lp: &'a Loop }
impl Ctx<'_> {
    fn ends(&self, u: f64) -> (f64, f64) {
        let s1 = self.par.phi(self.p, u);
        let s4 = self.par.phi(self.p, u + self.lp.l(u));
        (s1, s4)
    }
    fn eval(&self, u: f64) -> Vec<Cand> {
        let p = self.p;
        let (s1, s4) = self.ends(u);
        let x1 = p.pt(s1);
        let x4 = p.pt(s4);
        let b = norm(sub(x4, x1));
        let e = mul(sub(x4, x1), 1.0 / b);
        let nrm = (-e.1, e.0);
        let mid = mul(add(x1, x4), 0.5);
        let n = p.n();
        let mut out = Vec::new();
        // walk the edges covering (s1, s4)
        let base = s1.floor();
        let (i0, _) = p.locate(s1);
        let mut i = i0;
        let mut wrap = base;
        loop {
            let lo_e = wrap + p.cum[i];
            let hi_e = wrap + p.cum[i + 1];
            let lo = lo_e.max(s1);
            let hi = hi_e.min(s4);
            if hi > lo {
                let a0 = p.v[i];
                let d = sub(p.v[(i + 1) % n], a0);
                let q0 = sub(a0, x1);
                let c0 = b - 2.0 * dot(q0, e);
                let c1 = 2.0 * dot(d, e);
                let qa = dot(d, d) - c1 * c1;
                let qb = 2.0 * dot(q0, d) + 2.0 * c0 * c1;
                let qc = dot(q0, q0) - c0 * c0;
                let mut roots: Vec<f64> = Vec::new();
                if qa.abs() < 1e-14 * dot(d, d) {
                    if qb.abs() > 0.0 { roots.push(-qc / qb); }
                } else {
                    let disc = qb * qb - 4.0 * qa * qc;
                    if disc >= 0.0 {
                        let sq = disc.sqrt();
                        let qq = -0.5 * (qb + if qb >= 0.0 { sq } else { -sq });
                        roots.push(qq / qa);
                        if qq != 0.0 { roots.push(qc / qq); }
                    }
                }
                let w = hi_e - lo_e;
                for t in roots {
                    if !(t.is_finite()) { continue; }
                    let s2 = lo_e + t * w;
                    if s2 <= lo || s2 >= hi { continue; }
                    let x2 = add(a0, mul(d, t));
                    let q = sub(x2, x1);
                    // both sheets of the squared equation are special trapezoids by the distance
                    // definition: q.e = -(a-b)/2 (convex) and q.e = (a+b)/2 (legs crossing)
                    // the crossing sheet always passes through x4 itself (a = b there); that root and
                    // anything within 1e-9 of a = b is not a candidate
                    let a = norm(q);
                    if a <= b * (1.0 + 1e-9) { continue; }
                    let r = sub(x2, mid);
                    let x3 = add(mid, add(mul(e, -dot(r, e)), mul(nrm, dot(r, nrm))));
                    out.push(Cand { s2, a, b, x2, x3, inside: p.inside(x3) });
                }
            }
            if hi_e >= s4 { break; }
            i += 1;
            if i == n { i = 0; wrap += 1.0; }
        }
        out.sort_by(|x, y| x.s2.partial_cmp(&y.s2).unwrap());
        out
    }
}

#[derive(Default, Clone)]
struct Tally { roots: Vec<(f64, f64, f64, bool)>, amb: Vec<String>, warn: Vec<String>, events: usize }

fn finalize(cx: &Ctx, u: f64, c: &Cand, t: &mut Tally) {
    let p = cx.p;
    let (s1, s4) = cx.ends(u);
    let (d, s3, _) = p.nearest(c.x3);
    let mut s3u = s3 + s1.floor();
    while s3u < s1 { s3u += 1.0; }
    let valid = s3u > c.s2 && s3u < s4;
    if d > 1e-6 * p.diam { t.amb.push(format!("flag change without crossing at u={u:.9} (dist {d:.2e})")); return; }
    let rel = c.a / c.b - 1.0;
    let (_, _, dv2) = p.nearest(c.x2);
    let (_, _, dv3) = p.nearest(c.x3);
    let m = (s3u - c.s2).abs().min((s4 - s3u).abs());
    if rel < 1e-6 { t.warn.push(format!("a/b-1={rel:.1e} at u={u:.9}")); }
    if dv2.min(dv3) < 1e-7 * p.diam { t.warn.push(format!("corner at a vertex at u={u:.9}")); }
    if m < 1e-9 { t.amb.push(format!("order margin {m:.1e} at u={u:.9}")); }
    t.roots.push((u, c.a, c.b, valid));
}

fn process(cx: &Ctx, u0: f64, c0: &[Cand], u1: f64, c1: &[Cand], t: &mut Tally) {
    let same = c0.len() == c1.len() && c0.iter().zip(c1).all(|(x, y)| x.inside == y.inside);
    if same { return; }
    if u1 - u0 > 1e-13 {
        let m = 0.5 * (u0 + u1);
        let cm = cx.eval(m);
        process(cx, u0, c0, m, &cm, t);
        process(cx, m, &cm, u1, c1, t);
        return;
    }
    // finest level: align the two sorted lists
    let tol = 1e-6;
    let (mut i, mut j) = (0, 0);
    let mut un: Vec<(&Cand, bool)> = Vec::new();
    while i < c0.len() || j < c1.len() {
        if i < c0.len() && j < c1.len() && (c0[i].s2 - c1[j].s2).abs() < tol {
            if c0[i].inside != c1[j].inside { finalize(cx, 0.5 * (u0 + u1), &c0[i], t); }
            i += 1;
            j += 1;
        } else if j >= c1.len() || (i < c0.len() && c0[i].s2 < c1[j].s2) {
            un.push((&c0[i], false));
            i += 1;
        } else {
            un.push((&c1[j], true));
            j += 1;
        }
    }
    // classify the unmatched: single with a ~ b (leaves through a = b), or a tangency pair
    let mut k = 0;
    while k < un.len() {
        let (c, side) = un[k];
        if c.a / c.b - 1.0 < 1e-5 {
            t.events += 1;
            k += 1;
        } else if k + 1 < un.len() && un[k + 1].1 == side && (un[k + 1].0.s2 - c.s2).abs() < 1e-4 && un[k + 1].0.a / un[k + 1].0.b - 1.0 >= 1e-5 {
            if un[k + 1].0.inside != c.inside {
                t.amb.push(format!("tangency pair with different flags at u={:.9}", u0));
            }
            t.events += 1;
            k += 2;
        } else if c.a / c.b - 1.0 < 1e-5 {
            t.events += 1;
            k += 1;
        } else {
            t.amb.push(format!("unexplained branch end at u={:.9} (a/b-1={:.2e})", u0, c.a / c.b - 1.0));
            k += 1;
        }
    }
}

fn count_traps(cx: &Ctx, grid: usize, off: f64) -> Tally {
    let mut t = Tally::default();
    let mut prev = cx.eval(off);
    let first = prev.clone();
    for k in 1..=grid {
        let u1 = off + k as f64 / grid as f64;
        let cur = if k == grid { first.clone() } else { cx.eval(u1) };
        // at k == grid the candidates are those of u = off shifted by one turn in s2
        let cur_cmp: Vec<Cand> = if k == grid { cx.eval(u1) } else { cur.clone() };
        process(cx, off + (k - 1) as f64 / grid as f64, &prev, u1, &cur_cmp, &mut t);
        prev = cur_cmp;
    }
    t
}

struct SqF { c: [V; 4], e: [usize; 4] }

/// squares in W: (number in W, number of cyclic squares, smallest margin)
fn squares_in_w(p: &Poly, par: &Par, lp: &Loop, sq: &[SqF]) -> (usize, usize, f64) {
    let mut q = 0;
    let mut cyc = 0;
    let mut margin = f64::INFINITY;
    for s in sq {
        let mut us: Vec<(f64, usize)> = (0..4).map(|k| (par.inv(p, p.arc_of(s.e[k], s.c[k])), k)).collect();
        us.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let idx: Vec<usize> = us.iter().map(|x| x.1).collect();
        let st = idx.iter().position(|&x| x == 0).unwrap();
        let rot: Vec<usize> = (0..4).map(|k| idx[(st + k) % 4]).collect();
        if !(rot == [0, 1, 2, 3] || rot == [0, 3, 2, 1]) { continue; }
        cyc += 1;
        let mut ok = true;
        for i in 0..4 {
            let y = us[i].0;
            let yprev = us[(i + 3) % 4].0;
            let gap = (y - yprev).rem_euclid(1.0);
            let a = 1.0 - gap;
            let m = a - lp.l(y);
            margin = margin.min(m.abs());
            if m < 0.0 { ok = false; }
        }
        if ok { q += 1; }
    }
    (q, cyc, margin)
}

fn to_exact(v: &[(i64, i64)]) -> Vec<exact::Pt> {
    v.iter().map(|&(x, y)| (BigRational::from_integer(BigInt::from(x)), BigRational::from_integer(BigInt::from(y)))).collect()
}

struct Item { name: String, v: Vec<(i64, i64)> }

fn prepare(name: &str, pts: &[V], r: &mut Rng) -> Option<Item> {
    let mut diam: f64 = 0.0;
    for a in pts { for b in pts { diam = diam.max(norm(sub(*a, *b))); } }
    let sc = 1.0e6 / diam;
    for attempt in 0..4 {
        let j = if attempt < 3 { 10.0 } else { 0.0 };
        let v: Vec<(i64, i64)> = pts.iter().map(|p| ((p.0 * sc + r.range(-j, j)).round() as i64, (p.1 * sc + r.range(-j, j)).round() as i64)).collect();
        if exact::is_simple(&to_exact(&v)) { return Some(Item { name: name.to_string(), v }); }
    }
    None
}

fn random_star(r: &mut Rng) -> Vec<V> {
    let n = 5 + (r.next() * 9.0) as usize;
    (0..n).map(|i| {
        let th = 2.0 * PI * (i as f64 + r.range(-0.3, 0.3)) / n as f64;
        let rad = r.range(0.3, 1.0);
        (rad * th.cos(), rad * th.sin())
    }).collect()
}

fn run(args: &[String]) {
    let file = args.first().cloned().unwrap_or("data/polygons.txt".into()); // copy of quasicircles/data/polygons.txt of [small]; run from the directory code/;
    let nrand: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(45);
    let seed: u64 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(20261130);
    let mut rng = Rng(seed);
    let mut items: Vec<Item> = Vec::new();
    for line in std::fs::read_to_string(&file).unwrap().lines() {
        if line.starts_with('#') || !line.contains('|') { continue; }
        let (name, poly) = line.split_once('|').unwrap();
        let pts: Vec<V> = poly.split(';').filter(|x| !x.trim().is_empty()).map(|x| { let (a, b) = x.split_once(',').unwrap(); (a.trim().parse().unwrap(), b.trim().parse().unwrap()) }).collect();
        if pts.len() > 30 { continue; }
        if let Some(it) = prepare(name, &pts, &mut rng) { items.push(it); } else { eprintln!("skip (not simple after rounding): {name}"); }
    }
    for k in 0..nrand {
        let pts = random_star(&mut rng);
        if let Some(it) = prepare(&format!("random star {k} (n={})", pts.len()), &pts, &mut rng) { items.push(it); }
    }
    let nitems = items.len();
    let work = Arc::new(Mutex::new((0usize, items)));
    let out = Arc::new(Mutex::new(Vec::<(usize, Vec<String>)>::new()));
    let mut hs = Vec::new();
    for _ in 0..16 {
        let work = work.clone();
        let out = out.clone();
        hs.push(std::thread::spawn(move || loop {
            let (idx, name, v) = {
                let mut w = work.lock().unwrap();
                if w.0 >= w.1.len() { return; }
                let i = w.0;
                w.0 += 1;
                (i, w.1[i].name.clone(), w.1[i].v.clone())
            };
            let ex = to_exact(&v);
            let res = exact::inscribed_squares(&ex);
            let mut lines = Vec::new();
            if !res.families.is_empty() {
                lines.push(format!("SKIP\t{name}\tsliding family"));
                out.lock().unwrap().push((idx, lines));
                continue;
            }
            let mut r = Rng(0x9E3779B97F4A7C15 ^ ((idx as u64 + 1) * 0x2545F4914F6CDD1D));
            for orient in 0..2 {
                let mut vf: Vec<V> = v.iter().map(|&(x, y)| (x as f64, y as f64)).collect();
                let n = vf.len();
                if orient == 1 { vf.reverse(); }
                let p = Poly::new(vf);
                let sq: Vec<SqF> = res.squares.iter().map(|s| {
                    let c = [0, 1, 2, 3].map(|k| (exact::f(&s.corners[k].0), exact::f(&s.corners[k].1)));
                    let e = [0, 1, 2, 3].map(|k| if orient == 0 { s.edges[k] } else { (2 * n - 2 - s.edges[k]) % n });
                    SqF { c, e }
                }).collect();
                let warp = |r: &mut Rng| Par::Warp(r.range(0.3, 0.9), (1 + (r.next() * 3.0) as usize) as f64, r.range(0.0, 6.28));
                let mut cases: Vec<(String, Par, Loop)> = Vec::new();
                for c in [0.07, 0.2, 0.33, 0.45] { cases.push((format!("const {c} arc"), Par::Arc, Loop::Const(c))); }
                cases.push(("const 0.25 warp".into(), warp(&mut r), Loop::Const(0.25)));
                cases.push(("const 0.4 edge".into(), Par::Edge, Loop::Const(0.4)));
                for _ in 0..4 { cases.push(("trig arc".into(), Par::Arc, trig_loop(&mut r))); }
                for _ in 0..3 { cases.push(("trig warp".into(), warp(&mut r), trig_loop(&mut r))); }
                for _ in 0..2 { cases.push(("trig edge".into(), Par::Edge, trig_loop(&mut r))); }
                for fr in [0.15, 0.3] { cases.push((format!("exit {fr} arc"), Par::Arc, exit_loop(&p, fr * p.diam))); }
                for (desc, par, lp) in cases {
                    let cx = Ctx { p: &p, par: &par, lp: &lp };
                    let (q, cyc, margin) = squares_in_w(&p, &par, &lp, &sq);
                    let minfrac = (0..n).map(|i| p.cum[i + 1] - p.cum[i]).fold(1.0, f64::min);
                    let g1 = ((40.0 / minfrac) as usize).clamp(3000, 1_500_000);
                    let t1 = count_traps(&cx, g1, 0.000123);
                    let t2 = count_traps(&cx, g1 * 7 / 3 + 1, 0.000377);
                    let n1 = t1.roots.iter().filter(|x| x.3).count();
                    let n2 = t2.roots.iter().filter(|x| x.3).count();
                    let minrel = t2.roots.iter().filter(|x| x.3).map(|x| x.1 / x.2 - 1.0).fold(f64::INFINITY, f64::min);
                    let status = if !t1.amb.is_empty() || !t2.amb.is_empty() { "AMBIGUOUS" }
                        else if n1 != n2 { "GRIDS_DIFFER" }
                        else if margin < 1e-7 { "SQUARE_ON_LOOP" }
                        else if (q + n2) % 2 == 1 { "OK" } else { "VIOLATION" };
                    let kind = desc.split(' ').next().unwrap().to_string() + " " + desc.split(' ').last().unwrap();
                    lines.push(format!("CASE\t{name}\t{}\t{desc}\t{kind}\tn={n}\tsquares={}\tcyclic={cyc}\tQ={q}\tT={n2}\tT_coarse={n1}\traw_roots={}\tevents={}\tmargin={margin:.2e}\tmin_a/b-1={minrel:.2e}\twarn={}\t{status}\t{}",
                        if orient == 0 { "fwd" } else { "rev" }, sq.len(), t2.roots.len(), t2.events, t2.warn.len(),
                        t1.amb.iter().chain(t2.amb.iter()).next().cloned().unwrap_or_default()));
                }
            }
            out.lock().unwrap().push((idx, lines));
        }));
    }
    for h in hs { h.join().unwrap(); }
    let mut o = out.lock().unwrap().clone();
    o.sort_by_key(|x| x.0);
    let mut tab: std::collections::BTreeMap<String, [usize; 6]> = Default::default();
    let mut tot = [0usize; 6];
    let mut polys = 0;
    for (_, lines) in &o {
        let mut any = false;
        for l in lines {
            println!("{l}");
            if !l.starts_with("CASE") { continue; }
            any = true;
            let f: Vec<&str> = l.split('\t').collect();
            let kind = f[4].to_string();
            let st = f[16];
            let t: usize = f[9].trim_start_matches("T=").parse().unwrap();
            let k = match st { "OK" => 0, "VIOLATION" => 1, "AMBIGUOUS" => 2, "GRIDS_DIFFER" => 3, _ => 4 };
            let e = tab.entry(kind).or_insert([0; 6]);
            e[k] += 1;
            tot[k] += 1;
            if t > 0 { e[5] += 1; tot[5] += 1; }
        }
        if any { polys += 1; }
    }
    println!("\nSUMMARY  polygons prepared {nitems}, tested {polys}");
    println!("{:<14}{:>8}{:>11}{:>11}{:>13}{:>15}{:>9}", "loop kind", "OK", "VIOLATION", "AMBIGUOUS", "GRIDS_DIFFER", "SQUARE_ON_LOOP", "T>0");
    for (k, e) in &tab { println!("{:<14}{:>8}{:>11}{:>11}{:>13}{:>15}{:>9}", k, e[0], e[1], e[2], e[3], e[4], e[5]); }
    println!("{:<14}{:>8}{:>11}{:>11}{:>13}{:>15}{:>9}", "all", tot[0], tot[1], tot[2], tot[3], tot[4], tot[5]);
}

/// Base case.  (1) Jacobian of the test map at the inscribed square of an ellipse;
/// (2) special trapezoids on loops for a fine polygon inscribed in the ellipse.
fn ellipse() {
    for &(ea, eb) in &[(1.2f64, 1.0f64), (2.0, 1.0), (4.0, 1.0)] {
        let c = ea * eb / (ea * ea + eb * eb).sqrt();
        let g = |th: f64| (ea * th.cos(), eb * th.sin());
        let th0 = (c / eb).atan2(c / ea);
        let base = [th0, PI - th0, PI + th0, 2.0 * PI - th0];
        let fmap = |t: &[f64; 4]| -> [f64; 4] {
            let x: Vec<V> = t.iter().map(|&a| g(a)).collect();
            let d = |i: usize, j: usize| norm(sub(x[i], x[j]));
            [d(0, 1) - d(1, 2), d(1, 2) - d(2, 3), d(2, 3) - d(3, 0), d(0, 2) - d(1, 3)]
        };
        let h = 1e-6;
        let mut jac = [[0.0f64; 4]; 4];
        for k in 0..4 {
            let mut tp = base;
            let mut tm = base;
            tp[k] += h;
            tm[k] -= h;
            let (fp, fm) = (fmap(&tp), fmap(&tm));
            for r in 0..4 { jac[r][k] = (fp[r] - fm[r]) / (2.0 * h); }
        }
        // determinant by elimination
        let mut m = jac;
        let mut det = 1.0;
        for col in 0..4 {
            let piv = (col..4).max_by(|&a, &b| m[a][col].abs().partial_cmp(&m[b][col].abs()).unwrap()).unwrap();
            if piv != col { m.swap(piv, col); det = -det; }
            det *= m[col][col];
            for r in col + 1..4 {
                let fct = m[r][col] / m[col][col];
                for cc in col..4 { m[r][cc] -= fct * m[col][cc]; }
            }
        }
        println!("ellipse {ea} x {eb}: square half-side {c:.6}, residual {:?}, Jacobian determinant of the test map at the square = {det:.6}", fmap(&base).map(|x| (x * 1e12).round() / 1e12));
        // fine polygon, irregular vertex angles so that it has no symmetry
        let nv = 1501;
        let mut r = Rng(77 + (ea * 100.0) as u64);
        let v: Vec<V> = (0..nv).map(|i| g(2.0 * PI * (i as f64 + r.range(-0.3, 0.3)) / nv as f64)).collect();
        let p = Poly::new(v);
        let mut loops: Vec<(String, Par, Loop)> = Vec::new();
        for cst in [0.05, 0.15, 0.25, 0.35, 0.45, 0.49] { loops.push((format!("const {cst} arc"), Par::Arc, Loop::Const(cst))); }
        for _ in 0..4 { loops.push(("trig arc".into(), Par::Arc, trig_loop(&mut r))); }
        for _ in 0..4 { loops.push(("trig warp".into(), Par::Warp(r.range(0.3, 0.9), 1.0 + (r.next() * 3.0).floor(), r.range(0.0, 6.28)), trig_loop(&mut r))); }
        // the ellipse's square, as a square "of the polygon" for the W test only (corners projected)
        let corners = [(c, c), (-c, c), (-c, -c), (c, -c)];
        for (desc, par, lp) in loops {
            let cx = Ctx { p: &p, par: &par, lp: &lp };
            let t = count_traps(&cx, 4000, 0.000123);
            let nvalid = t.roots.iter().filter(|x| x.3).count();
            // W membership of the ellipse's square
            let mut us: Vec<f64> = corners.iter().map(|&q| par.inv(&p, p.nearest(q).1)).collect();
            us.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let mut inw = true;
            let mut margin = f64::INFINITY;
            for i in 0..4 {
                let gap = (us[i] - us[(i + 3) % 4]).rem_euclid(1.0);
                let m = 1.0 - gap - lp.l(us[i]);
                margin = margin.min(m.abs());
                if m < 0.0 { inw = false; }
            }
            println!("  {desc:<16} T={nvalid} (raw crossings {}, ambiguous {})  square in W: {inw} (margin {margin:.3})  Q+T = {} -> {}",
                t.roots.len(), t.amb.len(), inw as usize + nvalid, if (inw as usize + nvalid) % 2 == 1 { "odd" } else { "EVEN" });
        }
    }
}

/// mprime debug FILE NAME fwd|rev c1,c2,...   constant loops in arclength, everything printed
fn debug(args: &[String]) {
    let text = std::fs::read_to_string(&args[0]).unwrap();
    let line = text.lines().find(|l| l.starts_with(&format!("{}|", args[1]))).expect("name");
    let pts: Vec<V> = line.split_once('|').unwrap().1.split(';').filter(|x| !x.trim().is_empty()).map(|x| { let (a, b) = x.split_once(',').unwrap(); (a.trim().parse().unwrap(), b.trim().parse().unwrap()) }).collect();
    let mut rng = Rng(20261130);
    let it = prepare(&args[1], &pts, &mut rng).unwrap();
    let res = exact::inscribed_squares(&to_exact(&it.v));
    let rev = args[2] == "rev";
    let mut vf: Vec<V> = it.v.iter().map(|&(x, y)| (x as f64, y as f64)).collect();
    let n = vf.len();
    if rev { vf.reverse(); }
    let p = Poly::new(vf);
    let sq: Vec<SqF> = res.squares.iter().map(|s| {
        let c = [0, 1, 2, 3].map(|k| (exact::f(&s.corners[k].0), exact::f(&s.corners[k].1)));
        let e = [0, 1, 2, 3].map(|k| if !rev { s.edges[k] } else { (2 * n - 2 - s.edges[k]) % n });
        SqF { c, e }
    }).collect();
    for s in &sq {
        let mut us: Vec<f64> = (0..4).map(|k| p.arc_of(s.e[k], s.c[k])).collect();
        let side = norm(sub(s.c[0], s.c[1]));
        let raw = us.clone();
        us.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let gaps: Vec<f64> = (0..4).map(|i| (us[i] - us[(i + 3) % 4]).rem_euclid(1.0)).collect();
        let mg = gaps.iter().cloned().fold(0.0, f64::max);
        println!("square side {side:.3} corners(arc, square order) {raw:.6?} largest gap {mg:.6} => size {:.6}", 1.0 - mg);
    }
    let minfrac = (0..n).map(|i| p.cum[i + 1] - p.cum[i]).fold(1.0, f64::min);
    println!("n {n} min edge fraction {minfrac:.3e}");
    // Newton continuation of each cyclic square into a trapezoid of slightly different size
    if args.get(5).map(String::as_str) == Some("newton") {
        for s in &sq {
            let mut us: Vec<f64> = (0..4).map(|k| p.arc_of(s.e[k], s.c[k])).collect();
            us.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let gaps: Vec<f64> = (0..4).map(|i| (us[i] - us[(i + 3) % 4]).rem_euclid(1.0)).collect();
            let im = (0..4).max_by(|&a, &b| gaps[a].partial_cmp(&gaps[b]).unwrap()).unwrap();
            let y: Vec<f64> = (0..4).map(|k| { let v = us[(im + k) % 4]; if v < us[im] { v + 1.0 } else { v } }).collect();
            let size = y[3] - y[0];
            if size > 0.5 { continue; }
            for del in [-0.02, -0.005, -0.001, 0.001, 0.005, 0.02] {
                let eps = size * (1.0 + del);
                let res = |z: &[f64; 3]| -> [f64; 3] {
                    let x = [p.pt(z[0]), p.pt(z[1]), p.pt(z[2]), p.pt(z[0] + eps)];
                    let d = |i: usize, j: usize| norm(sub(x[i], x[j]));
                    [d(0, 1) - d(1, 2), d(1, 2) - d(2, 3), d(0, 2) - d(1, 3)]
                };
                let mut z = [y[0], y[1], y[2]];
                for _ in 0..60 {
                    let r0 = res(&z);
                    let h = 1e-9;
                    let mut j = [[0.0; 3]; 3];
                    for k in 0..3 { let mut zp = z; zp[k] += h; let rp = res(&zp); for i in 0..3 { j[i][k] = (rp[i] - r0[i]) / h; } }
                    let det = j[0][0] * (j[1][1] * j[2][2] - j[1][2] * j[2][1]) - j[0][1] * (j[1][0] * j[2][2] - j[1][2] * j[2][0]) + j[0][2] * (j[1][0] * j[2][1] - j[1][1] * j[2][0]);
                    let mut dz = [0.0; 3];
                    for k in 0..3 {
                        let mut m = j;
                        for i in 0..3 { m[i][k] = -r0[i]; }
                        dz[k] = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) / det;
                    }
                    for k in 0..3 { z[k] += dz[k]; }
                }
                let r = res(&z);
                let x = [p.pt(z[0]), p.pt(z[1]), p.pt(z[2]), p.pt(z[0] + eps)];
                let (a, b) = (norm(sub(x[0], x[1])), norm(sub(x[3], x[0])));
                let ord = z[0] < z[1] && z[1] < z[2] && z[2] < z[0] + eps;
                let lp = Loop::Const(eps);
                let cx = Ctx { p: &p, par: &Par::Arc, lp: &lp };
                let cands = cx.eval(z[0]);
                let near = cands.iter().map(|c| (c.s2 - z[1]).abs().min((c.s2 - z[1] - 1.0).abs()).min((c.s2 - z[1] + 1.0).abs())).fold(f64::INFINITY, f64::min);
                println!("  square size {size:.6} side {:.1}: eps {eps:.6} newton x1={:.7} x2={:.7} x3={:.7} resid {:.1e} a={a:.2} b={b:.2} a>b {} ordered {ord}; candidates at this u: {} nearest s2 distance {near:.2e}",
                    norm(sub(s.c[0], s.c[1])), z[0], z[1], z[2], r[0].abs().max(r[1].abs()).max(r[2].abs()), a > b, cands.len());
            }
        }
    }
    for c in args[3].split(',') {
        let c: f64 = c.parse().unwrap();
        let (par, lp) = (Par::Arc, Loop::Const(c));
        let cx = Ctx { p: &p, par: &par, lp: &lp };
        let (q, cyc, margin) = squares_in_w(&p, &par, &lp, &sq);
        let g: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(((40.0 / minfrac) as usize).clamp(3000, 1_500_000));
        let t = count_traps(&cx, g, 0.000123);
        let nv = t.roots.iter().filter(|x| x.3).count();
        println!("eps {c}: Q={q} of {cyc} (margin {margin:.2e})  T={nv}  raw {}  events {}  amb {:?}  parity {}", t.roots.len(), t.events, t.amb, if (q + nv) % 2 == 1 { "odd OK" } else { "EVEN" });
        for r in &t.roots { println!("    root u={:.9} a={:.3} b={:.3} valid={}", r.0, r.1, r.2, r.3); }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.first().map(String::as_str) {
        Some("run") => run(&a[1..]),
        Some("ellipse") => ellipse(),
        Some("debug") => debug(&a[1..]),
        _ => eprintln!("usage: mprime run [file] [n random] [seed] | mprime ellipse"),
    }
}
