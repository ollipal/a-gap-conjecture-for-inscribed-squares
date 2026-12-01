//! flooranat: anatomy of the floor of phi found by phimin (max over cyclic squares of the smallest
//! threshold, over rho, per direction).
//!
//!   flooranat anat FILE name           EXACT: every cyclic square with its four thresholds per direction
//!                                      (rational squared distances), the vertices realising them, ties
//!                                      (exact comparisons), proved enclosure of rho; the incircle contact
//!                                      set from a rational point near the incentre (labelled as such)
//!   flooranat probe FILE name [steps]  EXACT squares and thresholds, proved rho (1e-5): pull the vertex that
//!                                      realises the forward threshold of the carrier towards the corner,
//!                                      half a per cent at a time, and report who carries phi after each step
//!   flooranat screen FILE...           FLOATING thresholds and inradius, exact squares: phi fwd, bwd per polygon
//!   flooranat run STARTS OUT secs threads mode seed cap   phimin's chain with TARGETED moves added
//!                                      (FLOATING search, exact squares at records; a proposal)
//! Helpers copied from phimin.rs and rlarge.rs.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use std::io::Write;
use std::sync::Mutex;
use std::time::Instant;

// ------------------------------------------------------------------ exact helpers (as in cert59.rs)
// ------------------------------------------------------------------ float helpers (as in rlarge.rs)
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c }
    }
    c
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn bbox(v: &[DVec2]) -> (DVec2, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    (lo, hi)
}
/// Inradius (lower estimate) and a point attaining it: grid, then pattern search.
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (lo, hi) = bbox(v);
    let g = 40;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let qq = p + DVec2::new(dx, dy) * h;
                if inside(v, qq) { let dq = bdist(v, qq); if dq > d { d = dq; p = qq; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best.0 { best = (d, p) }
    }
    best
}
fn well_simple(v: &[DVec2], tol: f64) -> bool {
    let n = v.len();
    if n < 4 { return false }
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element();
    let o = |a: DVec2, b: DVec2, c: DVec2| cross(b - a, c - a);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (b - a).length() < tol * size { return false }
        for j in 0..n {
            if j == i || j == (i + 1) % n { continue }
            if seg_dist(v[j], a, b) < tol * size { return false }
        }
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) { continue }
            let (c, d) = (v[j], v[(j + 1) % n]);
            let (o1, o2, o3, o4) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
            if (o1 > 0.0) != (o2 > 0.0) && (o3 > 0.0) != (o4 > 0.0) { return false }
        }
    }
    true
}
fn parse(s: &str) -> Vec<DVec2> {
    s.trim().split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let (x, y) = p.split_once(',').expect("x,y");
        DVec2::new(x.trim().parse().expect("x"), y.trim().parse().expect("y"))
    }).collect()
}
fn enc(v: &[DVec2]) -> String {
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element().max(1e-300);
    let dec = (7.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
    v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";")
}
fn bpos(v: &[DVec2], c: DVec2, e: usize) -> f64 {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    let t = ((c - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    if t >= 1.0 { ((e + 1) % n) as f64 } else { e as f64 + t }
}
fn fwd(a: f64, b: f64, n: usize) -> f64 { let d = b - a; if d < 0.0 { d + n as f64 } else { d } }
fn arc_vmax(v: &[DVec2], a: f64, b: f64, from: DVec2) -> f64 {
    let n = v.len();
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let mut m = 0.0f64;
    while k - a < len - 1e-12 {
        if k - a > 1e-12 { m = m.max((v[(k as usize) % n] - from).length()) }
        k += 1.0;
    }
    m
}
/// One cyclic square in floating point.
#[derive(Clone, Debug)]
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}

fn fq(x: &Q) -> f64 { exact::f(x) }
// ------------------------------------------------------------------ squares with all thresholds
#[derive(Clone, Debug)]
struct S { c: [DVec2; 4], e: [usize; 4], side: f64, mf: [f64; 4], mb: [f64; 4], round: bool, ctr: DVec2 }
impl S {
    fn tf(&self) -> f64 { self.mf.iter().cloned().fold(f64::INFINITY, f64::min) }
    fn tb(&self) -> f64 { self.mb.iter().cloned().fold(f64::INFINITY, f64::min) }
}
fn point_in_quad(c: &[DVec2; 4], p: DVec2) -> bool {
    let s: Vec<f64> = (0..4).map(|i| cross(c[(i + 1) % 4] - c[i], p - c[i])).collect();
    s.iter().all(|x| *x > 0.0) || s.iter().all(|x| *x < 0.0)
}
fn build(v: &[DVec2], list: &[([DVec2; 4], [usize; 4], f64)], c0: DVec2) -> Vec<S> {
    let n = v.len();
    let mut out = Vec::new();
    for (c, e, side) in list {
        let p: Vec<f64> = (0..4).map(|j| bpos(v, c[j], e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let diag = side * std::f64::consts::SQRT_2;
        let (mut mf, mut mb) = ([0.0; 4], [0.0; 4]);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            mf[i] = arc_vmax(v, p[a], p[b], c[a]).max(diag);
            mb[i] = arc_vmax(v, p[a], p[b], c[b]).max(diag);
        }
        let cc = [c[y[0]], c[y[1]], c[y[2]], c[y[3]]];
        let ee = [e[y[0]], e[y[1]], e[y[2]], e[y[3]]];
        let ctr = (c[0] + c[1] + c[2] + c[3]) * 0.25;
        out.push(S { c: cc, e: ee, side: *side, mf, mb, round: point_in_quad(c, c0), ctr });
    }
    out
}
struct Ev { rho: f64, c0: DVec2, sq: Vec<S>, nall: usize }
fn eval_fp(v: &[DVec2]) -> Ev {
    let (rho, c0) = inradius(v);
    let all = fp::squares(v);
    let list: Vec<([DVec2; 4], [usize; 4], f64)> = all.iter().map(|s| (s.c, s.e, s.side)).collect();
    Ev { rho, c0, sq: build(v, &list, c0), nall: all.len() }
}
/// squares from the exact enumerator on the rounded polygon; None if not simple or sliding families
fn eval_exact(v: &[DVec2]) -> Option<Ev> {
    let text = enc(v);
    let qv = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&qv) { return None }
    let res = exact::inscribed_squares(&qv);
    if !res.families.is_empty() { return None }
    let w = parse(&text);
    let (rho, c0) = inradius(&w);
    let list: Vec<([DVec2; 4], [usize; 4], f64)> = res.squares.iter().map(|s| ([0, 1, 2, 3].map(|j| DVec2::new(fq(&s.corners[j].0), fq(&s.corners[j].1))), s.edges, fq(&s.side2).sqrt())).collect();
    Some(Ev { rho, c0, sq: build(&w, &list, c0), nall: res.squares.len() })
}
fn depth_in_square(s: &S, c0: DVec2) -> f64 {
    (0..4).map(|i| seg_dist(c0, s.c[i], s.c[(i + 1) % 4])).fold(f64::INFINITY, f64::min)
}
/// deepest point of the polygon's inside lying in the closed square (grid 21 x 21), in absolute units
fn deepest_in_square(v: &[DVec2], s: &S) -> f64 {
    let (a, u, w) = (s.c[0], s.c[1] - s.c[0], s.c[3] - s.c[0]);
    let g = 20;
    let mut best = 0.0f64;
    for i in 0..=g { for j in 0..=g {
        let p = a + u * (i as f64 / g as f64) + w * (j as f64 / g as f64);
        if inside(v, p) { best = best.max(bdist(v, p)) }
    } }
    best
}
/// variant 2 of the surrogate (environment NS_VARIANT=2) adds 0.4 * min(side/rho, 2.5)/2.5 per counted square:
/// a square of side >= rho/sqrt2 cannot be small, and the threshold term alone gives no reason to shrink it.
#[derive(Clone, Copy, PartialEq)]
enum Mode { Fwd, Bwd, Max }
fn mname(m: Mode) -> &'static str { match m { Mode::Fwd => "fwd", Mode::Bwd => "bwd", Mode::Max => "max" } }
fn thr(s: &S, mode: Mode) -> f64 { match mode { Mode::Fwd => s.tf(), Mode::Bwd => s.tb(), Mode::Max => s.tf().max(s.tb()) } }
/// (phi, score): phi = max over cyclic squares of the smallest threshold / rho in the mode;
/// score = phi + 0.02 * (number of other squares within 2 per cent of the maximum) + 0.005 * (second value / phi).
fn score(e: &Ev, mode: Mode) -> (f64, f64) {
    if e.sq.is_empty() { return (f64::INFINITY, f64::INFINITY) }
    let mut t: Vec<f64> = e.sq.iter().map(|s| thr(s, mode) / e.rho).collect();
    t.sort_by(|a, b| b.partial_cmp(a).unwrap());
    let phi = t[0];
    let near = t.iter().skip(1).filter(|x| **x >= 0.98 * phi).count() as f64;
    let second = if t.len() > 1 { t[1] / phi } else { 0.0 };
    (phi, phi + 0.02 * near + 0.005 * second)
}
/// which boundary point realises max |x - from| over the arc from parameter a to b: (value, description)
fn arc_argmax(v: &[DVec2], a: f64, b: f64, from: DVec2, endpoints: &[(DVec2, &str)]) -> (f64, String) {
    let n = v.len();
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let (mut m, mut who) = (0.0f64, String::new());
    while k - a < len - 1e-12 {
        if k - a > 1e-12 {
            let d = (v[(k as usize) % n] - from).length();
            if d > m { m = d; who = format!("vertex {} at {:.0}% of the arc", (k as usize) % n, 100.0 * (k - a) / len) }
        }
        k += 1.0;
    }
    for (p, nm) in endpoints { let d = (*p - from).length(); if d > m { m = d; who = nm.to_string() } }
    (m, who)
}
fn anat(v: &[DVec2], e: &Ev) -> String {
    let n = v.len();
    let mut s = format!("rho {:.6} (floating)  squares {} cyclic {}  vertices {}\n", e.rho, e.nall, e.sq.len(), n);
    for mode in [Mode::Fwd, Mode::Bwd, Mode::Max] { s += &format!("  phi {} = {:.6}\n", mname(mode), score(e, mode).0) }
    let mut idx: Vec<usize> = (0..e.sq.len()).collect();
    idx.sort_by(|&a, &b| e.sq[b].tf().min(e.sq[b].tb()).partial_cmp(&e.sq[a].tf().min(e.sq[a].tb())).unwrap());
    for &i in idx.iter().take(6) {
        let q = &e.sq[i];
        let deep = deepest_in_square(v, q) / e.rho;
        s += &format!("  square on sides {:?}: side {:.5} rho, diagonal {:.5} rho, deepest point inside {:.3} rho, {}\n", q.e, q.side / e.rho, q.side * std::f64::consts::SQRT_2 / e.rho, deep, if q.round { "round c0" } else { "not round c0" });
        let p: Vec<f64> = (0..4).map(|j| bpos(v, q.c[j], q.e[j])).collect();
        for k in 0..4 {
            let (a, b) = (k, (k + 3) % 4);
            let ends = [(q.c[(k + 1) % 4], "corner +1"), (q.c[(k + 2) % 4], "opposite corner (diagonal)"), (q.c[(k + 3) % 4], "corner +3")];
            let (mf, wf) = arc_argmax(v, p[a], p[b], q.c[a], &ends);
            let endsb = [(q.c[k], "corner -3"), (q.c[(k + 1) % 4], "opposite corner (diagonal)"), (q.c[(k + 2) % 4], "corner -1")];
            let (mb, wb) = arc_argmax(v, p[a], p[b], q.c[b], &endsb);
            s += &format!("      T_{k}: fwd m = {:.5} rho at {}; bwd m = {:.5} rho at {}\n", mf / e.rho, wf, mb / e.rho, wb);
        }
        s += &format!("      min fwd {:.5} rho, min bwd {:.5} rho\n", q.tf() / e.rho, q.tb() / e.rho);
    }
    s
}
fn mutate(v: &[DVec2], r: &mut Rng, size: f64, cap: usize) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let u = r.f();
    if u < 0.04 && n < cap {
        let i = r.below(n);
        let m = (t[i] + t[(i + 1) % n]) * 0.5 + DVec2::new(r.sym(), r.sym()) * size * 0.002 * (0.01f64).powf(r.f());
        t.insert(i + 1, m);
        return t;
    }
    if u < 0.06 && n > 6 { let i = r.below(n); t.remove(i); return t }
    let scale = size * 0.1 * (0.0002f64).powf(r.f());
    let i = r.below(n);
    let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
    let d = DVec2::new(r.sym(), r.sym()) * scale;
    for j in 0..k { t[(i + j) % n] += d }
    t
}
/// one nearly greedy chain with restarts from the best confirmed polygon; returns (confirmed phi, polygon, report)
fn chain(name: &str, start: &[DVec2], mode: Mode, secs: f64, seed: u64, cap: usize, temp: f64) -> (f64, String, String) {
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let mut out = String::new();
    let mut v = parse(&enc(start));
    let Some(e0) = eval_exact(&v) else { return (f64::NAN, enc(start), format!("[{name}] start refused by the exact enumerator (not simple or sliding families)\n")) };
    let (phi0, mut sc) = score(&e0, mode);
    out += &format!("[{name}] mode {} START phi {:.6}  vertices {}\n{}", mname(mode), phi0, v.len(), anat(&v, &e0));
    let t0 = Instant::now();
    let (mut evals, mut acc, mut conf, mut refused) = (0u64, 0u64, 0u64, 0u64);
    let mut best = (phi0, enc(&v));      // confirmed by the exact enumerator
    let mut cur_phi = phi0;
    let mut last_restart = Instant::now();
    while t0.elapsed().as_secs_f64() < secs {
        let w = mutate(&v, &mut rng, size, cap);
        evals += 1;
        if !well_simple(&w, 3e-4) { continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 || f.sq.is_empty() { continue }
        let (fphi, fs) = score(&f, mode);
        let d = fs - sc;
        if !(d < 0.0 || rng.f() < (-d / temp).exp()) { continue }
        // candidate record: confirm with the exact enumerator before accepting anything 0.5% below the confirmed best
        if fphi < best.0 * 0.999 {
            let text = enc(&w);
            match eval_exact(&parse(&text)) {
                Some(x) => {
                    let (xphi, xs) = score(&x, mode);
                    if xphi < best.0 * 0.9998 {
                        conf += 1;
                        best = (xphi, text.clone());
                        out += &format!("[{name}] RECORD phi {:.6} (exact squares, floating thresholds) after {} evaluations, {:.0} s, {} vertices\n", xphi, evals, t0.elapsed().as_secs_f64(), parse(&text).len());
                        v = parse(&text); sc = xs; cur_phi = xphi; acc += 1;
                    } else { refused += 1 }
                }
                None => refused += 1,
            }
            continue;
        }
        v = w; sc = fs; cur_phi = fphi; acc += 1;
        // restart from the confirmed best if the walk has drifted 3% above it for 60 s
        if cur_phi > best.0 * 1.03 && last_restart.elapsed().as_secs_f64() > 60.0 {
            v = parse(&best.1);
            if let Some(x) = eval_exact(&v) { sc = score(&x, mode).1 }
            last_restart = Instant::now();
        }
    }
    // final: the current polygon if the exact enumerator confirms it below the best, else the best
    let text = enc(&v);
    if let Some(x) = eval_exact(&parse(&text)) { let (xphi, _) = score(&x, mode); if xphi < best.0 { best = (xphi, text) } }
    let w = parse(&best.1);
    let fin = eval_exact(&w);
    out += &format!("[{name}] END phi {:.6} (exact squares, floating thresholds)  vertices {}  evaluations {} accepted {} records confirmed {} refused {}\n{}POLY {}\n",
        best.0, w.len(), evals, acc, conf, refused, fin.as_ref().map_or("(exact enumeration refused)\n".to_string(), |x| anat(&w, x)), best.1);
    (best.0, best.1, out)
}
// ================================================================== flooranat: exact anatomy
use num_traits::{One, Zero};
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qcross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// vertices strictly inside the forward arc a -> b with their squared distance from `from`, farthest first
fn qarc_list(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Vec<(Q, usize)> {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut l = Vec::new();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { l.push((qd2(&v[w], from), w)) }
    }
    l.sort_by(|x, y| y.0.cmp(&x.0));
    l
}
/// one cyclic square, exact.  lab[d][i] = (squared threshold m_i, vertex realising it, list of the arc)
struct XS { k: usize, side2: Q, c: [Pt; 4], e: [usize; 4], p: [(usize, Q); 4], m: [[Q; 4]; 2], arg: [[usize; 4]; 2], lists: [Vec<Vec<(Q, usize)>>; 2] }
impl XS {
    fn theta(&self, d: usize) -> Q { self.m[d].iter().cloned().min().unwrap() }
    fn imin(&self, d: usize) -> usize { (0..4).min_by(|&a, &b| self.m[d][a].cmp(&self.m[d][b])).unwrap() }
    fn centre(&self) -> Pt { let four = Q::from_integer(4.into()); ((&self.c[0].0 + &self.c[1].0 + &self.c[2].0 + &self.c[3].0) / &four, (&self.c[0].1 + &self.c[1].1 + &self.c[2].1 + &self.c[3].1) / &four) }
}
/// all cyclic squares with exact thresholds; (list, number of all squares, number of families)
fn xsquares(v: &[Pt]) -> (Vec<XS>, usize, usize) {
    let n = v.len();
    let res = exact::inscribed_squares(v);
    let mut out = Vec::new();
    for (k, s) in res.squares.iter().enumerate() {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let z = Q::zero();
        let mut m = [[z.clone(), z.clone(), z.clone(), z.clone()], [z.clone(), z.clone(), z.clone(), z.clone()]];
        let mut arg = [[usize::MAX; 4]; 2];
        let mut lists: [Vec<Vec<(Q, usize)>>; 2] = [Vec::new(), Vec::new()];
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            for d in 0..2 {
                let from = if d == 0 { &s.corners[a] } else { &s.corners[b] };
                let l = qarc_list(v, &p[a], &p[b], from);
                // the arc contains the opposite corner, and some vertex of the arc is at least as far (convexity along edges)
                if let Some(f) = l.first() { m[d][i] = f.0.clone().max(s.side2.clone()); arg[d][i] = f.1 } else { m[d][i] = s.side2.clone() }
                lists[d].push(l);
            }
        }
        out.push(XS { k, side2: s.side2.clone(), c: [0, 1, 2, 3].map(|j| s.corners[y[j]].clone()), e: [0, 1, 2, 3].map(|j| s.edges[y[j]]), p: [0, 1, 2, 3].map(|j| p[y[j]].clone()), m, arg, lists });
    }
    (out, res.squares.len(), res.families.len())
}
fn qf(x: &Q) -> f64 { exact::f(x) }
fn rq(a: i64, b: i64) -> Q { Q::new(a.into(), b.into()) }
/// a2 <= b2 squared lengths: tied at relative tolerance tol (on lengths), decided exactly
fn tied(a2: &Q, b2: &Q, tol: &Q) -> bool { let (lo, hi) = if a2 <= b2 { (a2, b2) } else { (b2, a2) }; let f = Q::one() + tol; &(lo * &f * &f) >= hi }
fn dirname(d: usize) -> &'static str { if d == 0 { "forward" } else { "backward" } }
fn read_poly(file: &str) -> String {
    let t = std::fs::read_to_string(file).unwrap_or_else(|_| file.to_string());
    let line = t.lines().find(|l| l.contains(';')).unwrap_or("").to_string();
    let line = line.rsplit(['|', '\t']).next().unwrap_or("").to_string();
    line.trim().trim_start_matches("POLY ").to_string()
}
/// VALIDATION (rule 4).  (a) the 3-4-5 triangle has rho = 1 exactly: the enclosure must contain 1.
/// (b) the acute triangle (0,0),(4,0),(1,3) has three inscribed squares; the one on the base has side 12/7,
/// corners (4/7,0),(16/7,0),(16/7,12/7),(4/7,12/7), and forward squared thresholds {576, 522, 400, 720}/49 (by hand).
fn validate() -> bool {
    let eps = rq(1, 10_000_000);
    let t = exact::parse_poly("0,0;4,0;0,3").expect("triangle");
    let lo2 = exact::enclose_rho(&t, &eps, 4_000_000).unwrap_or_else(|_| Q::zero());
    let hi2 = &lo2 * (Q::one() + &eps) * (Q::one() + &eps);
    let rho_ok = lo2 <= Q::one() && hi2 >= Q::one();
    let v = exact::parse_poly("0,0;4,0;1,3").expect("triangle");
    let (xs, nall, nfam) = xsquares(&v);
    let want = { let mut w = vec![rq(576, 49), rq(522, 49), rq(400, 49), rq(720, 49)]; w.sort(); w };
    let sq = xs.iter().find(|s| s.side2 == rq(144, 49));
    let thr_ok = sq.map_or(false, |s| { let mut g = s.m[0].to_vec(); g.sort(); g == want });
    let ok = rho_ok && thr_ok && nall == 3 && nfam == 0 && xs.len() == 3;
    println!("VALIDATION: 3-4-5 triangle, rho enclosure contains 1: {rho_ok}.  Triangle (0,0),(4,0),(1,3): squares {nall} (want 3), families {nfam} (want 0), cyclic {} (want 3), base square of side 12/7 found: {}, its forward squared thresholds = {{576, 522, 400, 720}}/49: {thr_ok}  => {}",
        xs.len(), sq.is_some(), if ok { "PASS" } else { "FAIL" });
    ok
}
/// rational point near the incentre (float guess, exact depth)
fn near_incentre(v: &[Pt]) -> Option<(Pt, Q)> {
    let w: Vec<DVec2> = v.iter().map(|p| DVec2::new(qf(&p.0), qf(&p.1))).collect();
    let (_, c0) = inradius(&w);
    let p = (exact::parse_q(&format!("{:.9}", c0.x)).ok()?, exact::parse_q(&format!("{:.9}", c0.y)).ok()?);
    if !exact::inside(v, &p) { return None }
    let d2 = exact::bd2(v, &p);
    Some((p, d2))
}
fn anat_exact(text: &str, name: &str, cap: usize) {
    if !validate() { println!("validation failed: no output"); return }
    let v = exact::parse_poly(text).expect("polygon");
    let n = v.len();
    println!("== {name}: {n} vertices (cap of the search {cap}: {})", if n >= cap { "AT THE CAP" } else { "below the cap" });
    if !exact::is_simple(&v) { println!("NOT SIMPLE"); return }
    let (xs, nall, nfam) = xsquares(&v);
    println!("inscribed squares {nall}, sliding families {nfam}, cyclic {}   (EXACT)", xs.len());
    if nfam > 0 { println!("sliding families: list incomplete, UNDECIDED"); return }
    let eps = rq(1, 10_000_000);
    let lo2 = match exact::enclose_rho(&v, &eps, 40_000_000) { Ok(x) => x, Err(e) => { println!("rho: {e}: UNDECIDED"); return } };
    let hi2 = &lo2 * (Q::one() + &eps) * (Q::one() + &eps);
    let (rl, rh) = (qf(&lo2).sqrt(), qf(&hi2).sqrt());
    println!("rho in [{rl:.9}, {rh:.9}] (PROVED).  Lengths below are sqrt(exact rational) / rho_lo, rounded; relative width of rho 1e-7.");
    let u = |x: &Q| qf(x).sqrt() / rl;
    let tol6 = rq(1, 1_000_000);
    let tol2 = rq(1, 100);
    for d in 0..2 {
        let car = (0..xs.len()).max_by(|&a, &b| xs[a].theta(d).cmp(&xs[b].theta(d))).unwrap();
        let top = xs[car].theta(d);
        println!("-- direction {}: phi in [{:.7}, {:.7}] (exact threshold, proved rho); carrier #{} ", dirname(d), qf(&top).sqrt() / rh, qf(&top).sqrt() / rl, xs[car].k);
        let mut idx: Vec<usize> = (0..xs.len()).collect();
        idx.sort_by(|&a, &b| xs[b].theta(d).cmp(&xs[a].theta(d)));
        let (mut n1, mut n6, mut n5pc, mut n10pc) = (0, 0, 0, 0);
        for &i in &idx {
            let s = &xs[i];
            let th = s.theta(d);
            if i != car { if tied(&th, &top, &tol2) { n1 += 1 } if tied(&th, &top, &tol6) { n6 += 1 } if tied(&th, &top, &rq(5, 100)) { n5pc += 1 } if tied(&th, &top, &rq(10, 100)) { n10pc += 1 } }
            let im = s.imin(d);
            println!("   #{:<2} side {:.5}  edges {:?}  m_0..3 = {:.6} {:.6} {:.6} {:.6}  at vertices {:?}  min = m_{} = {:.6}  ({:.4} of phi)",
                s.k, u(&s.side2), s.e, u(&s.m[d][0]), u(&s.m[d][1]), u(&s.m[d][2]), u(&s.m[d][3]), s.arg[d], im, u(&th), (qf(&th) / qf(&top)).sqrt());
        }
        println!("   TIES (exact comparison of rational squares; nothing undecided): other squares within 1e-6 of phi: {n6}; within 1%: {n1}; within 5%: {n5pc}; within 10%: {n10pc}");
        // carrier in detail
        let s = &xs[car];
        let im = s.imin(d);
        let labt6 = (0..4).filter(|&i| i != im && tied(&s.m[d][i], &s.m[d][im], &tol6)).count();
        let labt2 = (0..4).filter(|&i| i != im && tied(&s.m[d][i], &s.m[d][im], &tol2)).count();
        println!("   CARRIER #{}: side {:.6} rho, diagonal {:.6} rho; minimising labelling i = {im}; other labellings tied at 1e-6: {labt6}, within 1%: {labt2}", s.k, u(&s.side2), u(&(&s.side2 * rq(2, 1))));
        let l = &s.lists[d][im];
        let from = if d == 0 { &s.c[im] } else { &s.c[(im + 3) % 4] };
        let diag2 = &s.side2 * rq(2, 1);
        println!("      threshold point: vertex {} at distance {:.7} rho from corner y_{} = ({:.6}, {:.6}); m / diagonal = {:.5}; m / side = {:.5}",
            l[0].1, u(&l[0].0), if d == 0 { im } else { (im + 3) % 4 }, qf(&from.0), qf(&from.1), (qf(&l[0].0) / qf(&diag2)).sqrt(), (qf(&l[0].0) / qf(&s.side2)).sqrt());
        let vt6 = l.iter().skip(1).filter(|x| tied(&x.0, &l[0].0, &tol6)).count();
        let vt2 = l.iter().skip(1).filter(|x| tied(&x.0, &l[0].0, &tol2)).count();
        let vt5 = l.iter().skip(1).filter(|x| tied(&x.0, &l[0].0, &rq(5, 100))).count();
        println!("      vertices of the arc T_{im}: {}; other vertices tied with the threshold vertex at 1e-6: {vt6}; within 1%: {vt2}; within 5%: {vt5}; the farthest five: {}", l.len(),
            l.iter().take(5).map(|x| format!("v{} {:.5}", x.1, u(&x.0))).collect::<Vec<_>>().join(", "));
        // position of the threshold vertex in the arc (vertex count) and whether it is next to a corner's edge
        let w = l[0].1;
        let on_edges: Vec<usize> = (0..4).filter(|&j| s.e[j] == w || (s.e[j] + 1) % n == w).collect();
        println!("      threshold vertex {} is an end of the carrier's own edges: {:?} (indices of corners); it is {} of the polygon (exact turn sign)", w, on_edges,
            { let a = qsub(&v[w], &v[(w + n - 1) % n]); let b = qsub(&v[(w + 1) % n], &v[w]); let c = qcross(&a, &b); let area = exact::area2(&v); if (c > Q::zero()) == (area > Q::zero()) { "a convex corner" } else { "a reflex corner" } });
        // angle at the threshold vertex between the direction to the corner and the two edges: is it a local max of distance along the boundary (always) and how blunt
        for j in 0..4 {
            let at_vertex = s.p[j].1.is_zero();
            let e = s.e[j];
            let dv = [qd2(&s.c[j], &v[e]), qd2(&s.c[j], &v[(e + 1) % n])];
            let near = if dv[0] < dv[1] { (e, &dv[0]) } else { ((e + 1) % n, &dv[1]) };
            println!("      corner y_{j} = ({:.6}, {:.6}) on edge {}{}; nearest end of that edge: vertex {} at {:.6} rho", qf(&s.c[j].0), qf(&s.c[j].1), e, if at_vertex { " AT A VERTEX (exact)" } else { "" }, near.0, u(near.1));
        }
    }
    // incircle
    match near_incentre(&v) {
        None => println!("incircle: no rational point found: UNDECIDED"),
        Some((p, d2)) => {
            println!("INCIRCLE.  Rational point p = ({:.9}, {:.9}) with exact depth d(p) = {:.9} = {:.9} rho_lo.  The contact set below is read off p with tolerance 1e-4 d(p): exact distances from p, NOT a proof that p is the incentre.", qf(&p.0), qf(&p.1), qf(&d2).sqrt(), u(&d2));
            let t4 = rq(1, 10_000);
            let mut touch = Vec::new();
            for i in 0..n {
                let s2 = exact::seg_d2(&p, &v[i], &v[(i + 1) % n]);
                if tied(&s2, &d2, &t4) {
                    let (a, b) = (qd2(&p, &v[i]), qd2(&p, &v[(i + 1) % n]));
                    let kind = if a == s2 { format!("at its start vertex {i}") } else if b == s2 { format!("at its end vertex {}", (i + 1) % n) } else { "in its interior".to_string() };
                    touch.push(format!("edge {i} ({kind}, {:.7} d(p))", (qf(&s2) / qf(&d2)).sqrt()));
                }
            }
            println!("   contacts ({}): {}", touch.len(), touch.join("; "));
            for d in 0..2 {
                let car = (0..xs.len()).max_by(|&a, &b| xs[a].theta(d).cmp(&xs[b].theta(d))).unwrap();
                let s = &xs[car];
                let c = s.centre();
                let inside_sq = { let sg: Vec<Q> = (0..4).map(|i| qcross(&qsub(&s.c[(i + 1) % 4], &s.c[i]), &qsub(&p, &s.c[i]))).collect(); sg.iter().all(|x| *x > Q::zero()) || sg.iter().all(|x| *x < Q::zero()) };
                let ds = (0..4).map(|i| exact::seg_d2(&p, &s.c[i], &s.c[(i + 1) % 4])).min().unwrap();
                let dist = if inside_sq { 0.0 } else { u(&ds) };
                let im = s.imin(d);
                let w = s.lists[d][im][0].1;
                println!("   {} carrier #{}: |centre - p| = {:.5} rho; p inside the square: {}; distance from p to the closed square {:.5} rho => the incircle {} the square (margin {:.3} rho; p is the incentre only to the tolerance above); threshold vertex {} is at {:.5} rho from p; contact edges that are carrier edges: {:?}",
                    dirname(d), s.k, u(&qd2(&c, &p)), inside_sq, dist, if dist < 1.0 { "MEETS" } else { "does NOT meet" }, (dist - 1.0).abs(), w, u(&qd2(&v[w], &p)), s.e.iter().filter(|e| tied(&exact::seg_d2(&p, &v[**e], &v[(**e + 1) % n]), &d2, &t4)).collect::<Vec<_>>());
                // corners inside the incircle?  (cannot be: corners are boundary points, at distance >= rho from the incentre)
                println!("      corner distances from p: {}", (0..4).map(|j| format!("{:.4}", u(&qd2(&s.c[j], &p)))).collect::<Vec<_>>().join(", "));
            }
        }
    }
    // constraints of the search
    let (mut xlo, mut xhi, mut ylo, mut yhi) = (v[0].0.clone(), v[0].0.clone(), v[0].1.clone(), v[0].1.clone());
    for p in &v { if p.0 < xlo { xlo = p.0.clone() } if p.0 > xhi { xhi = p.0.clone() } if p.1 < ylo { ylo = p.1.clone() } if p.1 > yhi { yhi = p.1.clone() } }
    let size = (&xhi - &xlo).max(&yhi - &ylo);
    let size2 = &size * &size;
    let lim = rq(3, 10_000);
    let lim2x = &lim * &lim * rq(4, 1) * &size2;          // (2 * 3e-4 * size)^2
    let short_rho = &lo2 * rq(1, 1_000_000);              // (1e-3 rho)^2
    let (mut short, mut nearlim_e, mut nearlim_v, mut coll) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut minedge = None::<Q>;
    let mut minvd = None::<Q>;
    for i in 0..n {
        let l2 = qd2(&v[i], &v[(i + 1) % n]);
        if l2 < short_rho { short.push(i) }
        if l2 < lim2x { nearlim_e.push(i) }
        if minedge.as_ref().map_or(true, |m| &l2 < m) { minedge = Some(l2.clone()) }
        for j in 0..n {
            if j == i || j == (i + 1) % n { continue }
            let s2 = exact::seg_d2(&v[j], &v[i], &v[(i + 1) % n]);
            if s2 < lim2x && !nearlim_v.contains(&(j, i)) && (j + 1) % n != i && (i + 2) % n != j { nearlim_v.push((j, i)) }
            if minvd.as_ref().map_or(true, |m| &s2 < m) { minvd = Some(s2) }
        }
        let a = qsub(&v[i], &v[(i + n - 1) % n]);
        let b = qsub(&v[(i + 1) % n], &v[i]);
        let c = qcross(&a, &b);
        if &c * &c < qdot(&a, &a) * qdot(&b, &b) * rq(1, 1_000_000) { coll.push(i) }
    }
    println!("CONSTRAINTS (exact comparisons).  size (larger side of the bounding box) = {:.4} rho.  The search refuses edges and vertex-to-edge distances below 3e-4 size = {:.5} rho.", u(&size2), 3e-4 * u(&size2));
    println!("   shortest edge {:.5} rho; smallest vertex-to-other-edge distance {:.5} rho", u(&minedge.unwrap()), u(&minvd.unwrap()));
    println!("   edges shorter than 1e-3 rho: {} {:?}", short.len(), short);
    println!("   edges shorter than twice the search limit: {} {:?}", nearlim_e.len(), nearlim_e);
    println!("   (vertex, non-neighbouring edge) pairs closer than twice the search limit: {} {:?}", nearlim_v.len(), nearlim_v);
    println!("   vertices collinear with their neighbours to 1e-3 (sine of the turn): {} {:?}", coll.len(), coll);
}
/// pull the forward threshold vertex of the carrier towards the corner, t per step; everything exact, rho proved to 1e-5
fn probe(text: &str, name: &str, steps: usize) {
    if !validate() { println!("validation failed: no output"); return }
    let mut v = exact::parse_poly(text).expect("polygon");
    let n = v.len();
    let eps = rq(1, 100_000);
    let t = rq(199, 200);
    let mut rho0 = None::<f64>;
    println!("== probe {name}: exact squares and thresholds; rho proved to relative 1e-5; phi printed as threshold / rho_lo (upper end of its enclosure)");
    println!("step\tphi_fwd\trho/rho_start\tcarrier side/rho\tcarrier edges\tlabelling\tthreshold vertex\tsecond square (theta/phi, side/rho, edges)\tcyclic\tevent");
    let mut prev: Option<([usize; 4], usize)> = None;
    for step in 0..=steps {
        if !exact::is_simple(&v) { println!("{step}\tNOT SIMPLE: stop"); return }
        let (xs, _, nfam) = xsquares(&v);
        if nfam > 0 { println!("{step}\tsliding families: UNDECIDED, stop"); return }
        if xs.is_empty() { println!("{step}\tno cyclic square?! stop"); return }
        let lo2 = match exact::enclose_rho(&v, &eps, 20_000_000) { Ok(x) => x, Err(_) => { println!("{step}\trho UNDECIDED, stop"); return } };
        let rl = qf(&lo2).sqrt();
        let r0 = *rho0.get_or_insert(rl);
        let mut idx: Vec<usize> = (0..xs.len()).collect();
        idx.sort_by(|&a, &b| xs[b].theta(0).cmp(&xs[a].theta(0)));
        let s = &xs[idx[0]];
        let im = s.imin(0);
        let w = s.lists[0][im][0].1;
        let top = s.theta(0);
        let second = idx.get(1).map(|&i| format!("{:.4}, {:.4}, {:?}", (qf(&xs[i].theta(0)) / qf(&top)).sqrt(), qf(&xs[i].side2).sqrt() / rl, xs[i].e)).unwrap_or_default();
        let event = match &prev { None => String::new(), Some((e, pw)) => if *e != s.e { "CARRIER CHANGED (another square, or the same one on other edges)".to_string() } else if *pw != w { "threshold vertex changed".to_string() } else { String::new() } };
        println!("{step}\t{:.6}\t{:.6}\t{:.5}\t{:?}\tm_{im}\tv{w} (next {})\t{second}\t{}\t{event}", qf(&top).sqrt() / rl, rl / r0, qf(&s.side2).sqrt() / rl, s.e,
            s.lists[0][im].get(1).map(|x| format!("v{} at {:.4} of it", x.1, (qf(&x.0) / qf(&top)).sqrt())).unwrap_or_default(), xs.len());
        prev = Some((s.e, w));
        let y = s.c[im].clone();
        let dv = qsub(&v[w], &y);
        v[w] = (&y.0 + &dv.0 * &t, &y.1 + &dv.1 * &t);
        let _ = n;
    }
}
fn screen(files: &[String]) {
    println!("FLOATING thresholds and inradius (proposals), exact squares.  name<TAB>vertices<TAB>phi_fwd<TAB>phi_bwd<TAB>max<TAB>cyclic");
    let mut jobs: Vec<(String, String)> = Vec::new();
    for f in files {
        let Ok(t) = std::fs::read_to_string(f) else { continue };
        for (k, line) in t.lines().filter(|l| l.contains(';')).enumerate() {
            let poly = line.rsplit(['|', '\t']).next().unwrap_or("").trim().trim_start_matches("POLY ").to_string();
            if poly.split(';').count() < 4 || poly.split(';').any(|p| p.split(',').count() != 2 || p.split(',').any(|x| x.trim().parse::<f64>().is_err())) { continue }
            jobs.push((format!("{f}:{k}"), poly));
        }
    }
    let next = Mutex::new(0usize);
    let out = Mutex::new(());
    std::thread::scope(|sc| {
        for _ in 0..6 {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let v = parse(&jobs[k].1);
                if v.len() > 150 { continue }
                let line = match eval_exact(&v) {
                    Some(e) if !e.sq.is_empty() => { let (a, b) = (score(&e, Mode::Fwd).0, score(&e, Mode::Bwd).0); format!("{}\t{}\t{:.6}\t{:.6}\t{:.6}\t{}", jobs[k].0, v.len(), a, b, a.max(b), e.sq.len()) }
                    _ => format!("{}\t{}\trefused (not simple, families or no cyclic square): UNDECIDED", jobs[k].0, v.len()),
                };
                let _g = out.lock().unwrap();
                println!("{line}");
            });
        }
    });
}
// ------------------------------------------------------------------ targeted moves
fn arg_vertex(v: &[DVec2], a: f64, b: f64, from: DVec2) -> Option<usize> {
    let n = v.len();
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let (mut m, mut who) = (0.0f64, None);
    while k - a < len - 1e-12 {
        if k - a > 1e-12 { let d = (v[(k as usize) % n] - from).length(); if d > m { m = d; who = Some((k as usize) % n) } }
        k += 1.0;
    }
    who
}
/// (threshold vertex of the carrier in the mode, its corner, the carrier's corners with their edges)
fn targets(v: &[DVec2], e: &Ev, mode: Mode) -> Option<(usize, DVec2, [DVec2; 4], [usize; 4])> {
    let q = e.sq.iter().max_by(|a, b| thr(a, mode).partial_cmp(&thr(b, mode)).unwrap())?;
    let p: Vec<f64> = (0..4).map(|j| bpos(v, q.c[j], q.e[j])).collect();
    let bw = mode == Mode::Bwd || (mode == Mode::Max && q.tb() > q.tf());
    let ms = if bw { q.mb } else { q.mf };
    let k = (0..4).min_by(|&a, &b| ms[a].partial_cmp(&ms[b]).unwrap())?;
    let from = if bw { q.c[(k + 3) % 4] } else { q.c[k] };
    let w = arg_vertex(v, p[k], p[(k + 3) % 4], from)?;
    Some((w, from, q.c, q.e))
}
fn mutate_t(v: &[DVec2], r: &mut Rng, size: f64, cap: usize, tg: &Option<(usize, DVec2, [DVec2; 4], [usize; 4])>) -> Vec<DVec2> {
    let n = v.len();
    let Some((w, from, c, e)) = tg else { return mutate(v, r, size, cap) };
    let u = r.f();
    if u > 0.5 { return mutate(v, r, size, cap) }
    let mut t = v.to_vec();
    let sc = size * 0.03 * (0.0005f64).powf(r.f());
    if u < 0.12 {
        // pull the threshold vertex towards the corner, with a little noise
        let d = (*from - t[*w]).normalize_or_zero();
        t[*w] += d * sc + DVec2::new(r.sym(), r.sym()) * sc * 0.3;
    } else if u < 0.22 && n < cap {
        // new vertex next to the threshold vertex, on one of its two edges
        let (a, b) = if r.f() < 0.5 { (*w, (*w + 1) % n) } else { ((*w + n - 1) % n, *w) };
        let s = if a == *w { 0.02 + 0.3 * r.f() } else { 0.98 - 0.3 * r.f() };
        let m = t[a] + (t[b] - t[a]) * s + DVec2::new(r.sym(), r.sym()) * sc * 0.2;
        t.insert(a + 1, m);
    } else if u < 0.32 && n < cap {
        // new vertex on a carrier edge next to the corner
        let j = r.below(4);
        let (a, b) = (e[j], (e[j] + 1) % n);
        let len = (t[b] - t[a]).length().max(1e-300);
        let off = (0.002 + 0.05 * r.f()) * size * if r.f() < 0.5 { 1.0 } else { -1.0 };
        let s = ((c[j] - t[a]).dot(t[b] - t[a]) / (len * len) + off / len).clamp(0.02, 0.98);
        let m = t[a] + (t[b] - t[a]) * s + DVec2::new(r.sym(), r.sym()) * sc * 0.2;
        t.insert(a + 1, m);
    } else if u < 0.42 {
        // move an end of a carrier edge
        let j = r.below(4);
        let i = if r.f() < 0.5 { e[j] } else { (e[j] + 1) % n };
        t[i] += DVec2::new(r.sym(), r.sym()) * sc;
    } else {
        // move the threshold vertex and a neighbour together
        let d = DVec2::new(r.sym(), r.sym()) * sc;
        t[*w] += d;
        let i = if r.f() < 0.5 { (*w + 1) % n } else { (*w + n - 1) % n };
        t[i] += d;
    }
    t
}
/// phimin's chain with the targeted move set (same acceptance, same exact confirmation of records)
fn chain_t(name: &str, start: &[DVec2], mode: Mode, secs: f64, seed: u64, cap: usize, temp: f64) -> (f64, String, String) {
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let mut out = String::new();
    let mut v = parse(&enc(start));
    let Some(e0) = eval_exact(&v) else { return (f64::NAN, enc(start), format!("[{name}] start refused by the exact enumerator\n")) };
    let (phi0, mut sc) = score(&e0, mode);
    let mut tg = targets(&v, &e0, mode);
    out += &format!("[{name}] TARGETED moves, mode {} START phi {:.6}  vertices {}\n", mname(mode), phi0, v.len());
    let t0 = Instant::now();
    let (mut evals, mut acc, mut conf, mut refused) = (0u64, 0u64, 0u64, 0u64);
    let mut best = (phi0, enc(&v));
    while t0.elapsed().as_secs_f64() < secs {
        let w = mutate_t(&v, &mut rng, size, cap, &tg);
        evals += 1;
        if !well_simple(&w, 3e-4) { continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 || f.sq.is_empty() { continue }
        let (fphi, fs) = score(&f, mode);
        let d = fs - sc;
        if !(d < 0.0 || rng.f() < (-d / temp).exp()) { continue }
        if fphi < best.0 * 0.999 {
            let text = enc(&w);
            match eval_exact(&parse(&text)) {
                Some(x) => {
                    let (xphi, xs) = score(&x, mode);
                    if xphi < best.0 * 0.9998 {
                        conf += 1;
                        best = (xphi, text.clone());
                        v = parse(&text);
                        let car = x.sq.iter().max_by(|a, b| thr(a, mode).partial_cmp(&thr(b, mode)).unwrap()).map(|q| (q.side / x.rho, q.e));
                        out += &format!("[{name}] RECORD phi {:.6} (exact squares, floating thresholds) after {} evaluations, {:.0} s, {} vertices, carrier side/rho and edges {:?}\n", xphi, evals, t0.elapsed().as_secs_f64(), v.len(), car);
                        sc = xs; acc += 1;
                        tg = targets(&v, &x, mode);
                    } else { refused += 1 }
                }
                None => refused += 1,
            }
            continue;
        }
        tg = targets(&w, &f, mode);
        v = w; sc = fs; acc += 1;
        if fphi > best.0 * 1.03 { v = parse(&best.1); if let Some(x) = eval_exact(&v) { sc = score(&x, mode).1; tg = targets(&v, &x, mode); } }
    }
    let w = parse(&best.1);
    out += &format!("[{name}] END phi {:.6} (exact squares, floating thresholds)  vertices {}  evaluations {} accepted {} records confirmed {} refused {}\nPOLY {}\n", best.0, w.len(), evals, acc, conf, refused, best.1);
    (best.0, best.1, out)
}
fn run_t(startfile: &str, outdir: &str, secs: f64, threads: usize, modes: &str, seed: u64, cap: usize) {
    std::fs::create_dir_all(outdir).ok();
    let text = std::fs::read_to_string(startfile).expect("starts");
    let mut jobs: Vec<(String, Vec<DVec2>, Mode, u64)> = Vec::new();
    for (k, line) in text.lines().filter(|l| l.contains('|')).enumerate() {
        let (name, poly) = line.split_once('|').unwrap();
        for m in modes.split(',') {
            let mode = match m { "fwd" => Mode::Fwd, "bwd" => Mode::Bwd, _ => Mode::Max };
            jobs.push((format!("{}:{}", name.trim(), mname(mode)), parse(poly), mode, seed + 1009 * k as u64 + mode as u64));
        }
    }
    println!("FLOATING POINT search with targeted moves, exact squares at every record.  {} chains, {} s each", jobs.len(), secs);
    let next = Mutex::new(0usize);
    let prog = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let (name, v, mode, sd) = &jobs[k];
                let temp = std::env::var("FLOOR_TEMP").ok().and_then(|s| s.parse().ok()).unwrap_or(0.001);
                let (phi, poly, rep) = chain_t(name, v, *mode, secs, *sd, cap, temp);
                let file = name.replace([':', ' ', '/', ',', '='], "_");
                std::fs::write(format!("{outdir}/{file}.txt"), &rep).ok();
                let mut f = prog.lock().unwrap();
                writeln!(f, "{}\tphi {:.6}\t{}", name, phi, poly).ok();
                println!("{name}: phi {phi:.6}");
            });
        }
    });
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("anat") => anat_exact(&read_poly(&a[2]), a.get(3).map_or("polygon", |s| s.as_str()), a.get(4).and_then(|s| s.parse().ok()).unwrap_or(90)),
        Some("probe") => probe(&read_poly(&a[2]), a.get(3).map_or("polygon", |s| s.as_str()), a.get(4).and_then(|s| s.parse().ok()).unwrap_or(20)),
        Some("screen") => screen(&a[2..]),
        Some("run") => run_t(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a.get(6).map(|s| s.as_str()).unwrap_or("fwd"), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(1), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(90)),
        _ => eprintln!("usage: flooranat anat FILE name [cap] | probe FILE name [steps] | screen FILE... | run STARTS OUT secs threads mode seed cap"),
    }
}
