//! floor2: second pass on the floor of phi (after flooranat).  A descent with moves aimed at the fold,
//! and an exact location of the fold.
//!
//!   floor2 run STARTS OUT secs threads mode seed cap   FLOATING search (a proposal), exact squares at records.
//!        Moves: phimin's, flooranat's targeted ones, and: clip / scale the near-circular arc T_i about the
//!        corner y_i; moves of the vertices next to the edges that carry the squares born at the fold (found by
//!        a floating clip of the arc); smooth bumps, bends and squeezes of the gap arc (the incircle's part).
//!   floor2 fold FILE name OUT [vertex|arc]   locate the fold.  The pull is bisected in FLOATING point; the two
//!        ends of the bracket are then decided EXACTLY (rational squares and thresholds, proved rho).
//!        vertex: the forward threshold vertex goes to (1-t) of its distance from the corner y_i.
//!        arc:    every vertex of T_i farther than (1-t) m from y_i is put at distance (1-t) m.
//!        The pulled polygons are rounded to the printed decimals; every exact statement is about the printed
//!        polygon.  What the exact check does not confirm is printed as UNDECIDED.
//! Environment of `run`: FLOOR_TEMP (temperature, default 2e-4), FLOOR_STEP (relative step of a record that is
//! confirmed exactly, default 1e-3), FLOOR_TOL (simplicity margin as a fraction of the size, default 3e-4),
//! FLOOR_HOLD=h (HOLD mode: the arc of the start carrier is clipped to h m, which may cross the fold; that carrier
//! is tracked and must keep its threshold <= h phi_start; the search then works on the squares born at the fold).
//! Helpers copied from flooranat.rs (which copied phimin.rs and rlarge.rs).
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
// ================================================================== floor2: moves aimed at the fold
/// vertices strictly inside the forward arc from parameter a to b, in boundary order
fn arc_vertices(n: usize, a: f64, b: f64) -> Vec<usize> {
    let len = fwd(a, b, n);
    let mut k = a.floor() + 1.0;
    let mut l = Vec::new();
    while k - a < len - 1e-12 { if k - a > 1e-12 { l.push((k as usize) % n) } k += 1.0; }
    l
}
/// the carrier in the mode: threshold vertex w, its corner, threshold m, the arc T_i, the gap arc, the mouth
struct Tg { w: usize, from: DVec2, m: f64, arc: Vec<usize>, gap: Vec<usize>, rho: f64, c0: DVec2, mouth: DVec2 }
fn targets2(v: &[DVec2], e: &Ev, mode: Mode) -> Option<Tg> {
    let n = v.len();
    let q = e.sq.iter().max_by(|a, b| thr(a, mode).partial_cmp(&thr(b, mode)).unwrap())?;
    let p: Vec<f64> = (0..4).map(|j| bpos(v, q.c[j], q.e[j])).collect();
    let bw = mode == Mode::Bwd || (mode == Mode::Max && q.tb() > q.tf());
    let ms = if bw { q.mb } else { q.mf };
    let k = (0..4).min_by(|&a, &b| ms[a].partial_cmp(&ms[b]).unwrap())?;
    let from = if bw { q.c[(k + 3) % 4] } else { q.c[k] };
    let (a, b) = (p[k], p[(k + 3) % 4]);
    let w = arg_vertex(v, a, b, from)?;
    Some(Tg { w, from, m: (v[w] - from).length(), arc: arc_vertices(n, a, b), gap: arc_vertices(n, b, a), rho: e.rho, c0: e.c0, mouth: (q.c[k] + q.c[(k + 3) % 4]) * 0.5 })
}
/// every vertex of the arc farther than (1 - t) m from the corner is put at distance (1 - t) m
fn clip(v: &[DVec2], g: &Tg, t: f64) -> Vec<DVec2> {
    let r = g.m * (1.0 - t);
    let mut o = v.to_vec();
    for &i in &g.arc { let d = o[i] - g.from; let l = d.length(); if l > r { o[i] = g.from + d * (r / l) } }
    o
}
/// FLOATING: clip the arc until phi jumps by 5 per cent; (pull, edges of the squares that then carry phi)
fn fold_probe(v: &[DVec2], g: &Tg, phi: f64, mode: Mode) -> Option<(f64, Vec<usize>)> {
    for t in [0.002, 0.004, 0.008, 0.016, 0.032] {
        let w = clip(v, g, t);
        let f = eval_fp(&w);
        if f.sq.is_empty() || f.rho <= 0.0 { continue }
        let p2 = score(&f, mode).0;
        if p2 > 1.05 * phi {
            let mut ed = Vec::new();
            for s in &f.sq { if thr(s, mode) / f.rho >= 0.9 * p2 { for x in s.e { if !ed.contains(&x) { ed.push(x) } } } }
            return Some((t, ed));
        }
    }
    None
}
const KINDS: [&str; 8] = ["phimin", "targeted(flooranat)", "clip arc", "scale band", "fold edges", "gap bump", "gap bend", "gap squeeze"];
fn mutate2(v: &[DVec2], r: &mut Rng, size: f64, cap: usize, tg: &Option<Tg>, fe: &[usize], old: &Option<(usize, DVec2, [DVec2; 4], [usize; 4])>) -> (Vec<DVec2>, usize) {
    let n = v.len();
    let Some(g) = tg else { return (mutate(v, r, size, cap), 0) };
    let u = r.f();
    if u < 0.12 { return (mutate(v, r, size, cap), 0) }
    if u < 0.40 { return (mutate_t(v, r, size, cap, old), 1) }
    let mut t = v.to_vec();
    let sc = size * 0.03 * (0.0005f64).powf(r.f());
    let dl = (sc * 0.3 / g.m).min(0.02);
    let rnd = |r: &mut Rng| DVec2::new(r.sym(), r.sym());
    if u < 0.50 { return (clip(v, g, dl), 2) }
    if u < 0.57 {
        let band = if r.f() < 0.7 { 0.01 } else { 0.03 };
        let f = 1.0 - dl * if r.f() < 0.85 { 1.0 } else { -1.0 };
        for &i in &g.arc { let d = t[i] - g.from; if d.length() >= (1.0 - band) * g.m { t[i] = g.from + d * f } }
        return (t, 3);
    }
    if u < 0.77 && !fe.is_empty() {
        let e = fe[r.below(fe.len())] % n;
        let pull = r.f() < 0.5;
        if r.f() < 0.2 && n < cap {
            let (a, b) = (e, (e + 1) % n);
            let m = t[a] + (t[b] - t[a]) * (0.15 + 0.7 * r.f()) + rnd(r) * sc * 0.3;
            if pull { t = clip(&t, g, dl) }
            t.insert(a + 1, m);
            return (t, 4);
        }
        let k = 1 + r.below(3);
        let i0 = (e + 1 + n - r.below(k + 1)) % n;
        let d = rnd(r) * sc;
        for j in 0..k { t[(i0 + j) % n] += d }
        if pull { t = clip(&t, g, dl) }
        return (t, 4);
    }
    if u < 0.88 && g.gap.len() >= 3 {
        let k = 2 + r.below(9.min(g.gap.len() - 1));
        let k = k.min(g.gap.len());
        let s0 = r.below(g.gap.len() - k + 1);
        let d = rnd(r) * sc;
        for j in 0..k { let wgt = (std::f64::consts::PI * (j as f64 + 0.5) / k as f64).sin(); t[g.gap[s0 + j]] += d * wgt }
        if r.f() < 0.5 { t = clip(&t, g, dl) }
        return (t, 5);
    }
    if u < 0.94 && !g.gap.is_empty() {
        let ang = sc / size * 3.0 * r.sym();
        let far = g.gap.iter().map(|&i| (t[i] - g.mouth).length()).fold(1e-300, f64::max);
        let pw = 1.0 + 2.0 * r.f();
        for &i in &g.gap {
            let d = t[i] - g.mouth;
            let a = ang * (d.length() / far).powf(pw);
            t[i] = g.mouth + DVec2::new(d.x * a.cos() - d.y * a.sin(), d.x * a.sin() + d.y * a.cos());
        }
        return (t, 6);
    }
    let th = r.f() * std::f64::consts::PI;
    let nrm = DVec2::new(th.cos(), th.sin());
    let del = sc / size * 2.0 * if r.f() < 0.8 { 1.0 } else { -1.0 };
    for &i in &g.gap {
        let d = t[i] - g.c0;
        let wgt = ((d.length() / g.rho - 1.05) / 0.25).clamp(0.0, 1.0);
        t[i] -= nrm * (d.dot(nrm) * del * wgt);
    }
    (t, 7)
}
/// HOLD mode: the tracked square (nearest centre, side within 25 per cent) must exist with threshold <= cap; returns the
/// updated track.  Without a track: always Some.
fn tracked(e: &Ev, tr: &Option<(DVec2, f64, f64)>, mode: Mode) -> Option<Option<(DVec2, f64, f64)>> {
    let Some((c, side, cap)) = tr else { return Some(None) };
    let q = e.sq.iter().filter(|q| (q.side - side).abs() < 0.25 * side).min_by(|a, b| a.ctr.distance(*c).partial_cmp(&b.ctr.distance(*c)).unwrap())?;
    if q.ctr.distance(*c) > 0.3 * side || thr(q, mode) / e.rho > *cap { return None }
    Some(Some((q.ctr, q.side, *cap)))
}
fn fold_or_top(v: &[DVec2], tg: &Option<Tg>, phi: f64, mode: Mode, hold: bool) -> Option<(f64, Vec<usize>)> {
    let g = tg.as_ref()?;
    if !hold { return fold_probe(v, g, phi, mode) }
    let e = eval_fp(v);
    let mut ed = Vec::new();
    for s in &e.sq { if thr(s, mode) / e.rho >= 0.98 * phi { for x in s.e { if !ed.contains(&x) { ed.push(x) } } } }
    Some((0.0, ed))
}
fn chain2(name: &str, start: &[DVec2], mode: Mode, secs: f64, seed: u64, cap: usize, temp: f64, step: f64, outbase: &str, hold: Option<f64>) -> (f64, String) {
    // simplicity margin of the search as a fraction of the size (phimin and flooranat: 3e-4); environment FLOOR_TOL
    let tolm: f64 = std::env::var("FLOOR_TOL").ok().and_then(|s| s.parse().ok()).unwrap_or(3e-4);
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let log = |s: &str| { if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outbase}.txt")) { let _ = f.write_all(s.as_bytes()); } };
    let mut v = parse(&enc(start));
    let Some(mut e0) = eval_exact(&v) else { log(&format!("[{name}] start refused by the exact enumerator: UNDECIDED\n")); return (f64::NAN, enc(start)) };
    // HOLD mode: the arc of the start carrier is clipped to hold * m and the carrier (tracked by its centre) must keep
    // its threshold at or below hold * phi_start; the search then works on the squares born at the fold.
    let mut track: Option<(DVec2, f64, f64)> = None;
    if let Some(h) = hold {
        let p00 = score(&e0, mode).0;
        let Some(g) = targets2(&v, &e0, mode) else { return (f64::NAN, enc(start)) };
        let Some(q) = e0.sq.iter().max_by(|a, b| thr(a, mode).partial_cmp(&thr(b, mode)).unwrap()) else { return (f64::NAN, enc(start)) };
        track = Some((q.ctr, q.side, h * p00 * (1.0 + 1e-6)));
        let v00 = v.clone();
        let mut got = None;
        for attempt in 0..6 {
            // clipped vertices get a small random inward offset (the clip alone puts many vertices on one circle)
            let mut c = clip(&v00, &g, 1.0 - h);
            for &i in &g.arc { if c[i] != v00[i] { let d = c[i] - g.from; c[i] = g.from + d * (1.0 - 2e-4 * (attempt as f64) * rng.f()) } }
            let c = parse(&enc(&c));
            let simple = well_simple(&c, 1e-6);
            match eval_exact(&c) { Some(x) => { got = Some((c, x)); break } None => log(&format!("[{name}] HOLD: clipped start, attempt {attempt}: refused by the exact enumerator (floating simplicity test: {simple})\n")) }
        }
        let Some((c, e1)) = got else { log(&format!("[{name}] HOLD: clipped start refused by the exact enumerator: UNDECIDED\n")); return (f64::NAN, enc(start)) };
        v = c;
        e0 = e1;
        match tracked(&e0, &track, mode) { Some(t) => track = t, None => { log(&format!("[{name}] HOLD: the tracked carrier is lost or above the cap after the clip: UNDECIDED\n")); return (f64::NAN, enc(start)) } }
        log(&format!("[{name}] HOLD {h}: start phi {:.6}; arc clipped; tracked carrier held at theta <= {:.6} rho; phi after the clip {:.6} (exact squares, floating thresholds)\n", p00, h * p00, score(&e0, mode).0));
    }
    let (phi0, mut sc) = score(&e0, mode);
    let mut old = targets(&v, &e0, mode);
    let mut tg = targets2(&v, &e0, mode);
    let mut fold = fold_or_top(&v, &tg, phi0, mode, hold.is_some());
    log(&format!("[{name}] floor2 moves, mode {} START phi {:.6}  vertices {}  cap {cap}  temperature {temp}  record step {step}  floating fold probe (pull, edges) {:?}\n", mname(mode), phi0, v.len(), fold));
    let t0 = Instant::now();
    let (mut evals, mut acc, mut conf, mut refused) = (0u64, 0u64, 0u64, 0u64);
    let (mut prop, mut accs, mut down) = ([0u64; 8], [0u64; 8], [0u64; 8]);
    let mut best = (phi0, enc(&v));
    let mut cur = phi0;
    let mut fbest = (phi0, enc(&v));
    let mut since = 0u64;
    let mut last_log = 0.0f64;
    let mut t_exact = 0.0f64;
    let mut held = 0u64;
    while t0.elapsed().as_secs_f64() < secs {
        let el = t0.elapsed().as_secs_f64();
        if el - last_log > 120.0 {
            last_log = el;
            log(&format!("[{name}] t {:.0} s: confirmed best {:.6}, floating current {:.6}, floating best {:.6}, vertices {}, evaluations {evals}, accepted {acc}, seconds in exact confirmations {:.0}\n", el, best.0, cur, fbest.0, v.len(), t_exact));
        }
        let fe: &[usize] = fold.as_ref().map_or(&[], |f| &f.1[..]);
        let (w, kind) = mutate2(&v, &mut rng, size, cap, &tg, fe, &old);
        evals += 1;
        prop[kind] += 1;
        if !well_simple(&w, tolm) { continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 || f.sq.is_empty() { continue }
        let (fphi, fs) = score(&f, mode);
        let Some(ntrack) = tracked(&f, &track, mode) else { held += 1; continue };
        let d = fs - sc;
        if !(d < 0.0 || rng.f() < (-d / temp).exp()) { continue }
        if fphi < best.0 * (1.0 - step) {
            let text = enc(&w);
            let tx = Instant::now();
            let ex = eval_exact(&parse(&text));
            t_exact += tx.elapsed().as_secs_f64();
            match ex {
                Some(x) => {
                    let (xphi, xs) = score(&x, mode);
                    let xt = tracked(&x, &track, mode);
                    if xphi < best.0 * (1.0 - 0.2 * step) && xt.is_some() {
                        if let Some(t) = xt { track = t }
                        conf += 1;
                        best = (xphi, text.clone());
                        v = parse(&text);
                        let car = x.sq.iter().max_by(|a, b| thr(a, mode).partial_cmp(&thr(b, mode)).unwrap()).map(|q| (q.side / x.rho, q.e));
                        sc = xs; acc += 1; accs[kind] += 1; down[kind] += 1; cur = xphi;
                        if xphi < fbest.0 { fbest = (xphi, text.clone()) }
                        old = targets(&v, &x, mode);
                        tg = targets2(&v, &x, mode);
                        fold = fold_or_top(&v, &tg, xphi, mode, hold.is_some());
                        since = 0;
                        log(&format!("[{name}] RECORD phi {:.6} (exact squares, floating thresholds) after {} evaluations, {:.0} s, {} vertices, by move '{}', carrier side/rho and edges {:?}, floating fold probe {:?}\n", xphi, evals, t0.elapsed().as_secs_f64(), v.len(), KINDS[kind], car, fold));
                        std::fs::write(format!("{outbase}.poly"), format!("{text}\n")).ok();
                    } else { refused += 1 }
                }
                None => refused += 1,
            }
            continue;
        }
        old = targets(&w, &f, mode);
        tg = targets2(&w, &f, mode);
        if d < 0.0 { down[kind] += 1 }
        v = w; sc = fs; acc += 1; accs[kind] += 1; cur = fphi; since += 1; track = ntrack;
        if fphi < fbest.0 { fbest = (fphi, enc(&v)) }
        if since >= 150 { since = 0; fold = fold_or_top(&v, &tg, fphi, mode, hold.is_some()); }
        if fphi > best.0 * 1.01 {
            v = parse(&best.1);
            if let Some(x) = eval_exact(&v) { sc = score(&x, mode).1; cur = score(&x, mode).0; old = targets(&v, &x, mode); tg = targets2(&v, &x, mode); fold = fold_or_top(&v, &tg, cur, mode, hold.is_some()); }
        }
    }
    if fbest.0 < best.0 {
        match eval_exact(&parse(&fbest.1)) {
            Some(x) => { let xphi = score(&x, mode).0; if xphi < best.0 && tracked(&x, &track, mode).is_some() { log(&format!("[{name}] END RECORD: the floating best {:.6} is confirmed by the exact enumerator as {:.6}\n", fbest.0, xphi)); best = (xphi, fbest.1.clone()); std::fs::write(format!("{outbase}.poly"), format!("{}\n", best.1)).ok(); } else { log(&format!("[{name}] the floating best {:.6} is NOT confirmed (exact squares give {:.6})\n", fbest.0, xphi)) } }
            None => log(&format!("[{name}] the floating best {:.6} is refused by the exact enumerator: UNDECIDED, not used\n", fbest.0)),
        }
    }
    let w = parse(&best.1);
    let mut s = format!("[{name}] END phi {:.6} (exact squares, floating thresholds)  vertices {}  evaluations {} accepted {} records confirmed {} refused {}  seconds in exact confirmations {:.0}  proposals refused by the hold constraint {held}\n", best.0, w.len(), evals, acc, conf, refused, t_exact);
    for k in 0..8 { s += &format!("    move {:<20} proposed {:>6}  accepted {:>6}  downhill {:>6}\n", KINDS[k], prop[k], accs[k], down[k]) }
    s += &format!("POLY {}\n", best.1);
    log(&s);
    (best.0, best.1)
}
fn run2(startfile: &str, outdir: &str, secs: f64, threads: usize, modes: &str, seed: u64, cap: usize) {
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
    let temp: f64 = std::env::var("FLOOR_TEMP").ok().and_then(|s| s.parse().ok()).unwrap_or(0.0002);
    let hold: Option<f64> = std::env::var("FLOOR_HOLD").ok().and_then(|s| s.parse().ok());
    let step: f64 = std::env::var("FLOOR_STEP").ok().and_then(|s| s.parse().ok()).unwrap_or(0.001);
    println!("FLOATING POINT search (a proposal), exact squares at every record.  {} chains, {} s each, cap {cap}, temperature {temp}, record step {step}", jobs.len(), secs);
    let next = Mutex::new(0usize);
    let prog = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let (name, v, mode, sd) = &jobs[k];
                let file = name.replace([':', ' ', '/', ',', '='], "_");
                let (phi, poly) = chain2(name, v, *mode, secs, *sd, cap, temp, step, &format!("{outdir}/{file}"), hold);
                let mut f = prog.lock().unwrap();
                writeln!(f, "{}|{}", name.replace(':', "_"), poly).ok();
                println!("{name}: phi {phi:.6} (exact squares, floating thresholds)  vertices {}", parse(&poly).len());
            });
        }
    });
}
// ================================================================== floor2: the fold, exact at the ends
/// EXACT state of a printed polygon: prints it; returns (squared forward theta of the carrier, number of squares)
fn exact_end(label: &str, txt: &str, eps: Q) -> Option<(Q, usize, String)> {
    let t0 = Instant::now();
    let v = match exact::parse_poly(txt) { Ok(v) => v, Err(e) => { println!("{label}: {e}: UNDECIDED"); return None } };
    let n = v.len();
    if !exact::is_simple(&v) { println!("{label}: NOT SIMPLE (exact): UNDECIDED"); return None }
    let (xs, nall, nfam) = xsquares(&v);
    if nfam > 0 { println!("{label}: sliding families: UNDECIDED"); return None }
    if xs.is_empty() { println!("{label}: no cyclic square found: UNDECIDED"); return None }
    let lo2 = match exact::enclose_rho(&v, &eps, 40_000_000) { Ok(x) => x, Err(e) => { println!("{label}: rho: {e}: UNDECIDED"); return None } };
    let hi2 = &lo2 * (Q::one() + &eps) * (Q::one() + &eps);
    let (rl, rh) = (qf(&lo2).sqrt(), qf(&hi2).sqrt());
    println!("{label}: {n} vertices, inscribed squares {nall}, families 0, cyclic {} (EXACT); rho in [{rl:.9}, {rh:.9}] (PROVED); {:.0} s", xs.len(), t0.elapsed().as_secs_f64());
    let mut summary = String::new();
    let mut topf = Q::zero();
    for d in 0..2 {
        let mut idx: Vec<usize> = (0..xs.len()).collect();
        idx.sort_by(|&a, &b| xs[b].theta(d).cmp(&xs[a].theta(d)));
        let s = &xs[idx[0]];
        let top = s.theta(d);
        let im = s.imin(d);
        let second = idx.get(1).map(|&i| format!("second square: theta ratio {:.5}, side {:.5} rho, edges {:?}", (qf(&xs[i].theta(d)) / qf(&top)).sqrt(), qf(&xs[i].side2).sqrt() / rl, xs[i].e)).unwrap_or_else(|| "no second cyclic square".to_string());
        // phi < 1 decided exactly: theta^2 < rho_lo^2
        let below1 = top < lo2;
        println!("   {}: phi in [{:.7}, {:.7}] (exact threshold, proved rho){}; carrier side {:.5} rho, edges {:?}, labelling m_{im}, threshold vertex {}; {second}",
            dirname(d), qf(&top).sqrt() / rh, qf(&top).sqrt() / rl, if below1 { "  *** PHI < 1 PROVED IN THIS DIRECTION ***" } else { "" }, qf(&s.side2).sqrt() / rl, s.e,
            s.lists[d][im].first().map_or("none (corner)".to_string(), |x| format!("v{}", x.1)));
        summary += &format!("{:.7}|{:.5}|", qf(&top).sqrt() / rl, qf(&s.side2).sqrt() / rl);
        if d == 0 { topf = top }
    }
    Some((topf, nall, format!("{n}|{summary}")))
}
fn fold(text: &str, name: &str, out: &str, how: &str) {
    if !validate() { println!("validation failed: no output"); return }
    println!("== fold {name}, pull = {how}.  The bracket is found in FLOATING point; its two ends are decided EXACTLY below.");
    let Ok(v0) = exact::parse_poly(text) else { println!("polygon unreadable"); return };
    if !exact::is_simple(&v0) { println!("NOT SIMPLE"); return }
    let (xs, nall0, nfam) = xsquares(&v0);
    if nfam > 0 || xs.is_empty() { println!("start: sliding families or no cyclic square: UNDECIDED"); return }
    let car = (0..xs.len()).max_by(|&a, &b| xs[a].theta(0).cmp(&xs[b].theta(0))).unwrap();
    let s = &xs[car];
    let im = s.imin(0);
    let l = &s.lists[0][im];
    if l.is_empty() { println!("the threshold is not at a vertex: nothing to pull"); return }
    let top0 = s.theta(0);
    let (w, m) = (l[0].1, qf(&top0).sqrt());
    let yf = DVec2::new(qf(&s.c[im].0), qf(&s.c[im].1));
    let arc: Vec<usize> = l.iter().map(|x| x.1).collect();
    let vf = parse(text);
    println!("start (EXACT): {} vertices, squares {nall0}, cyclic {}; forward carrier side {:.6} (absolute), edges {:?}, labelling m_{im}, threshold vertex v{w} at {:.6} (absolute); arc T_{im} has {} vertices", v0.len(), xs.len(), qf(&s.side2).sqrt(), s.e, m, arc.len());
    let pulled = |t: f64| -> String {
        let mut o = vf.clone();
        if how == "vertex" { o[w] = yf + (o[w] - yf) * (1.0 - t) } else { let r = m * (1.0 - t); for &i in &arc { let d = o[i] - yf; let len = d.length(); if len > r { o[i] = yf + d * (r / len) } } }
        enc(&o)
    };
    let fphi = |txt: &str| -> Option<(f64, usize)> { let p = parse(txt); let e = eval_fp(&p); if e.sq.is_empty() || e.rho <= 0.0 { None } else { Some((score(&e, Mode::Fwd).0, e.nall)) } };
    let Some((p0, _)) = fphi(&enc(&vf)) else { println!("floating evaluation of the start failed"); return };
    println!("FLOATING scan (proposal): t, phi_fwd, squares");
    let born = |t: f64| -> Option<bool> { let r = fphi(&pulled(t)); if let Some((p, k)) = r { println!("   t {:.7}  phi {:.6}  squares {k}{}", t, p, if p > 1.05 * p0 { "  JUMP" } else { "" }); } r.map(|(p, _)| p > 1.05 * p0) };
    let (mut lo, mut hi) = (0.0f64, 0.0005f64);
    let mut found = false;
    while hi < 0.36 {
        match born(hi) { Some(true) => { found = true; break } Some(false) => { lo = hi; hi *= 2.0 } None => { println!("   t {hi:.7}: floating evaluation failed; scan stopped"); break } }
    }
    if found {
        for _ in 0..12 { let mid = 0.5 * (lo + hi); match born(mid) { Some(true) => hi = mid, Some(false) => lo = mid, None => break } }
        println!("floating bracket of the jump: t in ({lo:.7}, {hi:.7}]");
    } else {
        println!("NO JUMP found by the floating scan up to t = {lo:.7}; the last polygon without a jump is checked exactly below");
    }
    let lim = &top0 * rq(441, 400);
    println!("EXACT, start:");
    let st = exact_end("   start", &enc(&vf), rq(1, 1_000_000));
    println!("EXACT, lower end t_lo = {lo:.7} (polygon as printed in {out}_lo.poly):");
    let tl = pulled(lo);
    std::fs::write(format!("{out}_lo.poly"), format!("{tl}\n")).ok();
    let a = exact_end("   t_lo", &tl, rq(1, 10_000_000));
    let la = a.as_ref().map(|x| if x.0 > lim { "JUMPED (exact: theta^2 > 1.1025 theta_start^2): the floating bracket is WRONG at this end, UNDECIDED".to_string() } else if x.0 <= top0 { "no jump (exact: theta <= theta_start)".to_string() } else { "theta above the start by less than 5 per cent (exact)".to_string() });
    println!("   t_lo verdict: {}", la.clone().unwrap_or_else(|| "UNDECIDED".to_string()));
    let mut line = format!("FOLD|{name}|{how}|{lo:.7}|{hi:.7}|start {}|lo {}", st.as_ref().map_or("UNDECIDED".to_string(), |x| x.2.clone()), a.as_ref().map_or("UNDECIDED".to_string(), |x| x.2.clone()));
    if found {
        println!("EXACT, upper end t_hi = {hi:.7} (polygon as printed in {out}_hi.poly):");
        let th = pulled(hi);
        std::fs::write(format!("{out}_hi.poly"), format!("{th}\n")).ok();
        let b = exact_end("   t_hi", &th, rq(1, 100_000));
        let lb = b.as_ref().map(|x| if x.0 > lim { format!("JUMPED (exact: theta^2 > 1.1025 theta_start^2); squares {} against {nall0} at the start", x.1) } else { "NO jump (exact): the floating bracket is WRONG at this end, UNDECIDED".to_string() });
        println!("   t_hi verdict: {}", lb.unwrap_or_else(|| "UNDECIDED".to_string()));
        line += &format!("|hi {}", b.as_ref().map_or("UNDECIDED".to_string(), |x| x.2.clone()));
    }
    println!("{line}");
    println!("(fields: name|pull|t_lo|t_hi|start n|phi_fwd upper end|carrier side/rho|phi_bwd upper end|carrier side/rho| ... the same for lo and hi)");
    println!("Not excluded: a jump inside (0, t_lo) that the floating scan missed; only the two ends are exact.");
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("fold") if a.len() >= 5 => fold(&read_poly(&a[2]), &a[3], &a[4], a.get(5).map_or("vertex", |s| s.as_str())),
        Some("run") if a.len() >= 6 => run2(&a[2], &a[3], a[4].parse().unwrap_or(60.0), a[5].parse().unwrap_or(4), a.get(6).map(|s| s.as_str()).unwrap_or("fwd"), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(1), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(140)),
        _ => eprintln!("usage: floor2 run STARTS OUT secs threads mode seed cap | fold FILE name OUT [vertex|arc]"),
    }
}
