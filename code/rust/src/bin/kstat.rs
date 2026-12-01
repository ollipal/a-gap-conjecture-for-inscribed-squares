//! Statement (K): loops above first exit.  Experiments for the note `statement-K.md`.
//! FLOATING POINT throughout (exploration; nothing here is a proof).
//!
//! Notation.  J a simple polygon, counterclockwise, inradius rho.  For p on J and r > 0, F_r(p)
//! is the forward arc from p to the first point at distance r.  f(p, q) is the largest distance
//! from p of a point of the forward arc from p to q; so the arc p -> q lies in cl B(p, r) iff
//! f(p, q) <= r.
//!
//!   cover radius   r_adm = inf over pairs p != q of max(f(p, q), f(q, p)):
//!                  the least radius at which two first-exit arcs cover J.  Below it the
//!                  first-exit arcs admit a parametrisation with all lengths < 1/2
//!                  (pair criterion, note Section 1).  The note proves r_adm >= 2 rho.
//!   thresholds     for a cyclic square, theta = min_i max_{x in T_i} |x - p_i| (forward) and the
//!                  same with the disc about the last point of T_i (backward): the square is
//!                  r-large iff theta >= r.  N_large(r) = #{theta >= r}.  By the parity law,
//!                  T(r) + N_large(r) is odd, so first exit at radius r proves a rho-large
//!                  square iff N_large(r) is odd.
//!   class          per orientation: A  N_large(rho) odd;  B  else some theta in [rho, 2 rho);
//!                  C  else some theta in [2 rho, r_adm);  D  N_large even on all of [rho, r_adm).
//!   bad radii      V(p) = the radii r at which p is a jump point of first exit: the distances
//!                  |u - p| to the vertices u that are local maxima of the distance from p along
//!                  the forward arc and larger than everything before them.
//!   jump-free loop a continuous R : J -> [rho, top) with R(p) not in V(p) for all p.  First exit
//!                  at the variable radius R(p) is then continuous and all its pairs are records.
//!
//! Modes
//!   kstat report "<poly>" [m]            everything for one polygon, both orientations
//!   kstat screen FILE [threads] [m]      one line per polygon (name|poly)
//!   kstat spikes N h eps                 circumscribed regular N-gon of the unit circle with two spikes
//!   kstat badset "<poly>" m [rev]        the bad radii per sample point (for plotting)
//!   kstat search FILE OUT secs threads seed [nmax]   annealing towards class D in both orientations
use doorways::fp;
use glam::DVec2;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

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
fn area2(v: &[DVec2]) -> f64 { let n = v.len(); (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum() }
/// Inradius by best-first branch and bound on squares ("polylabel"): the depth of the centre
/// plus half the diagonal bounds the depth in a square.  Relative precision 1e-7.
fn inradius(v: &[DVec2]) -> f64 {
    #[derive(PartialEq)]
    struct C(f64, f64, DVec2, f64); // bound, depth of centre, centre, half side
    impl Eq for C {}
    impl PartialOrd for C { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { self.0.partial_cmp(&o.0) } }
    impl Ord for C { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.partial_cmp(o).unwrap_or(std::cmp::Ordering::Equal) } }
    let sd = |p: DVec2| { let d = bdist(v, p); if inside(v, p) { d } else { -d } };
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element();
    let mut heap = std::collections::BinaryHeap::new();
    let g = 8;
    let h0 = size / (2.0 * g as f64);
    let mut best = 0.0f64;
    for i in 0..g {
        for j in 0..g {
            let c = lo + DVec2::new((2 * i + 1) as f64, (2 * j + 1) as f64) * h0;
            let d = sd(c);
            best = best.max(d);
            heap.push(C(d + h0 * std::f64::consts::SQRT_2, d, c, h0));
        }
    }
    let mut it = 0;
    while let Some(C(bound, _, c, h)) = heap.pop() {
        it += 1;
        if bound <= best * (1.0 + 1e-7) || it > 400_000 { break }
        let h2 = h / 2.0;
        for (dx, dy) in [(-1.0, -1.0), (1.0, -1.0), (-1.0, 1.0), (1.0, 1.0)] {
            let c2 = c + DVec2::new(dx, dy) * h2;
            let d = sd(c2);
            best = best.max(d);
            let b = d + h2 * std::f64::consts::SQRT_2;
            if b > best * (1.0 + 1e-7) { heap.push(C(b, d, c2, h2)) }
        }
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
    let s = s.trim();
    let s = s.strip_prefix("POLY").unwrap_or(s);
    let mut v: Vec<DVec2> = s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let (x, y) = p.split_once(',').expect("x,y");
        DVec2::new(x.trim().parse().expect("x"), y.trim().parse().expect("y"))
    }).collect();
    if area2(&v) < 0.0 { v.reverse() }
    v
}
fn enc(v: &[DVec2]) -> String {
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element().max(1e-300);
    let dec = (7.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
    v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";")
}

// ------------------------------------------------------------------ thresholds of the squares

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
/// (theta_f, theta_b, side) for every cyclic square.
fn thresholds(v: &[DVec2]) -> (usize, Vec<(f64, f64, f64)>) {
    let n = v.len();
    let sq = fp::squares(v);
    let mut out = Vec::new();
    for s in &sq {
        let p: Vec<f64> = (0..4).map(|j| bpos(v, s.c[j], s.e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            tf = tf.min(arc_vmax(v, p[a], p[b], s.c[a]).max(s.side));
            tb = tb.min(arc_vmax(v, p[a], p[b], s.c[b]).max(s.side));
        }
        out.push((tf, tb, s.side));
    }
    (sq.len(), out)
}

// ------------------------------------------------------------------ sample points on the curve

struct Sam { p: DVec2, pos: f64, vertex: bool }
fn samples(v: &[DVec2], m: usize) -> Vec<Sam> {
    let n = v.len();
    let per: f64 = (0..n).map(|i| (v[(i + 1) % n] - v[i]).length()).sum();
    let mut out = Vec::new();
    for e in 0..n {
        let (a, b) = (v[e], v[(e + 1) % n]);
        let k = (((b - a).length() / per) * m as f64).ceil().max(2.0) as usize;
        for j in 0..k {
            let t = j as f64 / k as f64;
            out.push(Sam { p: a + (b - a) * t, pos: e as f64 + t, vertex: j == 0 });
        }
    }
    out
}

/// The cover radius r_adm (forward arcs of the polygon as given) and the witnesses.
fn cover(v: &[DVec2], m: usize) -> (f64, DVec2, DVec2, f64) {
    let s = samples(v, m);
    let mm = s.len();
    let mut f = vec![0f32; mm * mm];
    let mut rmin = f64::INFINITY;
    for i in 0..mm {
        let mut run = 0.0f64;
        let mut all = 0.0f64;
        for dj in 1..mm {
            let j = (i + dj) % mm;
            let d = (s[j].p - s[i].p).length();
            f[i * mm + j] = run.max(d) as f32;
            if s[j].vertex { run = run.max(d) }
            all = all.max(d);
        }
        rmin = rmin.min(all);
    }
    let mut best = (f64::INFINITY, DVec2::ZERO, DVec2::ZERO);
    for i in 0..mm {
        for j in i + 1..mm {
            let r = f[i * mm + j].max(f[j * mm + i]) as f64;
            if r < best.0 { best = (r, s[i].p, s[j].p) }
        }
    }
    (best.0, best.1, best.2, rmin)
}

// ------------------------------------------------------------------ bad radii and jump-free loops

/// The radii in (0, top] at which the point p (at position pos) is a jump point of first exit.
fn bad_radii(v: &[DVec2], p: DVec2, pos: f64, top: f64) -> Vec<f64> {
    let n = v.len();
    let k0 = pos.floor() as usize + 1;
    let at_vertex = pos.fract() == 0.0;
    let cnt = if at_vertex { n - 1 } else { n };
    let mut out = Vec::new();
    let mut run = 0.0f64;
    let mut prev = p;
    for s in 0..cnt {
        let u = v[(k0 + s) % n];
        let next = v[(k0 + s + 1) % n];
        let w = u - p;
        let d = w.length();
        if w.dot(u - prev) > 0.0 && w.dot(next - u) < 0.0 && d > run { out.push(d) }
        run = run.max(d);
        if run > top { break }
        prev = u;
    }
    out.retain(|&d| d <= top);
    out
}
struct JumpFree { exists: bool, const_gap: Option<f64>, min_top: f64 }
/// Is there a continuous R : J -> [lo, top) avoiding the bad radii?  Layered graph of free
/// intervals; intervals in neighbouring columns are joined if they overlap by more than
/// 1.5 times the distance between the two sample points (a bad radius moves at most that far).
fn jump_free(v: &[DVec2], m: usize, lo: f64, top: f64) -> JumpFree {
    let s = samples(v, m);
    let mm = s.len();
    let bad: Vec<Vec<f64>> = s.iter().map(|x| bad_radii(v, x.p, x.pos, top)).collect();
    let free: Vec<Vec<(f64, f64)>> = bad.iter().map(|b| {
        let mut cuts = vec![lo];
        for &x in b { if x > lo && x < top { cuts.push(x) } }
        cuts.push(top);
        cuts.windows(2).map(|w| (w[0], w[1])).collect()
    }).collect();
    // a constant radius without jump points: a gap in the union of all bad radii
    let mut all: Vec<f64> = bad.iter().flatten().cloned().filter(|&x| x > lo && x < top).collect();
    all.push(lo); all.push(top);
    all.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let hmax = (0..mm).map(|i| (s[(i + 1) % mm].p - s[i].p).length()).fold(0.0, f64::max);
    let mut const_gap = None;
    for w in all.windows(2) { if w[1] - w[0] > 4.0 * hmax && const_gap.is_none() { const_gap = Some(0.5 * (w[0] + w[1])) } }
    // variable radius: smallest `top' for which a loop exists, by bisection on a cap
    let exists_with = |cap: f64| -> bool {
        for st in 0..free[0].len() {
            if free[0][st].0 >= cap { continue }
            let mut reach = vec![false; free[0].len()];
            reach[st] = true;
            let mut cur = reach;
            for i in 0..mm {
                let j = (i + 1) % mm;
                let h = 1.5 * (s[j].p - s[i].p).length();
                let mut nxt = vec![false; free[j].len()];
                for (a, ia) in free[i].iter().enumerate() {
                    if !cur[a] { continue }
                    for (b, ib) in free[j].iter().enumerate() {
                        let (x, y) = (ia.0.max(ib.0), ia.1.min(ib.1).min(cap));
                        if y - x > h { nxt[b] = true }
                    }
                }
                cur = nxt;
                if !cur.iter().any(|&x| x) { break }
            }
            if cur.len() == free[0].len() && cur[st] { return true }
        }
        false
    };
    let exists = exists_with(top);
    let mut min_top = f64::NAN;
    if exists {
        let (mut a, mut b) = (lo, top);
        for _ in 0..24 { let c = 0.5 * (a + b); if exists_with(c) { b = c } else { a = c } }
        min_top = b;
    }
    JumpFree { exists, const_gap, min_top }
}

// ------------------------------------------------------------------ report

struct Rep { n: usize, nsq: usize, ncyc: usize, rho: f64, radm: [f64; 2], rmin: f64, th: [Vec<f64>; 2], class: [char; 2], jf: [JumpFree; 2] }
fn classify(th: &[f64], rho: f64, radm: f64) -> char {
    let nrho = th.iter().filter(|&&t| t >= rho).count();
    if nrho % 2 == 1 { return 'A' }
    if th.iter().any(|&t| t >= rho && t < 2.0 * rho) { return 'B' }
    if th.iter().any(|&t| t >= 2.0 * rho && t < radm) { return 'C' }
    'D'
}
fn report(v: &[DVec2], m: usize) -> Rep {
    let rho = inradius(v);
    let (nsq, t) = thresholds(v);
    let mut w = v.to_vec();
    w.reverse();
    let cf = cover(v, m.min(1500));
    let cb = cover(&w, m.min(1500));
    let th = [t.iter().map(|x| x.0).collect::<Vec<_>>(), t.iter().map(|x| x.1).collect::<Vec<_>>()];
    let class = [classify(&th[0], rho, cf.0), classify(&th[1], rho, cb.0)];
    let jf = [jump_free(v, 4 * m, rho, 1.999 * rho), jump_free(&w, 4 * m, rho, 1.999 * rho)];
    Rep { n: v.len(), nsq, ncyc: t.len(), rho, radm: [cf.0, cb.0], rmin: cf.3, th, class, jf }
}
fn best_class(c: [char; 2]) -> char { c[0].min(c[1]) }
fn row(name: &str, r: &Rep) -> String {
    let cnt = |th: &Vec<f64>, a: f64, b: f64| th.iter().filter(|&&t| t >= a * r.rho && t < b * r.rho).count();
    let j = |x: &JumpFree| format!("{}{}", if x.exists { format!("yes(top {:.3})", x.min_top / r.rho) } else { "no".to_string() }, match x.const_gap { Some(g) => format!(",const {:.3}", g / r.rho), None => String::new() });
    format!("{}\t{}\tn {}\tsquares {} cyclic {}\tradm/rho {:.3} {:.3}\tRmin/rho {:.3}\tfwd: <1:{} [1,2):{} >=2:{} class {}\trev: <1:{} [1,2):{} >=2:{} class {}\tjumpfree fwd {} rev {}",
        best_class(r.class), name, r.n, r.nsq, r.ncyc, r.radm[0] / r.rho, r.radm[1] / r.rho, r.rmin / r.rho,
        cnt(&r.th[0], 0.0, 1.0), cnt(&r.th[0], 1.0, 2.0), cnt(&r.th[0], 2.0, f64::INFINITY), r.class[0],
        cnt(&r.th[1], 0.0, 1.0), cnt(&r.th[1], 1.0, 2.0), cnt(&r.th[1], 2.0, f64::INFINITY), r.class[1],
        j(&r.jf[0]), j(&r.jf[1]))
}

fn read_starts(file: &str) -> Vec<(String, Vec<DVec2>)> {
    let text = std::fs::read_to_string(file).expect("file");
    let mut out = Vec::new();
    for l in text.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        let (name, poly) = if let Some((a, b)) = l.rsplit_once('\t') { (a.replace('\t', " "), b) } else if let Some((a, b)) = l.rsplit_once('|') { (a.to_string(), b) } else { (format!("line{}", out.len()), l) };
        if !poly.contains(';') { continue }
        out.push((name, parse(poly)));
    }
    out
}

// ------------------------------------------------------------------ search for class D

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}
fn mutate(v: &[DVec2], r: &mut Rng, size: f64, nmax: usize) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let scale = size * 0.25 * (0.0004f64).powf(r.f());
    let kind = r.f();
    if kind < 0.72 || (kind < 0.86 && n >= nmax) {
        let i = r.below(n);
        let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
        let d = DVec2::new(r.sym(), r.sym()) * scale;
        for j in 0..k { t[(i + j) % n] += d }
    } else if kind < 0.86 {
        let i = r.below(n);
        let (a, b) = (v[i], v[(i + 1) % n]);
        let nrm = DVec2::new(-(b - a).y, (b - a).x).normalize();
        t.insert(i + 1, a + (b - a) * (0.15 + 0.7 * r.f()) + nrm * r.sym() * scale);
    } else if n > 5 {
        t.remove(r.below(n));
    }
    t
}
/// Cost of one orientation: the least total displacement (in units of rho) of thresholds that
/// leaves none in [1 - mg, hi + mg) and an even number at or above hi + mg.
fn cost1(th: &[f64], rho: f64, hi: f64, mg: f64) -> f64 {
    let (a, b) = (1.0 - mg, hi + mg);
    // dp over squares: parity of the number above
    let mut dp = [0.0f64, f64::INFINITY];
    for &t in th {
        let x = t / rho;
        let down = (x - a).max(0.0);
        let up = (b - x).max(0.0);
        let nd = [(dp[0] + down).min(dp[1] + up), (dp[1] + down).min(dp[0] + up)];
        dp = nd;
    }
    dp[0]
}
fn cost(v: &[DVec2], hi_adm: bool) -> Option<(f64, f64)> {
    if !well_simple(v, 2e-4) { return None }
    let rho = inradius(v);
    if rho <= 0.0 { return None }
    let (_, t) = thresholds(v);
    if t.is_empty() { return None }
    let tf: Vec<f64> = t.iter().map(|x| x.0).collect();
    let tb: Vec<f64> = t.iter().map(|x| x.1).collect();
    let (hf, hb) = if hi_adm {
        let mut w = v.to_vec();
        w.reverse();
        (cover(v, 300).0 / rho, cover(&w, 300).0 / rho)
    } else { (2.0, 2.0) };
    Some((cost1(&tf, rho, hf, 0.03) + cost1(&tb, rho, hb, 0.03), rho))
}
fn anneal(start: &[DVec2], secs: f64, seed: u64, nmax: usize, hi_adm: bool) -> (f64, f64, Vec<DVec2>, u64) {
    let mut r = Rng::new(seed);
    let t0 = Instant::now();
    let Some((c0, _)) = cost(start, hi_adm) else { return (f64::NAN, f64::NAN, start.to_vec(), 0) };
    let (mut cur, mut fcur) = (start.to_vec(), c0);
    let (mut best, mut fbest) = (cur.clone(), fcur);
    let mut evals = 0u64;
    while t0.elapsed().as_secs_f64() < secs && fbest > 0.0 {
        let el = t0.elapsed().as_secs_f64();
        let temp = 0.3 * (0.003f64 / 0.3).powf(el / secs);
        for _ in 0..20 {
            let (lo, hi) = bbox(&cur);
            let cand = mutate(&cur, &mut r, (hi - lo).max_element(), nmax.max(start.len()));
            let Some((fc, _)) = cost(&cand, hi_adm) else { continue };
            evals += 1;
            if fc <= fcur || r.f() < ((fcur - fc) / temp).exp() {
                cur = cand;
                fcur = fc;
                if fc < fbest { fbest = fc; best = cur.clone(); }
            }
            if fbest <= 0.0 { break }
        }
    }
    (c0, fbest, best, evals)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("report") => {
            let v = parse(&a[2]);
            let m: usize = a.get(3).map_or(1500, |s| s.parse().unwrap());
            let r = report(&v, m);
            println!("{}", row("polygon", &r));
            println!("rho {:.9}   cover radius r_adm: forward {:.6} = {:.4} rho, backward {:.6} = {:.4} rho;  min_p max_x |x-p| = {:.4} rho", r.rho, r.radm[0], r.radm[0] / r.rho, r.radm[1], r.radm[1] / r.rho, r.rmin / r.rho);
            for (o, name) in ["forward", "backward"].iter().enumerate() {
                let mut t: Vec<f64> = r.th[o].iter().map(|x| x / r.rho).collect();
                t.sort_by(|x, y| x.partial_cmp(y).unwrap());
                println!("{name}: thresholds/rho {}", t.iter().map(|x| format!("{x:.4}")).collect::<Vec<_>>().join(" "));
                let jf = &r.jf[o];
                println!("{name}: class {}   jump-free variable radius in [rho, 2rho): {}{}   constant jump-free radius: {}",
                    r.class[o], if jf.exists { "EXISTS" } else { "none found" },
                    if jf.exists { format!(" (possible with R <= {:.4} rho)", jf.min_top / r.rho) } else { String::new() },
                    match jf.const_gap { Some(g) => format!("{:.4} rho", g / r.rho), None => "none".to_string() });
            }
        }
        Some("screen") => {
            let starts = read_starts(&a[2]);
            let threads: usize = a.get(3).map_or(4, |s| s.parse().unwrap());
            let m: usize = a.get(4).map_or(1000, |s| s.parse().unwrap());
            let next = AtomicUsize::new(0);
            let rows = Mutex::new(Vec::new());
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| loop {
                        let i = next.fetch_add(1, Ordering::SeqCst);
                        if i >= starts.len() { break }
                        let (name, v) = &starts[i];
                        if !well_simple(v, 1e-9) { rows.lock().unwrap().push(format!("?\t{name}\tnot simple")); continue }
                        let r = report(v, m);
                        rows.lock().unwrap().push(row(name, &r));
                    });
                }
            });
            let mut rows = rows.into_inner().unwrap();
            rows.sort();
            for r in rows { println!("{r}") }
        }
        Some("spikes") => {
            let n: usize = a[2].parse().unwrap();
            let h: f64 = a[3].parse().unwrap();
            let eps: f64 = a[4].parse().unwrap();
            let d = std::f64::consts::TAU / n as f64;
            let rc = 1.0 / (d / 2.0).cos();
            let mut v = Vec::new();
            for k in 0..n {
                // vertex between the edges tangent at angles k d and (k+1) d
                if k == n / 4 { v.push(DVec2::new(eps, 1.0)); v.push(DVec2::new(0.0, 1.0 + h)); v.push(DVec2::new(-eps, 1.0)); }
                if k == 3 * n / 4 { v.push(DVec2::new(-eps, -1.0)); v.push(DVec2::new(0.0, -1.0 - h)); v.push(DVec2::new(eps, -1.0)); }
                let ang = (k as f64 + 0.5) * d;
                v.push(DVec2::new(rc * ang.cos(), rc * ang.sin()));
            }
            println!("{}", v.iter().map(|p| format!("{:.9},{:.9}", p.x, p.y)).collect::<Vec<_>>().join(";"));
        }
        Some("badset") => {
            let mut v = parse(&a[2]);
            let m: usize = a[3].parse().unwrap();
            if a.get(4).is_some() { v.reverse() }
            let rho = inradius(&v);
            let s = samples(&v, m);
            for (i, x) in s.iter().enumerate() {
                let b = bad_radii(&v, x.p, x.pos, 3.0 * rho);
                println!("{i}\t{:.4}\t{}", x.pos, b.iter().map(|r| format!("{:.4}", r / rho)).collect::<Vec<_>>().join(" "));
            }
        }
        Some("search") => {
            let starts = read_starts(&a[2]);
            let out = a[3].clone();
            let secs: f64 = a[4].parse().unwrap();
            let threads: usize = a[5].parse().unwrap();
            let seed: u64 = a[6].parse().unwrap();
            let nmax: usize = a.get(7).map_or(40, |s| s.parse().unwrap());
            let hi_adm = a.get(8).map_or(false, |s| s == "adm");
            let next = AtomicUsize::new(0);
            let log = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&out).unwrap());
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| loop {
                        let i = next.fetch_add(1, Ordering::SeqCst);
                        if i >= starts.len() { break }
                        let (name, v) = &starts[i];
                        let (c0, c1, best, ev) = anneal(v, secs, seed.wrapping_add(i as u64 * 7919), nmax, hi_adm);
                        let mut f = log.lock().unwrap();
                        writeln!(f, "{name}\t{c0:.5}\t{c1:.5}\t{ev}\t{}\t{}", best.len(), enc(&best)).unwrap();
                        f.flush().unwrap();
                    });
                }
            });
        }
        _ => eprintln!("usage: kstat report|screen|spikes|badset|search ..."),
    }
}
