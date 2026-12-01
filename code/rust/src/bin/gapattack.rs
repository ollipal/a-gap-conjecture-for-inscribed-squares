//! Designed attack on the gap conjecture S >= c g (floating point; proposes polygons only).
//!
//! Observation behind it: if an inscribed square has two corners a, b such that both boundary
//! arcs between them leave the disc B(a, rho), then (a, b) is a counting pair and
//! g <= |a - b| <= sqrt2 * side.  So S < g is possible only if NO inscribed square has a
//! counting pair among its corners ("every square is local").  This program anneals
//!
//!     tau(P) = max over inscribed squares q and ordered pairs of corners (a, b) of q of
//!              reach(a, b) / rho ,     reach(a, b) = min over the two arcs of max |x - a| ,
//!
//! and tries to push it below 1.  A polygon with tau < 1 has only local squares.
//!
//!   gapattack eval "x,y;x,y;..."
//!   gapattack anneal "x,y;..." CHAINS SECONDS T0 SEED [NMAX]
use doorways::fp;
use glam::DVec2;
use std::time::Instant;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect()
}
fn enc(v: &[DVec2]) -> String { v.iter().map(|p| format!("{:.5},{:.5}", p.x, p.y)).collect::<Vec<_>>().join(";") }
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn is_simple(v: &[DVec2]) -> bool {
    let n = v.len();
    let inter = |a: DVec2, b: DVec2, c: DVec2, d: DVec2| {
        let (d1, d2) = (cross(b - a, c - a), cross(b - a, d - a));
        let (d3, d4) = (cross(d - c, a - c), cross(d - c, b - c));
        (d1 > 0.0) != (d2 > 0.0) && (d3 > 0.0) != (d4 > 0.0)
    };
    for i in 0..n {
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) { continue }
            if inter(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]) { return false }
        }
    }
    true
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
/// Inradius, a lower estimate: grid, then pattern search from the best few points.
fn inradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 44;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(5) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-7 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        best = best.max(d);
    }
    best
}
/// max distance from `a` over the boundary arc going forward from parameter s to parameter t
fn arcmax(v: &[DVec2], s: f64, t: f64, a: DVec2) -> f64 {
    let n = v.len();
    let pt = |u: f64| { let e = (u.floor() as usize) % n; let f = u - u.floor(); v[e] + (v[(e + 1) % n] - v[e]) * f };
    let t = if t < s { t + n as f64 } else { t };
    let mut best = a.distance(pt(s)).max(a.distance(pt(t)));
    let mut k = s.floor() + 1.0;
    while k < t { best = best.max(a.distance(v[(k as usize) % n])); k += 1.0; }
    best
}
struct Info { tau: f64, s: f64, rho: f64, nsq: usize, nonlocal: usize, s_nonlocal: f64 }
fn info(v: &[DVec2]) -> Option<Info> {
    let n = v.len();
    let sq = fp::squares(v);
    if sq.is_empty() { return None }
    let rho = inradius(v);
    if rho <= 0.0 { return None }
    let mut tau = 0.0f64;
    let (mut nonlocal, mut s_nonlocal) = (0, 0.0f64);
    for q in &sq {
        let u: Vec<f64> = (0..4).map(|i| { let (a, b) = (v[q.e[i]], v[(q.e[i] + 1) % n]); let l = (b - a).length(); q.e[i] as f64 + if l > 0.0 { ((q.c[i] - a).length() / l).clamp(0.0, 0.999999) } else { 0.0 } }).collect();
        let mut tq = 0.0f64;
        for i in 0..4 {
            for j in 0..4 {
                if i == j { continue }
                let r = arcmax(v, u[i], u[j], q.c[i]).min(arcmax(v, u[j], u[i], q.c[i]));
                tq = tq.max(r / rho);
            }
        }
        if tq >= 1.0 { nonlocal += 1; s_nonlocal = s_nonlocal.max(q.side); }
        tau = tau.max(tq);
    }
    Some(Info { tau, s: sq[0].side, rho, nsq: sq.len(), nonlocal, s_nonlocal })
}
fn feature(v: &[DVec2]) -> f64 {
    let n = v.len();
    (0..n).map(|i| (v[(i + 1) % n] - v[i]).length()).fold(f64::INFINITY, f64::min)
}
struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { 2.0 * self.f() - 1.0 }
    fn below(&mut self, n: usize) -> usize { (self.f() * n as f64) as usize % n.max(1) }
}
fn report(v: &[DVec2]) {
    match info(v) {
        None => println!("no squares or degenerate"),
        Some(i) => {
            let (g, x, y) = fp::neck_width_r(v, i.rho, 400);
            println!("n {}  squares {}  with a counting corner pair {}  tau {:.5}  S {:.5}  S(nonlocal) {:.5}  rho {:.5}  g {:.5}  S/g {:.5}  pair ({:.3},{:.3})-({:.3},{:.3})", v.len(), i.nsq, i.nonlocal, i.tau, i.s, i.s_nonlocal, i.rho, g, i.s / g, x.x, x.y, y.x, y.y);
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.first().map(String::as_str) {
        Some("eval") => report(&parse(&a[1])),
        Some("anneal") => {
            let start = parse(&a[1]);
            let chains: usize = a[2].parse().unwrap();
            let secs: f64 = a[3].parse().unwrap();
            let t0: f64 = a[4].parse().unwrap();
            let seed: u64 = a[5].parse().unwrap();
            let nmax: usize = a.get(6).map_or(start.len() + 12, |s| s.parse().unwrap());
            let begin = Instant::now();
            let res: Vec<(f64, Vec<DVec2>)> = std::thread::scope(|sc| {
                let hs: Vec<_> = (0..chains).map(|ch| {
                    let start = start.clone();
                    sc.spawn(move || {
                        let mut r = Rng(0x9E3779B97F4A7C15 ^ (seed * 1000 + ch as u64 + 1));
                        for _ in 0..20 { r.f(); }
                        let mut cur = start.clone();
                        let Some(i0) = info(&cur) else { return (f64::INFINITY, cur) };
                        let mut cv = i0.tau;
                        let (mut best, mut bv) = (cur.clone(), cv);
                        while begin.elapsed().as_secs_f64() < secs {
                            let frac = begin.elapsed().as_secs_f64() / secs;
                            let temp = t0 * (1.0 - frac).max(0.02);
                            let mut v = cur.clone();
                            let n = v.len();
                            let scale = inradius(&v) * 0.25 * (0.02f64).powf(r.f());
                            let k = r.f();
                            if k < 0.08 && n < nmax {
                                let i = r.below(n);
                                let p = (v[i] + v[(i + 1) % n]) * 0.5 + DVec2::new(r.sym(), r.sym()) * scale;
                                v.insert(i + 1, p);
                            } else if k < 0.14 && n > 5 {
                                v.remove(r.below(n));
                            } else {
                                let i = r.below(n);
                                v[i] += DVec2::new(r.sym(), r.sym()) * scale;
                            }
                            if !is_simple(&v) { continue }
                            let Some(inf) = info(&v) else { continue };
                            if feature(&v) < inf.rho / 400.0 { continue }
                            let nv = inf.tau;
                            if nv <= cv || r.f() < (-(nv - cv) / temp).exp() {
                                cur = v; cv = nv;
                                if cv < bv { bv = cv; best = cur.clone(); }
                            }
                        }
                        (bv, best)
                    })
                }).collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for (bv, v) in res {
                println!("BEST tau {bv:.5} n {}", v.len());
                report(&v);
                println!("POLY {}", enc(&v));
            }
        }
        _ => println!("usage: gapattack eval POLY | anneal POLY CHAINS SECONDS T0 SEED [NMAX]"),
    }
}
