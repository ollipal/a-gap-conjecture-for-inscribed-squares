//! Anatomy for the question (T2): does every polygon have an inscribed square two corners
//! a, b of which satisfy reach(a, b) >= 2 rho?  Floating point; exploration only.
//!
//!   reach(a, b) = min over the two closed boundary arcs from a to b of max |x - a|,
//!   tau(P)      = max over inscribed squares (any order of corners) and ordered pairs of
//!                 corners (a, b) of reach(a, b) / rho          (same as gapattack.rs).
//!
//! For a corner a of a square whose corners cut the curve into four gap arcs G1..G4 with
//! m_i = max over the closed arc G_i of |x - a|, the largest reach(a, b) over the other
//! three corners b equals the SECOND largest of m_1..m_4.  The program prints these.
//!
//!   reach2 anat "x,y;x,y;..."     per-square table, tau, tau over neighbouring corners,
//!                                 g at thresholds rho, sqrt2 rho and 2 rho
//!   reach2 check POLY RHO EXACTFILE   tau recomputed from the squares listed by the exact program
//!                                 (`exact POLY --squares-only`: lines with `edges [..] corners (..) ..`)
//!                                 and a given lower bound RHO for the inradius (e.g. from gapx);
//!                                 the reach of each pair is evaluated at the vertices of the arcs
//!   reach2 dom SEED COUNT [KMAX]  random hub polygons with ONE dominant room (the other rooms
//!                                 scaled down so that they stay within 2 rho of the hub):
//!                                 the configuration in which (T2) could fail if such a polygon
//!                                 had only small squares.  Prints tau statistics and the
//!                                 polygons with the smallest tau.
use doorways::fp;
use glam::DVec2;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect()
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
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 120;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let (mut best, mut bp) = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(12) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-11 * (hi - lo).max_element() {
            let mut moved = false;
            for k in 0..16 {
                let a = std::f64::consts::TAU * k as f64 / 16.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best { best = d; bp = p; }
    }
    (best, bp)
}
/// max distance from `a` over the closed boundary arc going forward from parameter s to t
fn arcmax(v: &[DVec2], s: f64, t: f64, a: DVec2) -> f64 {
    let n = v.len();
    let pt = |u: f64| { let e = (u.floor() as usize) % n; let f = u - u.floor(); v[e] + (v[(e + 1) % n] - v[e]) * f };
    let t = if t <= s { t + n as f64 } else { t };
    let mut best = a.distance(pt(s)).max(a.distance(pt(t)));
    let mut k = s.floor() + 1.0;
    while k < t { best = best.max(a.distance(v[(k as usize) % n])); k += 1.0; }
    best
}
struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn u(&mut self, a: f64, b: f64) -> f64 { a + (b - a) * self.f() }
    fn below(&mut self, n: usize) -> usize { (self.f() * n as f64) as usize % n.max(1) }
}
/// tau and S/rho of a polygon (None if no squares)
fn tau_of(v: &[DVec2]) -> Option<(f64, f64, usize)> {
    let n = v.len();
    let sq = fp::squares(v);
    if sq.is_empty() { return None }
    let (rho, _) = inradius(v);
    if rho <= 0.0 { return None }
    let mut tau = 0.0f64;
    for q in &sq {
        let u: Vec<f64> = (0..4).map(|i| { let (p, r) = (v[q.e[i]], v[(q.e[i] + 1) % n]); let l = (r - p).length(); q.e[i] as f64 + if l > 0.0 { ((q.c[i] - p).length() / l).clamp(0.0, 0.999999) } else { 0.0 } }).collect();
        for i in 0..4 { for j in 0..4 { if i != j {
            tau = tau.max(arcmax(v, u[i], u[j], q.c[i]).min(arcmax(v, u[j], u[i], q.c[i])) / rho);
        } } }
    }
    Some((tau, sq[0].side / rho, sq.len()))
}
/// a star-shaped hub polygon: k rooms in sectors about the origin, room 0 of scale 1, the
/// others of scale in [0.15, 0.6]; hub corners at radius about eps in the exterior gaps
fn dominant(r: &mut Rng, kmax: usize) -> Vec<DVec2> {
    let k = 3 + r.below(kmax - 2);
    let w: Vec<f64> = (0..k).map(|_| r.u(40.0, 330.0 / k as f64)).collect();
    let rest = 360.0 - w.iter().sum::<f64>();
    let mut gp: Vec<f64> = (0..k).map(|_| if r.f() < 0.5 { r.u(0.02, 0.2) } else { r.u(0.2, 1.0) }).collect();
    let gs: f64 = gp.iter().sum();
    for x in gp.iter_mut() { *x = (*x / gs * rest).max(0.5) }
    let eps = r.u(0.004, 0.03);
    let mut v = Vec::new();
    let mut ang = r.u(0.0, 360.0);
    let pol = |rad: f64, deg: f64| DVec2::new(rad * deg.to_radians().cos(), rad * deg.to_radians().sin());
    for i in 0..k {
        let sc = if i == 0 { 1.0 } else { r.u(0.15, 0.6) };
        let m = 2 + r.below(4);
        for j in 0..m {
            let t = j as f64 / (m - 1) as f64;
            v.push(pol(sc * r.u(0.55, 1.25), ang + w[i] * t));
        }
        ang += w[i];
        let h = 1 + r.below(2);
        for j in 0..h {
            let t = if h == 1 { r.u(0.2, 0.8) } else { [r.u(0.05, 0.4), r.u(0.6, 0.95)][j] };
            v.push(pol(eps * r.u(0.3, 1.0), ang + gp[i] * t));
        }
        ang += gp[i];
    }
    v
}
fn enc(v: &[DVec2]) -> String { v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";") }
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() >= 3 && a[0] == "dom" {
        let seed: u64 = a[1].parse().unwrap();
        let count: usize = a[2].parse().unwrap();
        let kmax: usize = a.get(3).map_or(4, |s| s.parse().unwrap());
        let mut r = Rng(0x9E3779B97F4A7C15 ^ (seed * 7919 + 1));
        for _ in 0..20 { r.f(); }
        let mut hist = [0usize; 6];
        let mut best: Vec<(f64, f64, usize, String)> = Vec::new();
        let (mut done, mut min_s) = (0usize, f64::INFINITY);
        for _ in 0..count {
            let v = dominant(&mut r, kmax);
            let Some((tau, s, nsq)) = tau_of(&v) else { continue };
            done += 1;
            min_s = min_s.min(s);
            let b = if tau < 2.0 { 0 } else if tau < 2.05 { 1 } else if tau < 2.2 { 2 } else if tau < 2.5 { 3 } else if tau < 3.0 { 4 } else { 5 };
            hist[b] += 1;
            best.push((tau, s, nsq, enc(&v)));
            best.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
            best.truncate(8);
            if tau < 2.0 { println!("BELOW2 tau {tau:.5} S/rho {s:.5} squares {nsq} POLY {}", enc(&v)); }
        }
        println!("evaluated {done} of {count}   tau<2: {}  [2,2.05): {}  [2.05,2.2): {}  [2.2,2.5): {}  [2.5,3): {}  >=3: {}   smallest S/rho {min_s:.5}", hist[0], hist[1], hist[2], hist[3], hist[4], hist[5]);
        for (tau, s, nsq, p) in best { println!("LOW tau {tau:.5} S/rho {s:.5} squares {nsq} POLY {p}"); }
        return
    }
    if a.len() >= 4 && a[0] == "check" {
        let v = parse(&a[1]);
        let n = v.len();
        let rho: f64 = a[2].parse().unwrap();
        let body = std::fs::read_to_string(&a[3]).unwrap();
        let (mut tau, mut count, mut worst) = (0.0f64, 0usize, String::new());
        for line in body.lines() {
            let (Some(ei), Some(ci)) = (line.find("edges ["), line.find("corners ")) else { continue };
            let es: Vec<usize> = line[ei + 7..line[ei..].find(']').unwrap() + ei].split(',').map(|x| x.trim().parse().unwrap()).collect();
            let cs: Vec<DVec2> = line[ci + 8..].split(')').filter_map(|t| { let t = t.trim().trim_start_matches('('); let mut it = t.split(','); Some(DVec2::new(it.next()?.trim().parse().ok()?, it.next()?.trim().parse().ok()?)) }).take(4).collect();
            if es.len() != 4 || cs.len() != 4 { continue }
            count += 1;
            let u: Vec<f64> = (0..4).map(|i| { let (p, r) = (v[es[i]], v[(es[i] + 1) % n]); es[i] as f64 + ((cs[i] - p).length() / (r - p).length()).clamp(0.0, 0.999999) }).collect();
            for i in 0..4 { for j in 0..4 { if i != j {
                let r = arcmax(&v, u[i], u[j], cs[i]).min(arcmax(&v, u[j], u[i], cs[i])) / rho;
                if r > tau { tau = r; worst = format!("side {:.4} corners ({:.3},{:.3}) -> ({:.3},{:.3})", cs[0].distance(cs[1]), cs[i].x, cs[i].y, cs[j].x, cs[j].y); }
            } } }
        }
        println!("squares read {count}   largest reach over all pairs of corners / RHO = {tau:.6}   ({worst})   RHO = {rho}");
        return
    }
    if a.len() < 2 || a[0] != "anat" { println!("usage: reach2 anat POLY | dom SEED COUNT [KMAX]"); return }
    let v = parse(&a[1]);
    let n = v.len();
    let sq = fp::squares(&v);
    let (rho, c) = inradius(&v);
    println!("n {n}  squares {}  rho {rho:.6}  incentre ({:.3},{:.3})  S {:.6}  S/rho {:.5}", sq.len(), c.x, c.y, sq.first().map_or(0.0, |q| q.side), sq.first().map_or(0.0, |q| q.side) / rho);
    let (mut tau, mut tau_nb, mut tau_cyc) = (0.0f64, 0.0f64, 0.0f64);
    let mut arg = String::new();
    for (k, q) in sq.iter().enumerate() {
        let u: Vec<f64> = (0..4).map(|i| { let (p, r) = (v[q.e[i]], v[(q.e[i] + 1) % n]); let l = (r - p).length(); q.e[i] as f64 + if l > 0.0 { ((q.c[i] - p).length() / l).clamp(0.0, 0.999999) } else { 0.0 } }).collect();
        // order of the corners along the curve
        let mut ord: Vec<usize> = (0..4).collect();
        ord.sort_by(|&i, &j| u[i].partial_cmp(&u[j]).unwrap());
        // cyclic iff the curve order is a rotation or reflection of 0,1,2,3
        let pos: Vec<usize> = { let mut p = vec![0; 4]; for (r, &i) in ord.iter().enumerate() { p[i] = r } p };
        let cyclic = (0..4).all(|i| { let d = (pos[(i + 1) % 4] + 4 - pos[i]) % 4; d == 1 }) || (0..4).all(|i| { let d = (pos[(i + 1) % 4] + 4 - pos[i]) % 4; d == 3 });
        let (mut tq, mut tq_nb) = (0.0f64, 0.0f64);
        let mut lines = Vec::new();
        for i in 0..4 {
            // gap extents from corner i, the four gaps in curve order starting at corner i
            let r0 = pos[i];
            let m: Vec<f64> = (0..4).map(|g| { let (s, t) = (ord[(r0 + g) % 4], ord[(r0 + g + 1) % 4]); arcmax(&v, u[s], u[t], q.c[i]) / rho }).collect();
            let mut best = (0.0f64, 0usize);
            for j in 0..4 {
                if i == j { continue }
                let r = arcmax(&v, u[i], u[j], q.c[i]).min(arcmax(&v, u[j], u[i], q.c[i])) / rho;
                if r > best.0 { best = (r, j) }
                let nb = (i + 1) % 4 == j || (j + 1) % 4 == i;
                if nb { tq_nb = tq_nb.max(r) }
                if r > tau { arg = format!("square {k} side {:.4} corners ({:.3},{:.3}) -> ({:.3},{:.3}) {} reach/rho {r:.5} dist/rho {:.5}", q.side, q.c[i].x, q.c[i].y, q.c[j].x, q.c[j].y, if nb { "neighbouring" } else { "opposite" }, q.c[i].distance(q.c[j]) / rho); tau = r; }
            }
            tq = tq.max(best.0);
            lines.push(format!("      corner {i} ({:.3},{:.3}) edge {} dist to incentre/rho {:.3}  gap extents/rho [{:.3} {:.3} {:.3} {:.3}]  best partner {} reach/rho {:.4}", q.c[i].x, q.c[i].y, q.e[i], q.c[i].distance(c) / rho, m[0], m[1], m[2], m[3], best.1, best.0));
        }
        tau_nb = tau_nb.max(tq_nb);
        if cyclic { tau_cyc = tau_cyc.max(tq) }
        println!("  square {k}: side {:.6} side/rho {:.5} {} tau_q {:.5} tau_q(neighbouring) {:.5}", q.side, q.side / rho, if cyclic { "cyclic" } else { "crossed" }, tq, tq_nb);
        for l in lines { println!("{l}") }
    }
    println!("TAU {tau:.5}  TAU_cyclic_only {tau_cyc:.5}  TAU_neighbouring {tau_nb:.5}   attained: {arg}");
    for lam in [1.0, std::f64::consts::SQRT_2, 2.0] {
        let (g, x, y) = fp::neck_width_r(&v, lam * rho, 400);
        println!("g at threshold {lam:.4} rho: {g:.6}  ({:.3},{:.3})-({:.3},{:.3})   S/g {:.5}", x.x, x.y, y.x, y.y, sq.first().map_or(0.0, |q| q.side) / g);
    }
}
