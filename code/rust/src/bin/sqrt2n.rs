//! sqrt2n: designed shapes against the statement "g = rho implies S >= sqrt2 rho".
//!
//! Floating point throughout (exploration); candidates are confirmed with the exact programs.
//!
//!   sqrt2n eval "<poly>"            S, rho, g (fine), g/rho, S/rho, and the squares
//!   sqrt2n chamber <w> <L> <taper> <step_deg> <a1_deg> <a2_deg> ...   polygon: round chamber
//!                                    of radius 1 with straight arms of width w, length L
//!   sqrt2n scan <family>            parameter scans, one line per polygon
//!   sqrt2n descend "<poly>" <secs> <seed> [kappa]   greedy descent of S/rho subject to g >= kappa rho
//!   sqrt2n certify "<poly>" [rho_eps] [depth]   EXACT: g = rho (2-point property) and S < sqrt2 rho;
//!                                    begins with a validation block (known cases, one line each)
use doorways::fp;
use glam::DVec2;
use std::f64::consts::PI;

fn parse_poly(s: &str) -> Vec<DVec2> {
    s.split(';')
        .filter(|t| !t.trim().is_empty())
        .map(|t| {
            let mut it = t.split(',');
            DVec2::new(it.next().unwrap().trim().parse().unwrap(), it.next().unwrap().trim().parse().unwrap())
        })
        .collect()
}
fn fmt_poly(v: &[DVec2]) -> String {
    v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";")
}
fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
}
fn area(v: &[DVec2]) -> f64 {
    let n = v.len();
    (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum::<f64>() / 2.0
}
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    (a + d * t - p).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) {
            c = !c;
        }
    }
    c
}
fn segs_cross(a: DVec2, b: DVec2, c: DVec2, d: DVec2) -> bool {
    let o = |p: DVec2, q: DVec2, r: DVec2| cross(q - p, r - p);
    let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
    (d1 > 0.0) != (d2 > 0.0) && (d3 > 0.0) != (d4 > 0.0)
}
fn simple(v: &[DVec2]) -> bool {
    let n = v.len();
    for i in 0..n {
        for j in i + 2..n {
            if i == 0 && j == n - 1 {
                continue;
            }
            if segs_cross(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]) {
                return false;
            }
        }
    }
    true
}
/// Inradius and an incentre: grid, then pattern search from the best few cells.
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let g = 70usize;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g {
        for j in 0..=g {
            let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
            if inside(v, p) {
                cand.push((bdist(v, p), p));
            }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (0.0, v[0]);
    for &(d0, p0) in cand.iter().take(12) {
        let (mut d, mut p) = (d0, p0);
        let mut h = (hi - lo).max_element() / g as f64;
        while h > 1e-12 {
            let mut moved = false;
            for k in 0..8 {
                let a = k as f64 * PI / 4.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if inside(v, q) {
                    let dq = bdist(v, q);
                    if dq > d {
                        d = dq;
                        p = q;
                        moved = true;
                    }
                }
            }
            if !moved {
                h *= 0.5;
            }
        }
        if d > best.0 {
            best = (d, p);
        }
    }
    best
}
fn in_square(c: &[DVec2; 4], p: DVec2) -> bool {
    let s = cross(c[1] - c[0], c[2] - c[1]).signum();
    (0..4).all(|i| s * cross(c[(i + 1) % 4] - c[i], p - c[i]) >= -1e-9)
}
struct Ev {
    s: f64,
    rho: f64,
    g: f64,
    nsq: usize,
}
fn eval(v: &[DVec2], per: usize) -> Option<Ev> {
    if !simple(v) {
        return None;
    }
    let (rho, _) = inradius(v);
    let sq = fp::squares(v);
    let s = sq.first()?.side;
    let (g, _, _) = fp::neck_width_r(v, rho, per);
    Some(Ev { s, rho, g, nsq: sq.len() })
}
fn report(v: &[DVec2]) {
    if !simple(v) {
        println!("not simple");
        return;
    }
    let (rho, c) = inradius(v);
    let sq = fp::squares(v);
    let (g, x, y) = fp::neck_width_r(v, rho, 400);
    let s = sq.first().map_or(f64::NAN, |q| q.side);
    println!(
        "n {}  squares {}  S {:.6}  rho {:.6}  incentre ({:.4},{:.4})  g {:.6}  g/rho {:.5}  S/rho {:.5}  pair ({:.4},{:.4})-({:.4},{:.4})",
        v.len(), sq.len(), s, rho, c.x, c.y, g, g / rho, s / rho, x.x, x.y, y.x, y.y
    );
    for q in sq.iter().take(14) {
        let m = (q.c[0] + q.c[2]) * 0.5;
        let dmin = q.c.iter().map(|p| (*p - c).length()).fold(f64::INFINITY, f64::min);
        println!(
            "  side {:.5}  side/rho {:.4}  centre ({:.3},{:.3})  edges {:?}  contains incentre {}  min corner-incentre dist/rho {:.4}",
            q.side, q.side / rho, m.x, m.y, q.e, in_square(&q.c, c), dmin / rho
        );
    }
}
/// Round chamber of radius 1 about the origin with straight arms.  Each arm: axis angle a (deg),
/// width w at the mouth, w*(1-taper) at the tip, length L (tip at distance L from the origin),
/// end cut slightly oblique.  Arc vertices on the unit circle about every `step` degrees, with
/// a small deterministic jitter so that no four sides are in special position.
/// General form: each arm = (axis angle deg, width at mouth, offset of the arm's centre line
/// from the origin (positive to the left of the axis direction), length, width at the tip).
/// The walls are at signed distances off - w/2 and off + w/2 from the axis line through the origin.
fn chamber_g(step: f64, arms: &[[f64; 5]]) -> Vec<DVec2> {
    let mut a: Vec<[f64; 5]> = arms.to_vec();
    for x in a.iter_mut() {
        x[0] = x[0].rem_euclid(360.0);
    }
    a.sort_by(|x, y| x[0].partial_cmp(&y[0]).unwrap());
    let pt = |deg: f64, r: f64| DVec2::new(deg.to_radians().cos(), deg.to_radians().sin()) * r;
    let mut v: Vec<DVec2> = Vec::new();
    let k = a.len();
    let mut jit = 0.37f64;
    for i in 0..k {
        let [al, w, off, len, wt] = a[i];
        let ax = pt(al, 1.0);
        let nr = DVec2::new(-ax.y, ax.x);
        let (h_lo, h_hi) = (off - w / 2.0, off + w / 2.0);
        let (b_lo, b_hi) = (h_lo.asin().to_degrees(), h_hi.asin().to_degrees());
        let (t_lo, t_hi) = (off - wt / 2.0, off + wt / 2.0);
        v.push(pt(al + b_lo, 1.0));
        v.push(ax * len + nr * t_lo);
        v.push(ax * (len + 0.031 * w) + nr * t_hi);
        v.push(pt(al + b_hi, 1.0));
        let start = al + b_hi;
        let [al2, w2, off2, _, _] = a[(i + 1) % k];
        let mut end = al2 + (off2 - w2 / 2.0).asin().to_degrees();
        while end <= start {
            end += 360.0;
        }
        let m = ((end - start) / step).round().max(1.0) as usize;
        for j in 1..m {
            jit = (jit * 7.13 + 0.211).fract();
            let t = (j as f64 + 0.3 * (jit - 0.5)) / m as f64;
            v.push(pt(start + (end - start) * t, 1.0));
        }
    }
    v
}
fn chamber(w: f64, len: f64, taper: f64, step: f64, arms: &[f64]) -> Vec<DVec2> {
    let mut a: Vec<f64> = arms.iter().map(|x| x.rem_euclid(360.0)).collect();
    a.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let beta = (w / 2.0).asin().to_degrees();
    let pt = |deg: f64, r: f64| DVec2::new(deg.to_radians().cos(), deg.to_radians().sin()) * r;
    let mut v: Vec<DVec2> = Vec::new();
    let k = a.len();
    let mut jit = 0.37f64;
    for i in 0..k {
        // arm i
        let ax = pt(a[i], 1.0);
        let nr = DVec2::new(-ax.y, ax.x);
        let wt = w * (1.0 - taper * (1.0 + 0.13 * i as f64));
        v.push(pt(a[i] - beta, 1.0));
        v.push(ax * (len * (1.0 + 0.021 * i as f64)) - nr * (wt / 2.0));
        v.push(ax * (len * (1.0 + 0.021 * i as f64) + 0.031 * w) + nr * (wt / 2.0));
        v.push(pt(a[i] + beta, 1.0));
        // arc to the next arm
        let start = a[i] + beta;
        let mut end = a[(i + 1) % k] - beta;
        if end <= start {
            end += 360.0;
        }
        let m = ((end - start) / step).round().max(1.0) as usize;
        for j in 1..m {
            jit = (jit * 7.13 + 0.211).fract();
            let t = (j as f64 + 0.3 * (jit - 0.5)) / m as f64;
            v.push(pt(start + (end - start) * t, 1.0));
        }
    }
    v
}
/// Round chamber of radius 1 about the origin, a stem of half-width a going up to a bar:
/// bar between heights hh and hh + th, half-length lb.  Small fixed distortions make it generic.
fn tfoot(a: f64, hh: f64, th: f64, lb: f64, step: f64) -> Vec<DVec2> {
    let ym = (1.0 - a * a).sqrt();
    let phi = ym.atan2(a).to_degrees();
    let mut v = vec![
        DVec2::new(a, ym),
        DVec2::new(a * 1.01, hh),
        DVec2::new(lb, hh + 0.013),
        DVec2::new(lb * 1.02, hh + th * 0.97),
        DVec2::new(-lb * 0.98, hh + th),
        DVec2::new(-lb, hh - 0.011),
        DVec2::new(-a * 0.99, hh),
        DVec2::new(-a, ym),
    ];
    let (start, end) = (180.0 - phi, 360.0 + phi);
    let m = ((end - start) / step).round().max(2.0) as usize;
    let mut jit = 0.61f64;
    for j in 1..m {
        jit = (jit * 7.13 + 0.211).fract();
        let t = (j as f64 + 0.3 * (jit - 0.5)) / m as f64;
        let ang = (start + (end - start) * t).to_radians();
        v.push(DVec2::new(ang.cos(), ang.sin()));
    }
    v
}
/// Largest margin (distance from the incentre to the nearest side, inside) over the squares
/// that contain the incentre, in units of rho; None if no square contains it.
fn margin(v: &[DVec2]) -> (usize, f64) {
    let (rho, c) = inradius(v);
    let mut n = 0;
    let mut m = 0.0f64;
    for q in fp::squares(v) {
        if in_square(&q.c, c) {
            n += 1;
            let d = (0..4)
                .map(|i| {
                    let (a, b) = (q.c[i], q.c[(i + 1) % 4]);
                    (cross(b - a, c - a) / (b - a).length()).abs()
                })
                .fold(f64::INFINITY, f64::min);
            m = m.max(d / rho);
        }
    }
    (n, m)
}
/// Phase 1: drive every square that contains the incentre out (lexicographic: fewer such
/// squares, then smaller margin), keeping g >= kappa rho.  Phase 2, once none contains it:
/// minimise S / rho under the same constraint.
fn flip(v0: Vec<DVec2>, secs: f64, seed: u64, kappa: f64, nmax: usize) {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut v = v0;
    let ok = |w: &[DVec2], per: usize| -> Option<Ev> {
        let e = eval(w, per)?;
        let d = fp::diameter(w);
        let minedge = (0..w.len()).map(|i| (w[(i + 1) % w.len()] - w[i]).length()).fold(f64::INFINITY, f64::min);
        if e.g < kappa * e.rho || d > 40.0 * e.rho || minedge < d / 2000.0 {
            None
        } else {
            Some(e)
        }
    };
    let Some(e0) = ok(&v, 24) else {
        println!("start invalid");
        return;
    };
    let (mut nc, mut mg) = margin(&v);
    let mut sr = e0.s / e0.rho;
    println!("start Nc {} margin {:.4} S/rho {:.5} g/rho {:.4} n {}", nc, mg, sr, e0.g / e0.rho, v.len());
    let t0 = std::time::Instant::now();
    let mut it = 0u64;
    let mut last = 0.0;
    let mut best = (f64::INFINITY, v.clone());
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let n = v.len();
        let mut w = v.clone();
        let r = rng.f();
        if r < 0.04 && n < nmax {
            let i = (rng.f() * n as f64) as usize % n;
            let t = 0.3 + 0.4 * rng.f();
            let p = w[i] + (w[(i + 1) % n] - w[i]) * t;
            w.insert(i + 1, p + DVec2::new(rng.gauss(), rng.gauss()) * 0.01);
        } else if r < 0.06 && n > 8 {
            let i = (rng.f() * n as f64) as usize % n;
            w.remove(i);
        } else {
            let scale = [0.3, 0.1, 0.03, 0.01, 0.003][(rng.f() * 5.0) as usize];
            let kk = 1 + (rng.f() * 2.0) as usize;
            let i = (rng.f() * n as f64) as usize % n;
            let dv = DVec2::new(rng.gauss(), rng.gauss()) * scale;
            for j in 0..kk {
                w[(i + j) % n] += dv;
            }
        }
        let Some(e) = ok(&w, 12) else { continue };
        let (nc2, mg2) = margin(&w);
        let sr2 = e.s / e.rho;
        let temp = 0.01 * (1.0 - t0.elapsed().as_secs_f64() / secs).max(0.05);
        let accept = if nc2 != nc {
            nc2 < nc
        } else if nc > 0 {
            mg2 < mg || rng.f() < ((mg - mg2) / temp).exp()
        } else {
            sr2 < sr || rng.f() < ((sr - sr2) / (0.3 * temp)).exp()
        };
        if !accept {
            continue;
        }
        if ok(&w, 60).is_none() {
            continue;
        }
        v = w;
        nc = nc2;
        mg = mg2;
        sr = sr2;
        if nc == 0 && sr < best.0 {
            best = (sr, v.clone());
        }
        let el = t0.elapsed().as_secs_f64();
        if el - last > 30.0 {
            last = el;
            println!("TRAJ t {:.0} it {} Nc {} margin {:.4} S/rho {:.5} n {} best(Nc=0) {:.5}", el, it, nc, mg, sr, v.len(), best.0);
        }
    }
    println!("END Nc {} margin {:.4} S/rho {:.5} n {} it {}", nc, mg, sr, v.len(), it);
    println!("POLY {}", fmt_poly(&v));
    if best.0.is_finite() {
        let e = eval(&best.1, 200).unwrap();
        let (n2, _) = margin(&best.1);
        println!("BEST Nc {} S/rho {:.6} g/rho {:.5} n {}", n2, e.s / e.rho, e.g / e.rho, best.1.len());
        println!("BESTPOLY {}", fmt_poly(&best.1));
    }
}
/// Number of (vertex or side, side) incidences at which, for some radius r in [rlo, rhi], the
/// circle of radius r about a point a of the polygon touches the polygon without crossing it:
/// at a vertex that is a local extremum of the distance from a along the curve, or at an
/// interior point of a side (foot of the perpendicular from a).  If there is none, the number of
/// points of the polygon on the circle is the same for every a and every r in the band; if it
/// is 2 for one of them, then g_r = r on the band.  Sampling cannot see shallow touchings (a
/// zigzag of depth 0.002 rho, a corner of 89 degrees); this test does.  Floating point.
fn events_band(v: &[DVec2], rlo: f64, rhi: f64) -> usize {
    let n = v.len();
    let mut ev = 0usize;
    // sub-intervals of [0,1] where lo <= q0 + q1 t <= hi
    let lin = |q0: f64, q1: f64, lo: f64, hi: f64| -> Option<(f64, f64)> {
        if q1.abs() < 1e-300 {
            return if q0 >= lo && q0 <= hi { Some((0.0, 1.0)) } else { None };
        }
        let (mut a, mut b) = ((lo - q0) / q1, (hi - q0) / q1);
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        let (a, b) = (a.max(0.0), b.min(1.0));
        if a <= b { Some((a, b)) } else { None }
    };
    for e in 0..n {
        let (pa, pb) = (v[e], v[(e + 1) % n]);
        let d = pb - pa;
        let l2 = d.length_squared();
        // vertices
        for i in 0..n {
            let (prv, nxt) = (v[(i + n - 1) % n], v[(i + 1) % n]);
            let w = pa - v[i];
            let (bq, c0) = (2.0 * w.dot(d), w.length_squared());
            // t-intervals with rlo^2 <= l2 t^2 + bq t + c0 <= rhi^2
            let roots = |c: f64| -> Option<(f64, f64)> {
                let disc = bq * bq - 4.0 * l2 * c;
                if disc < 0.0 { None } else { Some(((-bq - disc.sqrt()) / (2.0 * l2), (-bq + disc.sqrt()) / (2.0 * l2))) }
            };
            let Some((h0, h1)) = roots(c0 - rhi * rhi) else { continue };
            let mut ivs: Vec<(f64, f64)> = Vec::new();
            match roots(c0 - rlo * rlo) {
                Some((g0, g1)) => {
                    ivs.push((h0, g0));
                    ivs.push((g1, h1));
                }
                None => ivs.push((h0, h1)),
            }
            let din = |t: f64| (v[i] - (pa + d * t)).dot(v[i] - prv);
            let dout = |t: f64| (v[i] - (pa + d * t)).dot(nxt - v[i]);
            let mut hit = false;
            for (a, b) in ivs {
                let (a, b) = (a.max(1e-12), b.min(1.0 - 1e-12));
                if a > b {
                    continue;
                }
                // din, dout are linear in t: the product is <= 0 somewhere on [a, b] iff it is at
                // an end or a root of din or dout lies inside
                let mut pts = vec![a, b];
                for (f0, f1) in [(din(0.0), din(1.0)), (dout(0.0), dout(1.0))] {
                    if (f0 > 0.0) != (f1 > 0.0) {
                        let t = f0 / (f0 - f1);
                        if t > a && t < b {
                            pts.push(t);
                        }
                    }
                }
                if pts.iter().any(|&t| din(t) * dout(t) <= 0.0) {
                    hit = true;
                }
            }
            if hit {
                ev += 1;
            }
        }
        // interior points of sides
        for j in 0..n {
            if j == e {
                continue;
            }
            let (c, c1) = (v[j], v[(j + 1) % n]);
            let f = c1 - c;
            let len = f.length();
            let nrm = DVec2::new(-f.y, f.x) / len;
            let (s0, s1) = ((pa - c).dot(nrm), d.dot(nrm));
            let (u0, u1) = ((pa - c).dot(f) / (len * len), d.dot(f) / (len * len));
            let Some((ua, ub)) = lin(u0, u1, 1e-9, 1.0 - 1e-9) else { continue };
            let mut hit = false;
            for (lo, hi) in [(rlo, rhi), (-rhi, -rlo)] {
                if let Some((a, b)) = lin(s0, s1, lo, hi) {
                    if a.max(ua) <= b.min(ub) {
                        hit = true;
                    }
                }
            }
            if hit {
                ev += 1;
            }
        }
    }
    ev
}
/// gamma = min(g_rho / rho, g_{1.01 rho} / (1.01 rho)): 1 when no pair closer than the threshold
/// has both arcs leaving the disc, at the inradius and a little above it (a margin for the
/// certificate).  Floating point, `per` samples per edge.
fn gamma(v: &[DVec2], rho: f64, per: usize) -> f64 {
    let (g1, _, _) = fp::neck_width_r(v, rho, per);
    let (g2, _, _) = fp::neck_width_r(v, 1.01 * rho, per);
    (g1 / rho).min(g2 / (1.01 * rho))
}
/// Minimise S / rho + lambda * max(0, 1 - gamma): drives gamma to 1, then S / rho down.
fn push(v0: Vec<DVec2>, secs: f64, seed: u64, nmax: usize, fine: usize) {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let lambda = 30.0;
    let val = |w: &[DVec2], per: usize| -> Option<(f64, f64, f64)> {
        if !simple(w) {
            return None;
        }
        let d = fp::diameter(w);
        let n = w.len();
        let minedge = (0..n).map(|i| (w[(i + 1) % n] - w[i]).length()).fold(f64::INFINITY, f64::min);
        let (rho, _) = inradius(w);
        if d > 40.0 * rho || minedge < d / 1500.0 {
            return None;
        }
        // A corner of angle phi < 90 degrees with one side >= rho and the other >= rho cos(phi)
        // gives g <= rho sin(phi) < rho, which sampling cannot see when phi is close to 90
        // degrees; with `fine` >= 200 such corners (with a margin: phi < 91) are rejected.
        let mut pen = 0.0f64;
        if fine >= 200 {
            for i in 0..n {
                let (u, x) = (w[(i + n - 1) % n] - w[i], w[(i + 1) % n] - w[i]);
                let phi = (u.dot(x) / (u.length() * x.length())).clamp(-1.0, 1.0).acos();
                if phi < 91f64.to_radians() {
                    let (l1, l2) = (u.length().max(x.length()), u.length().min(x.length()));
                    if l1 >= 0.95 * rho && l2 >= 0.95 * rho * phi.cos().max(0.0) {
                        pen += 91f64.to_radians() - phi + 0.002;
                    }
                }
            }
        }
        let sq = fp::squares(w);
        let s = sq.first()?.side;
        let ga = gamma(w, rho, per);
        let def = (1.0 - 1e-6 - ga).max(0.0);
        // a corner penalty is reported as a deficiency of gamma so that such polygons are never recorded
        let ev = if fine >= 200 { events_band(w, 0.997 * rho, 1.003 * rho) } else { 0 };
        let ga = if pen > 0.0 || ev > 0 { ga.min(1.0 - 1e-3) } else { ga };
        Some((s / rho + lambda * def + 5.0 * pen + 0.04 * ev as f64, s / rho, ga))
    };
    let mut v = v0;
    let Some(mut cur) = val(&v, fine) else {
        println!("start invalid");
        return;
    };
    println!("start F {:.5} S/rho {:.5} gamma {:.5} n {}", cur.0, cur.1, cur.2, v.len());
    let t0 = std::time::Instant::now();
    let (mut it, mut last) = (0u64, 0.0);
    let mut best = (f64::INFINITY, v.clone());
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let n = v.len();
        let mut w = v.clone();
        let r = rng.f();
        if r < 0.03 && n < nmax {
            let i = (rng.f() * n as f64) as usize % n;
            let t = 0.3 + 0.4 * rng.f();
            let p = w[i] + (w[(i + 1) % n] - w[i]) * t;
            w.insert(i + 1, p + DVec2::new(rng.gauss(), rng.gauss()) * 0.01);
        } else if r < 0.06 && n > 8 {
            let i = (rng.f() * n as f64) as usize % n;
            w.remove(i);
        } else {
            let scale = [0.1, 0.03, 0.01, 0.003, 0.001][(rng.f() * 5.0) as usize];
            let kk = 1 + (rng.f() * 2.0) as usize;
            let i = (rng.f() * n as f64) as usize % n;
            let dv = DVec2::new(rng.gauss(), rng.gauss()) * scale;
            for j in 0..kk {
                w[(i + j) % n] += dv;
            }
        }
        let Some(c) = val(&w, 16) else { continue };
        let temp = 0.004 * (1.0 - t0.elapsed().as_secs_f64() / secs).max(0.03);
        if !(c.0 < cur.0 || rng.f() < ((cur.0 - c.0) / temp).exp()) {
            continue;
        }
        let Some(c2) = val(&w, fine) else { continue };
        if !(c2.0 < cur.0 || rng.f() < ((cur.0 - c2.0) / temp).exp()) {
            continue;
        }
        v = w;
        cur = c2;
        if cur.2 >= 1.0 - 2e-6 && cur.1 < best.0 {
            // record only if the condition also holds at 400 samples per edge
            let (rho, _) = inradius(&v);
            if fine < 200 || gamma(&v, rho, 400) >= 1.0 - 2e-6 {
                best = (cur.1, v.clone());
                println!("REC {:.6} {}", cur.1, fmt_poly(&v));
            }
        }
        let el = t0.elapsed().as_secs_f64();
        if el - last > 30.0 {
            last = el;
            println!("TRAJ t {:.0} it {} F {:.5} S/rho {:.5} gamma {:.6} n {} best(gamma=1) {:.5}", el, it, cur.0, cur.1, cur.2, v.len(), best.0);
        }
    }
    println!("END F {:.5} S/rho {:.5} gamma {:.6} n {} it {}", cur.0, cur.1, cur.2, v.len(), it);
    println!("POLY {}", fmt_poly(&v));
    if best.0.is_finite() {
        let (rho, _) = inradius(&best.1);
        println!("BEST S/rho {:.6} gamma(400) {:.6} n {}", best.0, gamma(&best.1, rho, 400), best.1.len());
        println!("BESTPOLY {}", fmt_poly(&best.1));
    }
}

// ---------------------------------------------------------------------------------------
// Certificate (exact rational arithmetic): g_r = r for every r in [r_lo, r_hi].
//
// Claim proved: for every point a of the polygon J and every r in [r_lo, r_hi], the circle of
// radius r about a meets J in exactly two points.  Then J minus the circle has two components,
// one inside the disc (it contains a) and one outside (J has a point at distance >= 2 rho > r
// from a), so J cap B(a, r) is connected for every a, which is g_r = r (Lemma nb:arc (3) of the
// paper; it needs r <= rho, so the conclusion is used for r = rho, which lies in the interval).
//
// Method: a runs over pieces A = [a0, a1] of each side, bisected until decided.  The squared
// distance from a point to a point of a segment is a convex quadratic in each variable, so
//   max over a in A of |a - p|^2 is attained at a0 or a1,
//   min over a in A of |a - p|^2 is the exact point-to-segment distance.
// A vertex is IN if its largest distance is < r_lo, OUT if its smallest distance is > r_hi.
// A side with both ends IN has no point on any of the circles (convexity along the side); with
// one end IN and one OUT exactly one; with both ends OUT none provided the exact
// segment-to-segment distance from A exceeds r_hi.  A vertex that is neither IN nor OUT is
// accepted only if its neighbours are IN and OUT and the distance from every a in A is strictly
// increasing along both sides from the IN neighbour to the OUT one (two sign tests, linear in
// a); the two sides together then carry exactly one point.  On the side that contains A the
// distance from a increases in both directions, so each direction carries one point if that
// end is OUT and none if it is IN.  Anything else: bisect A; give up below a minimum length.
// ---------------------------------------------------------------------------------------
mod cert {
    use doorways::exact::{Pt, Q};
    use num_traits::{Signed, Zero, One};
    fn sub(a: &Pt, b: &Pt) -> Pt {
        (&a.0 - &b.0, &a.1 - &b.1)
    }
    fn dot(a: &Pt, b: &Pt) -> Q {
        &a.0 * &b.0 + &a.1 * &b.1
    }
    fn cross(a: &Pt, b: &Pt) -> Q {
        &a.0 * &b.1 - &a.1 * &b.0
    }
    fn d2(a: &Pt, b: &Pt) -> Q {
        let d = sub(a, b);
        dot(&d, &d)
    }
    fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt {
        (&a.0 + (&b.0 - &a.0) * t, &a.1 + (&b.1 - &a.1) * t)
    }
    /// exact squared distance from p to segment ab
    fn pseg(p: &Pt, a: &Pt, b: &Pt) -> Q {
        let d = sub(b, a);
        let dd = dot(&d, &d);
        if dd.is_zero() {
            return d2(p, a);
        }
        let mut t = dot(&sub(p, a), &d) / dd;
        if t.is_negative() {
            t = Q::zero();
        }
        if t > Q::one() {
            t = Q::one();
        }
        d2(p, &lerp(a, b, &t))
    }
    fn proper_cross(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
        let o = |p: &Pt, q: &Pt, r: &Pt| cross(&sub(q, p), &sub(r, p));
        let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
        ((d1.is_positive() && d2.is_negative()) || (d1.is_negative() && d2.is_positive()))
            && ((d3.is_positive() && d4.is_negative()) || (d3.is_negative() && d4.is_positive()))
    }
    /// exact squared distance between segments ab and cd (0 if they cross or touch)
    fn segseg(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
        if proper_cross(a, b, c, d) {
            return Q::zero();
        }
        pseg(a, c, d).min(pseg(b, c, d)).min(pseg(c, a, b)).min(pseg(d, a, b))
    }
    #[derive(Clone, Copy, PartialEq)]
    enum St {
        In,
        Out,
        Unk,
    }
    /// Some(count) if the number of points of J on the circles is decided for the piece [a0, a1]
    /// of side e, the same for all a in the piece and all r in [r_lo, r_hi]; None if undecided.
    fn count(v: &[Pt], e: usize, a0: &Pt, a1: &Pt, lo2: &Q, hi2: &Q) -> Option<usize> {
        let n = v.len();
        let st: Vec<St> = (0..n)
            .map(|i| {
                let mx = d2(a0, &v[i]).max(d2(a1, &v[i]));
                let mn = pseg(&v[i], a0, a1);
                if &mx < lo2 {
                    St::In
                } else if &mn > hi2 {
                    St::Out
                } else {
                    St::Unk
                }
            })
            .collect();
        // increasing(i, j): for every a in the piece the distance from a strictly increases along
        // the side from v[i] to v[j] (they are neighbours)
        let increasing = |i: usize, j: usize| -> bool {
            let d = sub(&v[j], &v[i]);
            dot(&sub(&v[i], a0), &d).is_positive() && dot(&sub(&v[i], a1), &d).is_positive()
        };
        let (p_own, q_own) = (e, (e + 1) % n);
        let mut total = 0usize;
        // walk forward from the piece: sides own-forward part, then q_own.., until p_own
        // direction "forward": vertices q_own, q_own+1, ..., p_own
        let order: Vec<usize> = (0..n).map(|k| (q_own + k) % n).collect(); // ends with p_own
        // own side, forward half: from a to v[q_own]; backward half: from a to v[p_own]
        // treat as sides with a virtual IN start.
        // sequence of vertex states along the closed walk: [IN(a)] q_own ... p_own [IN(a)]
        let mut seq: Vec<(St, Option<usize>)> = Vec::with_capacity(n + 2);
        seq.push((St::In, None));
        for &i in &order {
            seq.push((st[i], Some(i)));
        }
        seq.push((St::In, None));
        // the two virtual sides (first and last) are halves of the own side: distance from a is
        // strictly increasing away from a along them.
        let m = seq.len();
        let mut k = 0;
        while k + 1 < m {
            let (s0, i0) = seq[k];
            let (s1, i1) = seq[k + 1];
            match (s0, s1) {
                (St::In, St::In) => {}
                (St::In, St::Out) | (St::Out, St::In) => total += 1,
                (St::Out, St::Out) => {
                    let (i, j) = (i0?, i1?);
                    if &segseg(a0, a1, &v[i], &v[j]) <= hi2 {
                        return None;
                    }
                }
                (_, St::Unk) => {
                    // s0 must be IN or OUT, the vertex after the unknown one the opposite, with
                    // monotone distance through the unknown vertex.
                    if k + 2 >= m {
                        return None;
                    }
                    let (s2, i2) = seq[k + 2];
                    let mid = i1?;
                    let ok = match (s0, s2) {
                        // Along a side the squared distance from a is convex.  On the side from
                        // the IN vertex to the unknown one the set {distance <= r} is therefore an
                        // interval that contains the IN end: at most one point at distance r, and
                        // none (other than possibly the unknown vertex itself) if the unknown
                        // vertex is within r.  On the side from the unknown vertex to the OUT
                        // vertex the distance is required to be increasing: no point if the
                        // unknown vertex is beyond r, exactly one otherwise.  One point in all.
                        (St::In, St::Out) => match i2 {
                            Some(j) => increasing(mid, j),
                            None => false,
                        },
                        (St::Out, St::In) => match i0 {
                            Some(i) => increasing(mid, i),
                            None => false,
                        },
                        _ => false,
                    };
                    if !ok {
                        return None;
                    }
                    total += 1;
                    k += 2;
                    continue;
                }
                (St::Unk, _) => return None,
            }
            k += 1;
        }
        Some(total)
    }
    /// Returns (pieces used, smallest piece length^2 as f64) or an error naming the place.
    pub fn certify(v: &[Pt], r_lo: &Q, r_hi: &Q, max_depth: usize) -> Result<(usize, usize), String> {
        let n = v.len();
        let (lo2, hi2) = (r_lo * r_lo, r_hi * r_hi);
        let two = Q::from_integer(2.into());
        let mut pieces = 0usize;
        let mut deepest = 0usize;
        for e in 0..n {
            let (p, q) = (v[e].clone(), v[(e + 1) % n].clone());
            let mut stack: Vec<(Q, Q, usize)> = vec![(Q::zero(), Q::one(), 0)];
            while let Some((t0, t1, depth)) = stack.pop() {
                let (a0, a1) = (lerp(&p, &q, &t0), lerp(&p, &q, &t1));
                match count(v, e, &a0, &a1, &lo2, &hi2) {
                    Some(2) => {
                        pieces += 1;
                        deepest = deepest.max(depth);
                    }
                    Some(c) => {
                        return Err(format!(
                            "side {e}, parameter [{:.9}, {:.9}]: the circles meet the polygon in {c} points, not 2",
                            doorways::exact::f(&t0), doorways::exact::f(&t1)
                        ));
                    }
                    None => {
                        if depth >= max_depth {
                            return Err(format!(
                                "side {e}, parameter [{:.12}, {:.12}]: undecided at depth {depth}",
                                doorways::exact::f(&t0), doorways::exact::f(&t1)
                            ));
                        }
                        let tm = (&t0 + &t1) / &two;
                        stack.push((t0, tm.clone(), depth + 1));
                        stack.push((tm, t1, depth + 1));
                    }
                }
            }
        }
        Ok((pieces, deepest))
    }
}
/// Validation, printed before every certificate of `certify`.
fn certify_validation() {
    use doorways::selfcheck::{poly, rat, Checks, DUMBBELL, TRI345};
    let mut c = Checks::new("sqrt2n certify");
    c.library();
    let show = |r: &Result<(usize, usize), String>| match r { Ok(_) => "PROVED".to_string(), Err(_) => "NOT PROVED".to_string() };
    // Octagon with corners (1,0),(3,0),(4,1),(4,3),(3,4),(1,4),(0,3),(0,1): rho = 2 (the centre
    // (2,2) is at distance 2 from the four long sides, 3/sqrt2 from the short ones).  Every
    // corner has angle 135 degrees; e.g. about a = (2,0) the circle of radius 2 meets the short
    // sides next to the side of a once each ((3 + t, t), 2t^2 + 2t - 3 = 0, t = 0.8228...) and
    // nothing else: 2 points.  Expected: the 2-point property is proved, g = rho.
    let oct = poly("1,0;3,0;4,1;4,3;3,4;1,4;0,3;0,1");
    let r = cert::certify(&oct, &rat(2, 1), &rat(2_000_001, 1_000_000), 40);
    c.eq("octagon (1,0),(3,0),(4,1),(4,3),(3,4),(1,4),(0,3),(0,1), rho = 2, all angles 135 degrees: circles of radius in [2, 2.000001] about boundary points meet it twice", "PROVED".to_string(), show(&r));
    // NEGATIVE: right triangle 3-4-5, rho = 1, g = 3/5 < rho: about a = (2.9, 0) the circle of
    // radius 1 meets the side of a at (1.9, 0), (3.9, 0) and the hypotenuse twice: 4 points.
    let r = cert::certify(&poly(TRI345), &rat(1, 1), &rat(1_000_001, 1_000_000), 12);
    c.eq("NEGATIVE right triangle 3-4-5 (g = 3/5 < rho = 1: 4 points about a = (2.9, 0)): must not be proved", "NOT PROVED".to_string(), show(&r));
    // NEGATIVE: two rooms joined by a corridor of width 1, rho = 2, g = 1.
    let r = cert::certify(&poly(DUMBBELL), &rat(2, 1), &rat(2_000_002, 1_000_000), 12);
    c.eq("NEGATIVE two 4 x 4 rooms joined by a corridor of width 1 (g = 1 < rho = 2): must not be proved", "NOT PROVED".to_string(), show(&r));
    c.finish();
}
fn certify_cmd(text: &str, rho_eps: &str, depth: usize) -> Result<(), String> {
    certify_validation();
    use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly as parse_exact, parse_q, sqrt_down, sqrt_up, Q};
    use num_traits::One;
    let v = parse_exact(text)?;
    if !is_simple(&v) {
        return Err("NOT SIMPLE".into());
    }
    println!("vertices {}  simple true", v.len());
    let sq = inscribed_squares(&v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).ok_or("no inscribed square")?;
    println!("inscribed squares {}   families {}   largest side {:.9}  (side^2 = {})", sq.squares.len(), sq.families.len(), f(&s2).sqrt(), s2);
    for q in &sq.squares {
        println!("  side {:.9}  edges {:?}", f(&q.side2).sqrt(), q.edges);
    }
    let eps = parse_q(rho_eps)?;
    let lo2 = enclose_rho(&v, &eps, 40_000_000)?;
    let r_lo = sqrt_down(&lo2);
    let r_hi = sqrt_up(&lo2) * (Q::one() + &eps);
    println!("inradius rho in [{:.10}, {:.10}]  (PROVED: witness and covering, eps = {eps})", f(&r_lo), f(&r_hi));
    match cert::certify(&v, &r_lo, &r_hi, depth) {
        Ok((pieces, deepest)) => {
            println!("PROVED: for every point a of the polygon and every r in [rho_lo, rho_hi] the circle of radius r about a meets the polygon in exactly 2 points ({pieces} pieces, deepest bisection {deepest})");
            println!("hence g_r = r on that interval, and g = rho EXACTLY");
        }
        Err(e) => {
            println!("NOT PROVED: {e}");
            return Ok(());
        }
    }
    // S^2 < 2 rho_lo^2 ?
    let two = Q::from_integer(2.into());
    let lim = &two * &r_lo * &r_lo;
    println!("S / rho in [{:.6}, {:.6}]", (f(&s2).sqrt()) / f(&r_hi), (f(&s2).sqrt()) / f(&r_lo));
    println!("S^2 < 2 rho_lo^2 (exact comparison): {}   families of squares: {}", s2 < lim, sq.families.len());
    if s2 < lim && sq.families.is_empty() {
        println!("PROVED: g = rho and S < sqrt2 * rho");
    }
    Ok(())
}
struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn gauss(&mut self) -> f64 {
        let (a, b) = (self.f().max(1e-12), self.f());
        (-2.0 * a.ln()).sqrt() * (2.0 * PI * b).cos()
    }
}
fn descend(v0: Vec<DVec2>, secs: f64, seed: u64, kappa: f64) {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut v = v0;
    let Some(e0) = eval(&v, 24) else {
        println!("start invalid");
        return;
    };
    let mut cur = e0.s / e0.rho;
    println!("start S/rho {:.5} g/rho {:.4}", cur, e0.g / e0.rho);
    let t0 = std::time::Instant::now();
    let mut it = 0u64;
    let mut temp = 0.004;
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let n = v.len();
        let mut w = v.clone();
        let scale = [0.2, 0.05, 0.02, 0.005, 0.001][(rng.f() * 5.0) as usize];
        let kk = 1 + (rng.f() * 2.0) as usize;
        for _ in 0..kk {
            let i = (rng.f() * n as f64) as usize % n;
            w[i] += DVec2::new(rng.gauss(), rng.gauss()) * scale;
        }
        let Some(e) = eval(&w, 12) else { continue };
        if e.g < kappa * e.rho {
            continue;
        }
        let val = e.s / e.rho;
        if val < cur || rng.f() < ((cur - val) / temp).exp() {
            // confirm the gap constraint with finer sampling before accepting an improvement
            if val < cur {
                let (g2, _, _) = fp::neck_width_r(&w, e.rho, 60);
                if g2 < kappa * e.rho {
                    continue;
                }
            }
            v = w;
            cur = val;
        }
        temp = 0.004 * (1.0 - t0.elapsed().as_secs_f64() / secs).max(0.02);
        if it % 2000 == 0 {
            println!("TRAJ t {:.0} it {} S/rho {:.5} n {}", t0.elapsed().as_secs_f64(), it, cur, v.len());
        }
    }
    let e = eval(&v, 200).unwrap();
    println!("END S/rho {:.6} g/rho {:.5} S {:.6} rho {:.6} squares {} it {}", e.s / e.rho, e.g / e.rho, e.s, e.rho, e.nsq, it);
    println!("POLY {}", fmt_poly(&v));
}
/// Number of inscribed squares whose closed region contains the incentre found by `inradius`.
fn n_c(v: &[DVec2]) -> usize {
    let (_, c) = inradius(v);
    fp::squares(v).iter().filter(|q| in_square(&q.c, c)).count()
}
fn line(name: &str, v: &[DVec2]) {
    match eval(v, 100) {
        Some(e) => println!("{name}\tn {}\tsq {}\tNc {}\tS/rho {:.5}\tg/rho {:.4}\trho {:.5}\tS {:.5}\t{}", v.len(), e.nsq, n_c(v), e.s / e.rho, e.g / e.rho, e.rho, e.s, fmt_poly(v)),
        None => println!("{name}\tinvalid"),
    }
}
/// Hub = equilateral triangle of inradius 1 (corners at distance 2, directions 90, 210, 330
/// degrees) with each corner opened into an arm: arm i has width w[i] at the mouth (the mouth
/// points are on the two sides of the triangle at distance w[i] from the corner), tip at
/// distance len[i] from the centre, tip width wt[i]; `rot` (degrees) turns the arm's axis about
/// the centre of its mouth.
fn yhub(w: [f64; 3], len: [f64; 3], wt: [f64; 3], rot: [f64; 3]) -> Vec<DVec2> {
    let pt = |deg: f64, r: f64| DVec2::new(deg.to_radians().cos(), deg.to_radians().sin()) * r;
    let ang = [90.0, 210.0, 330.0];
    let vx: Vec<DVec2> = ang.iter().map(|a| pt(*a, 2.0)).collect();
    let mut v = Vec::new();
    for i in 0..3 {
        let (prev, next) = (vx[(i + 2) % 3], vx[(i + 1) % 3]);
        let m_cw = vx[i] + (prev - vx[i]).normalize() * w[i];
        let m_ccw = vx[i] + (next - vx[i]).normalize() * w[i];
        let mid = (m_cw + m_ccw) * 0.5;
        let ax = pt(ang[i] + rot[i], 1.0);
        let n_cw = DVec2::new(ax.y, -ax.x);
        let reach = len[i] - mid.length();
        v.push(m_cw);
        v.push(mid + ax * reach + n_cw * (wt[i] / 2.0));
        v.push(mid + ax * (reach + 0.027 * w[i]) - n_cw * (wt[i] / 2.0));
        v.push(m_ccw);
    }
    v
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("eval") => report(&parse_poly(&args[1])),
        Some("chamber") => {
            let f: Vec<f64> = args[1..].iter().map(|x| x.parse().unwrap()).collect();
            let v = chamber(f[0], f[1], f[2], f[3], &f[4..]);
            println!("{}", fmt_poly(&v));
        }
        Some("chamberg") => {
            // sqrt2n chamberg <step> <angle w off L wtip> ...
            let f: Vec<f64> = args[1..].iter().map(|x| x.parse().unwrap()).collect();
            let arms: Vec<[f64; 5]> = f[1..].chunks(5).map(|c| [c[0], c[1], c[2], c[3], c[4]]).collect();
            println!("{}", fmt_poly(&chamber_g(f[0], &arms)));
        }
        Some("yhub") => {
            // sqrt2n yhub w1 w2 w3 L1 L2 L3 t1 t2 t3 r1 r2 r3
            let f: Vec<f64> = args[1..].iter().map(|x| x.parse().unwrap()).collect();
            println!("{}", fmt_poly(&yhub([f[0], f[1], f[2]], [f[3], f[4], f[5]], [f[6], f[7], f[8]], [f[9], f[10], f[11]])));
        }
        Some("scan") => match args[1].as_str() {
            "yhub" => {
                for &w in &[0.8, 1.0, 1.1, 1.2, 1.3, 1.4] {
                    for &tip in &[0.8, 0.95, 1.1] {
                        for &len in &[4.0, 6.0] {
                            for &rot in &[0.0, 8.0, 20.0] {
                                let v = yhub([w, w * 1.03, w * 0.97], [len, len * 1.07, len * 0.93], [w * tip, w * tip * 1.02, w * tip * 0.98], [rot, rot * 0.9, rot * 1.1]);
                                line(&format!("yhub w{w} tip{tip} L{len} rot{rot}"), &v);
                            }
                        }
                    }
                }
            }
            // one offset arm: opening wider than 90 degrees while the width stays below sqrt2
            "offset" => {
                for &w in &[1.0, 1.1, 1.2, 1.3, 1.38] {
                    for &hi in &[0.75, 0.8, 0.85, 0.9, 0.95, 0.98] {
                        let off = hi - w / 2.0;
                        if off - w / 2.0 <= -0.99 {
                            continue;
                        }
                        for &(len, wt) in &[(3.0, 0.9), (3.0, 1.0), (3.0, 1.1), (1.6, 1.0), (2.2, 0.8)] {
                            let v = chamber_g(9.0, &[[0.0, w, off, len, w * wt]]);
                            line(&format!("offset w{w} hi{hi} L{len} tip{wt}"), &v);
                        }
                    }
                }
            }
            // two offset arms
            "offset2" => {
                for &w in &[1.05, 1.2, 1.35] {
                    for &hi in &[0.6, 0.8, 0.95] {
                        for &w2 in &[1.05, 1.2, 1.35] {
                            for &hi2 in &[0.6, 0.8, 0.95] {
                                for sep in [120.0, 150.0, 180.0, 210.0] {
                                    for &wt in &[0.9, 1.1] {
                                        let v = chamber_g(10.0, &[[0.0, w, hi - w / 2.0, 3.0, w * wt], [sep, w2, hi2 - w2 / 2.0, 3.1, w2 * 0.9]]);
                                        line(&format!("offset2 w{w} hi{hi} w{w2} hi{hi2} sep{sep} tip{wt}"), &v);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // two arms, widths and angles
            "two" => {
                for &w in &[1.0, 1.05, 1.1, 1.2, 1.3] {
                    for &len in &[2.5, 4.0] {
                        for sep in [90.0, 105.0, 120.0, 135.0, 150.0, 165.0, 180.0] {
                            let v = chamber(w, len, 0.04, 12.0, &[0.0, sep]);
                            line(&format!("two w{w} L{len} sep{sep}"), &v);
                        }
                    }
                }
            }
            "three" => {
                for &w in &[1.0, 1.1, 1.2] {
                    for &len in &[2.5, 4.0] {
                        for s1 in [80.0, 100.0, 120.0, 140.0] {
                            for s2 in [80.0, 100.0, 120.0, 140.0] {
                                let v = chamber(w, len, 0.04, 12.0, &[0.0, s1, s1 + s2]);
                                line(&format!("three w{w} L{len} {s1} {s2}"), &v);
                            }
                        }
                    }
                }
            }
            "one" => {
                for &w in &[1.0, 1.1, 1.2, 1.4, 1.6, 1.8] {
                    for &len in &[2.0, 3.0, 5.0] {
                        let v = chamber(w, len, 0.04, 12.0, &[0.0]);
                        line(&format!("one w{w} L{len}"), &v);
                    }
                }
            }
            _ => eprintln!("unknown family"),
        },
        Some("ncscan") => {
            // sqrt2n ncscan <file> [maxn] [threads]: per line (polygon = last tab- or |-separated field):
            // n, squares, N_c, S/rho, g/rho.  Floating point.
            let text = std::fs::read_to_string(&args[1]).unwrap();
            let maxn: usize = args.get(2).map_or(45, |x| x.parse().unwrap());
            let th: usize = args.get(3).map_or(8, |x| x.parse().unwrap());
            let lines: Vec<String> = text.lines().map(|l| l.to_string()).collect();
            let lines = std::sync::Arc::new(lines);
            let mut hs = Vec::new();
            for k in 0..th {
                let lines = lines.clone();
                hs.push(std::thread::spawn(move || {
                    let mut out = Vec::new();
                    for (i, l) in lines.iter().enumerate() {
                        if i % th != k || l.trim().is_empty() || l.starts_with('#') {
                            continue;
                        }
                        let poly = l.rsplit(|c| c == '\t' || c == '|').next().unwrap();
                        let name: String = l[..l.len() - poly.len()].replace('\t', " ").replace('|', " ");
                        if !poly.contains(';') {
                            continue;
                        }
                        let v = parse_poly(poly);
                        if v.len() > maxn || v.len() < 3 {
                            continue;
                        }
                        if let Some(e) = eval(&v, 40) {
                            out.push(format!("{}\tn {}\tsq {}\tNc {}\tS/rho {:.5}\tg/rho {:.4}", name.trim(), v.len(), e.nsq, n_c(&v), e.s / e.rho, e.g / e.rho));
                        }
                    }
                    out
                }));
            }
            for h in hs {
                for l in h.join().unwrap() {
                    println!("{l}");
                }
            }
        }
        Some("tfoot") => {
            let f: Vec<f64> = args[1..].iter().map(|x| x.parse().unwrap()).collect();
            println!("{}", fmt_poly(&tfoot(f[0], f[1], f[2], f[3], f[4])));
        }
        Some("flip") => {
            // sqrt2n flip "<poly>" <secs> <seed> [kappa] [nmax]
            let v = parse_poly(&args[1]);
            let secs: f64 = args[2].parse().unwrap();
            let seed: u64 = args[3].parse().unwrap();
            let kappa: f64 = args.get(4).map_or(0.98, |x| x.parse().unwrap());
            let nmax: usize = args.get(5).map_or(36, |x| x.parse().unwrap());
            flip(v, secs, seed, kappa, nmax);
        }
        Some("push") => {
            // sqrt2n push "<poly>" <secs> <seed> [nmax] [fine samples per edge for the second test = 80]
            let v = parse_poly(&args[1]);
            push(v, args[2].parse().unwrap(), args[3].parse().unwrap(), args.get(4).map_or(40, |x| x.parse().unwrap()), args.get(5).map_or(80, |x| x.parse().unwrap()));
        }
        Some("events") => {
            // sqrt2n events "<poly>" [band = 0.003]: touchings at radii within the band of rho
            let v = parse_poly(&args[1]);
            let band: f64 = args.get(2).map_or(0.003, |x| x.parse().unwrap());
            let (rho, _) = inradius(&v);
            println!("rho {:.7}  events in [{:.4}, {:.4}] rho: {}", rho, 1.0 - band, 1.0 + band, events_band(&v, (1.0 - band) * rho, (1.0 + band) * rho));
        }
        Some("certify") => {
            // sqrt2n certify "<poly>" [rho_eps = 1/1000000] [max depth = 40]
            let eps = args.get(2).map_or("1/1000000", |x| x.as_str());
            let depth: usize = args.get(3).map_or(40, |x| x.parse().unwrap());
            if let Err(e) = certify_cmd(&args[1], eps, depth) {
                println!("ERROR: {e}");
            }
        }
        Some("descend") => {
            let v = parse_poly(&args[1]);
            let secs: f64 = args[2].parse().unwrap();
            let seed: u64 = args[3].parse().unwrap();
            let kappa: f64 = args.get(4).map_or(0.995, |x| x.parse().unwrap());
            descend(v, secs, seed, kappa);
        }
        _ => eprintln!("usage: sqrt2n eval|chamber|scan|descend ..."),
    }
}
