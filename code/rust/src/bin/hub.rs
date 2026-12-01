//! The hub statement, tested (floating point: PROPOSES polygons; every polygon reported is
//! re-checked with the exact tools `exact --squares-only` and `gapx`).
//!
//! Statement H: a polygon made of m >= 3 rooms of reach >= rho around a hub has an inscribed
//! square of side >= c * w, w the smallest distance of a counting pair (so w = g, the gap).
//!
//! The far structure (rooms) of a template polygon is kept fixed and only the hub corners move.
//! Objective: S / g, with S the largest inscribed square (fp::squares, complete enumeration) and
//! g the gap at threshold rho (fp::neck_width_r).  rho is taken from the template once: the rooms
//! do not change, and the hub is far smaller than the inscribed disc.
//!
//!   hub eval   "x,y;..."                        S, rho (estimate), g, S/g, tau of the largest square
//!   hub anneal "x,y;..." "i,j,k" BOX CHAINS SECONDS T0 SEED [SUB]
//!        move only the corners with the listed indices, each within BOX of its start
//!   hub family rooms13|hub16 M                  print the template polygon P(M) or H(M)
use doorways::fp;
use glam::DVec2;
use std::time::Instant;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let mut c = p.split(',');
        DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap())
    }).collect()
}
fn enc(v: &[DVec2]) -> String { v.iter().map(|p| format!("{:.4},{:.4}", p.x, p.y)).collect::<Vec<_>>().join(";") }
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn proper(a: DVec2, b: DVec2, c: DVec2, d: DVec2) -> bool {
    let (d1, d2) = (cross(b - a, c - a), cross(b - a, d - a));
    let (d3, d4) = (cross(d - c, a - c), cross(d - c, b - c));
    (d1 * d2 < 0.0) && (d3 * d4 < 0.0)
}
fn is_simple(v: &[DVec2], margin: f64) -> bool {
    let n = v.len();
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (b - a).length() < margin { return false }
        for j in i + 1..n {
            if j == i || (j + 1) % n == i || (i + 1) % n == j { continue }
            let (c, d) = (v[j], v[(j + 1) % n]);
            if proper(a, b, c, d) { return false }
            // keep non-adjacent edges apart
            if seg_dist(a, c, d).min(seg_dist(b, c, d)).min(seg_dist(c, a, b)).min(seg_dist(d, a, b)) < margin { return false }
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
/// Inradius, estimated from below: grid search and pattern refinement.
fn inradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 60;
    let mut cands: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if inside(v, p) { cands.push((bdist(v, p), p)); }
    } }
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cands.iter().take(12) {
        let (mut d, mut p, mut step) = (d0, p0, (hi - lo).max_element() / g as f64);
        while step > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for k in 0..8 {
                let a = k as f64 * std::f64::consts::FRAC_PI_4;
                let q = p + DVec2::new(a.cos(), a.sin()) * step;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { step *= 0.5 }
        }
        best = best.max(d);
    }
    best
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn f(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { 2.0 * self.f() - 1.0 }
    fn gauss(&mut self) -> f64 { (0..6).map(|_| self.sym()).sum::<f64>() / 1.4142 }
}

fn value(v: &[DVec2], rho: f64, sub: usize) -> Option<(f64, f64, f64)> {
    let sq = fp::squares(v);
    let s = sq.first()?.side;
    let (g, _, _) = fp::neck_width_r(v, rho, sub);
    if !g.is_finite() || g <= 0.0 { return None }
    Some((s / g, s, g))
}

fn family(name: &str, m: f64) -> Vec<DVec2> {
    // copies in data/ (run from the directory code/); DOORWAYS_DATA overrides
    let path = format!("{}/{name}.txt", std::env::var("DOORWAYS_DATA").unwrap_or_else(|_| "data".to_string()));
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| {
        let x: Vec<f64> = l.split_whitespace().map(|t| t.parse().unwrap()).collect();
        DVec2::new(m * x[0] + x[2], m * x[1] + x[3])
    }).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(|s| s.as_str()) {
        Some("family") => println!("{}", enc(&family(&args[1], args[2].parse().unwrap()))),
        Some("eval") => {
            let v = parse(&args[1]);
            let rho = inradius(&v);
            let sq = fp::squares(&v);
            let (g, a, b) = fp::neck_width_r(&v, rho, 400);
            let s = sq.first().map_or(f64::NAN, |q| q.side);
            println!("n {}  squares {}  S {:.6}  rho {:.6}  g {:.6}  S/g {:.6}  pair ({:.3},{:.3})-({:.3},{:.3})", v.len(), sq.len(), s, rho, g, s / g, a.x, a.y, b.x, b.y);
            for q in sq.iter().take(8) {
                println!("  side {:.6} edges {:?} corners {}", q.side, q.e, q.c.iter().map(|c| format!("({:.3},{:.3})", c.x, c.y)).collect::<Vec<_>>().join(" "));
            }
        }
        Some("anneal") => {
            let base = parse(&args[1]);
            let idx: Vec<usize> = args[2].split(',').map(|t| t.trim().parse().unwrap()).collect();
            let boxr: f64 = args[3].parse().unwrap();
            let chains: usize = args[4].parse().unwrap();
            let secs: f64 = args[5].parse().unwrap();
            let t0: f64 = args[6].parse().unwrap();
            let seed: u64 = args[7].parse().unwrap();
            let sub: usize = args.get(8).map_or(24, |s| s.parse().unwrap());
            let rho = inradius(&base);
            let margin = 1e-3 * boxr;
            let begin = Instant::now();
            let res: Vec<(f64, Vec<DVec2>, u64, f64, f64)> = std::thread::scope(|sc| {
                let hs: Vec<_> = (0..chains).map(|ch| {
                    let (base, idx) = (base.clone(), idx.clone());
                    sc.spawn(move || {
                        let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ (ch as u64 + 1).wrapping_mul(0xD1B54A32D192ED03) | 1);
                        // random start inside the box, retried until valid
                        let mut cur = base.clone();
                        let mut cv;
                        let mut evals = 0u64;
                        loop {
                            let mut v = base.clone();
                            if ch > 0 { for &i in &idx { v[i] = base[i] + DVec2::new(r.sym(), r.sym()) * boxr * 0.02; } }
                            evals += 1;
                            if is_simple(&v, margin) { if let Some(x) = value(&v, rho, sub) { cur = v; cv = x; break; } }
                        }
                        let mut best = (cv.0, cur.clone(), cv.1, cv.2);
                        while begin.elapsed().as_secs_f64() < secs {
                            let frac = begin.elapsed().as_secs_f64() / secs;
                            let temp = t0 * (1.0 - frac).max(0.0).powi(2) + 1e-5;
                            let mut v = cur.clone();
                            let i = idx[(r.next() % idx.len() as u64) as usize];
                            let scale = boxr * 10f64.powf(-3.5 * r.f());
                            v[i] += DVec2::new(r.gauss(), r.gauss()) * scale;
                            if (v[i] - base[i]).abs().max_element() > boxr { continue }
                            if !is_simple(&v, margin) { continue }
                            evals += 1;
                            let Some(x) = value(&v, rho, sub) else { continue };
                            if x.0 < cv.0 || r.f() < ((cv.0 - x.0) / temp).exp() {
                                cur = v; cv = x;
                                if cv.0 < best.0 { best = (cv.0, cur.clone(), cv.1, cv.2); }
                            }
                        }
                        (best.0, best.1, evals, best.2, best.3)
                    })
                }).collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let total: u64 = res.iter().map(|r| r.2).sum();
            println!("template rho {:.4}  polygons evaluated {}", rho, total);
            for (ratio, v, _, s, g) in &res {
                println!("BEST S/g {:.5}  S {:.5}  g {:.5}", ratio, s, g);
                println!("POLY {}", enc(v));
            }
        }
        Some("ideal") => {
            // hub ideal M SAMPLES SEED [CLIMB]: idealised hubs of M exterior wedges with infinite walls
            let m: usize = args[1].parse().unwrap();
            let samples: u64 = args[2].parse().unwrap();
            let seed: u64 = args[3].parse().unwrap();
            let climb: u32 = args.get(4).map_or(400, |s| s.parse().unwrap());
            let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
            let mut best: (f64, Vec<f64>) = (f64::INFINITY, vec![]);
            let (mut valid, mut nosq, mut below) = (0u64, 0u64, 0u64);
            let mut hist = [0u64; 8];
            for _ in 0..samples {
                let mut x = ideal_random(m, &mut r);
                let Some(mut val) = ideal_value(m, &x) else { continue };
                valid += 1;
                if val == 0.0 { nosq += 1 }
                if val < 1.0 { below += 1 }
                hist[((val * 2.0) as usize).min(7)] += 1;
                // hill climb on a few of the best-looking samples
                if val > 0.0 && val < 1.6 {
                    let mut step = 0.2;
                    for _ in 0..climb {
                        let mut y = x.clone();
                        let i = (r.next() % y.len() as u64) as usize;
                        y[i] += r.gauss() * step;
                        if let Some(v2) = ideal_value(m, &y) { if v2 < val && v2 > 0.0 { x = y; val = v2; } else { step = (step * 0.97).max(1e-4); } }
                    }
                }
                if val > 0.0 && val < best.0 { best = (val, x.clone()); }
            }
            println!("ideal hubs with {m} wedges: valid samples {valid}, with no square at all {nosq}, with S_max/w < 1 after climbing start {below}");
            println!("histogram of S_max/w in steps of 0.5 (last bin >= 3.5): {:?}", hist);
            println!("smallest POSITIVE S_max/w after hill climbing (moves to configurations without squares rejected): {:.6}", best.0);
            println!("PARAMS {}", best.1.iter().map(|t| format!("{t:.6}")).collect::<Vec<_>>().join(","));
            if !best.1.is_empty() { ideal_report(m, &best.1); }
        }
        _ => println!("usage: hub eval POLY | hub anneal POLY IDX BOX CHAINS SECONDS T0 SEED [SUB] | hub family NAME M"),
    }
}


// ---------------------------------------------------------------- idealised hubs
// Parameters per wedge i: tip (x, y), axis angle th, half opening h.  Rays: tip + t (cos(th -+ h), sin(th -+ h)).
fn ideal_random(m: usize, r: &mut Rng) -> Vec<f64> {
    let mut x = Vec::new();
    for i in 0..m {
        let th = std::f64::consts::TAU * (i as f64 + 0.35 * r.sym()) / m as f64;
        let rad = 0.4 + 1.6 * r.f();
        let ph = th + 0.9 * r.sym();
        x.extend([rad * ph.cos(), rad * ph.sin(), th, 0.03 + (std::f64::consts::PI / m as f64 - 0.06) * r.f() * 0.9]);
    }
    x
}
fn ideal_rays(m: usize, x: &[f64]) -> Vec<(DVec2, DVec2, usize)> {
    let mut rays = Vec::new();
    for i in 0..m {
        let (p, th, h) = (DVec2::new(x[4 * i], x[4 * i + 1]), x[4 * i + 2], x[4 * i + 3]);
        rays.push((p, DVec2::new((th - h).cos(), (th - h).sin()), i));
        rays.push((p, DVec2::new((th + h).cos(), (th + h).sin()), i));
    }
    rays
}
fn ray_dist(q: DVec2, p: DVec2, d: DVec2) -> f64 { let t = (q - p).dot(d).max(0.0); (q - p - d * t).length() }
fn rays_meet(p: DVec2, d: DVec2, q: DVec2, e: DVec2) -> bool {
    let den = cross(d, e);
    if den.abs() < 1e-12 { return false }
    let t = cross(q - p, e) / den;
    let u = cross(q - p, d) / den;
    t >= 0.0 && u >= 0.0
}
/// S_max / w for an idealised hub, None if the configuration is not a valid hub.
fn ideal_value(m: usize, x: &[f64]) -> Option<f64> {
    let pi = std::f64::consts::PI;
    for i in 0..m {
        let h = x[4 * i + 3];
        if !(0.02..pi / 2.0 - 0.02).contains(&h) { return None }
        // the room between wedge i and wedge i+1 must open outwards
        let j = (i + 1) % m;
        let mut gap = x[4 * j + 2] - x[4 * j + 3] - (x[4 * i + 2] + x[4 * i + 3]);
        if j == 0 { gap += std::f64::consts::TAU }
        if !(0.05..pi - 0.05).contains(&gap) { return None }
    }
    let rays = ideal_rays(m, x);
    let n = rays.len();
    let mut w = f64::INFINITY;
    for a in 0..n { for b in 0..n {
        if rays[a].2 == rays[b].2 { continue }
        if rays_meet(rays[a].0, rays[a].1, rays[b].0, rays[b].1) { return None }
        w = w.min(ray_dist(rays[a].0, rays[b].0, rays[b].1));
    } }
    if w < 0.05 { return None }
    // tips must lie in cyclic order and no tip inside another wedge: guaranteed by disjoint rays
    Some(ideal_squares(&rays).iter().fold(0.0f64, |a, s| a.max(s.0)) / w)
}
/// All squares with corners on the rays: (side, rays used, corners).
fn ideal_squares(rays: &[(DVec2, DVec2, usize)]) -> Vec<(f64, [usize; 4], [DVec2; 4])> {
    let n = rays.len();
    let co = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)];
    let mut out: Vec<(f64, [usize; 4], [DVec2; 4])> = Vec::new();
    let mut e = [0usize; 4];
    for code in 0..n.pow(4) {
        let mut c = code;
        for k in 0..4 { e[k] = c % n; c /= n; }
        if e[0] != *e.iter().min().unwrap() { continue } // each square once up to rotation of labels (roughly)
        // unknown (px, py, vx, vy); corner k = p + a v + b T v, T v = (-vy, vx)
        let mut mat = [[0.0f64; 5]; 4];
        for k in 0..4 {
            let (p, d, _) = rays[e[k]];
            let nrm = DVec2::new(-d.y, d.x);
            let (a, b) = co[k];
            mat[k] = [nrm.x, nrm.y, a * nrm.x + b * nrm.y, a * nrm.y - b * nrm.x, nrm.dot(p)];
        }
        // Gaussian elimination with partial pivoting
        let mut ok = true;
        for i in 0..4 {
            let mut piv = i;
            for r in i + 1..4 { if mat[r][i].abs() > mat[piv][i].abs() { piv = r } }
            if mat[piv][i].abs() < 1e-10 { ok = false; break }
            mat.swap(i, piv);
            for r in 0..4 { if r != i { let f = mat[r][i] / mat[i][i]; for c2 in i..5 { mat[r][c2] -= f * mat[i][c2]; } } }
        }
        if !ok { continue }
        let sol: Vec<f64> = (0..4).map(|i| mat[i][4] / mat[i][i]).collect();
        let (p, v) = (DVec2::new(sol[0], sol[1]), DVec2::new(sol[2], sol[3]));
        let side = v.length();
        if !(side > 1e-6) || side > 1e6 { continue }
        let tv = DVec2::new(-v.y, v.x);
        let mut cs = [DVec2::ZERO; 4];
        let mut on = true;
        for k in 0..4 {
            cs[k] = p + v * co[k].0 + tv * co[k].1;
            let (q, d, _) = rays[e[k]];
            if (cs[k] - q).dot(d) < -1e-9 { on = false; break }
        }
        if !on { continue }
        if out.iter().any(|o| (o.0 - side).abs() < 1e-7 * side.max(1.0) && (0..4).any(|s| (0..4).all(|k| (o.2[(k + s) % 4] - cs[k]).length() < 1e-6 * side.max(1.0)))) { continue }
        out.push((side, e, cs));
    }
    out.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    out
}
fn ideal_report(m: usize, x: &[f64]) {
    let rays = ideal_rays(m, x);
    for i in 0..m { println!("  wedge {i}: tip ({:.4},{:.4}) axis {:.2} deg, opening {:.2} deg", x[4 * i], x[4 * i + 1], x[4 * i + 2].to_degrees(), 2.0 * x[4 * i + 3].to_degrees()); }
    let mut w = f64::INFINITY;
    for a in 0..rays.len() { for b in 0..rays.len() { if rays[a].2 != rays[b].2 { w = w.min(ray_dist(rays[a].0, rays[b].0, rays[b].1)); } } }
    println!("  w (smallest distance between different wedges) {:.6}", w);
    for s in ideal_squares(&rays).iter().take(8) {
        println!("  square side {:.6} ({:.4} w) on rays {:?} (wedges {:?})", s.0, s.0 / w, s.1, s.1.map(|r| rays[r].2));
    }
}
