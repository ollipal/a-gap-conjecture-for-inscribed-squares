//! Threshold study of the gap (floating point; exploration only, nothing here is a proof).
//!
//!   g_r = inf { |a - b| : a != b on the polygon, reach(a, b) >= r },
//!   reach(a, b) = min over the two boundary arcs from a to b of max_{x in arc} |x - a|.
//!
//! For a polygon, a given inradius rho and a list of factors lambda, prints for r = lambda * rho:
//! g_r, the pair realising it, its reach in both directions, the vertex where the smaller arc
//! maximum is attained, the case (I: g_r = r; II: reach > r, a pinch; III: reach = r, a threshold
//! pair), the largest inscribed square S, and the largest square that is non-local at threshold r
//! (two neighbouring corners a, b with reach(a, b) >= r).
//!
//!   threshold "x,y;x,y;..." RHO LAMBDA[,LAMBDA...] [SAMPLES_PER_EDGE=400]
//!       (RHO = "auto" uses the float inradius below)
//!   threshold anneal "x,y;..." LAMBDA SECS SEED [NMAX=48] [TOL=2e-3]
//!       simulated annealing on the vertices, minimising S / g_{LAMBDA * rho}; prints improvements.
use doorways::fp;
use glam::DVec2;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let mut c = p.split(',');
        let f = |t: &str| -> f64 { if let Some((a, b)) = t.split_once('/') { a.trim().parse::<f64>().unwrap() / b.trim().parse::<f64>().unwrap() } else { t.trim().parse().unwrap() } };
        DVec2::new(f(c.next().unwrap()), f(c.next().unwrap()))
    }).collect()
}

/// (edge index, parameter in [0,1]) of the boundary point nearest to p
fn locate(v: &[DVec2], p: DVec2) -> (usize, f64) {
    let n = v.len();
    let mut best = (f64::INFINITY, 0usize, 0.0f64);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        let d = b - a;
        let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
        let e = (p - a - d * t).length();
        if e < best.0 { best = (e, i, t) }
    }
    (best.1, best.2)
}

/// (max over the forward arc from x to y, vertex index attaining it or usize::MAX for y;
///  the same for the backward arc)
fn arc_maxima(v: &[DVec2], x: DVec2, y: DVec2) -> ((f64, usize), (f64, usize)) {
    let n = v.len();
    let (i, tx) = locate(v, x);
    let (j, ty) = locate(v, y);
    // forward: from x on edge i to y on edge j
    let steps_f = if i == j && ty >= tx { 0 } else { (j + n - i) % n + if i == j { n } else { 0 } };
    let mut f = ((y - x).length(), usize::MAX);
    for k in 1..=steps_f { let idx = (i + k) % n; let d = (v[idx] - x).length(); if d > f.0 { f = (d, idx) } }
    // backward: vertices v[i], v[i-1], ..., v[j+1]
    let steps_b = if i == j && ty <= tx { 0 } else { (i + n - j) % n + if i == j { n } else { 0 } };
    let mut b = ((y - x).length(), usize::MAX);
    for k in 0..steps_b { let idx = (i + n - k) % n; let d = (v[idx] - x).length(); if d > b.0 { b = (d, idx) } }
    (f, b)
}
fn reach(v: &[DVec2], x: DVec2, y: DVec2) -> (f64, usize) {
    let (f, b) = arc_maxima(v, x, y);
    if f.0 <= b.0 { f } else { b }
}

fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    (p - a - d * t).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    (0..v.len()).map(|i| seg_dist(p, v[i], v[(i + 1) % v.len()])).fold(f64::INFINITY, f64::min)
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
/// float inradius: grid of inside points, then pattern search from the best few
fn inradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p) }
    let g = 48usize;
    let mut c: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { c.push((bdist(v, p), p)) }
    } }
    c.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in c.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for k in 0..8 {
                let ang = k as f64 * std::f64::consts::FRAC_PI_4;
                let q = p + DVec2::new(ang.cos(), ang.sin()) * h;
                if inside(v, q) { let e = bdist(v, q); if e > d { d = e; p = q; moved = true } }
            }
            if !moved { h *= 0.5 }
        }
        best = best.max(d);
    }
    best
}
fn segs_cross(a: DVec2, b: DVec2, c: DVec2, d: DVec2) -> bool {
    let (d1, d2, d3, d4) = (cross(b - a, c - a), cross(b - a, d - a), cross(d - c, a - c), cross(d - c, b - c));
    (d1 > 0.0) != (d2 > 0.0) && (d3 > 0.0) != (d4 > 0.0)
}
/// simple, and no vertex closer than tol to a non-incident edge
fn admissible(v: &[DVec2], tol: f64) -> bool {
    let n = v.len();
    for i in 0..n {
        if (v[(i + 1) % n] - v[i]).length() < tol { return false }
        for j in 0..n {
            if j == i || (j + 1) % n == i { continue }
            if seg_dist(v[i], v[j], v[(j + 1) % n]) < tol { return false }
            if j > i + 1 && !(i == 0 && j == n - 1) && segs_cross(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]) { return false }
        }
    }
    true
}
fn objective(v: &[DVec2], lam: f64, per: usize, tol: f64) -> Option<f64> {
    let diam = fp::diameter(v);
    if !admissible(v, tol * diam) { return None }
    let rho = inradius(v);
    if rho <= 0.0 || diam < lam * rho { return None }
    let s = fp::squares(v).iter().map(|q| q.side).fold(0.0, f64::max);
    if s <= 0.0 { return None }
    let (g, _, _) = fp::neck_width_r(v, lam * rho, per);
    Some(s / g)
}
struct Rng(u64);
impl Rng {
    fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn n(&mut self) -> f64 { (-2.0 * self.u().max(1e-300).ln()).sqrt() * (std::f64::consts::TAU * self.u()).cos() }
}
fn anneal(a: &[String]) {
    let mut v = parse(&a[2]);
    let lam: f64 = a[3].parse().unwrap();
    let secs: f64 = a[4].parse().unwrap();
    let mut r = Rng(a[5].parse::<u64>().unwrap().wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let nmax: usize = a.get(6).map_or(48, |t| t.parse().unwrap());
    let per = 16;
    let tol: f64 = a.get(7).map_or(2e-3, |t| t.parse().unwrap());
    let mut f = objective(&v, lam, per, tol).expect("start not admissible");
    let (mut bestf, t0) = (f64::INFINITY, std::time::Instant::now());
    let scale = fp::diameter(&v);
    while t0.elapsed().as_secs_f64() < secs {
        let frac = t0.elapsed().as_secs_f64() / secs;
        let temp = 0.02 * (1.0 - frac) + 1e-4;
        let mut w = v.clone();
        let n = w.len();
        let k = (r.u() * n as f64) as usize % n;
        let u = r.u();
        if u < 0.06 && n < nmax {
            let m = (w[k] + w[(k + 1) % n]) * 0.5 + DVec2::new(r.n(), r.n()) * scale * 0.003;
            w.insert(k + 1, m);
        } else if u < 0.10 && n > 5 {
            w.remove(k);
        } else {
            let amp = scale * 10f64.powf(-1.0 - 3.0 * r.u());
            w[k] += DVec2::new(r.n(), r.n()) * amp;
        }
        let Some(fw) = objective(&w, lam, per, tol) else { continue };
        if fw < f || r.u() < ((f - fw) / temp).exp() {
            v = w; f = fw;
            if f < bestf - 1e-4 {
                // confirm with a finer evaluation before reporting
                if let Some(ff) = objective(&v, lam, 120, tol) {
                    if ff < bestf - 1e-4 {
                        bestf = ff;
                        let enc: Vec<String> = v.iter().map(|p| format!("{:.5},{:.5}", p.x, p.y)).collect();
                        println!("BEST {:.5} n {} t {:.0} | {}", ff, v.len(), t0.elapsed().as_secs_f64(), enc.join(";"));
                    }
                    f = ff;
                }
            }
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "anneal" { return anneal(&a) }
    let v = parse(&a[1]);
    let rho: f64 = if a[2] == "auto" { inradius(&v) } else { a[2].parse().unwrap() };
    let lambdas: Vec<f64> = a[3].split(',').map(|t| t.parse().unwrap()).collect();
    let per: usize = a.get(4).map_or(400, |t| t.parse().unwrap());
    let sq = fp::squares(&v);
    let s = sq.iter().map(|q| q.side).fold(f64::NAN, f64::max);
    let diam = fp::diameter(&v);
    
    // for each square: the largest reach over ordered pairs of neighbouring corners
    let sq_reach: Vec<(f64, f64)> = sq.iter().map(|q| {
        let mut m = 0.0f64;
        for k in 0..4 { for (x, y) in [(q.c[k], q.c[(k + 1) % 4]), (q.c[(k + 1) % 4], q.c[k])] { m = m.max(reach(&v, x, y).0) } }
        (q.side, m)
    }).collect();
    // the reach of the squares: the largest reach of two neighbouring corners of an inscribed square
    let rsq = sq_reach.iter().map(|x| x.1).fold(0.0, f64::max);
    let rsq_big = sq_reach.iter().filter(|x| x.0 >= s * (1.0 - 1e-9)).map(|x| x.1).fold(0.0, f64::max);
    println!("n {}  squares {}  S {:.6}  rho {:.6}  diam {:.6}  S/rho {:.4}  Rsq/rho {:.4}  Rsq(largest)/rho {:.4}", v.len(), sq.len(), s, rho, diam, s / rho, rsq / rho, rsq_big / rho);
    for lam in lambdas {
        let r = lam * rho;
        if diam < r { println!("lambda {lam:.3}  r {r:.5}  no pair (diam < r)"); continue }
        let (g, x, y) = fp::neck_width_r(&v, r, per);
        let (rx, vx) = reach(&v, x, y);
        let (ry, _) = reach(&v, y, x);
        let case = if g >= r * (1.0 - 2e-3) { "I" } else if rx <= r * (1.0 + 2e-3) { "III" } else { "II" };
        let snl = sq_reach.iter().filter(|(_, m)| *m >= r * (1.0 - 1e-9)).map(|(sd, _)| *sd).fold(0.0, f64::max);
        let att = if vx == usize::MAX { "b".to_string() } else { format!("v{vx}=({:.3},{:.3})", v[vx].x, v[vx].y) };
        println!("lambda {lam:.3}  r {r:.5}  g {g:.6}  g/r {:.4}  S/g {:.4}  Snl/g {:.4}  case {case}  reach(a,b)/r {:.4} at {att}  reach(b,a)/r {:.4}  a ({:.4},{:.4}) b ({:.4},{:.4})", g / r, s / g, snl / g, rx / r, ry / r, x.x, x.y, y.x, y.y);
    }
}
