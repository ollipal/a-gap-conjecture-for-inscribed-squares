//! Question Q: does every polygon have an inscribed square two neighbouring corners a, b of
//! which have reach(a, b) >= sqrt2 * rho?   (Floating point search; exact squares for the
//! confirmation of candidates.  Nothing here is a proof.)
//!
//!   reach(a, b) = min over the two boundary arcs from a to b of max_{x in arc} |x - a|,
//!   tau2(P)     = max over inscribed squares Q and ordered neighbouring corners (a, b) of Q
//!                 of reach(a, b) / rho(P).
//!
//! Q holds for P iff tau2(P) >= sqrt2.  The circle has tau2 = sqrt2.
//!
//!   reachq eval "x,y;..."                 float: rho, every square with its largest reach, tau2
//!   reachq confirm "x,y;..."              squares from the exact enumerator (coordinates as
//!                                         written, rational), reach and rho in floating point
//!   reachq anneal "x,y;..." SECS SEED [NMAX=40] [TOL=2e-3] [T0=0.02]
//!   reachq starts COLLECTION HUB16 ROOMS13 [POLYFILE...]   prints "name|polygon" lines
//!   reachq batch STARTSFILE SECS THREADS REPEATS OUTFILE [NMAX=40] [T0=0.02]
//!   (REACHQ_CAP=x in the environment adds the penalty 5 max(0, S/rho - x) to anneal and batch)
//!   reachq roomscan FAMILYFILE BIG[,BIG..] RATIO[,RATIO..]   hub family with one large room
//!   reachq tri PHI_DEG                    isosceles triangle, apex angle PHI: squares and reaches
use doorways::{exact, fp};
use glam::DVec2;
use std::io::Write;
use std::sync::{Arc, Mutex};

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let mut c = p.split(',');
        let f = |t: &str| -> f64 { if let Some((a, b)) = t.split_once('/') { a.trim().parse::<f64>().unwrap() / b.trim().parse::<f64>().unwrap() } else { t.trim().parse().unwrap() } };
        DVec2::new(f(c.next().unwrap()), f(c.next().unwrap()))
    }).collect()
}
fn enc(v: &[DVec2]) -> String {
    v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";")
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
/// max of |x - .| over the forward arc from x to y and over the backward arc
fn arc_maxima(v: &[DVec2], x: DVec2, y: DVec2) -> (f64, f64) {
    let n = v.len();
    let (i, tx) = locate(v, x);
    let (j, ty) = locate(v, y);
    let steps_f = if i == j && ty >= tx { 0 } else { (j + n - i) % n + if i == j { n } else { 0 } };
    let mut f = (y - x).length();
    for k in 1..=steps_f { f = f.max((v[(i + k) % n] - x).length()) }
    let steps_b = if i == j && ty <= tx { 0 } else { (i + n - j) % n + if i == j { n } else { 0 } };
    let mut b = (y - x).length();
    for k in 0..steps_b { b = b.max((v[(i + n - k) % n] - x).length()) }
    (f, b)
}
fn reach(v: &[DVec2], x: DVec2, y: DVec2) -> f64 {
    let (f, b) = arc_maxima(v, x, y);
    f.min(b)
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
/// float inradius (a lower estimate: the distance of an explicit inside point to the boundary):
/// grid of inside points, then pattern search from the best few
fn inradius(v: &[DVec2], g: usize) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p) }
    let mut c: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { c.push((bdist(v, p), p)) }
    } }
    c.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in c.iter().take(8) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-10 * (hi - lo).max_element() {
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
/// the largest reach of an ordered pair of neighbouring corners of the square with corners c
fn sq_reach(v: &[DVec2], c: &[DVec2; 4]) -> f64 {
    let mut m = 0.0f64;
    for k in 0..4 {
        m = m.max(reach(v, c[k], c[(k + 1) % 4]));
        m = m.max(reach(v, c[(k + 1) % 4], c[k]));
    }
    m
}
/// (tau2, rho, S, number of squares)
fn tau2(v: &[DVec2], grid: usize) -> Option<(f64, f64, f64, usize)> {
    let rho = inradius(v, grid);
    if rho <= 0.0 { return None }
    let sq = fp::squares(v);
    if sq.is_empty() { return None }
    let r = sq.iter().map(|q| sq_reach(v, &q.c)).fold(0.0, f64::max);
    let s = sq.iter().map(|q| q.side).fold(0.0, f64::max);
    Some((r / rho, rho, s, sq.len()))
}
/// REACHQ_CAP=<x>: add the penalty 5 * max(0, S/rho - x), which keeps the search among polygons
/// all of whose squares are small (without it the chains drift to round shapes, tau2 -> sqrt2+).
fn cap() -> Option<f64> {
    static C: std::sync::OnceLock<Option<f64>> = std::sync::OnceLock::new();
    *C.get_or_init(|| std::env::var("REACHQ_CAP").ok().and_then(|t| t.parse().ok()))
}
fn objective(v: &[DVec2], tol: f64) -> Option<f64> {
    let diam = fp::diameter(v);
    if !admissible(v, tol * diam) { return None }
    let (t, rho, s, _) = tau2(v, 40)?;
    Some(match cap() { Some(c) => t + 5.0 * (s / rho - c).max(0.0), None => t })
}

struct Rng(u64);
impl Rng {
    fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn n(&mut self) -> f64 { (-2.0 * self.u().max(1e-300).ln()).sqrt() * (std::f64::consts::TAU * self.u()).cos() }
}

/// simulated annealing on the vertices, minimising tau2; returns (best value, best polygon)
fn anneal(start: &[DVec2], secs: f64, seed: u64, nmax: usize, tol: f64, t0: f64, verbose: bool) -> Option<(f64, Vec<DVec2>)> {
    let mut v = start.to_vec();
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut f = objective(&v, tol)?;
    let (mut bestf, mut bestv) = (f, v.clone());
    let clock = std::time::Instant::now();
    let scale = fp::diameter(&v);
    while clock.elapsed().as_secs_f64() < secs {
        let frac = clock.elapsed().as_secs_f64() / secs;
        let temp = t0 * (1.0 - frac) + 1e-5;
        let mut w = v.clone();
        let n = w.len();
        let k = (r.u() * n as f64) as usize % n;
        let u = r.u();
        if u < 0.05 && n < nmax {
            let m = (w[k] + w[(k + 1) % n]) * 0.5 + DVec2::new(r.n(), r.n()) * scale * 0.003;
            w.insert(k + 1, m);
        } else if u < 0.09 && n > 4 {
            w.remove(k);
        } else if u < 0.14 {
            // move two neighbouring vertices together
            let amp = scale * 10f64.powf(-1.0 - 3.0 * r.u());
            let d = DVec2::new(r.n(), r.n()) * amp;
            w[k] += d;
            w[(k + 1) % n] += d;
        } else {
            let amp = scale * 10f64.powf(-1.0 - 3.5 * r.u());
            w[k] += DVec2::new(r.n(), r.n()) * amp;
        }
        let Some(fw) = objective(&w, tol) else { continue };
        if fw < f || r.u() < ((f - fw) / temp).exp() {
            v = w;
            f = fw;
            if f < bestf - 1e-6 {
                // re-evaluate with a finer inradius grid before accepting as best
                if let Some(t) = tau2(&v, 96) {
                    let pen = cap().map_or(0.0, |c| 5.0 * (t.2 / t.1 - c).max(0.0));
                    let t = (t.0 + pen, t.1, t.2, t.3);
                    f = t.0;
                    if t.0 < bestf - 1e-6 {
                        bestf = t.0;
                        bestv = v.clone();
                        if verbose { println!("BEST {:.6} n {} t {:.0} | {}", bestf, v.len(), clock.elapsed().as_secs_f64(), enc(&v)) }
                    }
                }
            }
        }
    }
    Some((bestf, bestv))
}

/// squares from the exact enumerator (polygon = the coordinates as printed with 6 decimals),
/// reach and inradius in floating point.  Returns (tau2, rho, squares, families).
fn confirm(v: &[DVec2]) -> Option<(f64, f64, usize, usize, f64)> {
    let text = enc(v);
    let p = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&p) { return None }
    let w: Vec<DVec2> = p.iter().map(|q| DVec2::new(exact::f(&q.0), exact::f(&q.1))).collect();
    let sq = exact::inscribed_squares(&p);
    let rho = inradius(&w, 160);
    let mut r = 0.0f64;
    let mut s = 0.0f64;
    for q in &sq.squares {
        let c: [DVec2; 4] = std::array::from_fn(|k| DVec2::new(exact::f(&q.corners[k].0), exact::f(&q.corners[k].1)));
        r = r.max(sq_reach(&w, &c));
        s = s.max((c[1] - c[0]).length());
    }
    Some((r / rho, rho, sq.squares.len(), sq.families.len(), s))
}

fn regular(n: usize, rad: f64, phase: f64) -> Vec<DVec2> {
    (0..n).map(|k| { let a = phase + std::f64::consts::TAU * k as f64 / n as f64; DVec2::new(rad * a.cos(), rad * a.sin()) }).collect()
}
fn family(path: &str, m: f64) -> Vec<DVec2> {
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| {
        let t: Vec<f64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        DVec2::new(m * t[0] + t[2], m * t[1] + t[3])
    }).collect()
}
fn starts(a: &[String]) {
    let mut out: Vec<(String, Vec<DVec2>)> = Vec::new();
    // the collection, at most 45 vertices
    for l in std::fs::read_to_string(&a[2]).unwrap().lines() {
        if l.starts_with('#') || !l.contains('|') { continue }
        let (name, poly) = l.split_once('|').unwrap();
        let v = parse(poly);
        if v.len() >= 4 && v.len() <= 45 { out.push((name.trim().replace(' ', "_"), v)) }
    }
    for m in [20.0, 135.0] { out.push((format!("H({m})"), family(&a[3], m))) }
    for m in [10.0, 40.0] { out.push((format!("P({m})"), family(&a[4], m))) }
    for f in &a[5..] {
        let name = std::path::Path::new(f).file_stem().unwrap().to_string_lossy().to_string();
        out.push((name, parse(std::fs::read_to_string(f).unwrap().trim())));
    }
    // thin triangles with a bump on one long side, plain, and with the apex cut
    for phi in [10.0f64, 20.0, 30.0, 45.0, 60.0] {
        let h = 1.0 / (phi.to_radians() / 2.0).tan();
        out.push((format!("triangle_{phi}"), vec![DVec2::new(-1.0, 0.0), DVec2::new(1.0, 0.0), DVec2::new(0.013, h)]));
        let (p, q) = (DVec2::new(1.0, 0.0), DVec2::new(0.013, h));
        let (m1, m2) = (p + (q - p) * 0.40, p + (q - p) * 0.55);
        let nrm = DVec2::new((q - p).y, -(q - p).x).normalize();
        out.push((format!("triangle_{phi}_bump"), vec![DVec2::new(-1.0, 0.0), p, m1, (m1 + m2) * 0.5 + nrm * 0.35, m2, q]));
        out.push((format!("triangle_{phi}_dent"), vec![DVec2::new(-1.0, 0.0), p, m1, (m1 + m2) * 0.5 - nrm * 0.25, m2, q]));
        let cut = 0.85;
        out.push((format!("triangle_{phi}_cut"), vec![DVec2::new(-1.0, 0.0), DVec2::new(1.0, 0.0), DVec2::new(1.0 - cut * (1.0 - 0.013), cut * h), DVec2::new(-1.0 + cut * 1.013 - 0.02, cut * h + 0.01)]));
    }
    // kites
    for (wd, up, dn) in [(1.0, 3.0, 1.0), (1.0, 6.0, 0.5), (1.0, 2.0, 2.3), (1.0, 4.0, -1.0), (1.0, 8.0, -2.0)] {
        out.push((format!("kite_{wd}_{up}_{dn}"), vec![DVec2::new(0.0, -dn), DVec2::new(wd, 0.03), DVec2::new(0.011, up), DVec2::new(-wd, 0.0)]));
    }
    // random polygons: star-shaped with random radii, and the same with a sharp spike
    let mut r = Rng(0x1234_5678_9ABC_DEF1);
    for n in [5usize, 6, 7, 8, 10, 12, 16, 20, 30] {
        for s in 0..3 {
            let mut v = regular(n, 1.0, 0.1 * s as f64);
            let rough = [0.15, 0.4, 0.7][s];
            for p in v.iter_mut() { *p *= 1.0 + rough * (r.u() - 0.5) * 2.0 }
            out.push((format!("random_{n}_{s}"), v.clone()));
            if s == 1 { v[0] *= 3.5; out.push((format!("random_{n}_spike"), v)) }
        }
    }
    // round room with small rooms at a hub: a big disc, a doorway, two small discs behind it
    for small in [0.35f64, 0.55] {
        let mut v: Vec<DVec2> = Vec::new();
        let big = 14usize;
        for k in 1..big { let ang = std::f64::consts::TAU * (k as f64 + 0.07) / big as f64; v.push(DVec2::new(-1.0 - ang.cos() * 1.0 + 0.0, ang.sin()) + DVec2::new(-0.05, 0.0)) }
        // v runs clockwise round the big room from the lower door jamb to the upper; reverse to ccw later
        v.reverse();
        let mut w: Vec<DVec2> = Vec::new();
        // lower small room
        for k in 1..8 { let ang = std::f64::consts::TAU * (k as f64) / 8.0 + 2.2; w.push(DVec2::new(0.45, -0.62) * (1.0 + small) + DVec2::new(ang.cos(), ang.sin()) * small) }
        let mut u: Vec<DVec2> = Vec::new();
        for k in 1..8 { let ang = std::f64::consts::TAU * (k as f64) / 8.0 - 1.4; u.push(DVec2::new(0.47, 0.6) * (1.0 + small) + DVec2::new(ang.cos(), ang.sin()) * small) }
        let mut poly = v;
        poly.extend(w);
        poly.extend(u);
        out.push((format!("bigroom_two_small_{small}"), poly));
    }
    for (name, v) in out {
        let ok = admissible(&v, 1e-6 * fp::diameter(&v));
        if ok && tau2(&v, 40).is_some() { println!("{name}|{}", enc(&v)) } else { eprintln!("skipped {name} (not simple or no square)") }
    }
}

fn batch(a: &[String]) {
    let text = std::fs::read_to_string(&a[2]).unwrap();
    let secs: f64 = a[3].parse().unwrap();
    let threads: usize = a[4].parse().unwrap();
    let repeats: u64 = a[5].parse().unwrap();
    let outfile = a[6].clone();
    let nmax: usize = a.get(7).map_or(40, |t| t.parse().unwrap());
    let t0: f64 = a.get(8).map_or(0.02, |t| t.parse().unwrap());
    let mut jobs: Vec<(String, Vec<DVec2>, u64)> = Vec::new();
    for rep in 0..repeats {
        for l in text.lines() {
            if let Some((name, poly)) = l.split_once('|') { jobs.push((name.to_string(), parse(poly), rep + 1)) }
        }
    }
    let total = jobs.len();
    let jobs = Arc::new(Mutex::new(jobs));
    let out = Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&outfile).unwrap()));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (jobs, out) = (jobs.clone(), out.clone());
        hs.push(std::thread::spawn(move || loop {
            let job = jobs.lock().unwrap().pop();
            let Some((name, v, seed)) = job else { break };
            let start = objective(&v, 2e-3).or_else(|| objective(&v, 1e-5));
            let tol = if objective(&v, 2e-3).is_some() { 2e-3 } else { 1e-5 };
            let Some(f0) = start else { continue };
            let h = name.bytes().fold(seed, |s, b| s.wrapping_mul(131).wrapping_add(b as u64));
            let Some((bf, bv)) = anneal(&v, secs, h, nmax, tol, t0, false) else { continue };
            // confirmation with exact squares when the float value is close to or below sqrt2
            let conf = if bf < 1.4165 || (cap().is_some() && bf < 1.6) { confirm(&bv) } else { None };
            let c = match conf { Some((t, rho, k, fam, s)) => format!("EXACT tau2 {t:.6} rho {rho:.6} squares {k} families {fam} S {s:.6}"), None => "EXACT -".to_string() };
            let mut o = out.lock().unwrap();
            writeln!(o, "RUN {name} seed {seed} start {f0:.5} best {bf:.6} n {} {c} | {}", bv.len(), enc(&bv)).unwrap();
        }));
    }
    for h in hs { h.join().unwrap() }
    println!("done: {total} runs of {secs} s, results in {outfile}");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "eval" => {
            let v = parse(&a[2]);
            let rho = inradius(&v, 160);
            let sq = fp::squares(&v);
            let mut t = 0.0f64;
            for q in &sq {
                let m = sq_reach(&v, &q.c);
                t = t.max(m);
                let pr: Vec<String> = (0..4).map(|k| format!("{:.4}/{:.4}", reach(&v, q.c[k], q.c[(k + 1) % 4]) / rho, reach(&v, q.c[(k + 1) % 4], q.c[k]) / rho)).collect();
                println!("square side {:.6} side/rho {:.4} reach/rho {:.4}  pairs {}", q.side, q.side / rho, m / rho, pr.join(" "));
            }
            println!("n {} rho {:.6} diam {:.6} squares {} S/rho {:.5} tau2 {:.6} (sqrt2 = 1.414214)", v.len(), rho, fp::diameter(&v), sq.len(), sq.iter().map(|q| q.side).fold(0.0, f64::max) / rho, t / rho);
        }
        "confirm" => {
            let v = parse(&a[2]);
            match confirm(&v) {
                Some((t, rho, k, fam, s)) => println!("EXACT squares {k} families {fam} S {s:.6} rho(float) {rho:.6} tau2 {t:.6}"),
                None => println!("not simple or not parsable"),
            }
        }
        "anneal" => {
            let v = parse(&a[2]);
            let r = anneal(&v, a[3].parse().unwrap(), a[4].parse().unwrap(), a.get(5).map_or(40, |t| t.parse().unwrap()), a.get(6).map_or(2e-3, |t| t.parse().unwrap()), a.get(7).map_or(0.02, |t| t.parse().unwrap()), true);
            if let Some((f, v)) = r { println!("FINAL {:.6} | {}", f, enc(&v)) } else { println!("start not admissible") }
        }
        "starts" => starts(&a),
        "batch" => batch(&a),
        "tri" => {
            let phi: f64 = a[2].parse::<f64>().unwrap().to_radians();
            let h = 1.0 / (phi / 2.0).tan();
            let v = vec![DVec2::new(-1.0, 0.0), DVec2::new(1.0, 0.0), DVec2::new(0.0, h)];
            let l = (1.0 + h * h).sqrt();
            let rho = h / (1.0 + l);
            for q in fp::squares(&v) { println!("side/rho {:.5} reach/rho {:.5}", q.side / rho, sq_reach(&v, &q.c) / rho) }
        }
        "roomscan" => {
            // family file with rows "x y dx dy"; rows with x = y = 0 are the hub; each maximal
            // cyclic run of other rows is a room with its own scale m_i
            let rows: Vec<[f64; 4]> = std::fs::read_to_string(&a[2]).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| { let t: Vec<f64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); [t[0], t[1], t[2], t[3]] }).collect();
            let n = rows.len();
            let hub = |i: usize| rows[i][0] == 0.0 && rows[i][1] == 0.0;
            let first = (0..n).find(|&i| hub(i) && !hub((i + 1) % n)).unwrap();
            let mut room = vec![usize::MAX; n];
            let mut k = 0usize;
            for j in 1..=n { let i = (first + j) % n; if hub(i) { if !hub((i + n - 1) % n) { k += 1 } } else { room[i] = k } }
            let rooms = k;
            let bigs: Vec<f64> = a[3].split(',').map(|t| t.parse().unwrap()).collect();
            let ratios: Vec<f64> = a[4].split(',').map(|t| t.parse().unwrap()).collect();
            for &big in &bigs { for which in 0..rooms { for &r1 in &ratios { for &r2 in &ratios {
                if rooms == 3 || r1 == r2 || true {
                    let mut ms = vec![big; rooms];
                    let others: Vec<usize> = (0..rooms).filter(|&x| x != which).collect();
                    ms[others[0]] = big * r1;
                    for &o in &others[1..] { ms[o] = big * r2 }
                    let v: Vec<DVec2> = (0..n).map(|i| { let m = if hub(i) { 0.0 } else { ms[room[i]] }; DVec2::new(m * rows[i][0] + rows[i][2], m * rows[i][1] + rows[i][3]) }).collect();
                    if !admissible(&v, 1e-9 * fp::diameter(&v)) { continue }
                    if let Some((t, rho, s, k)) = tau2(&v, 96) { println!("big {big} room {which} ratios {r1} {r2} tau2 {t:.5} S/rho {:.5} squares {k} | {}", s / rho, enc(&v)) }
                }
            } } } }
        }
        _ => eprintln!("see the header of reachq.rs"),
    }
}
