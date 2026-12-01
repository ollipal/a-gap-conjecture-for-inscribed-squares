//! Designed attacks on statement (R) of the gap draft ("every simple polygon has a rho-large
//! cyclic inscribed square"): polygons built so that their inscribed squares sit in pockets.
//!
//! All evaluation here uses EXACT squares (doorways::exact::inscribed_squares on the polygon as
//! printed, 7 significant decimals) and floating-point thresholds and inradius, as in
//! `rlarge eval`; any polygon reported with a small margin must be confirmed with
//! `rlarge check` (exact thresholds, proved inradius).  Definitions as in rlarge.rs:
//!   theta_f(Q) = min_i max_{x in T_i} |x - y_i|,  theta_b likewise about the last corner,
//!   Lf = max over cyclic squares of theta_f/rho - 1,  L = min(Lf, Lb);  (R) fails iff L < 0.
//!
//! Modes
//!   pockets gen FAMILY            name|poly lines (unbal, gear, core, comb, snail)
//!   pockets screen FILE [threads] one row per polygon, sorted by L, with the surviving square
//!   pockets desc "<poly>"         every cyclic square: side, thresholds, sides, round incentre?
//!   pockets notch "<poly>" NAME [rounds] [depth]   iterated notching of large squares
//!   pockets deepscan "<poly>" NAME [K]   deep pockets (depth of order rho, narrow mouth) under each
//!                                 corner of each large square: all candidates in floating point
//!                                 (fp::squares), the K best and the best per corner and kind EXACTLY
//!   pockets deep "<poly>" NAME [rounds] [K]   the same, iterated greedily on the exact best
use doorways::exact;
use doorways::fp;
use glam::DVec2;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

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
/// Inradius (lower estimate) and a deepest point: grid, then pattern search.
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (lo, hi) = bbox(v);
    let g = 60;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let (mut best, mut bp) = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(8) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best { best = d; bp = p }
    }
    (best, bp)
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
fn area(v: &[DVec2]) -> f64 { let n = v.len(); (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum::<f64>() / 2.0 }
fn parse(s: &str) -> Vec<DVec2> {
    let s = s.trim();
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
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

#[derive(Clone)]
struct Sq { c: [DVec2; 4], e: [usize; 4], side: f64 }
#[derive(Clone)]
struct Row { side: f64, tf: f64, tb: f64, e: [usize; 4], round: bool, c: [DVec2; 4], y: [usize; 4] }
#[derive(Clone)]
struct Ev { nsq: usize, rho: f64, c0: DVec2, lf: f64, lb: f64, nf: usize, nb: usize, rows: Vec<Row>, text: String }
impl Ev {
    fn l(&self) -> f64 { self.lf.min(self.lb) }
    /// the direction in which the polygon is closer to having no large square, and the square
    /// with the largest threshold in that direction
    fn worst(&self) -> Option<(bool, &Row)> {
        let fwd = self.lf <= self.lb;
        self.rows.iter().max_by(|a, b| (if fwd { a.tf } else { a.tb }).partial_cmp(&(if fwd { b.tf } else { b.tb })).unwrap()).map(|r| (fwd, r))
    }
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
fn winds(c: &[DVec2; 4], p: DVec2) -> bool {
    let s: Vec<f64> = (0..4).map(|i| cross(c[(i + 1) % 4] - c[i], p - c[i])).collect();
    s.iter().all(|x| *x > 0.0) || s.iter().all(|x| *x < 0.0)
}
fn eval_with(w: &[DVec2], sq: &[Sq], nsq: usize, text: String) -> Ev {
    let n = w.len();
    let (rho, c0) = inradius(w);
    let mut e = Ev { nsq, rho, c0, lf: -1.0, lb: -1.0, nf: 0, nb: 0, rows: vec![], text };
    for s in sq {
        let p: Vec<f64> = (0..4).map(|j| bpos(w, s.c[j], s.e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            tf = tf.min(arc_vmax(w, p[a], p[b], s.c[a]).max(s.side));
            tb = tb.min(arc_vmax(w, p[a], p[b], s.c[b]).max(s.side));
        }
        e.lf = e.lf.max(tf / rho - 1.0);
        e.lb = e.lb.max(tb / rho - 1.0);
        if tf >= rho { e.nf += 1 }
        if tb >= rho { e.nb += 1 }
        e.rows.push(Row { side: s.side, tf, tb, e: s.e, round: winds(&s.c, c0), c: s.c, y });
    }
    e
}
/// Exact squares of the polygon as printed; None if not simple or with sliding families.
fn eval(v: &[DVec2]) -> Option<Ev> {
    if !well_simple(v, 1e-7) { return None }
    let text = enc(v);
    let q = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&q) { return None }
    let res = exact::inscribed_squares(&q);
    if !res.families.is_empty() { return None }
    let w = parse(&text);
    let sq: Vec<Sq> = res.squares.iter().map(|s| Sq { c: [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1))), e: s.edges, side: exact::f(&s.side2).sqrt() }).collect();
    Some(eval_with(&w, &sq, sq.len(), text))
}
/// FLOATING POINT squares (fp::squares): for ranking candidates only, never for a claim.
fn eval_fp(v: &[DVec2]) -> Option<Ev> {
    if !well_simple(v, 1e-7) { return None }
    let text = enc(v);
    let w = parse(&text);
    let sq: Vec<Sq> = fp::squares(&w).into_iter().map(|s| Sq { c: s.c, e: s.e, side: s.side }).collect();
    Some(eval_with(&w, &sq, sq.len(), text))
}
/// distance from the incentre to the boundary of the square (0 if on a side)
fn c0_side_dist(r: &Row, c0: DVec2) -> f64 { (0..4).map(|i| seg_dist(c0, r.c[i], r.c[(i + 1) % 4])).fold(f64::INFINITY, f64::min) }
fn rowtxt(r: &Row, rho: f64) -> String {
    format!("side {:.4} thf {:.4} thb {:.4} sides {:?} {}", r.side / rho, r.tf / rho, r.tb / rho, r.e, if r.round { "ROUND-INCENTRE" } else { "not-round" })
}
/// every cyclic square that is not rho-small in some direction
fn nonsmall(e: &Ev) -> String {
    let mut v: Vec<&Row> = e.rows.iter().filter(|r| r.tf >= e.rho || r.tb >= e.rho).collect();
    v.sort_by(|a, b| b.side.partial_cmp(&a.side).unwrap());
    v.iter().map(|r| format!("{{side {:.3} thf {:.3} thb {:.3} {} c0-to-sides {:.3} sides {:?}}}", r.side / e.rho, r.tf / e.rho, r.tb / e.rho, if r.round { "contains-c0" } else { "c0-outside" }, c0_side_dist(r, e.c0) / e.rho, r.e)).collect::<Vec<_>>().join(" ")
}
fn line(e: &Ev) -> String {
    let w = e.worst().map(|(f, r)| format!("{} worst: {}", if f { "fwd" } else { "bwd" }, rowtxt(r, e.rho))).unwrap_or_default();
    format!("L {:+.5} (Lf {:+.5} Lb {:+.5}) squares {} cyclic {} round {} large f/b {}/{} rho {:.6} | {}", e.l(), e.lf, e.lb, e.nsq, e.rows.len(), e.rows.iter().filter(|r| r.round).count(), e.nf, e.nb, e.rho, w)
}

// ---------------------------------------------------------------- generators

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn s(&mut self) -> f64 { 2.0 * self.f() - 1.0 }
}
fn pol(r: f64, t: f64) -> DVec2 { DVec2::new(r * t.cos(), r * t.sin()) }

/// P(m) of the counterexample paper with a scale per room (rooms: corners 2-4, 6-8, 11-12-0).
fn unbal(m: [f64; 3]) -> Vec<DVec2> {
    let d: [[f64; 4]; 13] = [[-8., 0., 0., 3.], [0., 0., -3., -3.], [-6., 0., 3., -1.], [-6., -6., -2., 1.], [0., -6., 4., -2.], [0., 0., 3., -16.],
        [0., -7., 7., -1.], [6., -8., 8., 2.], [6., 0., 5., 1.], [0., 0., 9., 0.], [0., 0., 0., 9.], [0., 6., 4., 1.], [-7., 6., -8., 1.]];
    let room = [2usize, 9, 0, 0, 0, 9, 1, 1, 1, 9, 9, 2, 2];
    (0..13).map(|i| { let s = if room[i] == 9 { 0.0 } else { m[room[i]] }; DVec2::new(s * d[i][0] + d[i][2], s * d[i][1] + d[i][3]) }).collect()
}
/// A disc with irregular teeth (pockets all round the inscribed disc).
fn gear(nt: usize, depth: f64, width: f64, seed: u64) -> Vec<DVec2> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut v = Vec::new();
    for k in 0..nt {
        let t0 = std::f64::consts::TAU * (k as f64 + 0.15 * r.s()) / nt as f64;
        let w = std::f64::consts::TAU / nt as f64 * width * (1.0 + 0.2 * r.s());
        v.push(pol(1.0 + 0.03 * r.s(), t0));
        v.push(pol(1.0 + depth * (1.0 + 0.3 * r.s()), t0 + 0.5 * w * (1.0 + 0.5 * r.s())));
        v.push(pol(1.0 + 0.03 * r.s(), t0 + w));
    }
    v
}
/// The channel model of two-sweeps.md (a trapezoid with an incentre on its base), perturbed.
fn core(eps: f64, seed: u64) -> Vec<DVec2> {
    let base = [(-5.5, -36.), (5.5, -36.), (5.53, 0.), (5.5, 32.), (12.3, 32.), (12.3, -8.), (12.5, -8.), (12.5, 34.), (-12.5, 34.), (-12.5, -8.), (-12.3, -8.), (-12.3, 32.), (-5.5, 32.), (-5.53, 0.)];
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    base.iter().map(|&(x, y)| DVec2::new(x + eps * r.s(), y + eps * r.s())).collect()
}
/// A round body (irregular k-gon) with one comb of thin teeth: squares at the comb are in a pocket.
fn comb(k: usize, teeth: usize, tw: f64, tl: f64, seed: u64) -> Vec<DVec2> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut v = Vec::new();
    for i in 0..k {
        let t = std::f64::consts::TAU * (i as f64 + 0.2 * r.s()) / k as f64;
        v.push(pol(1.0 + 0.05 * r.s(), t));
    }
    // teeth cut outwards between the last and the first body corner
    let (a, b) = (v[k - 1], v[0]);
    let d = (b - a).normalize();
    let nrm = DVec2::new(d.y, -d.x);
    let len = (b - a).length();
    let mut x = 0.25 * len;
    for _ in 0..teeth {
        v.push(a + d * x);
        v.push(a + d * (x + 0.5 * tw * (1.0 + 0.3 * r.s())) + nrm * tl * (1.0 + 0.3 * r.s()));
        v.push(a + d * (x + tw));
        x += tw * (1.5 + 0.3 * r.f());
    }
    v
}
/// A round chamber with a spiral corridor (snail) attached: the corridor is one long pocket.
fn snail(turns: f64, w: f64, seed: u64) -> Vec<DVec2> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let steps = (turns * 7.0) as usize;
    let rad = |t: f64| 0.08 + 0.9 * w * t / std::f64::consts::TAU;
    let c = DVec2::new(1.0 + rad(turns * std::f64::consts::TAU) + 0.3, 0.0);
    let (mut outer, mut inner) = (Vec::new(), Vec::new());
    for i in 0..=steps {
        let t = turns * std::f64::consts::TAU * i as f64 / steps as f64;
        let j = 1.0 + 0.04 * r.s();
        outer.push(c + pol(rad(t) * j + 0.55 * w * (0.7 + 0.3 * i as f64 / steps as f64), std::f64::consts::PI + t));
        inner.push(c + pol(rad(t) * j, std::f64::consts::PI + t));
    }
    // chamber: irregular 9-gon of radius about 1 round the origin, opened towards the snail
    let mut v = Vec::new();
    for i in 1..9 {
        let t = std::f64::consts::TAU * (i as f64 + 0.15 * r.s()) / 9.0;
        v.push(pol(1.0 + 0.05 * r.s(), t));
    }
    // the corridor ends (largest t) are at angle pi + turns*tau from c; rotate so that they face the chamber
    let rot = -(turns * std::f64::consts::TAU);
    let rotp = |p: DVec2| { let q = p - c; c + DVec2::new(q.x * rot.cos() - q.y * rot.sin(), q.x * rot.sin() + q.y * rot.cos()) };
    let outer: Vec<DVec2> = outer.into_iter().map(rotp).collect();
    let inner: Vec<DVec2> = inner.into_iter().map(rotp).collect();
    // chamber corners run counterclockwise from angle 40deg to 320deg; then into the corridor
    let (lo, up) = (outer[steps], inner[steps]);
    let (first, second) = if lo.y < up.y { (lo, up) } else { (up, lo) };
    let (fa, fb): (Vec<DVec2>, Vec<DVec2>) = if lo.y < up.y { (outer.clone(), inner.clone()) } else { (inner.clone(), outer.clone()) };
    let _ = (first, second);
    for p in fa.iter().rev() { v.push(*p) }
    for p in fb.iter() { v.push(*p) }
    if area(&v) < 0.0 { v.reverse() }
    v
}
fn generate(fam: &str) {
    match fam {
        "unbal" => for big in 0..3 { for &mb in &[400.0, 1000.0, 3000.0, 10000.0, 40000.0] { for &ms in &[40.0, 100.0, 171.0, 300.0] {
            let mut m = [ms; 3]; m[big] = mb;
            println!("unbal_big{big}_mb{mb}_ms{ms}|{}", enc(&unbal(m)));
        } } },
        "gear" => for &nt in &[5usize, 7, 9, 11, 13, 17] { for &dp in &[0.15, 0.4, 1.0, 2.5] { for &w in &[0.35, 0.7] { for seed in 1..4u64 {
            println!("gear_n{nt}_d{dp}_w{w}_s{seed}|{}", enc(&gear(nt, dp, w, seed)));
        } } } },
        "core" => for &eps in &[0.01, 0.03, 0.1, 0.3] { for seed in 1..13u64 { println!("core_e{eps}_s{seed}|{}", enc(&core(eps, seed))); } },
        "comb" => for &k in &[7usize, 9, 12] { for &t in &[1usize, 2, 4] { for &tw in &[0.04, 0.1] { for &tl in &[0.1, 0.3] { for seed in 1..3u64 {
            println!("comb_k{k}_t{t}_w{tw}_l{tl}_s{seed}|{}", enc(&comb(k, t, tw, tl, seed)));
        } } } } },
        "ratio" => for big in 0..3 { for &ms in &[200.0, 400.0] { for k in 0..41 {
            let r = 1.0 + 0.2 * k as f64;
            let mut m = [ms; 3]; m[big] = ms * r;
            println!("ratio_big{big}_ms{ms}_r{r:.1}|{}", enc(&unbal(m)));
        } } },
        "fine" => for big in 0..3 { for k in 0..21 {
            let r = 1.0 + 0.01 * k as f64;
            let mut m = [200.0; 3]; m[big] = 200.0 * r;
            println!("fine_big{big}_r{r:.2}|{}", enc(&unbal(m)));
        } },
        "snail" => for &turns in &[0.75, 1.25, 1.75, 2.25] { for &w in &[0.1, 0.18, 0.3] { for seed in 1..4u64 {
            println!("snail_t{turns}_w{w}_s{seed}|{}", enc(&snail(turns, w, seed)));
        } } },
        _ => eprintln!("families: unbal gear core comb snail"),
    }
}
fn read(file: &str) -> Vec<(String, Vec<DVec2>)> {
    std::fs::read_to_string(file).expect("file").lines().filter(|l| l.contains('|')).map(|l| { let (a, b) = l.split_once('|').unwrap(); (a.to_string(), parse(b)) }).collect()
}
fn screen(file: &str, threads: usize) {
    let starts = read(file);
    let next = AtomicUsize::new(0);
    let rows = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= starts.len() { break }
                let (name, v) = &starts[i];
                let row = match eval(v) { Some(e) => (e.l(), format!("{:+.5}\t{}\t{}\t{}\t{}", e.l(), name, v.len(), line(&e), e.text)), None => (f64::INFINITY, format!("nan\t{}\t{}\tnot simple, degenerate or sliding families", name, v.len())) };
                rows.lock().unwrap().push(row);
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for r in rows { println!("{}", r.1) }
}
fn desc(text: &str) {
    let v = parse(text);
    match eval(&v) {
        None => println!("not simple, degenerate or sliding families"),
        Some(e) => {
            println!("{}", line(&e));
            println!("incentre ({:.6}, {:.6})", e.c0.x, e.c0.y);
            let mut rows = e.rows.clone();
            rows.sort_by(|a, b| b.side.partial_cmp(&a.side).unwrap());
            for r in &rows { println!("  {}", rowtxt(r, e.rho)) }
        }
    }
}

// ---------------------------------------------------------------- notching
/// Replace the point c of side e by a small notch (outwards if out, else inwards).
fn notch_at(v: &[DVec2], e: usize, c: DVec2, h: f64, out: bool, sharp: f64) -> Option<Vec<DVec2>> {
    let n = v.len();
    let (a, b) = (v[e], v[(e + 1) % n]);
    let d = (b - a).normalize();
    let len = (b - a).length();
    let t = (c - a).dot(d);
    if t - 0.9 * h < 0.02 * len || t + 1.1 * h > 0.98 * len { return None }
    let ccw = area(v) > 0.0;
    // outward normal of a counterclockwise polygon is (d.y, -d.x)
    let mut nrm = DVec2::new(d.y, -d.x);
    if !ccw { nrm = -nrm }
    if !out { nrm = -nrm }
    let mut w = Vec::with_capacity(n + 3);
    for i in 0..n {
        w.push(v[i]);
        if i == e {
            w.push(a + d * (t - 0.9 * h));
            w.push(a + d * (t + 0.13 * h) + nrm * (sharp * h));
            w.push(a + d * (t + 1.1 * h));
        }
    }
    Some(w)
}
fn notch(text: &str, name: &str, rounds: usize, depth: f64) {
    let mut v = parse(text);
    let Some(mut cur) = eval(&v) else { println!("{name}: start not usable"); return };
    println!("NOTCH {name} round 0 n {} {}", v.len(), line(&cur));
    let mut best = (cur.l(), cur.text.clone());
    for round in 1..=rounds {
        let Some((fwd, _)) = cur.worst() else { break };
        // every cyclic square that is large in the chosen direction is a target
        let targets: Vec<Row> = cur.rows.iter().filter(|r| (if fwd { r.tf } else { r.tb }) >= cur.rho).cloned().collect();
        if targets.is_empty() { println!("NOTCH {name}: no large square left in the {} direction", if fwd { "forward" } else { "backward" }); break }
        let h = depth * cur.rho;
        let mut cands: Vec<(usize, f64, Vec<DVec2>, Ev, String)> = Vec::new();
        for (ti, r) in targets.iter().enumerate() {
            for j in 0..4 { for &out in &[true, false] { for &sharp in &[2.0, 0.8] {
                if let Some(w) = notch_at(&v, r.e[j], r.c[j], h, out, sharp) {
                    if let Some(e) = eval(&w) {
                        let nl = if fwd { e.nf } else { e.nb };
                        let l = if fwd { e.lf } else { e.lb };
                        cands.push((nl, l, w, e, format!("target {ti} (side {:.3} rho) corner {j} {} sharp {sharp}", r.side / cur.rho, if out { "out" } else { "in" })));
                    }
                }
            } } }
        }
        if cands.is_empty() { println!("NOTCH {name}: no admissible notch"); break }
        cands.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.partial_cmp(&b.1).unwrap()));
        let (_, _, w, e, how) = cands.remove(0);
        println!("NOTCH {name} round {round} n {} [{how}] {}", w.len(), line(&e));
        v = w;
        cur = e;
        if cur.l() < best.0 { best = (cur.l(), cur.text.clone()) }
        if cur.l() < 0.0 { println!("NOTCH {name}: L < 0 REACHED (floating thresholds; confirm with rlarge check)"); break }
        if v.len() > 90 { break }
    }
    println!("NOTCHBEST {name} {:+.5} {}", best.0, best.1);
}

// ---------------------------------------------------------------- deep pockets
// Local frame at the corner c of a square on side e: x along the side, y outwards.
// A pocket is a list of points from the left lip (-w/2, 0) to the right lip (w/2, 0); the part
// of the side between the lips (the mouth, centred at the corner) is removed.

#[derive(Clone)]
struct Pk { kind: &'static str, w: f64, d: f64, p1: f64, off: f64 }

/// Points of the pocket in the local frame, in units of rho (w = mouth, d = depth).
fn pocket_pts(k: &Pk, rng: &mut Rng) -> Vec<(f64, f64)> {
    let (w, d) = (k.w, k.d);
    let j = |rng: &mut Rng| 0.013 * w * rng.s();
    let mut pts: Vec<(f64, f64)> = match k.kind {
        // three thin slits at 120 degrees: the stem is the mouth, two tapering arms
        "y" => {
            let l0 = 1.3 * w;
            let jc = (0.0, l0 + 0.25 * w);
            let (a1, a2) = ((150.0f64 + k.p1).to_radians(), (30.0f64 + k.p1).to_radians());
            vec![(-w / 2.0, 0.0), (-w / 2.0, l0), (jc.0 + d * a1.cos(), jc.1 + d * a1.sin()), (0.0, l0 + 0.75 * w),
                (jc.0 + d * a2.cos(), jc.1 + d * a2.sin()), (w / 2.0, l0), (w / 2.0, 0.0)]
        }
        // walls diverging away from the mouth, closed by a far tip (no wall faces the mouth nearer than d)
        "wedge" => vec![(-w / 2.0, 0.0), (-w / 2.0 - k.p1 * d, 0.72 * d), (0.11 * d, d), (w / 2.0 + k.p1 * d, 0.78 * d), (w / 2.0, 0.0)],
        // one thin horn: a wedge with its tip at distance d in direction p1 (degrees)
        "aim" | "horn" => { let a = k.p1.to_radians(); vec![(-w / 2.0, 0.0), (d * a.cos(), d * a.sin()), (w / 2.0, 0.0)] }
        // two diverging horns from the mouth (a V): tips at +-p1 degrees from the normal
        "vee" => { let (a1, a2) = ((90.0 + k.p1).to_radians(), (90.0 - k.p1).to_radians());
            vec![(-w / 2.0, 0.0), (d * a1.cos(), d * a1.sin()), (0.0, 0.9 * w), (d * a2.cos(), d * a2.sin()), (w / 2.0, 0.0)] }
        // the wall rotated locally: a shallow notch whose floor is tilted by p1
        "tilt" => vec![(-w / 2.0, 0.0), (-w / 2.0, d * (1.0 - k.p1)), (w / 2.0, d * (1.0 + k.p1)), (w / 2.0, 0.0)],
        // the rotated wall hidden behind a narrow mouth: chamber three mouths wide
        "hid" => { let (m, hw) = (0.5 * w, 1.5 * w);
            vec![(-w / 2.0, 0.0), (-w / 2.0, m), (-hw, 1.1 * m), (-hw, m + d * (1.0 - k.p1)), (hw, m + d * (1.0 + k.p1)), (hw, 0.9 * m), (w / 2.0, m), (w / 2.0, 0.0)] }
        _ => panic!("kind"),
    };
    let n = pts.len();
    for q in pts.iter_mut().take(n - 1).skip(1) { q.0 += j(rng); q.1 += j(rng); }
    pts
}
/// Insert the pocket at the point c of side e; returns the polygon and the range of pocket sides.
fn pocket_at(v: &[DVec2], e: usize, c: DVec2, rho: f64, k: &Pk, seed: u64) -> Option<(Vec<DVec2>, (usize, usize))> {
    let n = v.len();
    let (a, b) = (v[e], v[(e + 1) % n]);
    let d = (b - a).normalize();
    let len = (b - a).length();
    let tc = (c - a).dot(d);
    let hw = 0.5 * k.w * rho;
    if 2.0 * hw > 0.96 * len { return None }
    // the mouth is shifted along the wall if needed, but must contain the corner
    let t = (tc + k.off * k.w * rho).clamp(0.02 * len + hw, 0.98 * len - hw);
    if (t - tc).abs() > 0.98 * hw { return None }
    let mut nrm = DVec2::new(d.y, -d.x);
    if area(v) < 0.0 { nrm = -nrm }
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let pts = pocket_pts(k, &mut rng);
    let mut w = Vec::with_capacity(n + pts.len());
    for i in 0..n {
        w.push(v[i]);
        if i == e { for q in &pts { w.push(a + d * (t + q.0 * rho) + nrm * (q.1 * rho)); } }
    }
    Some((w, (e + 1, e + pts.len() - 1)))
}
fn candidates(side_len_rho: f64) -> Vec<Pk> {
    let mut out = Vec::new();
    let mut ws = vec![0.03, 0.08, 0.2];
    if side_len_rho < 0.25 { ws = vec![0.3 * side_len_rho, 0.6 * side_len_rho] }
    for &w in &ws {
        for &d in &[0.5, 0.8, 1.2] { for &rot in &[0.0, 25.0] { for &off in &[0.0, 0.35, -0.35] { if rot == 0.0 || off == 0.0 { out.push(Pk { kind: "y", w, d, p1: rot, off }) } } } }
        for &d in &[0.6, 1.0, 1.5, 2.0] { for &sp in &[0.12, 0.3] { out.push(Pk { kind: "wedge", w, d, p1: sp, off: 0.0 }) } }
        for &d in &[0.6, 1.2, 2.0] { for &al in &[35.0, 65.0, 90.0, 115.0, 145.0] { out.push(Pk { kind: "horn", w, d, p1: al, off: 0.0 }) } }
        for &d in &[0.7, 1.3] { for &al in &[30.0, 55.0] { out.push(Pk { kind: "vee", w, d, p1: al, off: 0.0 }) } }
        for &d in &[0.05, 0.15] { for &ti in &[0.6, -0.6, 0.25, -0.25] { out.push(Pk { kind: "tilt", w, d, p1: ti, off: 0.0 }) } }
        for &d in &[0.15, 0.4] { for &ti in &[0.5, -0.5] { out.push(Pk { kind: "hid", w, d, p1: ti, off: 0.0 }) } }
    }
    out
}
/// What became of the square q (corners c) in the evaluation e: the nearest cyclic square.
fn fate(q: &Row, e: &Ev) -> String {
    let mut best: Option<(f64, &Row)> = None;
    for r in &e.rows {
        let mut dm = f64::INFINITY;
        for sh in 0..4 { for rev in [false, true] {
            let m = (0..4).map(|i| { let j = if rev { (sh + 4 - i) % 4 } else { (sh + i) % 4 }; (r.c[j] - q.c[i]).length() }).fold(0.0f64, f64::max);
            dm = dm.min(m);
        } }
        if best.map_or(true, |b| dm < b.0) { best = Some((dm, r)) }
    }
    match best {
        Some((dm, r)) if dm < 0.5 * e.rho => format!("Q moved {:.4} rho -> side {:.4} thf {:.4} thb {:.4} sides {:?}", dm / e.rho, r.side / e.rho, r.tf / e.rho, r.tb / e.rho, r.e),
        _ => "Q GONE".to_string(),
    }
}
/// Direction of motion of corner j of the square r when the other three corners stay on the
/// lines of their sides (the family of squares on three lines is affine in one parameter).
fn locus_dir(v: &[DVec2], r: &Row, j: usize) -> Option<DVec2> {
    let n = v.len();
    // square: corners z + R^k u, k = 0..3 (R = quarter turn), unknowns (zx, zy, ux, uy)
    let z = (r.c[0] + r.c[1] + r.c[2] + r.c[3]) / 4.0;
    let u0 = r.c[0] - z;
    let rot = |u: DVec2, k: usize| match k % 4 { 0 => u, 1 => DVec2::new(-u.y, u.x), 2 => -u, _ => DVec2::new(u.y, -u.x) };
    // orientation: is c[1] = z + R u0 or z + R^3 u0 ?
    let sgn = if (r.c[1] - (z + rot(u0, 1))).length() < (r.c[1] - (z + rot(u0, 3))).length() { 1 } else { 3 };
    let mut rows: Vec<[f64; 4]> = Vec::new();
    for k in 0..4 { if k == j { continue }
        let d = v[(r.e[k] + 1) % n] - v[r.e[k]];
        let nn = DVec2::new(-d.y, d.x);
        // corner_k = z + R^{sgn*k} u ; n . corner_k linear in (z, u)
        let ex = rot(DVec2::X, sgn * k); let ey = rot(DVec2::Y, sgn * k);
        rows.push([nn.x, nn.y, nn.dot(ex), nn.dot(ey)]);
    }
    // null vector of the 3x4 matrix by cofactors
    let det3 = |m: [[f64; 3]; 3]| m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let mut nv = [0.0f64; 4];
    for c in 0..4 {
        let cols: Vec<usize> = (0..4).filter(|x| *x != c).collect();
        let m = [0, 1, 2].map(|i| [rows[i][cols[0]], rows[i][cols[1]], rows[i][cols[2]]]);
        nv[c] = if c % 2 == 0 { det3(m) } else { -det3(m) };
    }
    let dz = DVec2::new(nv[0], nv[1]); let du = DVec2::new(nv[2], nv[3]);
    let dir = dz + rot(du, sgn * j);
    if dir.length() < 1e-12 { None } else { Some(dir.normalize()) }
}
struct Cand { desc: String, w: Vec<DVec2>, range: (usize, usize), fp_l: f64, fp_n: usize, group: String }
/// One round: all deep pockets under the corners of the large squares of `cur`; fp ranking, then
/// exact evaluation of the K best and of the best of each (target, corner, kind).
fn deep_round(v: &[DVec2], cur: &Ev, name: &str, k_exact: usize, seed: u64) -> Vec<(Ev, Cand, String)> {
    let Some((fwd, _)) = cur.worst() else { return vec![] };
    let n = v.len();
    let targets: Vec<Row> = cur.rows.iter().filter(|r| (if fwd { r.tf } else { r.tb }) >= cur.rho).cloned().collect();
    let mut cands: Vec<Cand> = Vec::new();
    let mut tried = 0usize;
    let mut why = [0usize; 3];
    for (ti, r) in targets.iter().enumerate().take(4) {
        for j in 0..4 {
            let len = (v[(r.e[j] + 1) % n] - v[r.e[j]]).length() / cur.rho;
            let mut list = candidates(len);
            if let Some(dir) = locus_dir(v, r, j) {
                let (a, b) = (v[r.e[j]], v[(r.e[j] + 1) % n]);
                let d = (b - a).normalize();
                let mut nrm = DVec2::new(d.y, -d.x);
                if area(v) < 0.0 { nrm = -nrm }
                let dir = if dir.dot(nrm) < 0.0 { -dir } else { dir };
                let ang = dir.dot(nrm).atan2(dir.dot(d)).to_degrees();
                let ws: Vec<f64> = if len < 0.25 { vec![0.3 * len, 0.6 * len] } else { vec![0.03, 0.08, 0.2] };
                for &w in &ws { for &dd in &[0.4, 0.8, 1.2, 1.6, 2.2, 3.0] { for &da in &[0.0, 4.0, -4.0] { for &off in &[0.0, 0.3, -0.3] { if da == 0.0 || off == 0.0 {
                    list.push(Pk { kind: "aim", w, d: dd, p1: ang + da, off });
                } } } } }
            }
            for (ci, k) in list.iter().enumerate() {
                tried += 1;
                let Some((w, range)) = pocket_at(v, r.e[j], r.c[j], cur.rho, k, seed + (ti * 1000 + j * 100 + ci) as u64) else { why[0] += 1; continue };
                let Some(e) = eval_fp(&w) else { why[1] += 1; continue };
                if e.rho > cur.rho * (1.0 + 1e-6) { why[2] += 1; continue }
                cands.push(Cand { desc: format!("target {ti} (side {:.3}) corner {j} side {} {} w {:.3} d {:.2} p {:.2} off {:.2}", r.side / cur.rho, r.e[j], k.kind, k.w, k.d, k.p1, k.off),
                    w, range, fp_l: e.l(), fp_n: e.nf.min(e.nb), group: format!("{ti}/{j}/{}", k.kind) });
            }
        }
    }
    println!("ROUND {name}: {} large target(s) in the {} direction, {} candidates tried, {} admissible (rejected: mouth does not fit on the wall {}, not simple {}, inradius grows {})", targets.len(), if fwd { "forward" } else { "backward" }, tried, cands.len(), why[0], why[1], why[2]);
    cands.sort_by(|a, b| a.fp_l.partial_cmp(&b.fp_l).unwrap());
    let mut pick: Vec<usize> = (0..cands.len().min(k_exact)).collect();
    let mut seen = std::collections::HashSet::new();
    for (i, c) in cands.iter().enumerate() { if seen.insert(c.group.clone()) && !pick.contains(&i) { pick.push(i) } }
    let mut out = Vec::new();
    let mut cands: Vec<Option<Cand>> = cands.into_iter().map(Some).collect();
    for i in pick {
        let c = cands[i].take().unwrap();
        let Some(e) = eval(&c.w) else { println!("  CAND {name} [{}] fp L {:+.4}: exact: not usable (sliding family or not simple)", c.desc, c.fp_l); continue };
        let f = targets.first().map(|q| fate(q, &e)).unwrap_or_default();
        let onp = e.worst().map(|(_, r)| r.e.iter().filter(|&&x| x >= c.range.0 && x <= c.range.1).count()).unwrap_or(0);
        println!("  CAND {name} [{}] pocket sides {}..{} fp L {:+.4} n {} | EXACT {} | worst has {} corner(s) on pocket walls | {}", c.desc, c.range.0, c.range.1, c.fp_l, c.fp_n, line(&e), onp, f);
        out.push((e, c, f));
    }
    out
}
fn deep(text: &str, name: &str, rounds: usize, k_exact: usize) {
    let mut v = parse(text);
    let Some(mut cur) = eval(&v) else { println!("{name}: start not usable"); return };
    println!("DEEP {name} round 0 n {} {}", v.len(), line(&cur));
    println!("NONSMALL {name} round 0 (large f/b {}/{}): {}", cur.nf, cur.nb, nonsmall(&cur));
    let mut best = (cur.l(), cur.text.clone());
    for round in 1..=rounds {
        let mut res = deep_round(&v, &cur, name, k_exact, 77 * round as u64);
        if res.is_empty() { println!("DEEP {name}: no usable candidate"); break }
        res.sort_by(|a, b| a.0.nf.min(a.0.nb).cmp(&b.0.nf.min(b.0.nb)).then(a.0.l().partial_cmp(&b.0.l()).unwrap()));
        let bl = res.iter().map(|r| r.0.l()).fold(f64::INFINITY, f64::min);
        let bn = res.iter().map(|r| r.0.nf.min(r.0.nb)).min().unwrap_or(0);
        println!("ROUNDSUM {name} round {round}: exact candidates {}, fewest large squares (min over directions) {}, smallest L {:+.5}", res.len(), bn, bl);
        if bn == 0 { println!("ZERO-LARGE {name}: a candidate has NO rho-large cyclic square in one direction (floating thresholds): confirm with rlarge check, both directions"); }
        let (e, c, f) = res.remove(0);
        println!("DEEP {name} round {round} n {} [{}] smallest L this round {:+.5}; taken: {} | {}", c.w.len(), c.desc, bl, line(&e), f);
        println!("NONSMALL {name} round {round} (large f/b {}/{}): {}", e.nf, e.nb, nonsmall(&e));
        println!("POLY {name} round {round} {}", e.text);
        v = parse(&e.text);
        cur = e;
        if cur.l() < best.0 { best = (cur.l(), cur.text.clone()) }
        if cur.l() < 0.0 { println!("DEEP {name}: L < 0 REACHED (floating thresholds; confirm with rlarge check)"); break }
        if v.len() > 120 { break }
    }
    println!("DEEPBEST {name} {:+.5} {}", best.0, best.1);
}

/// Pockets of one kind under ALL corners of the single large square at once (exact evaluation).
fn all4(text: &str, name: &str) {
    let v = parse(text);
    let Some(cur) = eval(&v) else { println!("{name}: start not usable"); return };
    println!("ALL4 {name} start n {} {}", v.len(), line(&cur));
    let Some((fwd, _)) = cur.worst() else { return };
    let targets: Vec<Row> = cur.rows.iter().filter(|r| (if fwd { r.tf } else { r.tb }) >= cur.rho).cloned().collect();
    let r = &targets[0];
    let n = v.len();
    let mut order: Vec<usize> = (0..4).collect();
    let tpar = |j: usize| (r.c[j] - v[r.e[j]]).length();
    order.sort_by(|&a, &b| r.e[b].cmp(&r.e[a]).then(tpar(b).partial_cmp(&tpar(a)).unwrap()));
    let mut cfgs: Vec<(Pk, usize)> = Vec::new();   // pocket, how many corners (4, or 3/2 = the first ones in the order)
    for &w in &[0.03, 0.08, 0.2, 0.4] {
        for &d in &[0.5, 1.0] { cfgs.push((Pk { kind: "y", w, d, p1: 0.0, off: 0.0 }, 4)); }
        for &d in &[0.6, 1.2, 2.0] { cfgs.push((Pk { kind: "wedge", w, d, p1: 0.2, off: 0.0 }, 4)); cfgs.push((Pk { kind: "horn", w, d, p1: 90.0, off: 0.0 }, 4)); cfgs.push((Pk { kind: "aim", w, d, p1: f64::NAN, off: 0.0 }, 4)); }
        for &d in &[0.7, 1.3] { cfgs.push((Pk { kind: "vee", w, d, p1: 40.0, off: 0.0 }, 4)); }
        cfgs.push((Pk { kind: "tilt", w, d: 0.1, p1: 0.5, off: 0.0 }, 4));
        cfgs.push((Pk { kind: "hid", w, d: 0.3, p1: 0.5, off: 0.0 }, 4));
    }
    let mut rows: Vec<(usize, f64, String)> = Vec::new();
    for (ci, (k, _)) in cfgs.iter().enumerate() {
        let mut w = v.clone();
        let mut placed = 0;
        for &j in &order {
            let mut kk = k.clone();
            if k.kind == "aim" {
                let Some(dir) = locus_dir(&v, r, j) else { continue };
                let (a, b) = (v[r.e[j]], v[(r.e[j] + 1) % n]);
                let d = (b - a).normalize();
                let mut nrm = DVec2::new(d.y, -d.x);
                if area(&v) < 0.0 { nrm = -nrm }
                let dir = if dir.dot(nrm) < 0.0 { -dir } else { dir };
                kk.p1 = dir.dot(nrm).atan2(dir.dot(d)).to_degrees().clamp(12.0, 168.0);
            }
            if let Some((x, _)) = pocket_at(&w, r.e[j], r.c[j], cur.rho, &kk, 1000 + (ci * 10 + j) as u64) { w = x; placed += 1; }
        }
        if placed < 2 { continue }
        match eval(&w) {
            None => println!("  ALL4 {name} {} w {:.2} d {:.1}: {} pockets placed: not usable (not simple or sliding family)", k.kind, k.w, k.d, placed),
            Some(e) => {
                if e.rho > cur.rho * 1.001 { println!("  ALL4 {name} {} w {:.2} d {:.1}: inradius grew, skipped", k.kind, k.w, k.d); continue }
                let t = format!("  ALL4 {name} {} w {:.2} d {:.1}: {} pockets | {} | {} | NONSMALL: {}", k.kind, k.w, k.d, placed, line(&e), fate(r, &e), nonsmall(&e));
                rows.push((e.nf.min(e.nb), e.l(), t));
                if e.nf.min(e.nb) == 0 { println!("ZERO-LARGE {name}: {}", e.text); }
            }
        }
    }
    rows.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.partial_cmp(&b.1).unwrap()));
    for r in &rows { println!("{}", r.2) }
    println!("ALL4SUM {name}: {} usable configurations; fewest large squares {}; smallest L {:+.5}", rows.len(), rows.iter().map(|r| r.0).min().unwrap_or(0), rows.iter().map(|r| r.1).fold(f64::INFINITY, f64::min));
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("gen") => generate(&a[2]),
        Some("screen") => screen(&a[2], a.get(3).and_then(|s| s.parse().ok()).unwrap_or(6)),
        Some("desc") => desc(&a[2]),
        Some("nonsmall") => { let v = parse(&a[2]); match eval(&v) { Some(e) => { println!("{}", line(&e)); println!("NONSMALL (large f/b {}/{}): {}", e.nf, e.nb, nonsmall(&e)) } None => println!("not usable") } }
        Some("notch") => notch(&a[2], &a[3], a.get(4).and_then(|s| s.parse().ok()).unwrap_or(20), a.get(5).and_then(|s| s.parse().ok()).unwrap_or(0.05)),
        Some("deepscan") => deep(&a[2], &a[3], 1, a.get(4).and_then(|s| s.parse().ok()).unwrap_or(12)),
        Some("deep") => deep(&a[2], &a[3], a.get(4).and_then(|s| s.parse().ok()).unwrap_or(6), a.get(5).and_then(|s| s.parse().ok()).unwrap_or(8)),
        Some("all4") => all4(&a[2], &a[3]),
        Some("fpdesc") => { let v = parse(&a[2]); match eval_fp(&v) { Some(e) => println!("FP {}", line(&e)), None => println!("not simple") } }
        _ => eprintln!("usage: pockets gen FAMILY | screen FILE [threads] | desc \"<poly>\" | notch \"<poly>\" NAME [rounds] [depth]"),
    }
}
