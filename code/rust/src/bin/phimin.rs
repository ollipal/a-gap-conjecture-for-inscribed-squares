//! phimin: search aimed at phi(P) = max over cyclic inscribed squares of (smallest threshold) / rho,
//! per direction.  (R) says phi >= 1; the question here is whether phi >= sqrt2 always.
//!
//! FLOATING POINT inside the search (thresholds, inradius); the squares are re-enumerated with the
//! exact enumerator whenever the record improves by a tenth of a per cent and at the end of every chain.
//! Every polygon reported is a PROPOSAL, to be checked with `rlarge check`.  Helpers copied from nsmall.rs.
//!
//!   phimin anat "<poly>"
//!   phimin run STARTS OUTDIR secs threads [modes: fwd,bwd,max] [seed] [vertex cap]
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
fn run(startfile: &str, outdir: &str, secs: f64, threads: usize, modes: &str, seed: u64, cap: usize) {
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
    println!("FLOATING POINT search (thresholds, inradius), exact squares at every record and at the end.  {} chains, {} s each, {} threads", jobs.len(), secs, threads);
    let next = Mutex::new(0usize);
    let prog = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let (name, v, mode, sd) = &jobs[k];
                let (phi, poly, rep) = chain(name, v, *mode, secs, *sd, cap, 0.001);
                let file = name.replace([':', ' ', '/', ',', '='], "_");
                std::fs::write(format!("{outdir}/{file}.txt"), &rep).ok();
                let mut f = prog.lock().unwrap();
                writeln!(f, "{}\tphi {:.6}\t{}", name, phi, poly).ok();
                f.flush().ok();
                println!("{name}: phi {phi:.6}");
            });
        }
    });
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("anat") => { let v = parse(&enc(&parse(&a[2]))); match eval_exact(&v) { Some(x) => print!("exact squares on the rounded polygon, FLOATING thresholds and inradius:\n{}", anat(&v, &x)), None => println!("refused by the exact enumerator (not simple or sliding families)") } }
        Some("run") => run(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a.get(6).map(|s| s.as_str()).unwrap_or("fwd"), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(1), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(90)),
        _ => eprintln!("usage: phimin anat \"<poly>\" | phimin run STARTS(name|poly per line) OUTDIR secs threads [modes: fwd,bwd,max] [seed] [vertex cap]"),
    }
}
