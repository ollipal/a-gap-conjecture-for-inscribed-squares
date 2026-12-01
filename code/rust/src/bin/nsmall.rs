//! nsmall: a search against statement (R) whose objective is the NUMBER of cyclic inscribed squares
//! with no rho-small labelling (per direction), not the margin L of rlarge.rs (which has a trap at
//! the square inscribed in the inscribed circle; see drafts/repel.md).
//!
//! FLOATING POINT inside the search (thresholds, inradius, incentre); the squares are re-enumerated
//! with the exact enumerator whenever the count drops and at the end of every chain.  Every polygon
//! reported from here is a PROPOSAL, to be checked with `rlarge check` (exact thresholds, proved
//! inradius).  Helpers copied from repel.rs / rlarge.rs.
//!
//!   nsmall table "<poly>"
//!   nsmall run STARTS OUTDIR secs threads [modes] [seed] [vertex cap]
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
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
fn variant2() -> bool { std::env::var("NS_VARIANT").is_ok_and(|v| v == "2") }
#[derive(Clone, Copy, PartialEq)]
enum Mode { Fwd, Bwd, Sum }
/// Score, to be minimised lexicographically: (count, surrogate).
/// count: number of (cyclic square, direction) with no rho-small labelling, over the directions of the mode.
/// surrogate, per counted square and direction, each term in [0, 1]:
///   0.5 * min(thr/rho - 1, 4)/4            how far its smallest threshold is above rho;
///   0.3 * min(depth of c0 inside it/rho, 1) if it is round the incentre (push the incentre out);
///   0.2 * min(distance to its nearest twin, 1)  (centre and side, in units of the side), which
///        rewards driving the square towards a fold with another square, the only way a square with
///        the incentre on a side (side >= 2 rho) can go.
fn score(e: &Ev, mode: Mode) -> (usize, f64, usize, usize) {
    let (mut n, mut sur) = (0usize, 0.0f64);
    let (mut nf, mut nb) = (0usize, 0usize);
    for (i, s) in e.sq.iter().enumerate() {
        let twin = e.sq.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, t)| ((t.ctr - s.ctr).length() + (t.side - s.side).abs()) / s.side).fold(f64::INFINITY, f64::min).min(1.0);
        let extra = (if s.round { 0.3 * (depth_in_square(s, e.c0) / e.rho).min(1.0) } else { 0.0 }) + 0.2 * twin
            + if variant2() { 0.4 * (s.side / e.rho).min(2.5) / 2.5 } else { 0.0 };
        let (tf, tb) = (s.tf() / e.rho, s.tb() / e.rho);
        if tf >= 1.0 { nf += 1 }
        if tb >= 1.0 { nb += 1 }
        if tf >= 1.0 && mode != Mode::Bwd { n += 1; sur += 0.5 * (tf - 1.0).min(4.0) / 4.0 + extra }
        if tb >= 1.0 && mode != Mode::Fwd { n += 1; sur += 0.5 * (tb - 1.0).min(4.0) / 4.0 + extra }
    }
    (n, sur, nf, nb)
}
fn classify(v: &[DVec2], e: &Ev, s: &S) -> (&'static str, f64, f64) {
    let deep = deepest_in_square(v, s) / e.rho;
    let onside = depth_in_square(s, e.c0) / e.rho;
    let distinct: std::collections::BTreeSet<usize> = s.e.iter().cloned().collect();
    let kind = if deep >= 0.5 { "DEEP" } else if s.side < e.rho / std::f64::consts::SQRT_2 && distinct.len() >= 3 { "HUB-SPANNING" } else { "OTHER" };
    (kind, deep, onside)
}
fn table(v: &[DVec2], e: &Ev) -> String {
    let (_, _, nf, nb) = score(e, Mode::Sum);
    let mut s = format!("rho {:.5}  c0 ({:.3}, {:.3})  squares {} cyclic {}  non-small fwd {} bwd {}\n", e.rho, e.c0.x, e.c0.y, e.nall, e.sq.len(), nf, nb);
    let mut idx: Vec<usize> = (0..e.sq.len()).collect();
    idx.sort_by(|&a, &b| e.sq[b].side.partial_cmp(&e.sq[a].side).unwrap());
    for i in idx {
        let q = &e.sq[i];
        let (tf, tb) = (q.tf() / e.rho, q.tb() / e.rho);
        if tf < 1.0 && tb < 1.0 { continue }
        let (kind, deep, onside) = classify(v, e, q);
        let f4 = |m: &[f64; 4]| m.iter().map(|x| format!("{:.3}", x / e.rho)).collect::<Vec<_>>().join(" ");
        s += &format!("    NON-SMALL{}{}  side {:.4} rho  thresholds fwd [{}] bwd [{}]  {}  c0 {}  deepest point inside {:.3} rho  corners on sides {:?}  centre at {:.2} rho from c0  -> {}\n",
            if tf >= 1.0 { " fwd" } else { "" }, if tb >= 1.0 { " bwd" } else { "" }, q.side / e.rho, f4(&q.mf), f4(&q.mb),
            if q.round { "ROUND c0" } else { "not round c0" }, if onside < 0.02 { "ON A SIDE".to_string() } else { format!("{:.2} rho from nearest side", onside) }, deep, q.e, (q.ctr - e.c0).length() / e.rho, kind);
    }
    let small = e.sq.iter().filter(|q| q.tf() < e.rho && q.tb() < e.rho).count();
    s += &format!("    ({} cyclic squares small in both directions; largest cyclic side {:.4} rho)\n", small, e.sq.iter().map(|q| q.side).fold(0.0, f64::max) / e.rho);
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
fn mname(m: Mode) -> &'static str { match m { Mode::Fwd => "fwd", Mode::Bwd => "bwd", Mode::Sum => "sum" } }
/// one nearly greedy chain; returns (final count, nf, nb, polygon text, report)
fn chain(name: &str, start: &[DVec2], mode: Mode, secs: f64, seed: u64, cap: usize, temp: f64) -> (usize, usize, usize, String, String) {
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let mut out = String::new();
    // start from the exact evaluation of the start if possible
    let mut v = parse(&enc(start));
    let Some(e0) = eval_exact(&v) else { return (usize::MAX, 0, 0, enc(start), format!("[{name}] start refused by the exact enumerator (not simple or sliding families)\n")) };
    let (mut n, mut sur, mut nf, mut nb) = score(&e0, mode);
    out += &format!("[{name}] mode {} START count {} (non-small fwd {} bwd {}) surrogate {:.4}  vertices {}\n{}", mname(mode), n, nf, nb, sur, v.len(), table(&v, &e0));
    let t0 = Instant::now();
    let (mut evals, mut acc, mut rej_exact, mut drops) = (0u64, 0u64, 0u64, 0u64);
    let mut best = (n, sur, enc(&v));
    while t0.elapsed().as_secs_f64() < secs && n > 0 {
        let w = mutate(&v, &mut rng, size, cap);
        evals += 1;
        if !well_simple(&w, 3e-4) { continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 || f.sq.is_empty() && f.nall == 0 { continue }
        let (fnn, fs, _, _) = score(&f, mode);
        if fnn > n { continue }
        if fnn == n {
            let d = fs - sur;
            if d < 0.0 || rng.f() < (-d / temp).exp() { v = w; sur = fs; acc += 1; }
            continue;
        }
        // the count dropped in floating point: confirm with the exact enumerator on the rounded polygon
        let Some(x) = eval_exact(&w) else { rej_exact += 1; continue };
        let (xn, xs, xf, xb) = score(&x, mode);
        if xn >= n { rej_exact += 1; continue }
        let text = enc(&w);
        drops += 1;
        out += &format!("[{name}] DROP count {} -> {} (non-small fwd {} bwd {}) after {} evaluations, {:.0} s; exact squares, floating thresholds:\n{}POLY {}\n", n, xn, xf, xb, evals, t0.elapsed().as_secs_f64(), table(&parse(&text), &x), text);
        v = parse(&text); n = xn; sur = xs; nf = xf; nb = xb; acc += 1;
        if (n, sur) < (best.0, best.1) { best = (n, sur, text) }
    }
    // final exact evaluation; fall back to the last exactly confirmed polygon if the float count was optimistic
    let mut text = enc(&v);
    let mut fin = eval_exact(&parse(&text));
    let ok = fin.as_ref().is_some_and(|x| score(x, mode).0 <= n);
    if !ok { text = best.2.clone(); fin = eval_exact(&parse(&text)); out += &format!("[{name}] (final polygon not confirmed by the exact enumerator; reporting the last confirmed one)\n"); }
    let w = parse(&text);
    if let Some(x) = &fin { let (a, b, c, d) = score(x, mode); n = a; sur = b; nf = c; nb = d; }
    out += &format!("[{name}] END count {} (non-small fwd {} bwd {}) surrogate {:.4}  vertices {}  evaluations {} accepted {} drops {} drops refused by exact {}\n{}POLY {}\n",
        n, nf, nb, sur, w.len(), evals, acc, drops, rej_exact, fin.as_ref().map_or("(exact enumeration refused)\n".to_string(), |x| table(&w, x)), text);
    (n, nf, nb, text, out)
}
fn run(startfile: &str, outdir: &str, secs: f64, threads: usize, modes: &str, seed: u64, cap: usize) {
    std::fs::create_dir_all(outdir).ok();
    let text = std::fs::read_to_string(startfile).expect("starts");
    let mut jobs: Vec<(String, Vec<DVec2>, Mode, u64)> = Vec::new();
    for (k, line) in text.lines().filter(|l| l.contains('|')).enumerate() {
        let (name, poly) = line.split_once('|').unwrap();
        for m in modes.split(',') {
            let mode = match m { "fwd" => Mode::Fwd, "bwd" => Mode::Bwd, _ => Mode::Sum };
            jobs.push((format!("{}:{}", name.trim(), mname(mode)), parse(poly), mode, seed + 1009 * k as u64 + mode as u64));
        }
    }
    println!("FLOATING POINT search (thresholds, inradius), exact squares at every drop and at the end.  {} chains, {} s each, {} threads", jobs.len(), secs, threads);
    let next = Mutex::new(0usize);
    let prog = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= jobs.len() { break }
                let (name, v, mode, sd) = &jobs[k];
                let (n, nf, nb, poly, rep) = chain(name, v, *mode, secs, *sd, cap, 0.001);
                let file = name.replace([':', ' ', '/', ',', '='], "_");
                std::fs::write(format!("{outdir}/{file}.txt"), &rep).ok();
                let mut f = prog.lock().unwrap();
                writeln!(f, "{}\tcount {}\tfwd {}\tbwd {}\t{}", name, if n == usize::MAX { "refused".into() } else { n.to_string() }, nf, nb, poly).ok();
                f.flush().ok();
                println!("{name}: count {} (fwd {nf}, bwd {nb})", if n == usize::MAX { "refused".into() } else { n.to_string() });
            });
        }
    });
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("table") => { let v = parse(&enc(&parse(&a[2]))); match eval_exact(&v) { Some(x) => print!("exact squares on the rounded polygon, floating thresholds and inradius:\n{}", table(&v, &x)), None => println!("refused by the exact enumerator (not simple or sliding families)") } }
        Some("run") => run(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a.get(6).map(|s| s.as_str()).unwrap_or("sum"), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(1), a.get(8).and_then(|s| s.parse().ok()).unwrap_or(80)),
        _ => eprintln!("usage: nsmall table \"<poly>\" | nsmall run STARTS(name|poly per line) OUTDIR secs threads [modes: sum,fwd,bwd] [seed] [vertex cap]"),
    }
}
