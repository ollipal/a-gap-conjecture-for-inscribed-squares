//! Essential squares (Route 2 of drafts/technique-survey.md; Matschke, survey, Lemma 2.5).
//!
//! For a simple polygon P and eps > 0 let X = N_eps(P) be the OPEN eps-neighbourhood and
//! Sq0(X) = { (z, w) in C x C : the four corners z + w, z + iw, z - w, z - iw lie in X }
//! (w = 0 allowed: the degenerate squares).  An inscribed square Q of P is eps-INESSENTIAL if
//! it lies in the component of Sq0(X) that contains the degenerate squares, eps-ESSENTIAL
//! otherwise.
//!
//! For each inscribed square Q (exact, from `exact::inscribed_squares`) and each eps the program
//! reports one of three outcomes.
//!
//! CONTRACTIBLE (exact).  A path of grid nodes (z, w) = O + h * (i, j, k, l), consecutive nodes
//!   differing by one step h in one coordinate, from the node O next to Q to a node with
//!   dist(z, P) + |w| < eps.  Every corner of every node is at distance <= eps - h/2 from P.
//!   Moving one coordinate by h moves every corner by exactly h, so on the straight segment
//!   between consecutive nodes every corner is within h/2 of a node corner: distance < eps.
//!   At the last node the square lies in one disc B(p, eps), p on P, which is convex and
//!   inside X: shrink about the centre.  Q itself is within 2*sqrt2/K of O (K the integer
//!   scale), and its corners are on P.  The path is found in floating point and then EVERY node
//!   is re-checked in exact integer arithmetic; only the exact check is reported.
//!
//! ESSENTIAL (exact).  R^4 is covered by the closed cubes of side h about the nodes.  A cube
//!   is OUT if some corner of its node is at distance >= eps + sqrt2 * h from P: inside the
//!   cube a corner moves by at most |dz| + |dw| <= sqrt2 * h, so no point of an OUT cube is in
//!   Sq0(X).  A path in Sq0(X) passes between cubes that share a point, so the component of Q
//!   lies in the union of the cubes reached from Q's cube through non-OUT cubes (all 80
//!   neighbours).  If that union is finite and none of its cubes meets w = 0, Q is
//!   eps-essential, and every square of its component has |w| >= the printed bound.  The cube
//!   search runs in floating point; then EVERY cube used as OUT is re-checked in exact integer
//!   arithmetic.  Cubes the floats call OUT but the exact check does not confirm make the
//!   outcome UNDECIDED.
//!
//! NO CONTRACTION FOUND (undecided).  Neither of the above within the budgets.  This is not a
//!   proof of anything.
//!
//! Usage
//!   essential validate
//!   essential batch FILE HDIV BUDGET1 BUDGET2 THREADS [M1,M2,...]   (FILE: lines NAME|G|POLY)
//!   essential run NAME "<poly>" G HDIV BUDGET1 BUDGET2 THREADS [M1,M2,...]
//!       eps = M * G for the multipliers M (default 1/4,1/2,1,2); G a rational (use the filed
//!       lower end of the enclosure of g); h = eps / HDIV rounded down to the integer grid.
use doorways::exact::{self, Pt, Q};
use num_bigint::BigInt;
use num_integer::{Integer, Roots};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, VecDeque};
use std::sync::Mutex;

type I = BigInt;
type Idx = [i32; 4];

fn bi(n: i64) -> I { BigInt::from(n) }
fn fq(x: &I) -> f64 { x.to_f64().unwrap_or(f64::NAN) }
fn isqrt_ceil(n: &I) -> I {
    let s = n.sqrt();
    if &(&s * &s) < n { s + bi(1) } else { s }
}

struct Ctx {
    vf: Vec<(f64, f64)>,
    vi: Vec<(I, I)>,
    k: I,
    kf: f64,
}

fn fseg(p: (f64, f64), a: (f64, f64), b: (f64, f64)) -> f64 {
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    let l2 = dx * dx + dy * dy;
    let t = if l2 == 0.0 { 0.0 } else { (((p.0 - a.0) * dx + (p.1 - a.1) * dy) / l2).clamp(0.0, 1.0) };
    let (ex, ey) = (p.0 - a.0 - t * dx, p.1 - a.1 - t * dy);
    (ex * ex + ey * ey).sqrt()
}
fn fdist(vf: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = vf.len();
    let mut m = f64::INFINITY;
    for i in 0..n {
        let d = fseg(p, vf[i], vf[(i + 1) % n]);
        if d < m { m = d }
    }
    m
}

/// Exact squared distance from the integer point `p` to the segment `ab`, as num / den, den > 0.
fn iseg(p: &(I, I), a: &(I, I), b: &(I, I)) -> (I, I) {
    let (dx, dy) = (&b.0 - &a.0, &b.1 - &a.1);
    let (ex, ey) = (&p.0 - &a.0, &p.1 - &a.1);
    let t = &ex * &dx + &ey * &dy;
    let l = &dx * &dx + &dy * &dy;
    if !t.is_positive() {
        (&ex * &ex + &ey * &ey, I::one())
    } else if t >= l {
        let (fx, fy) = (&p.0 - &b.0, &p.1 - &b.1);
        (&fx * &fx + &fy * &fy, I::one())
    } else {
        let c = &dx * &ey - &dy * &ex;
        (&c * &c, l)
    }
}
/// Exact: dist(p, P)^2 >= r2.
fn all_ge(vi: &[(I, I)], p: &(I, I), r2: &I) -> bool {
    let n = vi.len();
    (0..n).all(|i| {
        let (num, den) = iseg(p, &vi[i], &vi[(i + 1) % n]);
        num >= r2 * den
    })
}
/// Exact: dist(p, P)^2 <= r2.
fn any_le(vi: &[(I, I)], p: &(I, I), r2: &I) -> bool {
    let n = vi.len();
    (0..n).any(|i| {
        let (num, den) = iseg(p, &vi[i], &vi[(i + 1) % n]);
        num <= r2 * den
    })
}

struct Job {
    o: [I; 4],
    of: [f64; 4],
    h: I,
    hf: f64,
    eps_lo: I,
    eps_hi: I,
    epsf: f64,
}

impl Job {
    fn node_f(&self, x: &Idx) -> [f64; 4] {
        [0, 1, 2, 3].map(|c| self.of[c] + self.hf * f64::from(x[c]))
    }
    fn node_i(&self, x: &Idx) -> [I; 4] {
        [0, 1, 2, 3].map(|c| &self.o[c] + &self.h * bi(i64::from(x[c])))
    }
}
fn corners_f(n: &[f64; 4]) -> [(f64, f64); 4] {
    let (zx, zy, wx, wy) = (n[0], n[1], n[2], n[3]);
    [(zx + wx, zy + wy), (zx - wy, zy + wx), (zx - wx, zy - wy), (zx + wy, zy - wx)]
}
fn corners_i(n: &[I; 4]) -> [(I, I); 4] {
    let (zx, zy, wx, wy) = (&n[0], &n[1], &n[2], &n[3]);
    [(zx + wx, zy + wy), (zx - wy, zy + wx), (zx - wx, zy - wy), (zx + wy, zy - wx)]
}

enum Outcome {
    Contractible { len: usize, popped: usize, excursion: f64, wmax: f64 },
    Essential { cubes: usize, out: usize, wmin: f64 },
    Undecided(String),
}

/// Greedy best-first search for a contraction; returns the node path (floats propose).
fn contract(ctx: &Ctx, job: &Job, budget: usize) -> (Option<Vec<Idx>>, usize) {
    let tol = 1e-7 * job.epsf;
    let rin = job.epsf - 0.5 * job.hf - tol;
    let is_in = |x: &Idx| corners_f(&job.node_f(x)).iter().all(|c| fdist(&ctx.vf, *c) <= rin);
    let start: Idx = [0; 4];
    if !is_in(&start) { return (None, 0) }
    let mut parent: HashMap<Idx, Idx> = HashMap::new();
    let mut heap: BinaryHeap<(Reverse<u64>, Idx)> = BinaryHeap::new();
    let key = |x: &Idx| { let n = job.node_f(x); (n[2] * n[2] + n[3] * n[3]).to_bits() };
    parent.insert(start, start);
    heap.push((Reverse(key(&start)), start));
    let mut popped = 0;
    while let Some((_, x)) = heap.pop() {
        popped += 1;
        let n = job.node_f(&x);
        let w = (n[2] * n[2] + n[3] * n[3]).sqrt();
        if w < job.epsf && fdist(&ctx.vf, (n[0], n[1])) + w < job.epsf - tol - 2.0 / ctx.kf {
            let mut path = vec![x];
            let mut cur = x;
            while cur != start { cur = parent[&cur]; path.push(cur) }
            path.reverse();
            return (Some(path), popped);
        }
        if popped >= budget { break }
        for c in 0..4 {
            for s in [-1, 1] {
                let mut y = x;
                y[c] += s;
                if parent.contains_key(&y) { continue }
                if is_in(&y) {
                    parent.insert(y, x);
                    heap.push((Reverse(key(&y)), y));
                }
            }
        }
    }
    (None, popped)
}

/// Exact verification of a contraction path.
fn verify_path(ctx: &Ctx, job: &Job, path: &[Idx]) -> Result<(), String> {
    let half: I = (&job.h + bi(1)) / bi(2); // ceil(h/2)
    let r: I = &job.eps_lo - &half - bi(1);
    if !r.is_positive() { return Err("h too large".into()) }
    let r2 = &r * &r;
    if path.first() != Some(&[0; 4]) { return Err("path does not start at O".into()) }
    for (t, x) in path.iter().enumerate() {
        if t > 0 {
            let p = &path[t - 1];
            let d: i32 = (0..4).map(|c| (x[c] - p[c]).abs()).sum();
            if d != 1 { return Err(format!("step {t} is not a unit step")) }
        }
        let n = job.node_i(x);
        for (j, c) in corners_i(&n).iter().enumerate() {
            if !any_le(&ctx.vi, c, &r2) { return Err(format!("node {t} corner {j} not within eps - h/2")) }
        }
    }
    let n = job.node_i(path.last().ok_or("empty path")?);
    let wup = isqrt_ceil(&(&n[2] * &n[2] + &n[3] * &n[3]));
    let rest: I = &job.eps_lo - &wup - bi(1);
    if !rest.is_positive() { return Err("end node: |w| not below eps".into()) }
    if !any_le(&ctx.vi, &(n[0].clone(), n[1].clone()), &(&rest * &rest)) { return Err("end node: dist(z,P) + |w| < eps not confirmed".into()) }
    Ok(())
}

/// Cube cover of the component of Q.
fn cover(ctx: &Ctx, job: &Job, budget: usize) -> Outcome {
    let tol = 1e-7 * job.epsf;
    let rout = job.epsf + std::f64::consts::SQRT_2 * job.hf + tol + 2.0 / ctx.kf;
    // 0 = not OUT (visited), 1..=4 = OUT by corner j-1 (float)
    let out_corner = |x: &Idx| -> u8 {
        for (j, c) in corners_f(&job.node_f(x)).iter().enumerate() {
            if fdist(&ctx.vf, *c) >= rout { return j as u8 + 1 }
        }
        0
    };
    let mut st: HashMap<Idx, u8> = HashMap::new();
    let mut queue: VecDeque<Idx> = VecDeque::new();
    st.insert([0; 4], 0);
    queue.push_back([0; 4]);
    let mut visited = 0usize;
    let mut wmin = f64::INFINITY;
    let hh: I = &job.h / bi(2) + bi(1);
    while let Some(x) = queue.pop_front() {
        visited += 1;
        if visited > budget { return Outcome::Undecided(format!("no contraction found; cube cover over budget ({budget} cubes)")) }
        let n = job.node_i(&x);
        if n[2].abs() <= hh && n[3].abs() <= hh {
            return Outcome::Undecided(format!("no contraction found; cube cover reaches w = 0 after {visited} cubes (not a proof of contractible)"));
        }
        let nf = job.node_f(&x);
        let w = (nf[2] * nf[2] + nf[3] * nf[3]).sqrt() - job.hf * std::f64::consts::FRAC_1_SQRT_2;
        if w < wmin { wmin = w }
        for code in 0..81u32 {
            if code == 40 { continue }
            let mut y = x;
            let mut c = code;
            for d in 0..4 { y[d] += (c % 3) as i32 - 1; c /= 3 }
            if st.contains_key(&y) { continue }
            let o = out_corner(&y);
            st.insert(y, o);
            if o == 0 { queue.push_back(y) }
        }
    }
    // exact verification of every OUT cube
    let rr: I = &job.eps_hi + isqrt_ceil(&(bi(2) * &job.h * &job.h)) + bi(1);
    let r2 = &rr * &rr;
    let mut nout = 0usize;
    for (x, &o) in &st {
        if o == 0 { continue }
        nout += 1;
        let cs = corners_i(&job.node_i(x));
        let j = usize::from(o - 1);
        if all_ge(&ctx.vi, &cs[j], &r2) { continue }
        if (0..4).any(|j2| j2 != j && all_ge(&ctx.vi, &cs[j2], &r2)) { continue }
        return Outcome::Undecided("no contraction found; cube cover closed in floating point but an OUT cube failed the exact check".into());
    }
    Outcome::Essential { cubes: visited, out: nout, wmin }
}

fn build_ctx(v: &[Pt]) -> Ctx {
    let mut den = I::one();
    for p in v { den = den.lcm(p.0.denom()).lcm(p.1.denom()) }
    let k = den * bi(1 << 20);
    let kq = Q::from_integer(k.clone());
    let vi: Vec<(I, I)> = v.iter().map(|p| ((&p.0 * &kq).to_integer(), (&p.1 * &kq).to_integer())).collect();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect();
    let kf = fq(&k);
    Ctx { vf, vi, k, kf }
}

fn make_job(ctx: &Ctx, s: &exact::Square, eps: &Q, hdiv: i64) -> Job {
    let kq = Q::from_integer(ctx.k.clone());
    let two = Q::from_integer(bi(2));
    let c = &s.corners;
    let z = ((&c[0].0 + &c[2].0) / &two, (&c[0].1 + &c[2].1) / &two);
    let w = ((&c[0].0 - &c[2].0) / &two, (&c[0].1 - &c[2].1) / &two);
    let o = [z.0, z.1, w.0, w.1].map(|x| (x * &kq).round().to_integer());
    let e = eps * &kq;
    let eps_lo = e.floor().to_integer();
    let eps_hi = e.ceil().to_integer();
    let h = &eps_lo / bi(hdiv);
    let of = [0, 1, 2, 3].map(|i| fq(&o[i]) / ctx.kf);
    Job { hf: fq(&h) / ctx.kf, epsf: exact::f(eps), of, o, h, eps_lo, eps_hi }
}

fn decide(ctx: &Ctx, s: &exact::Square, eps: &Q, hdiv: i64, b1: usize, b2: usize) -> Outcome {
    let job = make_job(ctx, s, eps, hdiv);
    if job.h < bi(1000) { return Outcome::Undecided("grid too coarse for the integer scale".into()) }
    let (path, popped) = contract(ctx, &job, b1);
    if let Some(path) = path {
        return match verify_path(ctx, &job, &path) {
            Ok(()) => {
                // excursion: largest distance from a corner of Q to a corner on the path (float, informational)
                let q: Vec<(f64, f64)> = s.corners.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect();
                let (mut ex, mut wmax) = (0.0f64, 0.0f64);
                for x in &path {
                    let n = job.node_f(x);
                    wmax = wmax.max((n[2] * n[2] + n[3] * n[3]).sqrt());
                    for c in corners_f(&n) { for y in &q { ex = ex.max(((c.0 - y.0).powi(2) + (c.1 - y.1).powi(2)).sqrt()) } }
                }
                Outcome::Contractible { len: path.len(), popped, excursion: ex, wmax }
            }
            Err(e) => Outcome::Undecided(format!("float path found but exact check failed: {e}")),
        };
    }
    match cover(ctx, &job, b2) {
        Outcome::Undecided(m) => Outcome::Undecided(format!("{m}; contraction search popped {popped}")),
        o => o,
    }
}

/// Runs all (square, eps) jobs of one polygon; returns one result line per job and the outcomes.
fn run(name: &str, v: &[Pt], epss: &[(String, Q)], hdiv: i64, b1: usize, b2: usize, threads: usize) -> Vec<(usize, String, char)> {
    println!("polygon {name}: vertices {}  simple {}", v.len(), exact::is_simple(v));
    let res = exact::inscribed_squares(v);
    println!("inscribed squares {} (exact)   sliding families {}", res.squares.len(), res.families.len());
    let ctx = build_ctx(v);
    let jobs: Vec<(usize, usize)> = (0..res.squares.len()).flat_map(|i| (0..epss.len()).map(move |j| (i, j))).collect();
    let next = Mutex::new(0usize);
    let out: Mutex<Vec<(usize, usize, Outcome)>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads.max(1) {
            sc.spawn(|| loop {
                let t = { let mut g = next.lock().unwrap(); let t = *g; *g += 1; t };
                if t >= jobs.len() { break }
                let (i, j) = jobs[t];
                let o = decide(&ctx, &res.squares[i], &epss[j].1, hdiv, b1, b2);
                out.lock().unwrap().push((i, j, o));
            });
        }
    });
    let mut out = out.into_inner().unwrap();
    out.sort_by_key(|r| (r.0, r.1));
    let mut rows = Vec::new();
    for (i, j, o) in &out {
        let s = &res.squares[*i];
        let side = exact::f(&s.side2).sqrt();
        let (tag, ch, detail) = match o {
            Outcome::Contractible { len, popped, excursion, wmax } => ("CONTRACTIBLE (exact)", 'C',
                format!("path {len} nodes, all re-checked exactly; search popped {popped}; float, informational: excursion D = {excursion:.4}, largest |w| on path {wmax:.4}")),
            Outcome::Essential { cubes, out, wmin } => ("ESSENTIAL (exact)", 'E',
                format!("component inside {cubes} cubes, {out} OUT cubes re-checked exactly; |w| >= {wmin:.6} in the component (so side >= {:.6})", wmin * std::f64::consts::SQRT_2)),
            Outcome::Undecided(m) => ("NO CONTRACTION FOUND (undecided)", 'U', m.clone()),
        };
        println!("ROW|{name}|#{i}|side {side:.6}|edges {:?}|eps = {} g = {:.6}|{tag}|{detail}", s.edges, epss[*j].0, exact::f(&epss[*j].1));
        rows.push((*i, epss[*j].0.clone(), ch));
    }
    rows
}

fn fmt6(x: f64) -> String { format!("{x:.6}") }

fn validate() -> bool {
    println!("VALIDATION (known answers first)");
    let mut ok = true;
    // 1. a 16-gon near the unit circle (radii perturbed to break the rotating family)
    let mut text = String::new();
    for j in 0..16 {
        let a = std::f64::consts::TAU * f64::from(j) / 16.0 + 0.1;
        let r = 1.0 + 0.004 * f64::from((j * 7 + 3) % 5) - 0.008 + 0.0013 * f64::from(j % 3);
        if j > 0 { text.push(';') }
        text.push_str(&format!("{},{}", fmt6(r * a.cos()), fmt6(r * a.sin())));
    }
    let v = exact::parse_poly(&text).expect("16-gon");
    println!("16-gon (rational, 6 decimals): {text}");
    // N_eps(P) lies in the annulus [0.97 - 1.36 eps, 1.01 + 1.36 eps] (cubes included); for eps = 1/5 its ratio is
    // 1.83 < 1 + sqrt2 (Matschke, Thm 1.3: big squares form their own component): expect ESSENTIAL.
    // For eps = 3/5 the neighbourhood of radius 0.875 eps contains an annulus of ratio
    // 1.49 / 0.49 > 1 + sqrt2, which contains a scaled copy of his path Q_alpha: expect CONTRACTIBLE.
    let e = |s: &str| (s.to_string(), exact::parse_q(s).expect("q"));
    let rows = run("validation 16-gon", &v, &[e("1/5"), e("3/5")], 4, 2_000_000, 3_000_000, 8);
    for (i, m, ch) in &rows {
        let want = if m == "1/5" { 'E' } else { 'C' };
        let pass = *ch == want;
        ok &= pass;
        println!("  16-gon square #{i} eps {m}: got {ch}, expected {want}: {}", if pass { "PASS" } else { "FAIL" });
    }
    if rows.is_empty() { ok = false; println!("  16-gon: no squares: FAIL") }
    // 2. a thin triangle: for eps = 1 the closed triangle (inradius < 1) lies in N_eps and is convex,
    // so every inscribed square shrinks inside it: expect CONTRACTIBLE.  For eps = 1/200 the squares
    // are isolated: expect ESSENTIAL.
    let v = exact::parse_poly("0,0;10,0.1;9.7,1.4").expect("triangle");
    let rows = run("validation triangle", &v, &[e("1/200"), e("1")], 4, 2_000_000, 3_000_000, 8);
    for (i, m, ch) in &rows {
        let want = if m == "1/200" { 'E' } else { 'C' };
        let pass = *ch == want;
        ok &= pass;
        println!("  triangle square #{i} eps {m}: got {ch}, expected {want}: {}", if pass { "PASS" } else { "FAIL" });
    }
    if rows.is_empty() { ok = false; println!("  triangle: no squares: FAIL") }
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("validate") => { validate(); }
        Some("batch") if a.len() >= 7 => {
            // FILE has lines NAME|G|POLY; validation is printed first and must pass.
            if !validate() { println!("validation failed: no run"); return }
            let Ok(text) = std::fs::read_to_string(&a[2]) else { println!("cannot read {}", a[2]); return };
            let hdiv: i64 = a[3].parse().unwrap_or(6);
            let b1: usize = a[4].parse().unwrap_or(1_000_000);
            let b2: usize = a[5].parse().unwrap_or(1_000_000);
            let th: usize = a[6].parse().unwrap_or(4);
            let ms = a.get(7).cloned().unwrap_or_else(|| "1/4,1/2,1,2".into());
            for line in text.lines() {
                let f: Vec<&str> = line.splitn(3, '|').collect();
                if f.len() < 3 { continue }
                let (Ok(v), Ok(g)) = (exact::parse_poly(f[2]), exact::parse_q(f[1])) else { println!("bad line {}", f[0]); continue };
                let epss: Vec<(String, Q)> = ms.split(',').filter_map(|m| exact::parse_q(m).ok().map(|q| (m.to_string(), q * &g))).collect();
                println!("g (filed lower end) = {}   h = eps / {hdiv}   budgets: contraction {b1} pops, cover {b2} cubes", f[1]);
                run(f[0], &v, &epss, hdiv, b1, b2, th);
                use std::io::Write;
                let _ = std::io::stdout().flush();
            }
        }
        Some("run") if a.len() >= 9 => {
            if !validate() { println!("validation failed: no run"); return }
            let v = match exact::parse_poly(&a[3]) { Ok(v) => v, Err(e) => { println!("polygon: {e}"); return } };
            let g = match exact::parse_q(&a[4]) { Ok(g) => g, Err(e) => { println!("g: {e}"); return } };
            let hdiv: i64 = a[5].parse().unwrap_or(6);
            let b1: usize = a[6].parse().unwrap_or(1_000_000);
            let b2: usize = a[7].parse().unwrap_or(1_000_000);
            let th: usize = a[8].parse().unwrap_or(4);
            let ms = a.get(9).cloned().unwrap_or_else(|| "1/4,1/2,1,2".into());
            let epss: Vec<(String, Q)> = ms.split(',').filter_map(|m| exact::parse_q(m).ok().map(|q| (m.to_string(), q * &g))).collect();
            println!("g (filed lower end) = {}   h = eps / {hdiv}   budgets: contraction {b1} pops, cover {b2} cubes", a[4]);
            run(&a[2], &v, &epss, hdiv, b1, b2, th);
        }
        _ => eprintln!("usage: essential validate | run NAME \"<poly>\" G HDIV BUDGET1 BUDGET2 THREADS [M1,M2,...]"),
    }
}
