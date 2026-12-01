//! Nearly greedy descents against two statements, and exact certificates for candidates.
//!
//!   (Q)  every polygon has an inscribed square with two NEIGHBOURING corners a, b of
//!        reach(a, b) >= sqrt2 * rho;      tau2 = max over squares and neighbouring ordered pairs
//!        of reach / rho;  (Q) fails for the polygon iff tau2 < sqrt2.
//!   (R)  every polygon has a rho-large cyclic inscribed square;  L as in rlarge.rs
//!        (L = min(Lf, Lb), L < 0 iff no rho-large square in one of the two orientations).
//!
//! Why this program exists: the earlier searches (reachq.rs, rlarge.rs) anneal hot (T0 = 0.02 and
//! 0.08), which melts every start into a round shape; reach2.rs found that a nearly greedy
//! descent from hub polygons goes far below the annealing floor.  Here the temperature is
//! T0 * (1 - t/T) + 1e-5 with T0 = 0.001 by default.
//!
//! FLOATING POINT in `run`: squares from fp::squares, inradius a lower estimate from an
//! explicit inside point (so reach/rho is over-estimated, never under-estimated, by the
//! inradius), simplicity with a margin.  Whenever a value below the alarm level (tau2 < 1.48,
//! L < 0.05) would become the best of its chain, the polygon is rounded to decimals, checked
//! simple EXACTLY and its squares are re-enumerated EXACTLY (sliding families rejected) before
//! the value is accepted.  Nothing printed by `run` is a proof.
//!
//! EXACT in `cert`: polygon as written (rational), simple (exact), squares from the exact
//! enumerator, reach as an exact rational squared distance (maximum over the vertices inside
//! the arc and the end point), inradius enclosed by exact::enclose_rho (lo2 <= rho^2 <= hi2).
//!
//!   greedy gen                               hub starting polygons, "name|poly" lines
//!   greedy eval  "<poly>"                    floating point: tau2, tau_all, L, ...
//!   greedy cert  "<poly>" [name] [eps=1/100000]   exact certificate (tau2, tau over all pairs)
//!   greedy run q|r STARTS OUT secs_per_chain threads wall_secs [nmax=80] [t0=0.001]
//!       chains from every start of STARTS (name|poly); when the list is exhausted, further
//!       chains continue from the best results so far until wall_secs have passed.
//!       One line per finished chain is appended to OUT and flushed.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Zero};
use std::io::Write;
use std::sync::{Arc, Mutex};
use std::time::Instant;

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
/// Inradius, a LOWER estimate: distance of an explicit inside point to the boundary.
fn inradius(v: &[DVec2], g: usize) -> f64 {
    let (lo, hi) = bbox(v);
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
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
        best = best.max(d);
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
    let s = s.trim();
    let s = s.strip_prefix("POLY").unwrap_or(s);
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

// ---------------------------------------------------------------- floating-point evaluation

#[derive(Clone, Copy, Debug)]
struct Ev { nsq: usize, ncyc: usize, rho: f64, lf: f64, lb: f64, tau2: f64, tauall: f64, smax: f64 }
impl Ev { fn l(&self) -> f64 { self.lf.min(self.lb) } }
struct Sq { c: [DVec2; 4], e: [usize; 4], side: f64 }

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
/// reach(a, b) for corners a, b of a square at boundary positions pa, pb
fn reach_fp(v: &[DVec2], pa: f64, pb: f64, a: DVec2, b: DVec2) -> f64 {
    let d = (b - a).length();
    arc_vmax(v, pa, pb, a).max(d).min(arc_vmax(v, pb, pa, a).max(d))
}
fn eval_with(v: &[DVec2], sq: &[Sq], rho: f64) -> Ev {
    let n = v.len();
    let mut e = Ev { nsq: sq.len(), ncyc: 0, rho, lf: -1.0, lb: -1.0, tau2: 0.0, tauall: 0.0, smax: 0.0 };
    for s in sq {
        e.smax = e.smax.max(s.side);
        let p: Vec<f64> = (0..4).map(|j| bpos(v, s.c[j], s.e[j])).collect();
        for a in 0..4 {
            for b in 0..4 {
                if a == b { continue }
                let r = reach_fp(v, p[a], p[b], s.c[a], s.c[b]) / rho;
                e.tauall = e.tauall.max(r);
                if (a + 1) % 4 == b || (b + 1) % 4 == a { e.tau2 = e.tau2.max(r) }
            }
        }
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        e.ncyc += 1;
        let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            tf = tf.min(arc_vmax(v, p[a], p[b], s.c[a]).max(s.side));
            tb = tb.min(arc_vmax(v, p[a], p[b], s.c[b]).max(s.side));
        }
        e.lf = e.lf.max(tf / rho - 1.0);
        e.lb = e.lb.max(tb / rho - 1.0);
    }
    e
}
fn eval_fp(v: &[DVec2], grid: usize) -> Ev {
    let sq: Vec<Sq> = fp::squares(v).into_iter().map(|s| Sq { c: s.c, e: s.e, side: s.side }).collect();
    eval_with(v, &sq, inradius(v, grid))
}
/// squares enumerated exactly on the rounded polygon; None if it is not simple (exact) or has a
/// sliding family of squares.  rho and the reaches are still floating point.
fn eval_exact_squares(v: &[DVec2]) -> Option<(Ev, String)> {
    let text = enc(v);
    let q = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&q) { return None }
    let res = exact::inscribed_squares(&q);
    if !res.families.is_empty() { return None }
    let w = parse(&text);
    let sq: Vec<Sq> = res.squares.iter().map(|s| Sq {
        c: [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1))),
        e: s.edges,
        side: exact::f(&s.side2).sqrt(),
    }).collect();
    Some((eval_with(&w, &sq, inradius(&w, 120)), text))
}
fn line(e: &Ev) -> String {
    format!("tau2 {:.6} tau_all {:.6} L {:+.6} (Lf {:+.6} Lb {:+.6}) squares {} cyclic {} rho {:.6} S/rho {:.4}", e.tau2, e.tauall, e.l(), e.lf, e.lb, e.nsq, e.ncyc, e.rho, e.smax / e.rho)
}

// ---------------------------------------------------------------- exact certificate

fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// largest squared distance from `from` to a vertex strictly inside the forward arc a -> b
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) }
    }
    m
}
/// reach(a, b)^2, exact
fn qreach2(v: &[Pt], pa: &(usize, Q), pb: &(usize, Q), a: &Pt, b: &Pt) -> Q {
    let d = qd2(a, b);
    qarc(v, pa, pb, a).max(d.clone()).min(qarc(v, pb, pa, a).max(d))
}
/// Validation, printed before every certificate of `cert`.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("greedy cert");
    c.library();
    doorways::validate_reach!(c, qpos, qarc);
    // qreach2 itself, same pairs: (3, 0), (4, 0) -> 1; (2, 0), (0, 3/2) -> 25/4
    let (t, r) = (doorways::selfcheck::poly(doorways::selfcheck::TRI345), doorways::selfcheck::rat);
    let (a, b) = ((r(3, 1), r(0, 1)), (r(4, 1), r(0, 1)));
    c.eq("qreach2 on the triangle 3-4-5, a = (3, 0), b = (4, 0)", r(1, 1), qreach2(&t, &qpos(&t, &a, 0), &qpos(&t, &b, 0), &a, &b));
    let (a, b) = ((r(2, 1), r(0, 1)), (r(0, 1), r(3, 2)));
    c.eq("qreach2 on the triangle 3-4-5, a = (2, 0), b = (0, 3/2)", r(25, 4), qreach2(&t, &qpos(&t, &a, 0), &qpos(&t, &b, 2), &a, &b));
    c.finish();
}
fn cert(text: &str, name: &str, eps: &str) {
    validation();
    let v = exact::parse_poly(text).expect("polygon");
    let n = v.len();
    println!("CERT polygon {name}  vertices {n}   (rational arithmetic throughout; decimals are displays)");
    if !exact::is_simple(&v) { println!("NOT SIMPLE (exact)"); println!("VERDICT|{name}|NOT SIMPLE"); return }
    println!("simple: yes (exact)");
    let res = exact::inscribed_squares(&v);
    println!("inscribed squares {}   sliding families {}", res.squares.len(), res.families.len());
    let eps = exact::parse_q(eps).unwrap();
    let lo2 = match exact::enclose_rho(&v, &eps, 60_000_000) { Ok(x) => x, Err(e) => { println!("rho: {e}"); println!("VERDICT|{name}|RHO FAILED"); return } };
    let one_eps = Q::one() + &eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    println!("inradius rho in [{:.9}, {:.9}]  (PROVED: witness and covering)", exact::f(&lo2).sqrt(), exact::f(&hi2).sqrt());
    let (mut m2, mut mall) = (Q::zero(), Q::zero());
    let (mut w2, mut wall) = (String::new(), String::new());
    for (k, s) in res.squares.iter().enumerate() {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
        let (mut s2, mut sall) = (Q::zero(), Q::zero());
        for a in 0..4 {
            for b in 0..4 {
                if a == b { continue }
                let r = qreach2(&v, &p[a], &p[b], &s.corners[a], &s.corners[b]);
                let nb = (a + 1) % 4 == b || (b + 1) % 4 == a;
                if r > sall { sall = r.clone() }
                if nb && r > s2 { s2 = r.clone() }
                if r > mall { mall = r.clone(); wall = format!("square #{k} corners {a}->{b} ({})", if nb { "neighbouring" } else { "opposite" }) }
                if nb && r > m2 { m2 = r.clone(); w2 = format!("square #{k} corners {a}->{b}") }
            }
        }
        println!("  #{k} side {:.9}  largest reach: neighbouring {:.9}  any pair {:.9}", exact::f(&s.side2).sqrt(), exact::f(&s2).sqrt(), exact::f(&sall).sqrt());
    }
    let rlo = exact::f(&lo2).sqrt();
    let rhi = exact::f(&hi2).sqrt();
    let two = Q::from_integer(2.into());
    let four = Q::from_integer(4.into());
    println!("largest reach, neighbouring corners: {:.9} at {w2};  tau2 in [{:.6}, {:.6}]", exact::f(&m2).sqrt(), exact::f(&m2).sqrt() / rhi, exact::f(&m2).sqrt() / rlo);
    println!("largest reach, any two corners:      {:.9} at {wall};  tau_all in [{:.6}, {:.6}]", exact::f(&mall).sqrt(), exact::f(&mall).sqrt() / rhi, exact::f(&mall).sqrt() / rlo);
    let complete = res.families.is_empty();
    // exact comparisons of squared quantities
    let q_fails = complete && m2 < &two * &lo2;
    let q_holds = m2 >= &two * &hi2;
    let t_fails = complete && mall < &four * &lo2;
    let t_holds = mall >= &four * &hi2;
    let nl_holds = m2 >= hi2;
    let word = |f: bool, h: bool| if f { "FAILS (proved)" } else if h { "HOLDS (proved)" } else if !complete { "not decided (sliding families: list of squares incomplete)" } else { "UNDECIDED (within the rho enclosure)" };
    println!("(Q)  a neighbouring pair of reach >= sqrt2 rho: {}", word(q_fails, q_holds));
    println!("(T2) a pair of corners of reach >= 2 rho:      {}", word(t_fails, t_holds));
    println!("(N)  a neighbouring pair of reach >= rho (a non-local square): {}", if nl_holds { "HOLDS (proved)" } else { "not proved here" });
    println!("VERDICT|{name}|{n}|squares {}|families {}|tau2 <= {:.6}|tau_all <= {:.6}|Q {}|T2 {}", res.squares.len(), res.families.len(), exact::f(&m2).sqrt() / rlo, exact::f(&mall).sqrt() / rlo,
        if q_fails { "FAILS" } else if q_holds { "HOLDS" } else { "?" }, if t_fails { "FAILS" } else if t_holds { "HOLDS" } else { "?" });
}

// ---------------------------------------------------------------- descent

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}
fn mutate(v: &[DVec2], r: &mut Rng, size: f64, nmax: usize) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let scale = size * 0.1 * (0.0002f64).powf(r.f());
    let kind = r.f();
    if kind < 0.80 || (kind < 0.90 && n >= nmax) {
        let i = r.below(n);
        let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
        let d = DVec2::new(r.sym(), r.sym()) * scale;
        for j in 0..k { t[(i + j) % n] += d }
    } else if kind < 0.90 {
        let i = r.below(n);
        let (a, b) = (v[i], v[(i + 1) % n]);
        let nrm = DVec2::new(-(b - a).y, (b - a).x).normalize();
        t.insert(i + 1, a + (b - a) * (0.15 + 0.7 * r.f()) + nrm * r.sym() * scale);
    } else if n > 5 {
        t.remove(r.below(n));
    }
    t
}
#[derive(Clone, Copy, PartialEq)]
enum Obj { Q, R }
fn score(o: Obj, e: &Ev) -> f64 { match o { Obj::Q => e.tau2, Obj::R => e.l() } }
fn alarm(o: Obj) -> f64 { match o { Obj::Q => 1.48, Obj::R => 0.05 } }
fn value(v: &[DVec2]) -> Option<Ev> {
    if !well_simple(v, 2e-4) { return None }
    let e = eval_fp(v, 40);
    if e.rho <= 0.0 || e.nsq == 0 || !e.l().is_finite() { return None }
    Some(e)
}
struct Out { f0: f64, best: f64, ev: Ev, text: String, evals: u64, exact_sq: bool, rejected: u64 }
fn descend(o: Obj, start: &[DVec2], secs: f64, seed: u64, nmax: usize, t0: f64) -> Option<Out> {
    let mut r = Rng::new(seed);
    let clock = Instant::now();
    let e0 = value(start)?;
    let (mut cur, mut fcur) = (start.to_vec(), score(o, &e0));
    let mut out = Out { f0: fcur, best: fcur, ev: e0, text: enc(start), evals: 0, exact_sq: false, rejected: 0 };
    let mut best = cur.clone();
    let mut stale = 0u64;
    loop {
        let el = clock.elapsed().as_secs_f64();
        if el > secs { break }
        let temp = t0 * (1.0 - el / secs) + 1e-5;
        for _ in 0..20 {
            let (lo, hi) = bbox(&cur);
            let cand = mutate(&cur, &mut r, (hi - lo).max_element(), nmax.max(start.len()));
            let Some(mut ev) = value(&cand) else { continue };
            out.evals += 1;
            let mut fc = score(o, &ev);
            let mut text = None;
            if fc < out.best {
                // finer inradius before a value may become the best of the chain
                let e2 = eval_fp(&cand, 100);
                ev = e2;
                fc = score(o, &ev);
                if fc < out.best && fc < alarm(o) {
                    match eval_exact_squares(&cand) {
                        Some((ex, tx)) => { fc = score(o, &ex); ev = ex; text = Some(tx); }
                        None => { out.rejected += 1; continue }
                    }
                }
            }
            stale += 1;
            if fc <= fcur || r.f() < ((fcur - fc) / temp).exp() {
                cur = cand;
                fcur = fc;
                if fc < out.best {
                    out.best = fc;
                    best = cur.clone();
                    out.ev = ev;
                    out.exact_sq = text.is_some();
                    out.text = text.unwrap_or_else(|| enc(&best));
                    stale = 0;
                }
            }
            if stale > 20_000 { cur = best.clone(); fcur = out.best; stale = 0; }
        }
    }
    Some(out)
}

fn family(path: &str, m: f64) -> Vec<DVec2> {
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| {
        let t: Vec<f64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        DVec2::new(m * t[0] + t[2], m * t[1] + t[3])
    }).collect()
}
/// k round rooms of radius 1 round a small hub: room centres at distance d from the origin,
/// each room an arc of m vertices open towards the origin by the half-angle al, hub corners at
/// radius h on the bisectors; jitter breaks the symmetry.
fn flower(k: usize, d: f64, al: f64, h: f64, m: usize, jit: f64, seed: u64) -> Vec<DVec2> {
    let mut r = Rng::new(seed);
    let mut v = Vec::new();
    for i in 0..k {
        let th = std::f64::consts::TAU * i as f64 / k as f64;
        let c = DVec2::new(th.cos(), th.sin()) * d;
        let rad = 1.0 + jit * r.sym();
        for j in 0..m {
            let phi = th - (std::f64::consts::PI - al) + 2.0 * (std::f64::consts::PI - al) * j as f64 / (m - 1) as f64;
            v.push(c + DVec2::new(phi.cos(), phi.sin()) * rad * (1.0 + 0.3 * jit * r.sym()));
        }
        let b = th + std::f64::consts::PI / k as f64;
        v.push(DVec2::new(b.cos(), b.sin()) * h * (1.0 + jit * r.sym()));
    }
    v
}
fn gen_starts() {
    let mut out: Vec<(String, Vec<DVec2>)> = Vec::new();
    let mut s = 1u64;
    for k in [4usize, 5] {
        let dmin = 1.0 / (std::f64::consts::PI / k as f64).sin();
        for dd in [1.08, 1.2] {
            for al in [0.25f64, 0.4, 0.6] {
                for hf in [0.5, 0.8] {
                    let d = dmin * dd;
                    // the door ends are at distance about d - cos(al) from the origin
                    let h = (d - al.cos()) * hf;
                    let v = flower(k, d, al, h, 9, 0.04, s);
                    s += 1;
                    out.push((format!("flower{k}_d{dd}_a{al}_h{hf}"), v));
                }
            }
        }
    }
    for (name, v) in out {
        match value(&v) {
            Some(_) => println!("{name}|{}", enc(&v)),
            None => eprintln!("skipped {name}"),
        }
    }
}

fn run(a: &[String]) {
    let o = if a[2] == "q" { Obj::Q } else { Obj::R };
    let text = std::fs::read_to_string(&a[3]).unwrap();
    let outfile = a[4].clone();
    let secs: f64 = a[5].parse().unwrap();
    let threads: usize = a[6].parse().unwrap();
    let wall: f64 = a[7].parse().unwrap();
    let nmax: usize = a.get(8).map_or(80, |t| t.parse().unwrap());
    let t0: f64 = a.get(9).map_or(0.001, |t| t.parse().unwrap());
    let mut jobs: Vec<(String, Vec<DVec2>)> = Vec::new();
    for l in text.lines() {
        if let Some((name, poly)) = l.split_once('|') { jobs.push((name.trim().to_string(), parse(poly))) }
    }
    jobs.reverse();
    let state = Arc::new(Mutex::new((jobs, Vec::<(f64, String, String)>::new(), 0u64)));
    let outf = Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&outfile).unwrap()));
    let clock = Instant::now();
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (state, outf) = (state.clone(), outf.clone());
        hs.push(std::thread::spawn(move || loop {
            if clock.elapsed().as_secs_f64() > wall { break }
            let (name, v, seed) = {
                let mut st = state.lock().unwrap();
                st.2 += 1;
                let seed = st.2;
                if let Some((n, v)) = st.0.pop() { (n, v, seed) } else {
                    // continue from one of the three best results so far
                    if st.1.is_empty() { break }
                    st.1.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
                    let k = (seed as usize) % st.1.len().min(3);
                    let (_, n, p) = st.1[k].clone();
                    (format!("{}+", n.trim_end_matches('+')), parse(&p), seed)
                }
            };
            let left = wall - clock.elapsed().as_secs_f64();
            let Some(res) = descend(o, &v, secs.min(left.max(30.0)), seed * 7919 + 13, nmax, t0) else {
                let mut f = outf.lock().unwrap();
                writeln!(f, "SKIP {name} (start not admissible)").unwrap();
                f.flush().unwrap();
                continue;
            };
            {
                let mut f = outf.lock().unwrap();
                writeln!(f, "CHAIN {} {name} seed {seed} start {:.6} best {:.6} n {} evals {} exact_squares {} rejected {} | {} | {}",
                    if o == Obj::Q { "Q" } else { "R" }, res.f0, res.best, parse(&res.text).len(), res.evals, res.exact_sq, res.rejected, line(&res.ev), res.text).unwrap();
                f.flush().unwrap();
            }
            state.lock().unwrap().1.push((res.best, name, res.text));
        }));
    }
    for h in hs { h.join().unwrap() }
    println!("done after {:.0} s, results in {outfile}", clock.elapsed().as_secs_f64());
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("gen") => gen_starts(),
        Some("eval") => {
            let v = parse(&a[2]);
            println!("FLOATING POINT  n {}  simple-with-margin {}  {}", v.len(), well_simple(&v, 2e-4), line(&eval_fp(&v, 160)));
            if let Some((e, _)) = eval_exact_squares(&v) { println!("exact squares, float reach and rho:  {}", line(&e)) } else { println!("exact squares: not simple or sliding family") }
        }
        Some("cert") => cert(&a[2], a.get(3).map_or("polygon", |s| s.as_str()), a.get(4).map_or("1/100000", |s| s.as_str())),
        Some("fam") => println!("{}", enc(&family(&a[2], a[3].parse().unwrap()))),
        Some("run") => run(&a),
        _ => eprintln!("see the header of greedy.rs"),
    }
}
