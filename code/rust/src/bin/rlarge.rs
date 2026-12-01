//! Adversarial search against statement (R): "every simple polygon has a rho-LARGE inscribed
//! square with corners in cyclic order" (gap draft, Lemma nb:S and the subsection "What remains").
//!
//! Definitions.  A cyclic square has corners y0 < y1 < y2 < y3 in boundary order.  T_i is the
//! boundary arc from y_i forward through y_{i+1}, y_{i+2} to y_{i+3}; G_i is the rest.
//!   forward orientation:  theta_f = min_i max_{x in T_i} |x - y_i|       (disc about the first point)
//!   backward orientation: theta_b = min_i max_{x in T_i} |x - y_{i+3}|   (disc about the last point)
//! The square is r-large (forward) iff no T_i lies in the OPEN disc B(y_i, r), i.e. iff
//! theta_f >= r; likewise backward.  The maximum over a polygonal arc is attained at a polygon
//! vertex inside the arc or at its end point, where the distance is the side s.
//!   Lf = max over cyclic squares of theta_f / rho - 1,   Lb likewise,   L = min(Lf, Lb).
//! (R) fails for the polygon (in one of the two orientations) iff L < 0.
//!   L2 = max over cyclic squares of min(theta_f, theta_b) / rho - 1     (R2: one square, both ways)
//!   NL = max over ALL squares and neighbouring corners a, b of max(reach(a,b), reach(b,a))/rho - 1,
//!        reach(a,b) = min over the two arcs between a and b of the largest distance from a
//!        (NL >= 0 iff some square is non-local: the sharp conjecture for the polygon).
//!
//! Modes
//!   rlarge eval  "<poly>"                 floating-point report (squares from fp::squares)
//!   rlarge check "<poly>" [name]          EXACT: squares, thresholds and reaches in rational
//!                                         arithmetic, rho enclosed by exact::enclose_rho
//!   rlarge screen FILE [threads]          one line per polygon of FILE (name|poly or name<TAB>..<TAB>poly)
//!   rlarge gen [HUB ROOMS]                prints designed and random starting polygons (name|poly);
//!                                         family files data/hub16.txt, data/rooms13.txt (run from
//!                                         the directory code/) unless given
//!   rlarge run FILE OUT secs threads seed [nmax]   annealing on L from every start in FILE
//!
//! In `run` the proposals are evaluated with the floating-point enumerator; whenever a value
//! below 0.05 would become the best of its chain, the squares are re-enumerated EXACTLY
//! (rational arithmetic, polygon rounded to 7 significant decimals of its diameter) and the value
//! recomputed from the exact list; polygons with sliding families of squares are rejected at that
//! point.  rho in `run` is a floating-point lower estimate; `check` proves the final claim.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Zero};
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// ------------------------------------------------------------------ small helpers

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
/// Inradius, a lower estimate: grid, then pattern search from the best few points.
fn inradius(v: &[DVec2]) -> f64 {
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
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-8 * (hi - lo).max_element() {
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
/// Simple, and not close to touching itself: every vertex keeps distance >= tol * size from
/// every non-adjacent edge, and every edge has length >= tol * size.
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
/// Decimal text with about 7 significant decimals of the size of the polygon.
fn enc(v: &[DVec2]) -> String {
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element().max(1e-300);
    let dec = (7.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
    v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";")
}

// ------------------------------------------------------------------ floating-point evaluation

#[derive(Clone, Copy, Debug)]
struct Ev { nsq: usize, ncyc: usize, rho: f64, lf: f64, lb: f64, l2: f64, nl: f64, nf: usize, nb: usize, smax: f64 }
impl Ev { fn l(&self) -> f64 { self.lf.min(self.lb) } }

struct Sq { c: [DVec2; 4], e: [usize; 4], side: f64 }

fn bpos(v: &[DVec2], c: DVec2, e: usize) -> f64 {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    let t = ((c - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    if t >= 1.0 { ((e + 1) % n) as f64 } else { e as f64 + t }
}
fn fwd(a: f64, b: f64, n: usize) -> f64 { let d = b - a; if d < 0.0 { d + n as f64 } else { d } }
/// Largest distance from `from` to a polygon vertex strictly inside the forward arc a -> b.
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
/// (theta_f, theta_b) of a cyclic square, None if the corners are crossed; and the largest
/// reach over the four neighbouring pairs.
fn thresholds(v: &[DVec2], s: &Sq) -> (Option<(f64, f64)>, f64) {
    let n = v.len();
    let p: Vec<f64> = (0..4).map(|j| bpos(v, s.c[j], s.e[j])).collect();
    let mut reach = 0.0f64;
    for j in 0..4 {
        let (a, b) = (j, (j + 1) % 4);
        let rab = arc_vmax(v, p[a], p[b], s.c[a]).max(s.side).min(arc_vmax(v, p[b], p[a], s.c[a]).max(s.side));
        let rba = arc_vmax(v, p[a], p[b], s.c[b]).max(s.side).min(arc_vmax(v, p[b], p[a], s.c[b]).max(s.side));
        reach = reach.max(rab).max(rba);
    }
    let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
    let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { return (None, reach) };
    let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
    for i in 0..4 {
        let (a, b) = (y[i], y[(i + 3) % 4]);
        tf = tf.min(arc_vmax(v, p[a], p[b], s.c[a]).max(s.side));
        tb = tb.min(arc_vmax(v, p[a], p[b], s.c[b]).max(s.side));
    }
    (Some((tf, tb)), reach)
}
fn eval_with(v: &[DVec2], sq: &[Sq], rho: f64) -> Ev {
    let mut e = Ev { nsq: sq.len(), ncyc: 0, rho, lf: -1.0, lb: -1.0, l2: -1.0, nl: -1.0, nf: 0, nb: 0, smax: 0.0 };
    for s in sq {
        e.smax = e.smax.max(s.side);
        let (t, reach) = thresholds(v, s);
        e.nl = e.nl.max(reach.max(s.side) / rho - 1.0);
        if let Some((tf, tb)) = t {
            e.ncyc += 1;
            e.lf = e.lf.max(tf / rho - 1.0);
            e.lb = e.lb.max(tb / rho - 1.0);
            e.l2 = e.l2.max(tf.min(tb) / rho - 1.0);
            if tf >= rho { e.nf += 1 }
            if tb >= rho { e.nb += 1 }
        }
    }
    e
}
fn eval_fp(v: &[DVec2]) -> Ev {
    let sq: Vec<Sq> = fp::squares(v).into_iter().map(|s| Sq { c: s.c, e: s.e, side: s.side }).collect();
    eval_with(v, &sq, inradius(v))
}
/// The same with the squares enumerated exactly on the rounded polygon; None if the rounded
/// polygon is not simple or has a sliding family of squares.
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
    Some((eval_with(&w, &sq, inradius(&w)), text))
}
fn line(e: &Ev) -> String {
    format!("L {:+.6} (Lf {:+.6} Lb {:+.6})  L2 {:+.6}  NL {:+.6}  squares {} cyclic {} large f/b {}/{}  rho {:.6}  S/rho {:.4}",
        e.l(), e.lf, e.lb, e.l2, e.nl, e.nsq, e.ncyc, e.nf, e.nb, e.rho, e.smax / e.rho)
}

// ------------------------------------------------------------------ exact check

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
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b.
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
/// Validation, printed before every report of `check`.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("rlarge check");
    c.library();
    doorways::validate_reach!(c, qpos, qarc);
    c.finish();
}
fn check(text: &str, name: &str) {
    validation();
    let v = exact::parse_poly(text).expect("polygon");
    let n = v.len();
    println!("polygon {name}  vertices {n}");
    if !exact::is_simple(&v) { println!("NOT SIMPLE"); println!("VERDICT|{name}|NOT SIMPLE"); return }
    let res = exact::inscribed_squares(&v);
    println!("inscribed squares {}   sliding families {}", res.squares.len(), res.families.len());
    let eps = exact::parse_q("1/10000000").unwrap();
    let lo2 = match exact::enclose_rho(&v, &eps, 40_000_000) { Ok(x) => x, Err(e) => { println!("rho: {e}"); println!("VERDICT|{name}|RHO FAILED"); return } };
    let one_eps = Q::one() + &eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    println!("inradius rho in [{:.9}, {:.9}]  (PROVED: witness and covering)", exact::f(&lo2).sqrt(), exact::f(&hi2).sqrt());
    // status of a squared threshold against rho: +1 proved >= rho, -1 proved < rho, 0 undecided
    let st = |t2: &Q| if t2 >= &hi2 { 1 } else if t2 < &lo2 { -1 } else { 0 };
    let word = |s: i32| match s { 1 => "LARGE", -1 => "small", _ => "UNDECIDED" };
    let (mut best_f, mut best_b, mut best_2, mut best_nl) = (-1, -1, -1, -1);
    let (mut cyc, mut nf, mut nb) = (0, 0, 0);
    let (mut mf, mut mb, mut mnl) = (Q::zero(), Q::zero(), Q::zero());
    for (k, s) in res.squares.iter().enumerate() {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
        let mut reach = Q::zero();
        for j in 0..4 {
            let (a, b) = (j, (j + 1) % 4);
            let rab = qarc(&v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone()).min(qarc(&v, &p[b], &p[a], &s.corners[a]).max(s.side2.clone()));
            let rba = qarc(&v, &p[a], &p[b], &s.corners[b]).max(s.side2.clone()).min(qarc(&v, &p[b], &p[a], &s.corners[b]).max(s.side2.clone()));
            reach = reach.max(rab).max(rba);
        }
        best_nl = best_nl.max(st(&reach));
        mnl = mnl.max(reach.clone());
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else {
            println!("  #{k} side {:.9}  CROSSED  largest neighbour reach {:.9} ({})", exact::f(&s.side2).sqrt(), exact::f(&reach).sqrt(), if st(&reach) == 1 { "non-local" } else if st(&reach) == -1 { "local" } else { "UNDECIDED" });
            continue;
        };
        cyc += 1;
        let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let rf = qarc(&v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone());
            let rb = qarc(&v, &p[a], &p[b], &s.corners[b]).max(s.side2.clone());
            tf = Some(match tf { Some(x) => x.min(rf), None => rf });
            tb = Some(match tb { Some(x) => x.min(rb), None => rb });
        }
        let (tf, tb) = (tf.unwrap(), tb.unwrap());
        let (sf, sb) = (st(&tf), st(&tb));
        if sf == 1 { nf += 1 }
        if sb == 1 { nb += 1 }
        best_f = best_f.max(sf);
        best_b = best_b.max(sb);
        best_2 = best_2.max(sf.min(sb));
        mf = mf.max(tf.clone());
        mb = mb.max(tb.clone());
        println!("  #{k} side {:.9}  cyclic  theta_f {:.9} ({})  theta_b {:.9} ({})  largest neighbour reach {:.9} ({})  edges {:?}",
            exact::f(&s.side2).sqrt(), exact::f(&tf).sqrt(), word(sf), exact::f(&tb).sqrt(), word(sb), exact::f(&reach).sqrt(),
            if st(&reach) == 1 { "non-local" } else if st(&reach) == -1 { "local" } else { "UNDECIDED" }, s.edges);
    }
    let rho = exact::f(&lo2).sqrt();
    println!("cyclic squares {cyc}   rho-large forward {nf}   backward {nb}");
    println!("Lf {:+.9}  Lb {:+.9}  NL {:+.9}  (max threshold / rho_lo - 1)", exact::f(&mf).sqrt() / rho - 1.0, exact::f(&mb).sqrt() / rho - 1.0, exact::f(&mnl).sqrt() / rho - 1.0);
    let complete = res.families.is_empty();
    let v3 = |b: i32, what: &str| if b == 1 { format!("{what} HOLDS (proved)") } else if b == 0 { format!("{what} UNDECIDED (threshold within the rho enclosure)") } else if complete { format!("{what} FAILS (proved: complete list of squares, all below rho_lo)") } else { format!("{what} not shown (sliding families: list incomplete)") };
    println!("{}", v3(best_f, "(R) forward"));
    println!("{}", v3(best_b, "(R) backward"));
    println!("{}", v3(best_2, "(R2) one square large both ways"));
    println!("{}", v3(best_nl, "(N) a non-local square"));
    println!("VERDICT|{name}|{n}|squares {}|families {}|cyclic {cyc}|Rf {best_f}|Rb {best_b}|R2 {best_2}|N {best_nl}", res.squares.len(), res.families.len());
}

// ------------------------------------------------------------------ search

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
    let scale = size * 0.25 * (0.0004f64).powf(r.f());
    let kind = r.f();
    if kind < 0.72 || (kind < 0.86 && n >= nmax) {
        let i = r.below(n);
        let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
        let d = DVec2::new(r.sym(), r.sym()) * scale;
        for j in 0..k { t[(i + j) % n] += d }
    } else if kind < 0.86 {
        let i = r.below(n);
        let (a, b) = (v[i], v[(i + 1) % n]);
        let nrm = DVec2::new(-(b - a).y, (b - a).x).normalize();
        t.insert(i + 1, a + (b - a) * (0.15 + 0.7 * r.f()) + nrm * r.sym() * scale);
    } else if n > 5 {
        t.remove(r.below(n));
    }
    t
}
fn value(v: &[DVec2]) -> Option<Ev> {
    if !well_simple(v, 2e-4) { return None }
    let e = eval_fp(v);
    if e.rho <= 0.0 || !e.l().is_finite() { return None }
    Some(e)
}
struct Out { name: String, n0: usize, l0: f64, best: f64, ev: Option<Ev>, text: String, evals: u64, confirmed: bool, rejected: u64 }

fn anneal(name: &str, start: &[DVec2], secs: f64, seed: u64, nmax: usize) -> Out {
    let mut r = Rng::new(seed);
    let t0 = Instant::now();
    let mut out = Out { name: name.to_string(), n0: start.len(), l0: f64::NAN, best: f64::INFINITY, ev: None, text: enc(start), evals: 0, confirmed: false, rejected: 0 };
    let Some(e0) = value(start) else { return out };
    out.l0 = e0.l();
    let (mut cur, mut fcur) = (start.to_vec(), e0.l());
    let (mut best, mut fbest) = (cur.clone(), fcur);
    out.best = fbest;
    out.ev = Some(e0);
    let mut stale = 0u64;
    loop {
        let el = t0.elapsed().as_secs_f64();
        if el > secs { break }
        let temp = 0.08 * (0.002f64 / 0.08).powf(el / secs);
        for _ in 0..40 {
            let (lo, hi) = bbox(&cur);
            let cand = mutate(&cur, &mut r, (hi - lo).max_element(), nmax.max(start.len()));
            let Some(e) = value(&cand) else { continue };
            out.evals += 1;
            let mut fc = e.l();
            let mut ev = e;
            let mut text = None;
            if fc < fbest && fc < 0.05 {
                // exact re-enumeration before a small value may become the best of the chain
                match eval_exact_squares(&cand) {
                    Some((ex, tx)) => { fc = ex.l(); ev = ex; text = Some(tx); }
                    None => { out.rejected += 1; continue }
                }
            }
            stale += 1;
            if fc <= fcur || r.f() < ((fcur - fc) / temp).exp() {
                cur = cand;
                fcur = fc;
                if fc < fbest {
                    fbest = fc;
                    best = cur.clone();
                    out.best = fc;
                    out.ev = Some(ev);
                    out.confirmed = text.is_some();
                    out.text = text.unwrap_or_else(|| enc(&best));
                    stale = 0;
                }
            }
            if stale > 30_000 { cur = best.clone(); fcur = fbest; stale = 0; }
        }
    }
    out
}

fn read_starts(file: &str) -> Vec<(String, Vec<DVec2>)> {
    let text = std::fs::read_to_string(file).expect("starts file");
    let mut out = Vec::new();
    for l in text.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        let (name, poly) = if let Some((a, b)) = l.rsplit_once('\t') { (a.replace('\t', " "), b) } else if let Some((a, b)) = l.rsplit_once('|') { (a.to_string(), b) } else { (format!("line{}", out.len()), l) };
        if !poly.contains(';') { continue }
        out.push((name, parse(poly)));
    }
    out
}

fn run(file: &str, outdir: &str, secs: f64, threads: usize, seed: u64, nmax: usize) {
    let starts = read_starts(file);
    std::fs::create_dir_all(outdir).unwrap();
    let next = AtomicUsize::new(0);
    let total = AtomicU64::new(0);
    let log = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/runs.tsv")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= starts.len() { break }
                let (name, v) = &starts[i];
                let o = anneal(name, v, secs, seed.wrapping_add(i as u64 * 7919), nmax);
                total.fetch_add(o.evals, Ordering::SeqCst);
                let e = o.ev;
                let mut f = log.lock().unwrap();
                writeln!(f, "{}\t{}\t{:+.6}\t{:+.6}\t{}\t{}\t{}\t{}\t{}\t{}",
                    o.name, o.n0, o.l0, o.best, if o.confirmed { "exact-squares" } else { "float" }, o.evals, o.rejected,
                    e.map(|e| line(&e)).unwrap_or_default(), o.text.split(';').count(), o.text).unwrap();
                f.flush().unwrap();
            });
        }
    });
    println!("starts {}  evaluations {}", starts.len(), total.load(Ordering::SeqCst));
}

fn screen(file: &str, threads: usize) {
    let starts = read_starts(file);
    let next = AtomicUsize::new(0);
    let rows = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= starts.len() { break }
                let (name, v) = &starts[i];
                let row = match value(v) { Some(e) => format!("{:+.6}\t{}\t{}\t{}\t{}", e.l(), name, v.len(), line(&e), enc(v)), None => format!("nan\t{}\t{}\tnot simple or degenerate\t{}", name, v.len(), enc(v)) };
                rows.lock().unwrap().push(row);
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort_by(|a, b| {
        let k = |s: &String| s.split('\t').next().unwrap().parse::<f64>().unwrap_or(f64::INFINITY);
        let (x, y) = (k(a), k(b));
        (if x.is_nan() { f64::INFINITY } else { x }).partial_cmp(&(if y.is_nan() { f64::INFINITY } else { y })).unwrap()
    });
    for r in rows { println!("{r}") }
}

// ------------------------------------------------------------------ designed starts

fn pol(r: f64, t: f64) -> DVec2 { DVec2::new(r * t.cos(), r * t.sin()) }
fn family(path: &str, m: f64) -> Vec<DVec2> {
    std::fs::read_to_string(path).expect("family file").lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| {
        let x: Vec<f64> = l.split_whitespace().map(|t| t.parse().unwrap()).collect();
        DVec2::new(m * x[0] + x[2], m * x[1] + x[3])
    }).collect()
}
/// Regular k-gon body of radius 1 (counter-clockwise) with keyhole pockets on chosen edges:
/// (edge, neck width, neck length, chamber radius, chamber sides).
fn pockets(k: usize, rot: f64, pk: &[(usize, f64, f64, f64, usize)]) -> Vec<DVec2> {
    let body: Vec<DVec2> = (0..k).map(|i| pol(1.0, rot + std::f64::consts::TAU * i as f64 / k as f64)).collect();
    let mut out = Vec::new();
    for i in 0..k {
        out.push(body[i]);
        for &(e, w, d, c, m) in pk.iter().filter(|p| p.0 == i) {
            let _ = e;
            let (a, b) = (body[i], body[(i + 1) % k]);
            let u = (b - a).normalize();
            let nrm = DVec2::new(u.y, -u.x); // outward for a counter-clockwise body
            let mid = (a + b) * 0.5;
            let delta = (w * 0.5 / c).asin();
            let cen = mid + nrm * (d + c * delta.cos());
            // local angles measured from -nrm; the chamber is traversed the long way round
            let pt = |ang: f64| cen + u * (c * ang.sin()) - nrm * (c * ang.cos());
            out.push(mid - u * (w * 0.5));
            for j in 0..=m {
                let ang = -delta - (std::f64::consts::TAU - 2.0 * delta) * j as f64 / m as f64;
                out.push(pt(ang));
            }
            out.push(mid + u * (w * 0.5));
        }
    }
    out
}
fn gen_starts() {
    let mut r = Rng::new(20261130);
    let emit = |name: String, v: Vec<DVec2>| { if well_simple(&v, 2e-4) { println!("{name}|{}", enc(&v)) } };
    // family files: copies in data/ (the program is run from the repository
    // directory); `rlarge gen HUB ROOMS` overrides the two paths
    let a: Vec<String> = std::env::args().collect();
    let hub = a.get(2).map_or("data/hub16.txt", |s| s.as_str());
    let rooms = a.get(3).map_or("data/rooms13.txt", |s| s.as_str());
    for m in [3.0, 8.0, 20.0, 135.0] { emit(format!("H({m})"), family(hub, m)) }
    for m in [5.0, 15.0, 40.0] { emit(format!("P({m})"), family(rooms, m)) }
    // random star-shaped polygons
    for n in [6usize, 7, 8, 9, 10, 12, 14, 16, 20, 24, 30, 40] {
        for rep in 0..3 {
            let v: Vec<DVec2> = (0..n).map(|i| pol(0.35 + 0.65 * r.f(), std::f64::consts::TAU * (i as f64 + 0.6 * r.sym() * 0.5) / n as f64)).collect();
            emit(format!("random star n={n} #{rep}"), v);
        }
    }
    // spiky stars: deep reflex vertices
    for n in [5usize, 6, 8, 11] {
        for (k, inner) in [0.15, 0.3, 0.5].iter().enumerate() {
            let v: Vec<DVec2> = (0..2 * n).map(|i| pol(if i % 2 == 0 { 1.0 + 0.2 * r.sym() } else { *inner * (1.0 + 0.3 * r.sym()) }, std::f64::consts::PI * i as f64 / n as f64)).collect();
            emit(format!("spiky star n={n} inner {k}"), v);
        }
    }
    // spiral bands
    for (turns, wd) in [(1.5, 0.25), (2.0, 0.18), (2.5, 0.12)] {
        let m = (turns * 14.0) as usize;
        let mut outer = Vec::new();
        let mut inner = Vec::new();
        for i in 0..=m {
            let t = std::f64::consts::TAU * turns * i as f64 / m as f64;
            let rad = 0.25 + 0.3 * t / std::f64::consts::TAU;
            outer.push(pol(rad + wd * 0.5, t));
            inner.push(pol(rad - wd * 0.5, t));
        }
        inner.reverse();
        outer.extend(inner);
        emit(format!("spiral turns {turns} width {wd}"), outer);
    }
    // combs
    for (teeth, tw, th) in [(3usize, 0.5, 2.0), (4, 0.35, 1.5), (6, 0.3, 3.0)] {
        let mut v = vec![DVec2::new(0.0, -0.6), DVec2::new(teeth as f64, -0.6)];
        for i in (0..teeth).rev() {
            let x = i as f64 + 0.5;
            v.push(DVec2::new(x + tw * 0.5 + 0.07 * r.sym(), 0.0));
            v.push(DVec2::new(x + tw * 0.5 + 0.07 * r.sym(), th * (1.0 + 0.2 * r.sym())));
            v.push(DVec2::new(x - tw * 0.5 + 0.07 * r.sym(), th * (1.0 + 0.2 * r.sym())));
            v.push(DVec2::new(x - tw * 0.5 + 0.07 * r.sym(), 0.0));
        }
        emit(format!("comb teeth {teeth}"), v);
    }
    // body with keyhole pockets: chamber radius below, near and above the inradius of the body
    for k in [5usize, 7, 12] {
        for c in [0.25, 0.5, 0.8] {
            for np in [1usize, 2, 3, 5] {
                if np > k { continue }
                let pk: Vec<(usize, f64, f64, f64, usize)> = (0..np).map(|j| (j * k / np, 0.06 + 0.1 * r.f(), 0.05 + 0.2 * r.f(), c * (0.8 + 0.4 * r.f()) * (std::f64::consts::PI / k as f64).cos() * 0.5, 7 + r.below(4))).collect();
                // chamber radius is capped by half the side so that neighbouring pockets do not meet
                let side = 2.0 * (std::f64::consts::PI / k as f64).sin();
                let pk: Vec<_> = pk.into_iter().map(|(e, w, d, c, m)| (e, w.min(side * 0.3), d, c, m)).collect();
                emit(format!("pockets body {k} chamber {c} count {np}"), pockets(k, 0.1 * r.f(), &pk));
            }
        }
    }
    // pocket chain: chambers in a row joined by short necks (a string of beads), sizes varied
    for (beads, ratio) in [(3usize, 1.0), (4, 0.7), (5, 1.3), (3, 0.4)] {
        let mut top = Vec::new();
        let mut bot = Vec::new();
        let mut x = 0.0;
        let mut rad = 1.0;
        for b in 0..beads {
            let m = 6;
            for j in 1..m {
                let a = std::f64::consts::PI * j as f64 / m as f64;
                top.push(DVec2::new(x + rad - rad * a.cos(), rad * a.sin() * (1.0 + 0.1 * r.sym())));
                bot.push(DVec2::new(x + rad - rad * a.cos(), -rad * a.sin() * (1.0 + 0.1 * r.sym())));
            }
            x += 2.0 * rad;
            if b + 1 < beads {
                let nw = 0.12 * rad;
                top.push(DVec2::new(x - 0.05 * rad, nw));
                top.push(DVec2::new(x + 0.25 * rad, nw));
                bot.push(DVec2::new(x - 0.05 * rad, -nw));
                bot.push(DVec2::new(x + 0.25 * rad, -nw));
                x += 0.2 * rad;
                rad *= ratio;
            }
        }
        let mut v = vec![DVec2::new(0.0, 0.0)];
        v.extend(top);
        v.push(DVec2::new(x, 0.0));
        bot.reverse();
        v.extend(bot);
        emit(format!("bead chain {beads} ratio {ratio}"), v);
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("eval") => {
            let v = parse(&a[2]);
            if !well_simple(&v, 1e-9) { println!("not simple"); return }
            println!("float squares:  {}", line(&eval_fp(&v)));
            match eval_exact_squares(&v) { Some((e, _)) => println!("exact squares:  {}", line(&e)), None => println!("exact squares:  not simple after rounding, or sliding families") }
        }
        Some("check") => check(&a[2], a.get(3).map(|s| s.as_str()).unwrap_or("polygon")),
        Some("screen") => screen(&a[2], a.get(3).and_then(|s| s.parse().ok()).unwrap_or(8)),
        Some("gen") => gen_starts(),
        Some("run") => run(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a.get(7).and_then(|s| s.parse().ok()).unwrap_or(44)),
        _ => eprintln!("usage: rlarge eval|check \"<poly>\" | screen FILE [threads] | gen | run FILE OUT secs threads seed [nmax]"),
    }
}
