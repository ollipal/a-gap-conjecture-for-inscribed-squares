//! depthg: test of the statement (DC_g): "some cyclic inscribed square contains, in its closed
//! region, a point at distance >= kappa * g from the polygon" (g the gap).
//!
//! For a polygon: the inscribed squares come from the exact enumerator; for each cyclic square Q
//! the number delta(Q) = max over the closed square of the distance to the polygon is found by
//! branch and bound in floating point (the distance is 1-Lipschitz, so a cell with centre c and
//! half-diagonal h has no value above d(c) + h), and the best point is then re-evaluated in
//! rational arithmetic: a rational point proved to lie in the closed square, with its exact
//! squared distance to the polygon.  That exact value is a PROVED lower bound for delta(Q); the
//! upper bound of the branch and bound is floating point.  The gap g and the inradius are
//! floating point here (g by `fp::neck_width_r`, fine sampling); proved enclosures of g are
//! taken from `gapx` for the rows that matter.
//!
//!   depthg list <file of name|poly lines> [samples per edge for g, default 400]
//!   depthg search <file of name|poly lines> <seconds per chain> <seed> [max vertices]
use doorways::{exact, fp};
use exact::{Pt, Q};
use glam::DVec2;
use num_traits::{Signed, Zero};
use std::time::Instant;

fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - (a + d * t)).length()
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
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c }
    }
    c
}
fn parse(s: &str) -> Vec<DVec2> {
    s.trim().split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let (x, y) = p.split_once(',').expect("x,y");
        DVec2::new(x.trim().parse().expect("x"), y.trim().parse().expect("y"))
    }).collect()
}
fn bbox(v: &[DVec2]) -> (DVec2, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p) }
    (lo, hi)
}
fn enc(v: &[DVec2]) -> String {
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element().max(1e-300);
    let dec = (7.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
    v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";")
}
fn simple_fp(v: &[DVec2], tol: f64) -> bool {
    let n = v.len();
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

/// Branch and bound: the largest value of `bdist` over the points `o + u e1 + w e2`, (u, w) in
/// the unit square, that satisfy `ok`.  Returns (best value, its point, upper bound over all
/// points whether or not they satisfy `ok` in cells still open).  `e1`, `e2` orthogonal of
/// equal length.
fn bb(v: &[DVec2], o: DVec2, e1: DVec2, e2: DVec2, ok: &dyn Fn(DVec2) -> bool, tol: f64, max_cells: usize, floor: f64) -> (f64, DVec2, f64) {
    let side = e1.length();
    let mut best = -1.0f64;
    let mut bp = o;
    // cells: (upper bound, u, w, size)
    let mut heap: std::collections::BinaryHeap<(u64, u64, u64, u32)> = std::collections::BinaryHeap::new();
    let key = |x: f64| (x.max(0.0) * 1e12) as u64;
    let scale = (side * 1e-12).max(1e-300);
    let _ = key;
    let mut cells = 0usize;
    let mut open_ub = 0.0f64;
    let push = |heap: &mut std::collections::BinaryHeap<(u64, u64, u64, u32)>, best: &mut f64, bp: &mut DVec2, iu: u64, iw: u64, lev: u32| {
        let s = 1.0 / (1u64 << lev) as f64;
        let c = o + e1 * ((iu as f64 + 0.5) * s) + e2 * ((iw as f64 + 0.5) * s);
        let d = bdist(v, c);
        if d > *best && ok(c) { *best = d; *bp = c }
        let ub = d + s * side * std::f64::consts::FRAC_1_SQRT_2;
        heap.push(((ub / scale) as u64, iu, iw, lev));
    };
    push(&mut heap, &mut best, &mut bp, 0, 0, 0);
    while let Some((k, iu, iw, lev)) = heap.pop() {
        let ub = k as f64 * scale;
        if ub <= best.max(floor) + tol * side { open_ub = ub; break }
        cells += 1;
        if cells > max_cells || lev >= 40 { open_ub = ub; break }
        for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            push(&mut heap, &mut best, &mut bp, 2 * iu + a, 2 * iw + b, lev + 1);
        }
    }
    (best, bp, open_ub.max(best))
}

fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (lo, hi) = bbox(v);
    let g = 60;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)) }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let (mut best, mut bp) = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(10) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-9 * (hi - lo).max_element() {
            let mut moved = false;
            for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (0.7, 0.7), (-0.7, 0.7), (0.7, -0.7), (-0.7, -0.7)] {
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best { best = d; bp = p }
    }
    (best, bp)
}

#[derive(Clone)]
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
/// (Some((theta_f, theta_b)) if cyclic, largest reach over neighbouring pairs).  Floating point.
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
fn in_square(s: &Sq, p: DVec2) -> bool {
    let (e1, e2) = (s.c[1] - s.c[0], s.c[3] - s.c[0]);
    let d = p - s.c[0];
    let (a, b) = (d.dot(e1) / e1.length_squared(), d.dot(e2) / e2.length_squared());
    (0.0..=1.0).contains(&a) && (0.0..=1.0).contains(&b)
}

struct Row {
    n: usize, nsq: usize, ncyc: usize, fam: usize, rho: f64, g: f64, s_all: f64, s_cyc: f64,
    d_any: f64, d_any_ub: f64, p_any: DVec2, k_any: usize,
    d_in: f64, p_in: DVec2, k_in: usize,
    d_odd: f64, p_odd: DVec2,
    flags: String,
}

/// Evaluation with a given list of squares (floating-point values).
fn eval(v: &[DVec2], sq: &[Sq], fam: usize, per: usize, quick: bool) -> Row {
    let (rho, _) = inradius(v);
    let (g, _, _) = fp::neck_width_r(v, rho, per);
    let g = g.min(rho);
    let cyc: Vec<(usize, &Sq, f64, f64, f64)> = sq.iter().enumerate().filter_map(|(k, s)| {
        let (t, reach) = thresholds(v, s);
        t.map(|(tf, tb)| (k, s, tf, tb, reach))
    }).collect();
    let (tol, cells) = if quick { (2e-3, 3_000) } else { (1e-6, 300_000) };
    let mut r = Row { n: v.len(), nsq: sq.len(), ncyc: cyc.len(), fam, rho, g,
        s_all: sq.iter().map(|s| s.side).fold(0.0, f64::max), s_cyc: cyc.iter().map(|c| c.1.side).fold(0.0, f64::max),
        d_any: 0.0, d_any_ub: 0.0, p_any: DVec2::ZERO, k_any: usize::MAX, d_in: 0.0, p_in: DVec2::ZERO, k_in: usize::MAX,
        d_odd: 0.0, p_odd: DVec2::ZERO, flags: String::new() };
    for &(k, s, _, _, _) in &cyc {
        let (e1, e2) = (s.c[1] - s.c[0], s.c[3] - s.c[0]);
        // a square of side s has no point deeper than s / sqrt2: skip hopeless ones
        if s.side * std::f64::consts::FRAC_1_SQRT_2 > r.d_any {
            let (d, p, ub) = bb(v, s.c[0], e1, e2, &|_| true, tol, cells, r.d_any);
            r.d_any_ub = r.d_any_ub.max(ub);
            if d > r.d_any { r.d_any = d; r.p_any = p; r.k_any = k }
        }
        if s.side * std::f64::consts::FRAC_1_SQRT_2 > r.d_in {
            let (d, p, _) = bb(v, s.c[0], e1, e2, &|c| inside(v, c), tol, cells, r.d_in);
            if d > r.d_in { r.d_in = d; r.p_in = p; r.k_in = k }
        }
        if !quick && s.side * std::f64::consts::FRAC_1_SQRT_2 > r.d_odd {
            let odd = |c: DVec2| cyc.iter().filter(|q| in_square(q.1, c)).count() % 2 == 1;
            let (d, p, _) = bb(v, s.c[0], e1, e2, &odd, tol, cells / 4, r.d_odd);
            if d > r.d_odd { r.d_odd = d; r.p_odd = p }
        }
    }
    if r.k_any != usize::MAX {
        let (_, s, tf, tb, reach) = cyc.iter().find(|c| c.0 == r.k_any).unwrap();
        let largest = (s.side - r.s_cyc).abs() <= 1e-9 * r.s_cyc;
        r.flags = format!("{}{}{}{}", if largest { "L" } else { "-" }, if *reach >= rho { "N" } else { "-" }, if *tf >= rho { "f" } else { "-" }, if *tb >= rho { "b" } else { "-" });
    }
    r
}

fn qpt(p: DVec2) -> Pt {
    (exact::parse_q(&format!("{:.12e}", p.x)).or_else(|_| exact::parse_q(&format!("{:.12}", p.x))).unwrap(),
     exact::parse_q(&format!("{:.12e}", p.y)).or_else(|_| exact::parse_q(&format!("{:.12}", p.y))).unwrap())
}
fn qdec(p: DVec2, dec: usize) -> Pt {
    (exact::parse_q(&format!("{:.*}", dec, p.x)).unwrap(), exact::parse_q(&format!("{:.*}", dec, p.y)).unwrap())
}
/// Exact: is p in the closed square with corners c (counter-clockwise)?
fn q_in_square(c: &[Pt; 4], p: &Pt) -> bool {
    let sub = |a: &Pt, b: &Pt| (&a.0 - &b.0, &a.1 - &b.1);
    let dot = |a: &(Q, Q), b: &(Q, Q)| &a.0 * &b.0 + &a.1 * &b.1;
    let (e1, e2, d) = (sub(&c[1], &c[0]), sub(&c[3], &c[0]), sub(p, &c[0]));
    let (a, b, l) = (dot(&d, &e1), dot(&d, &e2), dot(&e1, &e1));
    !a.is_negative() && !b.is_negative() && a <= l && b <= l
}

fn list(file: &str, per: usize) {
    let text = std::fs::read_to_string(file).expect("file");
    println!("name\tn\tsquares\tcyclic\tfamilies\trho_fp\tg_fp\tS/g\tScyc/g\tdelta_any/g (exact lower bound)\tdelta_any/g fp upper\tdelta_in/g (exact lower bound)\todd/g (exact lower bound)\tsquare side/g\tflags\tdelta/(side/sqrt2)");
    for line in text.lines() {
        let Some((name, poly)) = line.split_once('|') else { continue };
        let t0 = Instant::now();
        let Ok(q) = exact::parse_poly(poly) else { println!("{name}\tPARSE ERROR"); continue };
        if !exact::is_simple(&q) { println!("{name}\tNOT SIMPLE"); continue }
        let res = exact::inscribed_squares(&q);
        let v = parse(poly);
        let sq: Vec<Sq> = res.squares.iter().map(|s| {
            let c = [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1)));
            Sq { c, e: s.edges, side: exact::f(&s.side2).sqrt() }
        }).collect();
        let r = eval(&v, &sq, res.families.len(), per, false);
        let size = { let (lo, hi) = bbox(&v); (hi - lo).max_element() };
        let dec = (9.0 - size.log10().floor()).clamp(0.0, 14.0) as usize;
        // exact lower bounds: a rational point in the closed square, exact squared distance
        let cert = |k: usize, p: DVec2, want_inside: bool| -> f64 {
            if k == usize::MAX { return 0.0 }
            let c = &res.squares[k].corners;
            let centre = (sq[k].c[0] + sq[k].c[2]) * 0.5;
            for shrink in [0.0, 1e-9, 1e-7, 1e-5, 1e-3] {
                let pt = qdec(p + (centre - p) * shrink, dec);
                if q_in_square(c, &pt) && (!want_inside || exact::inside(&q, &pt)) {
                    return exact::f(&exact::sqrt_down(&exact::bd2(&q, &pt)));
                }
            }
            0.0
        };
        let la = cert(r.k_any, r.p_any, false);
        let li = cert(r.k_in, r.p_in, true);
        // odd covering: exact count at a rational point
        let lo = {
            let mut out = 0.0;
            if r.d_odd > 0.0 {
                let pt = qdec(r.p_odd, dec);
                let cnt = res.squares.iter().zip(&sq).filter(|(_, s)| thresholds(&v, s).0.is_some()).filter(|(e, _)| q_in_square(&e.corners, &pt)).count();
                if cnt % 2 == 1 { out = exact::f(&exact::sqrt_down(&exact::bd2(&q, &pt))) }
            }
            out
        };
        let _ = qpt;
        let side = if r.k_any != usize::MAX { sq[r.k_any].side } else { f64::NAN };
        println!("{name}\t{}\t{}\t{}\t{}\t{:.6}\t{:.6}\t{:.4}\t{:.4}\t{:.5}\t{:.5}\t{:.5}\t{:.5}\t{:.4}\t{}\t{:.4}\t# {:.1}s",
            r.n, r.nsq, r.ncyc, r.fam, r.rho, r.g, r.s_all / r.g, r.s_cyc / r.g, la / r.g, r.d_any_ub / r.g, li / r.g, lo / r.g, side / r.g, r.flags,
            la / (side * std::f64::consts::FRAC_1_SQRT_2), t0.elapsed().as_secs_f64());
    }
}

// ------------------------------------------------------------------ search

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn f(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
    fn n(&mut self) -> f64 { (-2.0 * self.f().max(1e-300).ln()).sqrt() * (std::f64::consts::TAU * self.f()).cos() }
}
/// Objective, floating point: delta_any / g with the float square enumerator.  None if unusable.
fn objective(v: &[DVec2], per: usize) -> Option<(f64, Row)> {
    if !simple_fp(v, 2e-4) { return None }
    let sq: Vec<Sq> = fp::squares(v).into_iter().map(|s| Sq { c: s.c, e: s.e, side: s.side }).collect();
    let r = eval(v, &sq, 0, per, true);
    if r.ncyc == 0 || !(r.g > 0.0) { return None }
    Some((r.d_any / r.g, r))
}
/// The same with exact squares on the rounded polygon (None if not simple or a sliding family).
fn objective_exact(v: &[DVec2], per: usize) -> Option<(f64, Row, String)> {
    let text = enc(v);
    let q = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&q) { return None }
    let res = exact::inscribed_squares(&q);
    if !res.families.is_empty() { return None }
    let w = parse(&text);
    let sq: Vec<Sq> = res.squares.iter().map(|s| Sq { c: [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1))), e: s.edges, side: exact::f(&s.side2).sqrt() }).collect();
    let r = eval(&w, &sq, 0, per, false);
    if r.ncyc == 0 { return None }
    Some((r.d_any / r.g, r, text))
}
fn chain(name: &str, v0: Vec<DVec2>, secs: f64, seed: u64, nmax: usize) -> String {
    let mut rng = Rng(seed | 1);
    let t0 = Instant::now();
    let per = 60;
    let Some((mut cur, _)) = objective(&v0, per) else { return format!("CHAIN|{name}|unusable start") };
    let start = cur;
    let mut v = v0.clone();
    let (mut best, mut bestv) = (cur, v.clone());
    let (mut evals, mut refused) = (0usize, 0usize);
    let temp = 0.001;
    while t0.elapsed().as_secs_f64() < secs {
        let mut w = v.clone();
        let n = w.len();
        let (lo, hi) = bbox(&w);
        let size = (hi - lo).max_element();
        let roll = rng.f();
        if roll < 0.04 && n < nmax {
            let i = (rng.next() % n as u64) as usize;
            let m = (w[i] + w[(i + 1) % n]) * 0.5 + DVec2::new(rng.n(), rng.n()) * size * 1e-3;
            w.insert(i + 1, m);
        } else if roll < 0.06 && n > 5 {
            let i = (rng.next() % n as u64) as usize;
            w.remove(i);
        } else {
            let sc = size * 10f64.powf(-1.0 - 3.5 * rng.f());
            let i = (rng.next() % n as u64) as usize;
            let k = 1 + (rng.next() % 3) as usize;
            let d = DVec2::new(rng.n(), rng.n()) * sc;
            for j in 0..k { w[(i + j) % n] += d }
        }
        let Some((val, _)) = objective(&w, per) else { continue };
        evals += 1;
        if val < cur || rng.f() < ((cur - val) / temp).exp() {
            if val < best {
                // confirm with exact squares and fine g before accepting a record
                match objective_exact(&w, 300) {
                    Some((ve, _, _)) if ve < best => { best = ve; bestv = w.clone(); cur = ve; v = w; }
                    _ => { refused += 1; }
                }
            } else { cur = val; v = w; }
        }
    }
    let fin = objective_exact(&bestv, 400);
    match fin {
        Some((ve, r, text)) => format!("CHAIN|{name}|start {start:.5}|best {ve:.5}|n {}|cyclic {}|S/g {:.4}|g/rho {:.4}|flags {}|evals {evals}|refused {refused}|POLY {text}", r.n, r.ncyc, r.s_cyc / r.g, r.g / r.rho, r.flags),
        None => format!("CHAIN|{name}|start {start:.5}|best {best:.5} (float; exact evaluation unusable)|evals {evals}|POLY {}", enc(&bestv)),
    }
}
fn search(file: &str, secs: f64, seed: u64, nmax: usize) {
    let text = std::fs::read_to_string(file).expect("file");
    let starts: Vec<(String, Vec<DVec2>)> = text.lines().filter_map(|l| l.split_once('|')).map(|(a, b)| (a.to_string(), parse(b))).collect();
    let threads = 8usize;
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if i >= starts.len() { break }
                let line = chain(&starts[i].0, starts[i].1.clone(), secs, seed.wrapping_add(7919 * i as u64 + 13), nmax);
                println!("{line}");
            });
        }
    });
}

/// Where the deep point sits relative to the gap pair (floating point: a description, not a claim).
fn where_(file: &str, per: usize) {
    let text = std::fs::read_to_string(file).expect("file");
    println!("name\tdelta/g\tside/g\tg/rho\t|deep - mid|/g\tdepth(mid)/g\tmid in deep square\tmid in some cyclic square\tcorner to a /g\tcorner to b /g\tdeep square centre depth/(side/sqrt2)");
    for line in text.lines() {
        let Some((name, poly)) = line.split_once('|') else { continue };
        let Ok(q) = exact::parse_poly(poly) else { continue };
        if !exact::is_simple(&q) { continue }
        let v = parse(poly);
        let res = exact::inscribed_squares(&q);
        let sq: Vec<Sq> = res.squares.iter().map(|s| Sq { c: [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1))), e: s.edges, side: exact::f(&s.side2).sqrt() }).collect();
        let r = eval(&v, &sq, res.families.len(), per, false);
        if r.k_any == usize::MAX { continue }
        let (gw, a, b) = fp::neck_width_r(&v, r.rho, per);
        let s = &sq[r.k_any];
        let centre = (s.c[0] + s.c[2]) * 0.5;
        let cd = bdist(&v, centre) / (s.side * std::f64::consts::FRAC_1_SQRT_2);
        if !(gw < r.rho) {
            println!("{name}\t{:.5}\t{:.4}\t1 (g = rho, no pair)\t-\t-\t-\t-\t-\t-\t{cd:.4}", r.d_any / r.g, s.side / r.g);
            continue;
        }
        let mid = (a + b) * 0.5;
        let cyclic: Vec<&Sq> = sq.iter().filter(|s| thresholds(&v, s).0.is_some()).collect();
        let ca = s.c.iter().map(|c| (*c - a).length()).fold(f64::INFINITY, f64::min);
        let cb = s.c.iter().map(|c| (*c - b).length()).fold(f64::INFINITY, f64::min);
        println!("{name}\t{:.5}\t{:.4}\t{:.5}\t{:.4}\t{:.4}\t{}\t{}\t{:.4}\t{:.4}\t{cd:.4}", r.d_any / r.g, s.side / r.g, r.g / r.rho,
            (r.p_any - mid).length() / r.g, bdist(&v, mid) / r.g, in_square(s, mid), cyclic.iter().any(|s| in_square(s, mid)), ca / r.g, cb / r.g);
    }
}

/// Designed attack: thin spikes from walls that see the centre of the largest cyclic square,
/// tips at the fraction t of the way to the centre.  Prints name|poly lines for `depthg list`.
fn spike(file: &str, wfrac: f64, dec: usize, ts: &[f64], multi: &[f64]) {
    let text = std::fs::read_to_string(file).expect("file");
    let encd = |v: &[DVec2]| v.iter().map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y)).collect::<Vec<_>>().join(";");
    for line in text.lines() {
        let Some((name, poly)) = line.split_once('|') else { continue };
        let Ok(q) = exact::parse_poly(poly) else { continue };
        let v = parse(poly);
        let n = v.len();
        let res = exact::inscribed_squares(&q);
        let sq: Vec<Sq> = res.squares.iter().map(|s| Sq { c: [0, 1, 2, 3].map(|j| DVec2::new(exact::f(&s.corners[j].0), exact::f(&s.corners[j].1))), e: s.edges, side: exact::f(&s.side2).sqrt() }).collect();
        let Some(big) = sq.iter().filter(|s| thresholds(&v, s).0.is_some()).max_by(|a, b| a.side.total_cmp(&b.side)) else { continue };
        let c = (big.c[0] + big.c[2]) * 0.5;
        let s = big.side;
        let h = wfrac * s * 0.5;
        eprintln!("{name}: largest cyclic square side {s:.6}, centre {:.4},{:.4}, corner edges {:?}", c.x, c.y, big.e);
        // base points that see the centre
        let crosses = |a: DVec2, b: DVec2, skip: usize| (0..n).any(|j| j != skip && {
            let (p, r) = (v[j], v[(j + 1) % n]);
            let (d1, d2) = (cross(b - a, p - a), cross(b - a, r - a));
            let (d3, d4) = (cross(r - p, a - p), cross(r - p, b - p));
            d1 * d2 <= 0.0 && d3 * d4 <= 0.0
        });
        let mut cand: Vec<(f64, usize, DVec2)> = Vec::new();
        for i in 0..n {
            let (a, b) = (v[i], v[(i + 1) % n]);
            let len = (b - a).length();
            if len < 4.0 * h { continue }
            let lo = (1.5 * h / len).min(0.5);
            for u in [((c - a).dot(b - a) / (len * len)).clamp(lo, 1.0 - lo), 0.5] {
                let m = a + (b - a) * u;
                // inward side: the centre must be on the left of a ccw polygon edge
                if crosses(m, c, i) { continue }
                if !inside(&v, m + (c - m) * 1e-3) { continue }
                cand.push(((c - m).length(), i, m));
                break;
            }
        }
        cand.sort_by(|a, b| a.0.total_cmp(&b.0));
        cand.truncate(10);
        let build = |list: &[(usize, DVec2, f64)]| -> Vec<DVec2> {
            let mut w = v.clone();
            let mut l = list.to_vec();
            l.sort_by(|a, b| b.0.cmp(&a.0));
            for (i, m, t) in l {
                let d = (v[(i + 1) % n] - v[i]).normalize();
                let tip = m + (c - m) * t;
                w.splice(i + 1..i + 1, [m - d * h, tip, m + d * h]);
            }
            w
        };
        for &(dist, i, m) in &cand {
            for &t in ts {
                println!("{name} spike e{i} dist {:.2}s t{t}|{}", dist / s, encd(&build(&[(i, m, t)])));
            }
        }
        for k in 2..=cand.len().min(6) {
            for &t in multi {
                let l: Vec<(usize, DVec2, f64)> = cand[..k].iter().map(|&(_, i, m)| (i, m, t)).collect();
                println!("{name} {k} spikes t{t}|{}", encd(&build(&l)));
            }
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.first().map(String::as_str) {
        Some("list") => list(&a[1], a.get(2).map_or(400, |t| t.parse().unwrap())),
        Some("where") => where_(&a[1], a.get(2).map_or(400, |t| t.parse().unwrap())),
        Some("spike") => { let l = |k: usize, d: &str| a.get(k).map_or(d, String::as_str).split(',').filter_map(|t| t.parse().ok()).collect::<Vec<f64>>(); spike(&a[1], a[2].parse().unwrap(), a[3].parse().unwrap(), &l(4, "0.2,0.4,0.6,0.8,0.9,1.0"), &l(5, "0.5,0.7,0.85,0.93")) }
        Some("search") => search(&a[1], a[2].parse().unwrap(), a[3].parse().unwrap(), a.get(4).map_or(60, |t| t.parse().unwrap())),
        _ => eprintln!("usage: depthg list <file> [samples] | depthg search <file> <secs> <seed> [nmax]"),
    }
    let _ = Q::zero();
}
