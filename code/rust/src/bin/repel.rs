//! repel: case study of why polygons with a bad arc keep rho-large squares.
//!
//!   repel anat "<poly>" [name]
//!       EXACT anatomy (rational arithmetic; decimals are formatting only): every inscribed
//!       square with its corners and sides, cyclic or crossed; a deep witness point c (exact depth,
//!       rho enclosed by exact::enclose_rho); for every cyclic square the winding number of the
//!       square about c, and for each of its four labellings, in both directions of the boundary,
//!       the exact threshold and the winding number W about c of "loop arc from x1 to x4, then the
//!       chord back".  Then a MAP: for a grid of inside points p, the number N_p of cyclic squares
//!       winding round p and the labellings with W_p even (exact, point by point).
//!
//!   repel push "<poly>" OUTDIR secs threads seed
//!       FLOATING POINT (proposals only).  Greedy descents of a score that counts the cyclic
//!       squares that are not rho-small (see `score`), while the square that is small at the
//!       start stays small; the number of vertices is fixed.  Every structural event (the incentre
//!       leaving a square, a non-small square becoming small or vanishing) is confirmed with the
//!       exact square enumerator on the rounded polygon and logged with the list of squares and
//!       the floating-point report of `badarc eval` on the arcs from small labellings.
//!       Even-numbered jobs use the forward direction, odd-numbered the backward one.
//!
//!   repel tc "<poly>" ["x,y;x,y;..."] [steps=N]
//!       FLOATING POINT.  For the incentre and each listed inside point c: N_c (cyclic squares
//!       winding round c) and the list of special trapezoids of convex type, corners in cyclic
//!       order, with c on the short base (T_c), found by scanning the direction of the base; the
//!       point law N_c + T_c odd is the check that the list is complete.
//!
//!   repel table "<poly>"
//!       FLOATING POINT one-screen table of the cyclic squares (side, thresholds, round c0 or not).
//!
//! Conventions as in rlarge.rs / cert59.rs: a cyclic square has corners y0 < y1 < y2 < y3 in
//! boundary order; T_i is the arc from y_i forward through the other three; the labelling i is
//! rho-small (forward) iff T_i lies in the open disc B(y_i, rho); backward: the disc about the
//! last point.  theta_f = min_i max_{T_i} |x - y_i|.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::io::Write;
use std::sync::Mutex;
use std::time::Instant;

// ------------------------------------------------------------------ exact helpers (as in cert59.rs)
fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn fq(x: &Q) -> f64 { exact::f(x) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn crossq(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn dotq(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dotq(&d, &d) }
fn orient(a: &Pt, b: &Pt, c: &Pt) -> i32 {
    let s = crossq(&sub(b, a), &sub(c, a));
    if s.is_positive() { 1 } else if s.is_negative() { -1 } else { 0 }
}
fn on_segment(a: &Pt, b: &Pt, p: &Pt) -> bool {
    if orient(a, b, p) != 0 { return false }
    let t = dotq(&sub(p, a), &sub(b, a));
    !t.is_negative() && t <= d2(a, b)
}
/// winding number of the closed polygonal path about p; None if p is on the path
fn winding(path: &[Pt], p: &Pt) -> Option<i32> {
    let m = path.len();
    let mut wn = 0;
    for i in 0..m {
        let a = &path[i];
        let b = &path[(i + 1) % m];
        if a == b { continue }
        if on_segment(a, b, p) { return None }
        if a.1 <= p.1 {
            if b.1 > p.1 && orient(a, b, p) > 0 { wn += 1 }
        } else if b.1 <= p.1 && orient(a, b, p) < 0 { wn -= 1 }
    }
    Some(wn)
}
fn param_on_side(v: &[Pt], side: usize, p: &Pt) -> Q {
    let n = v.len();
    let a = &v[side];
    let b = &v[(side + 1) % n];
    dotq(&sub(p, a), &sub(b, a)) / d2(a, b)
}
struct Lab { sq: usize, lab: usize, thr2: Q, thr2_last: Q, path: Vec<Pt> }
/// labellings of the cyclic squares (first corner x1, loop arc forward through the other three to
/// x4).  thr2 = largest squared distance from x1 on the loop arc (forward threshold of this
/// labelling); thr2_last = the same from x4 (backward threshold of the same arc).
fn labellings(v: &[Pt], sqs: &exact::Squares) -> (Vec<Lab>, Vec<bool>) {
    let n = v.len();
    let mut labs = Vec::new();
    let mut cyc = vec![false; sqs.squares.len()];
    for (si, s) in sqs.squares.iter().enumerate() {
        let par: Vec<Q> = (0..4).map(|j| param_on_side(v, s.edges[j], &s.corners[j])).collect();
        if par.iter().any(|p| !p.is_positive() || *p >= Q::one()) { continue }
        let mut idx = [0usize, 1, 2, 3];
        idx.sort_by(|&a, &b| (s.edges[a], par[a].clone()).cmp(&(s.edges[b], par[b].clone())));
        let opp = (idx[0] + 2) % 4 == idx[2] && (idx[1] + 2) % 4 == idx[3];
        if !opp { continue }
        cyc[si] = true;
        for lab in 0..4 {
            let o = [idx[lab], idx[(lab + 1) % 4], idx[(lab + 2) % 4], idx[(lab + 3) % 4]];
            let (c1, s1) = (s.edges[o[0]], &par[o[0]]);
            let (c4, s4) = (s.edges[o[3]], &par[o[3]]);
            let x1 = s.corners[o[0]].clone();
            let x4 = s.corners[o[3]].clone();
            let cnt = if c4 == c1 { if s4 > s1 { 0 } else { n } } else { (c4 + n - c1) % n };
            let mut path = vec![x1.clone()];
            let mut m = d2(&x1, &x4);
            let mut ml = d2(&x1, &x4);
            // the other two corners are on the arc as well
            for k in 1..3 {
                let c = &s.corners[o[k]];
                let d = d2(&x1, c); if d > m { m = d }
                let d = d2(&x4, c); if d > ml { ml = d }
            }
            for i in 1..=cnt {
                let w = &v[(c1 + i) % n];
                let d = d2(&x1, w); if d > m { m = d }
                let d = d2(&x4, w); if d > ml { ml = d }
                path.push(w.clone());
            }
            path.push(x4);
            labs.push(Lab { sq: si, lab, thr2: m, thr2_last: ml, path });
        }
    }
    (labs, cyc)
}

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
struct S { c: [DVec2; 4], side: f64, tf: f64, tb: f64, round: bool, ctr: DVec2 }
fn point_in_quad(c: &[DVec2; 4], p: DVec2) -> bool {
    let s: Vec<f64> = (0..4).map(|i| cross(c[(i + 1) % 4] - c[i], p - c[i])).collect();
    s.iter().all(|x| *x > 0.0) || s.iter().all(|x| *x < 0.0)
}
/// cyclic squares with thresholds, from a list of (corners, edges, side)
fn build(v: &[DVec2], list: &[([DVec2; 4], [usize; 4], f64)], c0: DVec2) -> Vec<S> {
    let n = v.len();
    let mut out = Vec::new();
    for (c, e, side) in list {
        let p: Vec<f64> = (0..4).map(|j| bpos(v, c[j], e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            // the other two corners lie on the arc: distance to them is at most the diagonal; include
            let diag = side * std::f64::consts::SQRT_2;
            tf = tf.min(arc_vmax(v, p[a], p[b], c[a]).max(diag));
            tb = tb.min(arc_vmax(v, p[a], p[b], c[b]).max(diag));
        }
        let ctr = (c[0] + c[1] + c[2] + c[3]) * 0.25;
        out.push(S { c: *c, side: *side, tf, tb, round: point_in_quad(c, c0), ctr });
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
/// the same with squares from the exact enumerator on the rounded polygon; None if not simple or families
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
fn table(e: &Ev) -> String {
    let mut s = format!("rho {:.4}  c0 ({:.2}, {:.2})  squares {} cyclic {}\n", e.rho, e.c0.x, e.c0.y, e.nall, e.sq.len());
    let mut idx: Vec<usize> = (0..e.sq.len()).collect();
    idx.sort_by(|&a, &b| e.sq[b].side.partial_cmp(&e.sq[a].side).unwrap());
    for i in idx {
        let q = &e.sq[i];
        s += &format!("    side {:.4} rho  theta_f {:.4}{}  theta_b {:.4}{}  {}  centre ({:.1}, {:.1}) at {:.3} rho from c0\n",
            q.side / e.rho, q.tf / e.rho, if q.tf < e.rho { " small" } else { "" }, q.tb / e.rho, if q.tb < e.rho { " small" } else { "" },
            if q.round { "ROUND c0" } else { "not round c0" }, q.ctr.x, q.ctr.y, (q.ctr - e.c0).length() / e.rho);
    }
    s
}

// ------------------------------------------------------------------ anat (exact)
fn anat(text: &str, name: &str) {
    let v = exact::parse_poly(text).expect("polygon");
    let n = v.len();
    println!("# repel anat {name}: EXACT (rational arithmetic; decimals are formatting only)");
    println!("vertices {n}   simple {}   {}", exact::is_simple(&v), if exact::area2(&v).is_positive() { "counterclockwise as given" } else { "clockwise as given" });
    let sqs = exact::inscribed_squares(&v);
    println!("inscribed squares {}   sliding families {}", sqs.squares.len(), sqs.families.len());
    // inradius enclosure
    let eps = Q::new(BigInt::from(1), BigInt::from(1_000_000));
    let lo2 = exact::enclose_rho(&v, &eps, 4_000_000).expect("enclose_rho");
    let rho_lo = exact::sqrt_down(&lo2);
    let rho_hi = exact::sqrt_up(&lo2) * (Q::one() + &eps);
    let hi2 = &rho_hi * &rho_hi;
    println!("inradius rho in [{:.6}, {:.6}]  (proved: witness and covering)", fq(&rho_lo), fq(&rho_hi));
    // a deep point: float pattern search, taken as an exact rational, exact depth
    let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(fq(&p.0), fq(&p.1))).collect();
    let (_, cf) = inradius(&vf);
    let c: Pt = (Q::from_float(cf.x).unwrap(), Q::from_float(cf.y).unwrap());
    let cd2 = exact::bd2(&v, &c);
    println!("deep point c = ({:.6}, {:.6}): inside {}  exact depth {:.6} = {:.8} rho_lo  (an incentre lies within the box given by cert59 where that was run; all windings below are about this point c)", cf.x, cf.y, exact::inside(&v, &c), fq(&cd2).sqrt(), (fq(&cd2) / fq(&lo2)).sqrt());
    let (labs, cyc) = labellings(&v, &sqs);
    let mut w = v.clone();
    w.reverse();
    let sw = exact::inscribed_squares(&w);
    let (labs_r, _) = labellings(&w, &sw);
    let key = |s: &exact::Square| -> Vec<(i64, i64)> { let mut c: Vec<(i64, i64)> = s.corners.iter().map(|p| ((fq(&p.0) * 1000.0).round() as i64, (fq(&p.1) * 1000.0).round() as i64)).collect(); c.sort(); c };
    let rho = fq(&rho_lo);
    let cls = |t2: &Q| -> &'static str { if *t2 < lo2 { "SMALL" } else if *t2 >= hi2 { "not small" } else { "UNDECIDED" } };
    let mut nlarge_f = 0;
    let mut nlarge_b = 0;
    let mut nround = 0;
    for (si, s) in sqs.squares.iter().enumerate() {
        let side = fq(&s.side2).sqrt();
        let wsq = winding(&s.corners.to_vec(), &c);
        println!("\nsquare #{si}  side {:.6} = {:.4} rho  {}  sides {:?}  winding about c: {}", side, side / rho, if cyc[si] { "cyclic" } else { "crossed (not cyclic)" }, s.edges, wsq.map_or("c ON the square".to_string(), |x| x.to_string()));
        println!("    corners {}", s.corners.iter().map(|p| format!("({:.4}, {:.4})", fq(&p.0), fq(&p.1))).collect::<Vec<_>>().join(" "));
        if !cyc[si] { continue }
        if wsq.is_some_and(|x| x != 0) { nround += 1 }
        let mut any_small_f = false;
        for l in labs.iter().filter(|l| l.sq == si) {
            let x1 = &l.path[0];
            let x4 = &l.path[l.path.len() - 1];
            let wn = winding(&l.path, &c);
            if l.thr2 < lo2 { any_small_f = true }
            println!("    fwd lab{}  x1 ({:.2}, {:.2}) x4 ({:.2}, {:.2})  threshold {:.6} = {:.4} rho  {}  W_c = {}", l.lab, fq(&x1.0), fq(&x1.1), fq(&x4.0), fq(&x4.1), fq(&l.thr2).sqrt(), fq(&l.thr2).sqrt() / rho, cls(&l.thr2), wn.map_or("on path".to_string(), |x| x.to_string()));
        }
        if !any_small_f { nlarge_f += 1 }
        // reversed direction: find the same square
        let k = key(s);
        let mut any_small_b = false;
        if let Some(sj) = sw.squares.iter().position(|t| key(t) == k) {
            for l in labs_r.iter().filter(|l| l.sq == sj) {
                let x1 = &l.path[0];
                let x4 = &l.path[l.path.len() - 1];
                let wn = winding(&l.path, &c);
                if l.thr2 < lo2 { any_small_b = true }
                println!("    rev lab{}  x1 ({:.2}, {:.2}) x4 ({:.2}, {:.2})  threshold {:.6} = {:.4} rho  {}  W_c = {}", l.lab, fq(&x1.0), fq(&x1.1), fq(&x4.0), fq(&x4.1), fq(&l.thr2).sqrt(), fq(&l.thr2).sqrt() / rho, cls(&l.thr2), wn.map_or("on path".to_string(), |x| x.to_string()));
            }
        }
        if !any_small_b { nlarge_b += 1 }
        let _ = labs.iter().map(|l| &l.thr2_last).count();
    }
    let ncyc = cyc.iter().filter(|x| **x).count();
    println!("\nSUMMARY {name}: squares {} cyclic {ncyc}  winding round c: {nround}  rho-large (no small labelling) fwd {nlarge_f} rev {nlarge_b}  largest cyclic side {:.4} rho", sqs.squares.len(), sqs.squares.iter().enumerate().filter(|(i, _)| cyc[*i]).map(|(_, s)| fq(&s.side2).sqrt() / rho).fold(0.0, f64::max));
    // ---- map of the interior
    println!("\n## map of the interior (exact, point by point; forward labellings): for inside points p of a 40 x 40 grid,");
    println!("## depth class, N_p = number of cyclic squares winding round p, and the set E_p of labellings (square.lab) with W_p even");
    let x0 = v.iter().map(|p| p.0.clone()).min().unwrap();
    let x1 = v.iter().map(|p| p.0.clone()).max().unwrap();
    let y0 = v.iter().map(|p| p.1.clone()).min().unwrap();
    let y1 = v.iter().map(|p| p.1.clone()).max().unwrap();
    let g = 40;
    let mut classes: std::collections::BTreeMap<(usize, String, String), (usize, f64, (f64, f64))> = Default::default();
    for i in 0..g {
        for j in 0..g {
            let p: Pt = (&x0 + (&x1 - &x0) * Q::new(BigInt::from(2 * i + 1), BigInt::from(2 * g)), &y0 + (&y1 - &y0) * Q::new(BigInt::from(2 * j + 1), BigInt::from(2 * g)));
            if !exact::inside(&v, &p) { continue }
            let dep = (fq(&exact::bd2(&v, &p)) / fq(&lo2)).sqrt();
            let dc = if dep >= 0.5 { "deep(>=rho/2)" } else { "shallow" }.to_string();
            let mut np = 0;
            let mut on = false;
            for (si, s) in sqs.squares.iter().enumerate() {
                if !cyc[si] { continue }
                match winding(&s.corners.to_vec(), &p) { Some(x) => { if x != 0 { np += 1 } } None => on = true }
            }
            let mut ev: Vec<String> = Vec::new();
            for l in &labs {
                match winding(&l.path, &p) { Some(x) => { if x % 2 == 0 { ev.push(format!("{}.{}", l.sq, l.lab)) } } None => on = true }
            }
            if on { continue }
            let e = classes.entry((np, dc, ev.join(" "))).or_insert((0, 0.0, (0.0, 0.0)));
            e.0 += 1;
            if dep > e.1 { e.1 = dep; e.2 = (fq(&p.0), fq(&p.1)); }
        }
    }
    for ((np, dc, ev), (cnt, dep, pt)) in &classes {
        println!("  N_p = {np}  {dc:14}  E_p = [{ev}]   grid points {cnt}   deepest: depth {:.3} rho at ({:.1}, {:.1})", dep, pt.0, pt.1);
    }
    println!("(point law, proved in the paper: N_p + T_p is odd for p inside off a null set, T_p = number of special trapezoids with p on the short base; so T_p is odd where N_p is even)");
}

// ------------------------------------------------------------------ push (floating point)
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1); for _ in 0..12 { r.f(); } r }
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { self.f() * 2.0 - 1.0 }
    fn below(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) }
}
fn mutate(v: &[DVec2], r: &mut Rng, size: f64) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let scale = size * 0.1 * (0.0002f64).powf(r.f());
    let i = r.below(n);
    let k = if r.f() < 0.7 { 1 } else if r.f() < 0.6 { 2 } else { 3 };
    let d = DVec2::new(r.sym(), r.sym()) * scale;
    for j in 0..k { t[(i + j) % n] += d }
    t
}
/// match a square of `e` to a previous square (centre and side close)
fn find(e: &Ev, ctr: DVec2, side: f64) -> Option<usize> {
    let mut best: Option<(f64, usize)> = None;
    for (i, s) in e.sq.iter().enumerate() {
        let d = (s.ctr - ctr).length() / side.max(s.side);
        let r = (s.side / side).ln().abs();
        if d < 0.25 && r < 0.25 {
            let sc = d + r;
            if best.is_none_or(|b| sc < b.0) { best = Some((sc, i)) }
        }
    }
    best.map(|b| b.1)
}
fn thr(s: &S, back: bool) -> f64 { if back { s.tb } else { s.tf } }
/// distance of c0 from the nearest side of a square that contains it
fn depth_in_square(s: &S, c0: DVec2) -> f64 {
    (0..4).map(|i| seg_dist(c0, s.c[i], s.c[(i + 1) % 4])).fold(f64::INFINITY, f64::min)
}
/// The score of `push` (to be minimised), for one direction:
///   every cyclic square that is not rho-small costs 1 + min(thr/rho - 1, 5)/5;
///   a square round c0 costs in addition (distance of c0 from its nearest side)/rho,
/// so the score falls by at least 1 whenever a non-small square becomes small or disappears, and
/// a square round the incentre (which can never be small: its side is >= sqrt2 rho) is pushed to
/// let the incentre out through a side.  (R) fails in this direction exactly when the score is 0.
fn score(e: &Ev, back: bool) -> (f64, usize, usize) {
    let mut sc = 0.0;
    let (mut nl, mut nr) = (0, 0);
    for s in &e.sq {
        let t = thr(s, back) / e.rho;
        if t >= 1.0 { nl += 1; sc += 1.0 + (t - 1.0).min(5.0) / 5.0; }
        if s.round { nr += 1; sc += depth_in_square(s, e.c0) / e.rho; }
    }
    (sc, nl, nr)
}
fn badarc_line(poly: &str) -> String {
    let exe = std::env::current_exe().ok().and_then(|p| p.parent().map(|d| d.join("badarc")));
    let Some(exe) = exe else { return "(badarc not found)".into() };
    match std::process::Command::new(exe).arg("eval").arg(poly).output() {
        Ok(o) => {
            let t = String::from_utf8_lossy(&o.stdout);
            let head = t.lines().nth(1).unwrap_or("").to_string();
            let bad: Vec<&str> = t.lines().filter(|l| l.contains("BAD ARC")).collect();
            format!("badarc (FP): {}\n      bad arcs listed: {}{}", head, bad.len(), bad.iter().map(|l| format!("\n      {}", l.trim())).collect::<String>())
        }
        Err(_) => "(badarc failed)".into(),
    }
}
/// One descent of the score, keeping the square that is small at the start small.
fn descend(name: &str, start: &[DVec2], back: bool, secs: f64, seed: u64, log: &Mutex<std::fs::File>) -> String {
    let mut rng = Rng::new(seed);
    let (lo, hi) = bbox(start);
    let size = (hi - lo).max_element();
    let mut v = start.to_vec();
    let mut e = eval_fp(&v);
    let mut out = String::new();
    let say = |out: &mut String, s: String| { out.push_str(&s); out.push('\n'); let mut f = log.lock().unwrap(); writeln!(f, "[{name}] {s}").ok(); f.flush().ok(); };
    let mut small: Vec<usize> = (0..e.sq.len()).filter(|&i| thr(&e.sq[i], back) < e.rho).collect();
    small.sort_by(|&a, &b| e.sq[b].side.partial_cmp(&e.sq[a].side).unwrap());
    if small.is_empty() { say(&mut out, "no small square at the start in this direction".into()); return out }
    let si = small[0];
    let (mut sc, mut ss) = (e.sq[si].ctr, e.sq[si].side);
    let (mut cur, mut nl, mut nr) = score(&e, back);
    say(&mut out, format!("START dir {} score {:.4} (non-small {nl}, round c0 {nr}); kept small: side {:.4} rho thr {:.4} rho\n{}", if back { "rev" } else { "fwd" }, cur, ss / e.rho, thr(&e.sq[si], back) / e.rho, table(&e)));
    let t0 = Instant::now();
    let (mut evals, mut rej_simple, mut rej_small, mut rej_lost, mut acc, mut rej_exact) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut next_snap = cur - 0.25;
    while t0.elapsed().as_secs_f64() < secs {
        let w = mutate(&v, &mut rng, size);
        evals += 1;
        if !well_simple(&w, 3e-4) { rej_simple += 1; continue }
        let f = eval_fp(&w);
        if f.rho <= 0.0 { continue }
        let Some(sj) = find(&f, sc, ss) else { rej_lost += 1; continue };
        if thr(&f.sq[sj], back) >= 0.995 * f.rho { rej_small += 1; continue }
        let (ns, fl, fr) = score(&f, back);
        if ns >= cur - 1e-12 { continue }
        let structural = fl != nl || fr != nr;
        if structural || ns < next_snap {
            // confirm with the exact enumerator (the float one can miss squares)
            let Some(x) = eval_exact(&w) else { rej_exact += 1; continue };
            let Some(xj) = find(&x, sc, ss) else { rej_exact += 1; continue };
            if thr(&x.sq[xj], back) >= 0.995 * x.rho { rej_exact += 1; continue }
            let (xs, xl, xr) = score(&x, back);
            if xs >= cur - 1e-12 { rej_exact += 1; continue }
            let text = enc(&w);
            let what = if xl < nl && xr < nr { "a square ROUND c0 is gone and a non-small square is gone" } else if xr < nr { "the incentre LEFT a square (or a round square vanished)" } else if xl < nl { "a NON-SMALL square became small or vanished" } else if xl > nl || xr > nr { "squares appeared" } else { "snapshot" };
            say(&mut out, format!("EVENT {what}: score {:.4} -> {:.4}; non-small {nl}->{xl}, round c0 {nr}->{xr}; after {evals} evaluations; exact squares on the rounded polygon:\n{}    {}\nPOLY {}", cur, xs, table(&x), badarc_line(&text), text));
            v = parse(&text);
            cur = xs; nl = xl; nr = xr;
            sc = x.sq[xj].ctr; ss = x.sq[xj].side;
            next_snap = cur - 0.25;
            acc += 1;
            if nl == 0 { say(&mut out, "NO NON-SMALL CYCLIC SQUARE LEFT in this direction (floating thresholds, exact squares): candidate for (R) failing; to be checked with rlarge check".into()); break }
            continue;
        }
        acc += 1;
        v = w; cur = ns;
        sc = f.sq[sj].ctr; ss = f.sq[sj].side;
        e = f;
    }
    let text = enc(&v);
    let fin = eval_exact(&v);
    say(&mut out, format!("END score {:.4} (non-small {nl}, round c0 {nr})  evaluations {evals} accepted {acc}; rejected: not simple {rej_simple}, small square lost {rej_lost}, small square would stop being small {rej_small}, not confirmed by the exact enumerator {rej_exact}\n{}    {}\nPOLY {}", cur, fin.as_ref().map_or("(exact enumeration refused)\n".to_string(), table), badarc_line(&text), text));
    let _ = e;
    out
}
fn push(text: &str, outdir: &str, secs: f64, threads: usize, seed: u64) {
    let v = parse(text);
    std::fs::create_dir_all(outdir).ok();
    let log = Mutex::new(std::fs::File::create(format!("{outdir}/events.txt")).unwrap());
    let e = eval_fp(&v);
    let jobs: Vec<(String, bool, u64)> = (0..threads).map(|k| (format!("{}_s{}", if k % 2 == 1 { "rev" } else { "fwd" }, k / 2), k % 2 == 1, seed + 101 * k as u64)).collect();
    println!("FLOATING POINT (proposals only).  start:\n{}jobs: {}", table(&e), jobs.iter().map(|j| j.0.clone()).collect::<Vec<_>>().join(" "));
    std::thread::scope(|sc| {
        for (name, back, sd) in &jobs {
            let v = &v;
            let log = &log;
            let outdir = outdir.to_string();
            sc.spawn(move || {
                let o = descend(name, v, *back, secs, *sd, log);
                std::fs::write(format!("{outdir}/{name}.txt"), o).ok();
            });
        }
    });
}

// ------------------------------------------------------------------ T_c: special trapezoids with c on the short base (FP)
/// boundary position (edge + parameter) of a point known to lie on edge e
fn upos(v: &[DVec2], e: usize, p: DVec2) -> f64 {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    e as f64 + ((p - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0)
}
/// is (a, b, c, d) met in this cyclic order going forward along the boundary?
fn cyc_fwd(n: usize, a: f64, b: f64, c: f64, d: f64) -> bool {
    let f = |x: f64| { let t = x - a; if t < 0.0 { t + n as f64 } else { t } };
    0.0 < f(b) && f(b) < f(c) && f(c) < f(d)
}
#[derive(Clone, Debug)]
struct Trap { x: [DVec2; 4], a: f64, b: f64, phi: f64, fwd: bool }
/// residuals of the branch (edge of p, edge of q, edge i, edge j) at direction phi:
/// p, q = hits of the line through c on edges ep, eq (c between them); the mirror in the
/// perpendicular bisector of pq maps edge j onto a segment that meets edge i at x; x' = mirror(x).
/// Returns (|px| - |xx'|, p, x, x', q) when all of this exists and x is on p's side.
fn branch(v: &[DVec2], c: DVec2, phi: f64, ep: usize, eq: usize, i: usize, j: usize) -> Option<(f64, [DVec2; 4])> {
    let n = v.len();
    let dir = DVec2::new(phi.cos(), phi.sin());
    let hit = |e: usize, sign: f64| -> Option<DVec2> {
        let (a, b) = (v[e], v[(e + 1) % n]);
        let d = b - a;
        let den = cross(dir, d);
        if den.abs() < 1e-14 { return None }
        let t = cross(a - c, d) / den; // c + t dir
        let u = cross(a - c, dir) / den;
        if (0.0..=1.0).contains(&u) && t * sign > 1e-12 { Some(c + dir * t) } else { None }
    };
    let p = hit(ep, 1.0)?;
    let q = hit(eq, -1.0)?;
    let m = (p + q) * 0.5;
    let ax = (p - q).normalize();
    let mir = |z: DVec2| z - ax * (2.0 * (z - m).dot(ax));
    let (a1, b1) = (v[i], v[(i + 1) % n]);
    let (a2, b2) = (mir(v[j]), mir(v[(j + 1) % n]));
    let (d1, d2) = (b1 - a1, b2 - a2);
    let den = cross(d1, d2);
    if den.abs() < 1e-14 { return None }
    let s = cross(a2 - a1, d2) / den;
    let t = cross(a2 - a1, d1) / den;
    if !(0.0..=1.0).contains(&s) || !(0.0..=1.0).contains(&t) { return None }
    let x = a1 + d1 * s;
    let xm = mir(x);
    if (x - m).dot(ax) <= 1e-12 { return None } // x must be on p's side of the bisector
    if (x - p).length() < 1e-9 * (p - q).length().max(1.0) { return None }
    Some(((p - x).length() - (x - xm).length(), [p, x, xm, q]))
}
/// All special trapezoids of convex type, corners in cyclic order along the boundary, with c on
/// the short base (floating point: scan of the direction of the base, bisection on sign changes).
fn traps_through(v: &[DVec2], c: DVec2, steps: usize) -> Vec<Trap> {
    let n = v.len();
    let mut out: Vec<Trap> = Vec::new();
    let h = std::f64::consts::PI * 2.0 / steps as f64;
    for ep in 0..n {
        for eq in 0..n {
            // quick: does any direction hit both?  (cheap filter by scanning)
            let mut prev: std::collections::HashMap<(usize, usize), f64> = Default::default();
            let mut any = false;
            for k in 0..=steps {
                let phi = k as f64 * h;
                let mut cur: std::collections::HashMap<(usize, usize), f64> = Default::default();
                // p on ep in direction +dir, q on eq in direction -dir
                if branch(v, c, phi, ep, eq, ep, eq).is_none() && !any {
                    // the trivial branch (x = p) is filtered inside `branch`; test existence of the hits by a dummy pair
                }
                for i in 0..n {
                    for j in 0..n {
                        if let Some((f, _)) = branch(v, c, phi, ep, eq, i, j) {
                            any = true;
                            if let Some(&f0) = prev.get(&(i, j)) {
                                if (f0 < 0.0) != (f < 0.0) {
                                    // bisection on [phi - h, phi]
                                    let (mut lo, mut hi, mut flo) = (phi - h, phi, f0);
                                    let mut ok = true;
                                    for _ in 0..60 {
                                        let mid = 0.5 * (lo + hi);
                                        match branch(v, c, mid, ep, eq, i, j) {
                                            Some((fm, _)) => { if (fm < 0.0) == (flo < 0.0) { lo = mid; flo = fm } else { hi = mid } }
                                            None => { ok = false; break }
                                        }
                                    }
                                    if ok {
                                        if let Some((fr, x)) = branch(v, c, 0.5 * (lo + hi), ep, eq, i, j) {
                                            let a = (x[0] - x[1]).length();
                                            let b = (x[0] - x[3]).length();
                                            if fr.abs() < 1e-6 * a && b < a {
                                                let (u1, u2, u3, u4) = (upos(v, ep, x[0]), upos(v, i, x[1]), upos(v, j, x[2]), upos(v, eq, x[3]));
                                                let fw = cyc_fwd(n, u1, u2, u3, u4);
                                                let bw = cyc_fwd(n, u4, u3, u2, u1);
                                                if fw || bw {
                                                    if !out.iter().any(|t| (0..4).all(|k| (t.x[k] - x[k]).length() < 1e-5 * a) || (0..4).all(|k| (t.x[k] - x[3 - k]).length() < 1e-5 * a)) {
                                                        out.push(Trap { x, a, b, phi: 0.5 * (lo + hi), fwd: fw });
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            cur.insert((i, j), f);
                        }
                    }
                }
                prev = cur;
            }
        }
    }
    out
}
fn tc(text: &str, pts: Option<&str>, steps: usize) {
    let v = parse(text);
    let e = eval_exact(&v).unwrap_or_else(|| eval_fp(&v));
    println!("FLOATING POINT.  {}", table(&e).trim_end());
    let mut list: Vec<(String, DVec2)> = vec![("c0 (incentre, FP)".to_string(), e.c0)];
    if let Some(p) = pts { for (k, q) in parse(p).into_iter().enumerate() { list.push((format!("p{k}"), q)) } }
    for (name, c) in list {
        if !inside(&v, c) { println!("{name} ({:.2}, {:.2}) is outside", c.x, c.y); continue }
        let np = e.sq.iter().filter(|s| point_in_quad(&s.c, c)).count();
        let tr = traps_through(&v, c, steps);
        println!("\n{name} = ({:.3}, {:.3})  depth {:.4} rho   N_c = {np} (cyclic squares round c)   T_c = {} (special trapezoids, convex type, c on the short base)   N_c + T_c = {} ({})",
            c.x, c.y, bdist(&v, c) / e.rho, tr.len(), np + tr.len(), if (np + tr.len()) % 2 == 1 { "odd, as the point law requires" } else { "EVEN: the count is incomplete or c is not generic" });
        for t in &tr {
            let sides: Vec<String> = t.x.iter().map(|p| { let n = v.len(); let mut best = (f64::INFINITY, 0); for k in 0..n { let d = seg_dist(*p, v[k], v[(k + 1) % n]); if d < best.0 { best = (d, k) } } best.1.to_string() }).collect();
            println!("    a {:.4} rho  b {:.4} rho  b/a {:.4}  corners x1 ({:.1}, {:.1}) x2 ({:.1}, {:.1}) x3 ({:.1}, {:.1}) x4 ({:.1}, {:.1})  on sides [{}]  order {}  base direction {:.4}",
                t.a / e.rho, t.b / e.rho, t.b / t.a, t.x[0].x, t.x[0].y, t.x[1].x, t.x[1].y, t.x[2].x, t.x[2].y, t.x[3].x, t.x[3].y, sides.join(","), if t.fwd { "x1..x4 forward" } else { "x4..x1 forward" }, t.phi);
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("anat") => anat(&a[2], a.get(3).map(|s| s.as_str()).unwrap_or("polygon")),
        Some("table") => { let v = parse(&a[2]); print!("FLOATING POINT\n{}", table(&eval_fp(&v))); if let Some(x) = eval_exact(&v) { print!("with exact squares (rounded polygon):\n{}", table(&x)) } }
        Some("push") => push(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a.get(6).and_then(|s| s.parse().ok()).unwrap_or(1)),
        Some("tc") => tc(&a[2], a.get(3).map(|s| s.as_str()).filter(|s| s.contains(',')), a.iter().find_map(|s| s.strip_prefix("steps=")).and_then(|s| s.parse().ok()).unwrap_or(7200)),
        _ => eprintln!("usage: repel anat \"<poly>\" [name] | repel table \"<poly>\" | repel push \"<poly>\" OUTDIR secs threads [seed]"),
    }
}
