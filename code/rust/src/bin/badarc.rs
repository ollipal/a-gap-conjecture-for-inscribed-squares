//! badarc: search for a BAD ARC of special trapezoids (floating point; proposals only).
//!
//! Setting (gap draft, Sections 9-10; drafts/kstar-alternatives.md, Theorem 3.1/3.2).  For a
//! polygon P with inradius rho and incentre c0, a labelled cyclic square (y_i first corner) is
//! rho-SMALL if the boundary arc from y_i forward through the other three corners stays in the
//! open disc B(y_i, rho).  The special trapezoids (x1..x4 in boundary order, d12 = d23 = d34 = a,
//! d13 = d24, b = d41 < a) form a curve; each labelled square is the end of one arc.  An arc from
//! a rho-small labelled square is BAD if it carries a trapezoid with c0 on its short base
//! [x4, x1]; then it ends at the top (x4 -> x1 from behind) or at a labelling with winding
//! number W = 1.  If no arc from a small labelling is bad, P has a rho-large square.
//!
//! This program traces, in f64, the arc from every rho-small labelling in both directions of the
//! boundary and reports along each: the largest height m / rho, the largest b / (2 rho), the
//! smallest distance D of c0 from the base in units of rho, the number of times the base sweeps
//! over c0, and the end.  NOTHING HERE IS CERTIFIED: squares come from the floating-point
//! enumerator, rho and c0 from a pattern search.  A candidate must be confirmed with ztrace
//! (certified tubes) and the exact square program before anything is claimed.
//!
//! Modes
//!   badarc eval "<poly>" [h=STEP]          report for one polygon
//!   badarc screen FILE [threads]            one line per polygon (name|poly)
//!   badarc gen                              designed starting polygons (name|poly)
//!   badarc run FILE OUT secs threads seed nmax OBJ   nearly greedy descent from every start
//!       OBJ = d  : minimise  Dmin - 0.3 * Bmax            (level 1: a bad arc)
//!       OBJ = ld : minimise  L + 0.3 * (Dmin - 0.3 Bmax)   (level 2: L of rlarge, towards a bad arc)
//!       OBJ = l  : minimise  L, only among polygons that keep a bad arc (needs a bad start)
//!       OBJ = s  : minimise  L + 20 * max(0, largest side of a cyclic square / rho - 0.7071)
//!       OBJ = top: keep a bad arc and minimise |d delta/ds| at its end square (a fold removes the square)
//!       OBJ = two: keep a bad arc and bring a long side over c0 after the base sweep
//!       OBJ = t  : minimise  Tsweep - 1, where Tsweep is the smallest threshold / rho of a W = 0
//!                  labelling (small or not) whose arc sweeps its base over c0; a bad arc is Tsweep < 1
use doorways::exact;
use doorways::fp;
use glam::DVec2;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// ------------------------------------------------------------------ polygon helpers (as in rlarge.rs)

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
/// Inradius (lower estimate) and a centre attaining it: grid, then pattern search.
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
                let q = p + DVec2::new(dx, dy) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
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

// ------------------------------------------------------------------ rlarge's L (floating point)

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
/// (Lf, Lb, largest side / rho, number of cyclic squares, largest side of a cyclic square / rho)
fn l_margin(v: &[DVec2], sq: &[fp::Sq], rho: f64) -> (f64, f64, f64, usize, f64) {
    let n = v.len();
    let (mut lf, mut lb, mut smax, mut ncyc) = (-1.0f64, -1.0f64, 0.0f64, 0usize);
    let mut scyc = 0.0f64;
    for s in sq {
        smax = smax.max(s.side / rho);
        let p: Vec<f64> = (0..4).map(|j| bpos(v, s.c[j], s.e[j])).collect();
        let o: Vec<f64> = (1..4).map(|j| fwd(p[0], p[j], n)).collect();
        let y: [usize; 4] = if o[0] < o[1] && o[1] < o[2] { [0, 1, 2, 3] } else if o[2] < o[1] && o[1] < o[0] { [0, 3, 2, 1] } else { continue };
        ncyc += 1;
        scyc = scyc.max(s.side / rho);
        let (mut tf, mut tb) = (f64::INFINITY, f64::INFINITY);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            tf = tf.min(arc_vmax(v, p[a], p[b], s.c[a]).max(s.side));
            tb = tb.min(arc_vmax(v, p[a], p[b], s.c[b]).max(s.side));
        }
        lf = lf.max(tf / rho - 1.0);
        lb = lb.max(tb / rho - 1.0);
    }
    (lf, lb, smax, ncyc, scyc)
}

// ------------------------------------------------------------------ the trapezoid curve (as in zset.rs)

type V = [f64; 2];
fn sub(a: V, b: V) -> V { [a[0] - b[0], a[1] - b[1]] }
fn dot(a: V, b: V) -> f64 { a[0] * b[0] + a[1] * b[1] }
fn norm(a: V) -> f64 { dot(a, a).sqrt() }

struct Poly { v: Vec<V>, cum: Vec<f64>, n: usize }
impl Poly {
    /// vertices already divided by the perimeter
    fn new(v: Vec<V>) -> Poly {
        let n = v.len();
        let mut cum = vec![0.0; n + 1];
        for i in 0..n { cum[i + 1] = cum[i] + norm(sub(v[(i + 1) % n], v[i])); }
        let per = cum[n];
        for c in cum.iter_mut() { *c /= per; }
        cum[n] = 1.0;
        Poly { v, cum, n }
    }
    fn edge(&self, s: f64) -> usize {
        let s = s.rem_euclid(1.0);
        let (mut lo, mut hi) = (0, self.n);
        while hi - lo > 1 { let mid = (lo + hi) / 2; if self.cum[mid] <= s { lo = mid } else { hi = mid } }
        lo
    }
    fn pt(&self, s: f64) -> (V, V) {
        let s = s.rem_euclid(1.0);
        let e = self.edge(s);
        let a = self.v[e]; let b = self.v[(e + 1) % self.n];
        let l = self.cum[e + 1] - self.cum[e];
        let t = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
        let w = s - self.cum[e];
        ([a[0] + t[0] * w, a[1] + t[1] * w], t)
    }
    /// max distance from X(s1) over the forward arc s1 .. s1+lam
    fn reach(&self, s1: f64, lam: f64) -> f64 {
        let (x1, _) = self.pt(s1);
        let mut m = norm(sub(self.pt(s1 + lam).0, x1));
        let s0 = s1.rem_euclid(1.0);
        for i in 0..self.n {
            let c = (self.cum[i] - s0).rem_euclid(1.0);
            if c < lam { m = m.max(norm(sub(self.v[i], x1))); }
        }
        m
    }
    /// winding number about c of (arc from X(s1) forward to X(s1+lam), then the chord back)
    fn wind(&self, s1: f64, lam: f64, c: V) -> f64 {
        let (x1, _) = self.pt(s1);
        let (x4, _) = self.pt(s1 + lam);
        let s0 = s1.rem_euclid(1.0);
        let mut vs: Vec<(f64, V)> = vec![];
        for i in 0..self.n {
            let d = (self.cum[i] - s0).rem_euclid(1.0);
            if d > 0.0 && d < lam { vs.push((d, self.v[i])); }
        }
        vs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let mut path = vec![x1];
        path.extend(vs.iter().map(|x| x.1));
        path.push(x4);
        path.push(x1);
        let mut tot = 0.0;
        for w in path.windows(2) {
            let (p, q) = (sub(w[0], c), sub(w[1], c));
            tot += (p[0] * q[1] - p[1] * q[0]).atan2(dot(p, q));
        }
        tot / std::f64::consts::TAU
    }
}

struct Ev { f: [f64; 3], j: [[f64; 4]; 3], delta: f64, a: f64, jd: [f64; 4], x1: V, x4: V, x: [V; 4] }
fn eval(p: &Poly, u: &[f64; 4]) -> Ev {
    let mut x = [[0.0; 2]; 4]; let mut t = [[0.0; 2]; 4];
    for i in 0..4 { let (a, b) = p.pt(u[i]); x[i] = a; t[i] = b; }
    let d = |i: usize, j: usize| norm(sub(x[i], x[j]));
    let dd = |i: usize, j: usize| dot(t[i], sub(x[i], x[j])) / norm(sub(x[i], x[j])).max(1e-300);
    let (d12, d23, d34, d41, d13, d24) = (d(0, 1), d(1, 2), d(2, 3), d(3, 0), d(0, 2), d(1, 3));
    let mut j = [[0.0; 4]; 3];
    j[0][0] = dd(0, 1); j[0][1] = dd(1, 0) - dd(1, 2); j[0][2] = -dd(2, 1);
    j[1][1] = dd(1, 2); j[1][2] = dd(2, 1) - dd(2, 3); j[1][3] = -dd(3, 2);
    j[2][0] = dd(0, 2); j[2][1] = -dd(1, 3); j[2][2] = dd(2, 0); j[2][3] = -dd(3, 1);
    let jd = [-dd(0, 3), 0.0, dd(2, 3), dd(3, 2) - dd(3, 0)];
    Ev { f: [d12 - d23, d23 - d34, d13 - d24], j, delta: d34 - d41, a: d12, jd, x1: x[0], x4: x[3], x }
}
fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn tangent(j: &[[f64; 4]; 3]) -> [f64; 4] {
    let mut n = [0.0; 4];
    for k in 0..4 {
        let mut m = [[0.0; 3]; 3];
        for r in 0..3 { let mut c = 0; for q in 0..4 { if q != k { m[r][c] = j[r][q]; c += 1; } } }
        n[k] = if k % 2 == 0 { det3(m) } else { -det3(m) };
    }
    let l = n.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-300);
    for k in 0..4 { n[k] /= l; }
    n
}
fn solve4(mut a: [[f64; 5]; 4]) -> Option<[f64; 4]> {
    for c in 0..4 {
        let mut p = c;
        for r in c + 1..4 { if a[r][c].abs() > a[p][c].abs() { p = r; } }
        if a[p][c].abs() < 1e-14 { return None; }
        a.swap(c, p);
        for r in 0..4 { if r != c { let f = a[r][c] / a[c][c]; for q in c..5 { a[r][q] -= f * a[c][q]; } } }
    }
    Some([a[0][4] / a[0][0], a[1][4] / a[1][1], a[2][4] / a[2][2], a[3][4] / a[3][3]])
}
fn gaps(u: &[f64; 4]) -> [f64; 4] { [u[1] - u[0], u[2] - u[1], u[3] - u[2], 1.0 - (u[3] - u[0])] }
fn mingap(u: &[f64; 4]) -> f64 { let g = gaps(u); g[0].min(g[1]).min(g[2]).min(g[3]) }

fn correct(p: &Poly, u0: &[f64; 4], tan: &[f64; 4]) -> Option<[f64; 4]> {
    let mut u = *u0;
    for _ in 0..12 {
        let e = eval(p, &u);
        let mut a = [[0.0; 5]; 4];
        for r in 0..3 { for c in 0..4 { a[r][c] = e.j[r][c]; } a[r][4] = -e.f[r]; }
        let mut off = 0.0;
        for c in 0..4 { a[3][c] = tan[c]; off += tan[c] * (u[c] - u0[c]); }
        a[3][4] = -off;
        let d = solve4(a)?;
        let mut dl = 0.0;
        for c in 0..4 { u[c] += d[c]; dl += d[c] * d[c]; }
        if mingap(&u) <= 0.0 { return None; }
        if dl.sqrt() < 1e-14 {
            let e = eval(p, &u);
            if e.f.iter().map(|x| x.abs()).fold(0.0, f64::max) < 1e-12 { return Some(u); }
        }
    }
    None
}
/// Newton on (F, delta) = 0 from an approximate labelled square
fn refine_square(p: &Poly, u0: &[f64; 4]) -> Option<[f64; 4]> {
    let mut u = *u0;
    for _ in 0..25 {
        let e = eval(p, &u);
        let mut m = [[0.0; 5]; 4];
        for r in 0..3 { for c in 0..4 { m[r][c] = e.j[r][c]; } m[r][4] = -e.f[r]; }
        for c in 0..4 { m[3][c] = e.jd[c]; }
        m[3][4] = -e.delta;
        let d = solve4(m)?;
        let mut dl = 0.0;
        for c in 0..4 { u[c] += d[c]; dl += d[c] * d[c]; }
        if mingap(&u) <= 1e-10 { return None; }
        if dl.sqrt() < 1e-14 { break; }
    }
    let e = eval(p, &u);
    if e.delta.abs() > 1e-10 || e.f.iter().any(|x| x.abs() > 1e-10) { return None; }
    Some(u)
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum End { Square, Top, Stuck }

/// What happened along one arc from a labelled square.
#[derive(Clone, Debug)]
struct ArcRep {
    end: End, endkind: String,
    mmax: f64,   // largest height / rho
    bmax: f64,   // largest b / (2 rho)
    dmin: f64,   // smallest distance of c0 from the base [x4, x1], / rho
    sweeps: usize, // number of times the base passes over c0
    steps: usize,
    uend: [f64; 4], m_end: f64, w_end: f64, side_end: f64,
    d_end: f64, // distance of c0 from the base of the end square, / rho
    base_end: [V; 2],
    sweeps_long: [usize; 3], // times c0 passes over the long sides x1x2, x2x3, x3x4
    dlong_after: f64,        // after the first base sweep: smallest distance of c0 from a long side, / rho
    amax: f64,               // largest a / rho
    wv0: [i64; 5], wv1: [i64; 5], // (w1, w2, w3, w4, wT) about c0 at the start and at a square end
    g_end: f64,              // |d delta / ds| at the end square (0 at a fold, where two squares merge)
    path: Vec<([f64; 8], bool)>, // sampled corners (x1..x4, perimeter units) and whether the base has not yet swept c0
}
/// windings about c of the four "gap arc + chord" paths and of the quadrilateral
fn wvec(p: &Poly, u: &[f64; 4], c: V) -> [i64; 5] {
    let mut w = [0i64; 5];
    for i in 0..3 { w[i] = p.wind(u[i], u[i + 1] - u[i], c).round() as i64; }
    w[3] = p.wind(u[3], 1.0 - (u[3] - u[0]), c).round() as i64;
    let x: Vec<V> = (0..4).map(|i| p.pt(u[i]).0).collect();
    let mut tot = 0.0;
    for i in 0..4 { let (a, b) = (sub(x[i], c), sub(x[(i + 1) % 4], c)); tot += (a[0] * b[1] - a[1] * b[0]).atan2(dot(a, b)); }
    w[4] = (tot / std::f64::consts::TAU).round() as i64;
    w
}

/// side of c relative to the line x4 -> x1 and whether the foot is on the segment
fn base_state(x1: V, x4: V, c: V) -> (f64, bool, f64) {
    let d = sub(x1, x4);
    let l2 = dot(d, d).max(1e-300);
    let w = sub(c, x4);
    let t = dot(w, d) / l2;
    let s = d[0] * w[1] - d[1] * w[0];
    let tc = t.clamp(0.0, 1.0);
    let q = [x4[0] + d[0] * tc, x4[1] + d[1] * tc];
    (s, (0.0..=1.0).contains(&t), norm(sub(c, q)))
}

fn trace(p: &Poly, u0: [f64; 4], rho: f64, c0: V, hmax: f64, maxsteps: usize) -> ArcRep { trace_dir(p, u0, rho, c0, hmax, maxsteps, None) }
/// As `trace`; with `dir = Some(sg)` the start is any special trapezoid and the first corner moves in the direction of sign sg.
fn trace_dir(p: &Poly, u0: [f64; 4], rho: f64, c0: V, hmax: f64, maxsteps: usize, dir: Option<f64>) -> ArcRep {
    let mut u = u0;
    let e0 = eval(p, &u);
    let mut tan = tangent(&e0.j);
    // direction of increasing delta (into the special trapezoids), or the prescribed direction of x1
    let s0: f64 = match dir { Some(sg) => tan[0] * sg, None => (0..4).map(|c| e0.jd[c] * tan[c]).sum() };
    if s0 < 0.0 { for c in 0..4 { tan[c] = -tan[c]; } }
    let mut rep = ArcRep { path: Vec::new(), end: End::Stuck, endkind: String::new(), mmax: 0.0, bmax: 0.0, dmin: f64::INFINITY, sweeps: 0, steps: 0, uend: u, m_end: 0.0, w_end: 0.0, side_end: 0.0, d_end: 0.0, base_end: [[0.0; 2]; 2], sweeps_long: [0; 3], dlong_after: f64::INFINITY, amax: 0.0, wv0: wvec(p, &u0, c0), wv1: [0; 5], g_end: 0.0 };
    { let x = e0.x; rep.path.push(([x[0][0], x[0][1], x[1][0], x[1][1], x[2][0], x[2][1], x[3][0], x[3][1]], true)); }
    let mut prev_state = base_state(e0.x1, e0.x4, c0);
    let mut prev_long = [base_state(e0.x[1], e0.x[0], c0), base_state(e0.x[2], e0.x[1], c0), base_state(e0.x[3], e0.x[2], c0)];
    let mut prev: Option<([f64; 4], f64)> = None; // last point with delta > 0, and its delta
    let mut firstneg: Option<([f64; 4], f64)> = None;
    let mut neg = 0usize;
    let mut acc = 1.0f64;
    loop {
        let g = mingap(&u);
        if g < 2e-8 {
            let gp = gaps(&u);
            rep.endkind = format!("gaps {:.1e},{:.1e},{:.1e},{:.1e}", gp[0], gp[1], gp[2], gp[3]);
            // the top: x4 -> x1 from behind (gap 4 tiny) while lambda is close to 1
            rep.end = if gp[3] < 1e-6 && (gp[1] > 1e-4 || (gp[0] < 1e-4 && gp[2] < 1e-4)) { End::Top } else { End::Stuck };
            rep.uend = u;
            return rep;
        }
        let mut h = hmax.min(0.05 * g);
        let mut nu = None;
        while h > 1e-13 {
            let mut up = u; for c in 0..4 { up[c] += h * tan[c]; }
            if mingap(&up) > 0.0 {
                if let Some(v) = correct(p, &up, &tan) {
                    let mut dl = 0.0; for c in 0..4 { dl += (v[c] - u[c]).powi(2); }
                    if dl.sqrt() < 2.0 * h { nu = Some(v); break; }
                }
            }
            h *= 0.5;
        }
        let mut forced: Option<(usize, f64)> = None;
        let v = match nu { Some(v) => v, None => {
            let mut best = (9usize, 0usize, 1.0f64);
            for i in 0..4 { let si = u[i].rem_euclid(1.0); for k in 0..=p.n { let d = (si - p.cum[k]).abs(); if d < best.2 { best = (i, k, d); } } }
            if best.2 > 1e-7 { rep.endkind = "stuck".into(); rep.uend = u; return rep; }
            let (i, k, _) = best;
            let si = u[i].rem_euclid(1.0);
            let sgn = if si >= p.cum[k] { 1.0 } else { -1.0 };
            let mut w = u; w[i] = u[i] - (si - p.cum[k]) - sgn * 1e-9;
            let others: Vec<usize> = (0..4).filter(|&c| c != i).collect();
            let mut ok = false;
            for _ in 0..30 {
                let e = eval(p, &w);
                let mut m = [[0.0; 3]; 3];
                for r in 0..3 { for c in 0..3 { m[r][c] = e.j[r][others[c]]; } }
                let dt = det3(m); if dt.abs() < 1e-18 { break; }
                let mut dl = 0.0;
                let mut d = [0.0; 3];
                for c in 0..3 { let mut mm = m; for r in 0..3 { mm[r][c] = -e.f[r]; } d[c] = det3(mm) / dt; dl += d[c] * d[c]; }
                for c in 0..3 { w[others[c]] += d[c]; }
                if mingap(&w) <= 0.0 { break; }
                if dl.sqrt() < 1e-14 { ok = true; break; }
            }
            let jump: f64 = (0..4).map(|c| (w[c] - u[c]).powi(2)).sum::<f64>().sqrt();
            if !ok || jump > 1e-5 { rep.endkind = "stuck at a vertex".into(); rep.uend = u; return rep; }
            forced = Some((i, -sgn));
            w
        } };
        let ev = eval(p, &v);
        let mut nt = tangent(&ev.j);
        let mut dl = [0.0; 4]; for c in 0..4 { dl[c] = v[c] - u[c]; }
        let s: f64 = match forced { Some((i, sg)) => nt[i] * sg, None => (0..4).map(|c| nt[c] * dl[c]).sum() };
        if s < 0.0 { for c in 0..4 { nt[c] = -nt[c]; } }
        let udelta = ev.delta;
        if udelta > 0.0 {
            let lam = v[3] - v[0];
            let b = ev.a - ev.delta;
            rep.mmax = rep.mmax.max(p.reach(v[0], lam) / rho);
            rep.bmax = rep.bmax.max(b / (2.0 * rho));
            let st = base_state(ev.x1, ev.x4, c0);
            rep.dmin = rep.dmin.min(st.2 / rho);
            if (st.0 > 0.0) != (prev_state.0 > 0.0) && (st.1 || prev_state.1) { rep.sweeps += 1; }
            prev_state = st;
            rep.amax = rep.amax.max(ev.a / rho);
            for k in 0..3 {
                let sl = base_state(ev.x[k + 1], ev.x[k], c0);
                if (sl.0 > 0.0) != (prev_long[k].0 > 0.0) && (sl.1 || prev_long[k].1) { rep.sweeps_long[k] += 1; }
                if rep.sweeps >= 1 { rep.dlong_after = rep.dlong_after.min(sl.2 / rho); }
                prev_long[k] = sl;
            }
            neg = 0;
        } else {
            neg += 1;
            if neg == 1 { firstneg = Some((v, udelta)); }
            if neg >= 2 {
                // passed a labelled square between `prev` (delta > 0) and the first negative point
                if let (Some((pu, pd)), Some((nu2, nd))) = (prev, firstneg) {
                    let w = pd / (pd - nd).max(1e-300);
                    let mut q = [0.0; 4]; for c in 0..4 { q[c] = pu[c] + w.clamp(0.0, 1.0) * (nu2[c] - pu[c]); }
                    if let Some(r) = refine_square(p, &q).or_else(|| refine_square(p, &nu2)).or_else(|| refine_square(p, &pu)) {
                        let lam = r[3] - r[0];
                        rep.end = End::Square; rep.endkind = "square".into(); rep.uend = r;
                        rep.m_end = p.reach(r[0], lam) / rho;
                        rep.w_end = p.wind(r[0], lam, c0);
                        let ee = eval(p, &r);
                        rep.side_end = ee.a / rho;
                        rep.d_end = base_state(ee.x1, ee.x4, c0).2 / rho;
                        rep.base_end = [ee.x1, ee.x4];
                        { let x = ee.x; rep.path.push(([x[0][0], x[0][1], x[1][0], x[1][1], x[2][0], x[2][1], x[3][0], x[3][1]], rep.sweeps == 0)); }
                        rep.wv1 = wvec(p, &r, c0);
                        let tt = tangent(&ee.j);
                        rep.g_end = (0..4).map(|c| ee.jd[c] * tt[c]).sum::<f64>().abs();
                        return rep;
                    }
                }
                rep.endkind = "square end not refined".into(); rep.uend = u; return rep;
            }
        }
        if udelta > 0.0 { prev = Some((v, udelta)); }
        {   // sample the path about every 4e-4 of parameter length, at most 3000 points
            acc += (0..4).map(|c| (v[c] - u[c]).powi(2)).sum::<f64>().sqrt();
            if acc > 4e-4 && rep.path.len() < 3000 { acc = 0.0; let x = ev.x; rep.path.push(([x[0][0], x[0][1], x[1][0], x[1][1], x[2][0], x[2][1], x[3][0], x[3][1]], rep.sweeps == 0)); }
        }
        u = v; tan = nt; rep.steps += 1;
        if rep.steps > maxsteps { rep.endkind = "step limit".into(); rep.uend = u; return rep; }
    }
}

// ------------------------------------------------------------------ evaluation of a polygon

#[derive(Clone, Debug)]
struct ArcInfo { dir: usize, sq: usize, lab: usize, side: f64, m0: f64, w0: f64, rep: ArcRep, bad: bool, same_square: bool, end_small: bool, u0: [f64; 4] }
#[derive(Clone, Debug)]
struct Res {
    rho: f64, per: f64, c0: DVec2, nsq: usize, ncyc: usize, lf: f64, lb: f64, smax: f64, scyc: f64,
    nsmall: [usize; 2], arcs: Vec<ArcInfo>,
    nbad: usize, nund: usize, dmin: f64, bmax: f64, mmax: f64,
    /// over arcs from W = 0 labellings (small or not): smallest start threshold / rho among those whose
    /// base sweeps over c0 (or which end at the top / at W != 0); and the smallest D over all of them
    tsweep: f64, dall: f64, nw0: usize, nsweep: usize,
    ntop: usize, ntwo: usize, gend: f64, dlong: f64, send: f64,
    /// reconnection: smallest distance (in rho, over the four corners) between an arc from a small labelling (K1)
    /// and the part before the first base sweep of an arc from a non-small W = 0 labelling that sweeps and runs to the top (K2)
    drec: f64, nk1: usize, nk2: usize, recinfo: String,
}
impl Res {
    fn l(&self) -> f64 { self.lf.min(self.lb) }
    fn summary(&self) -> String { self.summary0() + &format!("  K1 {} K2 {} drec {:.4}", self.nk1, self.nk2, if self.drec.is_finite() { self.drec } else { 99.0 }) }
    fn summary0(&self) -> String {
        format!("L {:+.4} (Lf {:+.4} Lb {:+.4})  squares {} cyclic {}  S/rho {:.4}  small labellings {}/{}  arcs: bad {} undecided {}  Dmin {:.4}  Bmax {:.4}  height {:.4}  rho {:.6}",
            self.l(), self.lf, self.lb, self.nsq, self.ncyc, self.smax, self.nsmall[0], self.nsmall[1], self.nbad, self.nund,
            if self.dmin.is_finite() { self.dmin } else { 99.0 }, self.bmax, self.mmax, self.rho)
            + &format!("  W0-arcs {} sweeping {} Tsweep {:.4}  Scyc/rho {:.4}  top {} two {} gend {:.4} send {:.4} dlong {:.4}", self.nw0, self.nsweep, if self.tsweep.is_finite() { self.tsweep } else { 99.0 }, self.scyc, self.ntop, self.ntwo, if self.gend.is_finite() { self.gend } else { 9.0 }, if self.send.is_finite() { self.send } else { 9.0 }, if self.dlong.is_finite() { self.dlong } else { 9.0 })
    }
}

/// a bad arc of the second kind: the end is a labelled square that does not wind round c0
/// (so a wrong labelling of a square that has, or could have, a small labelling)
fn end_small_or_wrong(rep: &ArcRep) -> bool { rep.wv1[4] == 0 }
fn arc_type(a: &ArcInfo) -> String {
    let r = &a.rep;
    let e = match r.end {
        End::Top => "TOP".to_string(),
        End::Stuck => "UNDECIDED".to_string(),
        End::Square => format!("square {} W{} wT{}", if a.end_small { "small" } else if r.side_end >= std::f64::consts::FRAC_1_SQRT_2 { "side>=rho/sqrt2" } else { "not-small side<rho/sqrt2" }, r.w_end.round().abs() as i64, r.wv1[4].abs()),
    };
    format!("base sweeps {} long sweeps {}/{}/{} -> {}", r.sweeps, r.sweeps_long[0], r.sweeps_long[1], r.sweeps_long[2], e)
}
fn evaluate(v: &[DVec2], hmax: f64, maxsteps: usize, all_w0: bool) -> Option<Res> {
    let n = v.len();
    let sq = fp::squares(v);
    let (rho, c0) = inradius(v);
    if !(rho > 0.0) { return None }
    let (lf, lb, smax, ncyc, scyc) = l_margin(v, &sq, rho);
    let per: f64 = (0..n).map(|i| (v[(i + 1) % n] - v[i]).length()).sum();
    let rn = rho / per;
    let cn: V = [c0.x / per, c0.y / per];
    let mut res = Res { rho, per, c0, nsq: sq.len(), ncyc, lf, lb, smax, scyc, nsmall: [0, 0], arcs: vec![], nbad: 0, nund: 0, dmin: f64::INFINITY, bmax: 0.0, mmax: 0.0, tsweep: f64::INFINITY, dall: f64::INFINITY, drec: f64::INFINITY, nk1: 0, nk2: 0, recinfo: String::new(), nw0: 0, nsweep: 0, ntop: 0, ntwo: 0, gend: f64::INFINITY, dlong: f64::INFINITY, send: f64::INFINITY };
    for dir in 0..2 {
        let vs: Vec<V> = if dir == 0 { v.iter().map(|p| [p.x / per, p.y / per]).collect() } else { v.iter().rev().map(|p| [p.x / per, p.y / per]).collect() };
        let p = Poly::new(vs);
        for (k, s) in sq.iter().enumerate() {
            // parameters of the four corners
            let mut par = [0.0f64; 4];
            for j in 0..4 {
                let e = s.e[j];
                par[j] = if dir == 0 {
                    p.cum[e] + (s.c[j] - v[e]).length() / per
                } else {
                    let jj = (2 * n - 2 - e) % n;
                    p.cum[jj] + (s.c[j] - v[(e + 1) % n]).length() / per
                };
                par[j] = par[j].rem_euclid(1.0);
            }
            let mut idx = [0usize, 1, 2, 3];
            idx.sort_by(|&a, &b| par[a].partial_cmp(&par[b]).unwrap());
            // cyclic: boundary order is a rotation of the geometric order, forwards or backwards
            let d = (idx[1] + 4 - idx[0]) % 4;
            if !(d == 1 || d == 3) || (idx[2] + 4 - idx[1]) % 4 != d || (idx[3] + 4 - idx[2]) % 4 != d { continue }
            let sp = [par[idx[0]], par[idx[1]], par[idx[2]], par[idx[3]]];
            for lab in 0..4 {
                let mut u = [0.0; 4];
                for c in 0..4 { let q = lab + c; u[c] = sp[q % 4] + if q >= 4 { 1.0 } else { 0.0 }; }
                let lam = u[3] - u[0];
                let m0 = p.reach(u[0], lam) / rn;
                let small = m0 < 1.0;
                if small { res.nsmall[dir] += 1; }
                let wq = p.wind(u[0], lam, cn);
                if !small && (!all_w0 || wq.round() as i64 != 0) { continue }
                let Some(u) = refine_square(&p, &u) else { if small { res.nund += 1; } continue };
                let w0 = p.wind(u[0], u[3] - u[0], cn);
                let rep = trace(&p, u, rn, cn, hmax, maxsteps);
                if w0.round() as i64 == 0 {
                    res.nw0 += 1;
                    res.dall = res.dall.min(rep.dmin);
                    let swept = rep.end == End::Top || rep.sweeps >= 1 || (rep.end == End::Square && rep.w_end.round() as i64 != 0);
                    if swept { res.nsweep += 1; res.tsweep = res.tsweep.min(m0); }
                }
                if !small {
                    res.arcs.push(ArcInfo { dir, sq: k, lab, side: s.side / rho, m0, w0, rep, bad: false, same_square: false, end_small: false, u0: u });
                    continue
                }
                let mut same = false;
                let mut end_small = false;
                let bad = match rep.end {
                    End::Top => true,
                    End::Square => {
                        end_small = rep.m_end < 1.0;
                        // the same square, another labelling?
                        let mut a: Vec<f64> = u.iter().map(|x| x.rem_euclid(1.0)).collect();
                        let mut b: Vec<f64> = rep.uend.iter().map(|x| x.rem_euclid(1.0)).collect();
                        a.sort_by(|x, y| x.partial_cmp(y).unwrap()); b.sort_by(|x, y| x.partial_cmp(y).unwrap());
                        same = (0..4).all(|i| (a[i] - b[i]).abs() < 1e-7);
                        rep.sweeps % 2 == 1 || rep.w_end.round() as i64 != 0
                    }
                    End::Stuck => false,
                };
                if rep.end == End::Stuck { res.nund += 1 }
                if bad { res.nbad += 1 }
                if rep.end == End::Top { res.ntop += 1 }
                let nl: usize = rep.sweeps_long.iter().sum();
                if bad && rep.end == End::Square && end_small_or_wrong(&rep) { res.ntwo += 1 }
                if bad && rep.end == End::Square { res.gend = res.gend.min(rep.g_end); res.send = res.send.min(rep.side_end); }
                if bad && nl == 0 { res.dlong = res.dlong.min(rep.dlong_after); }
                res.dmin = res.dmin.min(rep.dmin);
                res.bmax = res.bmax.max(rep.bmax);
                res.mmax = res.mmax.max(rep.mmax);
                res.arcs.push(ArcInfo { dir, sq: k, lab, side: s.side / rho, m0, w0, rep, bad, same_square: same, end_small, u0: u });
            }
        }
    }
    // reconnection distance, per direction
    for dir in 0..2 {
        let k1: Vec<&ArcInfo> = res.arcs.iter().filter(|a| a.dir == dir && a.m0 < 1.0 && !a.rep.path.is_empty()).collect();
        let k2: Vec<&ArcInfo> = res.arcs.iter().filter(|a| a.dir == dir && a.m0 >= 1.0 && a.w0.round() as i64 == 0 && a.rep.end == End::Top && a.rep.sweeps % 2 == 1).collect();
        res.nk1 += k1.len(); res.nk2 += k2.len();
        for a in &k1 { for b in &k2 {
            let sa = (a.rep.path.len() / 400).max(1); let sb = (b.rep.path.len() / 400).max(1);
            // exact end of K1 against exact start of K2 (a fold of the two squares joins the arcs)
            if let (Some((pa, _)), Some((pb, _))) = (a.rep.path.last(), b.rep.path.first()) { if a.rep.end == End::Square {
                let d: f64 = (0..8).map(|i| (pa[i] - pb[i]).powi(2)).sum::<f64>().sqrt() / rn;
                if d < res.drec { res.drec = d; res.recinfo = format!("dir {} END of K1 sq{} lab{} (side {:.3}, thr {:.3}; end side {:.4}, end thr {:.4}, |d delta/ds| {:.5}) against START of K2 sq{} lab{} (side {:.4}, thr {:.4})", dir, a.sq, a.lab, a.side, a.m0, a.rep.side_end, a.rep.m_end, a.rep.g_end, b.sq, b.lab, b.side, b.m0); }
            } }
            for (ia, (pa, _)) in a.rep.path.iter().enumerate().step_by(sa) { for (ib, (pb, pre)) in b.rep.path.iter().enumerate().step_by(sb) {
                if !*pre { continue }
                let d: f64 = (0..8).map(|i| (pa[i] - pb[i]).powi(2)).sum::<f64>().sqrt() / rn;
                if d < res.drec { res.drec = d; res.recinfo = format!("dir {} K1 sq{} lab{} (side {:.3}, thr {:.3}) at {:.2} of its path [end {:?}, end side {:.3}, end thr {:.3}]; K2 sq{} lab{} (side {:.3}, thr {:.3}) at {:.2} of its path",
                    dir, a.sq, a.lab, a.side, a.m0, ia as f64 / a.rep.path.len() as f64, a.rep.end, a.rep.side_end, a.rep.m_end, b.sq, b.lab, b.side, b.m0, ib as f64 / b.rep.path.len() as f64); }
            } }
        } }
    }
    Some(res)
}

/// The test of drafts/move-the-point.md, in floating point.  A point c inside P is ADMISSIBLE (for a
/// direction) if every rho-small labelling has W_c even and the other three labellings of its
/// square have W_c odd.  A genuinely bad arc changes the parity of W_c between its ends for EVERY
/// admissible c.  Returns (admissible points tested, those with the same parity at both ends).
fn admissible_test(v: &[DVec2], r: &Res, a: &ArcInfo) -> (usize, usize) {
    let n = v.len();
    let vs: Vec<V> = if a.dir == 0 { v.iter().map(|p| [p.x / r.per, p.y / r.per]).collect() } else { v.iter().rev().map(|p| [p.x / r.per, p.y / r.per]).collect() };
    let p = Poly::new(vs);
    let _ = n;
    let smalls: Vec<[f64; 4]> = r.arcs.iter().filter(|x| x.dir == a.dir && x.m0 < 1.0).map(|x| x.u0).collect();
    let par = |u: &[f64; 4], c: V| (p.wind(u[0], u[3] - u[0], c).round() as i64).rem_euclid(2);
    let rot = |u: &[f64; 4]| [u[1], u[2], u[3], u[0] + 1.0];
    let (lo, hi) = bbox(v);
    let g = 60;
    let (mut adm, mut same) = (0usize, 0usize);
    for i in 0..g { for j in 0..g {
        let q = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if !inside(v, q) || bdist(v, q) < 0.02 * r.rho { continue }
        let c: V = [q.x / r.per, q.y / r.per];
        let mut ok = true;
        for u in &smalls {
            if par(u, c) != 0 { ok = false; break }
            let mut w = *u;
            for _ in 0..3 { w = rot(&w); if par(&w, c) != 1 { ok = false; break } }
            if !ok { break }
        }
        if !ok { continue }
        adm += 1;
        if par(&a.u0, c) == par(&a.rep.uend, c) { same += 1; }
    } }
    (adm, same)
}
fn report(v: &[DVec2], hmax: f64) {
    if !well_simple(v, 1e-9) { println!("not simple"); return }
    let Some(r) = evaluate(v, hmax, 2_000_000, true) else { println!("degenerate"); return };
    println!("FLOATING POINT, UNCONFIRMED  (step {hmax})");
    println!("{}", r.summary());
    println!("closest K1-K2: {}", r.recinfo);
    for a in &r.arcs {
        let e = match a.rep.end {
            End::Top => "TOP".to_string(),
            End::Square => format!("square (side {:.4} rho, threshold {:.4}, {}, W {:+.2}, c0 at {:.4} rho from its base{})", a.rep.side_end, a.rep.m_end, if a.end_small { "small" } else { "not small" }, a.rep.w_end, a.rep.d_end, if a.same_square { ", SAME SQUARE" } else { "" }),
            End::Stuck => format!("UNDECIDED ({})", a.rep.endkind),
        };
        if a.bad && a.rep.end == End::Square {
            let (adm, same) = admissible_test(v, &r, a);
            println!("  admissible points tested (60 x 60 grid, depth >= 0.02 rho): {adm}; with EQUAL parity of W at the two ends: {same}  => {}", if adm == 0 { "no admissible point found" } else if same > 0 { "HARMLESS (some admissible point is swept an even number of times)" } else { "CANDIDATE: every tested admissible point changes parity" });
            let b = a.rep.base_end;
            println!("  end base x1 = ({:.6}, {:.6})  x4 = ({:.6}, {:.6})   c0 = ({:.6}, {:.6})", b[0][0] * r.per, b[0][1] * r.per, b[1][0] * r.per, b[1][1] * r.per, r.c0.x, r.c0.y);
        }
        println!("  dir {}  square {} lab {}  side {:.4} rho  threshold {:.4}  W0 {:+.2}  ->  {}   height {:.4}  b/(2 rho) {:.4}  D {:.4}  sweeps {}  steps {}{}",
            if a.dir == 0 { "fwd" } else { "rev" }, a.sq, a.lab, a.side, a.m0, a.w0, e, a.rep.mmax, a.rep.bmax, a.rep.dmin, a.rep.sweeps, a.rep.steps, if a.bad { "   <== BAD ARC" } else { "" });
        println!("      type: {}   start (w1,w2,w3,w4,wT) {:?}  end {:?}  a/rho <= {:.4}  |d delta/ds| at end {:.4}", arc_type(a), a.rep.wv0, a.rep.wv1, a.rep.amax, a.rep.g_end);
    }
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
#[derive(Clone, Copy, PartialEq)]
enum Obj { D, LD, L, T, S, Top, Two, Rec, LS }
fn objective(r: &Res, o: Obj) -> f64 {
    let d = if r.dmin.is_finite() { r.dmin - 0.3 * r.bmax } else { 9.0 };
    match o {
        Obj::D => if r.nbad > 0 { -1.0 - r.nbad as f64 } else { d },
        Obj::LD => r.l() + 0.3 * if r.nbad > 0 { -1.0 } else { d.min(3.0) },
        Obj::L => if r.nbad > 0 { r.l() } else { 50.0 + r.l() },
        // L among polygons all of whose cyclic squares have side < rho / sqrt2 (penalty outside)
        Obj::S => r.l() + 20.0 * (r.scyc - 0.7071).max(0.0),
        // an arc from a small labelling to the top: keep a bad arc and drive its end square to a fold
        Obj::Top => if r.ntop > 0 { -3.0 } else if r.nbad > 0 { -1.0 + r.gend.min(1.0) } else { 5.0 + if r.dmin.is_finite() { r.dmin } else { 9.0 } },
        // two sweeps: keep a bad arc and bring a long side back over c0
        Obj::Two => if r.ntwo > 0 { -3.0 } else if r.nbad > 0 { -1.0 + r.dlong.min(1.0) * 0.5 } else { 5.0 + if r.dmin.is_finite() { r.dmin } else { 9.0 } },
        // towards a sweeping arc that starts at a small labelling: threshold of the start of a sweeping arc
        Obj::LS => if r.ntop > 0 { r.l() + 20.0 * (r.scyc - 0.7071).max(0.0) } else { 50.0 + r.l() },
        Obj::Rec => if r.ntop > 0 || r.ntwo > 0 { -3.0 } else if r.drec.is_finite() { r.drec } else { 50.0 },
        Obj::T => if r.nbad > 0 { -1.0 - r.nbad as f64 } else if r.tsweep.is_finite() { r.tsweep - 1.0 } else if r.dall.is_finite() { 20.0 + r.dall } else { 60.0 },
    }
}
fn value(v: &[DVec2], hmax: f64, all_w0: bool) -> Option<Res> {
    if !well_simple(v, 2e-4) { return None }
    evaluate(v, hmax, 60_000, all_w0)
}
/// exact simplicity of the rounded polygon (rational arithmetic)
fn exact_simple(v: &[DVec2]) -> Option<(String, Vec<DVec2>)> {
    let text = enc(v);
    let q = exact::parse_poly(&text).ok()?;
    if !exact::is_simple(&q) { return None }
    let w = parse(&text);
    Some((text, w))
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

fn descend(name: &str, start: &[DVec2], secs: f64, seed: u64, nmax: usize, obj: Obj, outdir: &str, evals: &AtomicU64) -> String {
    let hmax = 1.5e-3;
    let mut r = Rng::new(seed);
    let t0 = Instant::now();
    let Some(e0) = value(start, hmax, matches!(obj, Obj::T | Obj::Rec)) else { return format!("{name}\t{}\tnan\tnan\tstart not simple or degenerate\t{}", start.len(), enc(start)) };
    let f0 = objective(&e0, obj);
    let (mut cur, mut fcur) = (start.to_vec(), f0);
    let (mut best, mut fbest, mut ebest) = (cur.clone(), fcur, e0.clone());
    let mut nev = 0u64;
    let mut stale = 0u64;
    let mut found_bad = e0.nbad > 0;
    let temp = 0.001;
    let safe = name.replace(|c: char| !c.is_ascii_alphanumeric(), "_");
    'outer: loop {
        if t0.elapsed().as_secs_f64() > secs { break }
        for _ in 0..20 {
            let (lo, hi) = bbox(&cur);
            let cand = mutate(&cur, &mut r, (hi - lo).max_element(), nmax.max(start.len()));
            let Some(e) = value(&cand, hmax, matches!(obj, Obj::T | Obj::Rec)) else { continue };
            nev += 1;
            let fc = objective(&e, obj);
            stale += 1;
            if fc <= fcur || r.f() < ((fcur - fc) / temp).exp() {
                if fc < fbest {
                    // before a new record is kept: exact simplicity, and the same value at a finer step
                    let Some((text, w)) = exact_simple(&cand) else { continue };
                    let Some(e2) = evaluate(&w, hmax / 15.0, 1_500_000, matches!(obj, Obj::T | Obj::Rec)) else { continue };
                    let f2 = objective(&e2, obj);
                    if !(f2 < fbest) { continue }
                    cur = w.clone(); fcur = f2;
                    best = w; fbest = f2; ebest = e2.clone();
                    stale = 0;
                    // a bad arc must also be seen at a third, finer step before it is written out
                    let bad3 = e2.nbad > 0 && evaluate(&best, hmax / 50.0, 5_000_000, matches!(obj, Obj::T | Obj::Rec)).map(|e| e.nbad > 0).unwrap_or(false);
                    if bad3 && !found_bad {
                        found_bad = true;
                        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/candidates.txt")).unwrap();
                        writeln!(f, "{name}|{text}").unwrap();
                        writeln!(f, "# {}", e2.summary()).unwrap();
                        f.flush().unwrap();
                        std::fs::write(format!("{outdir}/cand_{safe}.poly"), &text).unwrap();
                        if obj == Obj::D { break 'outer }
                    }
                    if obj == Obj::Rec && (e2.ntop > 0 || e2.ntwo > 0) {
                        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/candidates_top.txt")).unwrap();
                        writeln!(f, "{name}|{text}\n# {}", e2.summary()).unwrap();
                        f.flush().unwrap();
                        break 'outer
                    }
                    if matches!(obj, Obj::Top | Obj::Two | Obj::L | Obj::Rec | Obj::LS) {
                        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/trail_{safe}.txt")).unwrap();
                        writeln!(f, "{:.1}\t{:+.5}\t{}\t{}", t0.elapsed().as_secs_f64(), f2, e2.summary(), text).unwrap();
                    }
                } else {
                    cur = cand; fcur = fc;
                }
            }
            if stale > 4000 { cur = best.clone(); fcur = fbest; stale = 0; }
        }
    }
    evals.fetch_add(nev, Ordering::SeqCst);
    let text = enc(&best);
    std::fs::write(format!("{outdir}/best_{safe}.poly"), &text).unwrap();
    format!("{name}\t{}\t{:+.5}\t{:+.5}\t{}\t{}\t{}\t{}", start.len(), f0, fbest, nev, ebest.summary(), best.len(), text)
}

fn run(file: &str, outdir: &str, secs: f64, threads: usize, seed: u64, nmax: usize, obj: Obj) {
    let starts = read_starts(file);
    std::fs::create_dir_all(outdir).unwrap();
    let next = AtomicUsize::new(0);
    let total = AtomicU64::new(0);
    let log = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")).unwrap());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= starts.len() { break }
                let (name, v) = &starts[i];
                let row = descend(name, v, secs, seed.wrapping_add(i as u64 * 7919), nmax, obj, outdir, &total);
                let mut f = log.lock().unwrap();
                writeln!(f, "{row}").unwrap();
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
                let row = if !well_simple(v, 1e-9) { format!("{name}\t{}\tnot simple", v.len()) } else {
                    match evaluate(v, 2e-4, 2_000_000, true) { Some(e) => {
                        let mut t = format!("{name}\t{}\t{}", v.len(), e.summary());
                        for a in e.arcs.iter().filter(|a| a.m0 < 1.0) { t.push_str(&format!("\nARCTYPE\t{}\t{}", if a.dir == 0 { "fwd" } else { "rev" }, arc_type(a))); }
                        t }, None => format!("{name}\t{}\tdegenerate", v.len()) }
                };
                println!("{row}");
                rows.lock().unwrap().push(row);
            });
        }
    });
}

// ------------------------------------------------------------------ designed starts

fn family(path: &str, m: f64) -> Vec<DVec2> {
    std::fs::read_to_string(path).expect("family file").lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| {
        let x: Vec<f64> = l.split_whitespace().map(|t| t.parse().unwrap()).collect();
        DVec2::new(m * x[0] + x[2], m * x[1] + x[3])
    }).collect()
}
/// A chamber (regular k-gon of radius 1) with a funnel on its right side: the funnel has its
/// mouth of width `mouth` on the chamber, length `len`, and ends in a small notch (a rectangle
/// `nw` wide and `nd` deep, slightly sheared) at its narrow end of width `tip`.
fn funnel(k: usize, mouth: f64, len: f64, tip: f64, nw: f64, nd: f64, shear: f64, tilt: f64) -> Vec<DVec2> {
    let mut out = Vec::new();
    let a0 = (mouth * 0.5f64).asin();
    // chamber arc from angle a0 counter-clockwise round to -a0
    for i in 0..=k {
        let ang = a0 + (std::f64::consts::TAU - 2.0 * a0) * i as f64 / k as f64;
        out.push(DVec2::new(ang.cos(), ang.sin()));
    }
    let x0 = a0.cos();
    // lower wall of the funnel, the notch, the upper wall (counter-clockwise)
    let yt = tilt;
    out.push(DVec2::new(x0 + len, yt - tip * 0.5));
    out.push(DVec2::new(x0 + len + 0.02 * len, yt - nw * 0.5));
    out.push(DVec2::new(x0 + len + nd, yt - nw * 0.5 + shear));
    out.push(DVec2::new(x0 + len + nd * 1.03, yt + nw * 0.5 + shear));
    out.push(DVec2::new(x0 + len + 0.03 * len, yt + nw * 0.5));
    out.push(DVec2::new(x0 + len, yt + tip * 0.5));
    out
}
/// A chamber with a long thin spike whose tip carries a small notch square.
fn spike(k: usize, base: f64, len: f64, tipw: f64, nd: f64, skew: f64) -> Vec<DVec2> {
    let mut out = Vec::new();
    let a0 = (base * 0.5f64).asin();
    for i in 0..=k {
        let ang = a0 + (std::f64::consts::TAU - 2.0 * a0) * i as f64 / k as f64;
        out.push(DVec2::new(ang.cos(), ang.sin()));
    }
    let x0 = a0.cos();
    out.push(DVec2::new(x0 + len, skew - tipw * 0.5));
    out.push(DVec2::new(x0 + len + nd, skew - tipw * 0.47));
    out.push(DVec2::new(x0 + len + nd * 1.02, skew + tipw * 0.49));
    out.push(DVec2::new(x0 + len, skew + tipw * 0.5));
    out
}
fn gen_starts() {
    let mut r = Rng::new(20261201);
    let emit = |name: String, v: Vec<DVec2>| { if well_simple(&v, 2e-4) { println!("{name}|{}", enc(&v)) } };
    // family files: copies in data/ (the program is run from the repository
    // directory); the directory can be changed with the environment variable DOORWAYS_DATA
    let dir = std::env::var("DOORWAYS_DATA").unwrap_or_else(|_| "data".to_string());
    let (hub, rooms) = (format!("{dir}/hub16.txt"), format!("{dir}/rooms13.txt"));
    let (hub, rooms) = (hub.as_str(), rooms.as_str());
    for m in [3.0, 8.0, 20.0, 135.0] { emit(format!("H({m})"), family(hub, m)) }
    for m in [5.0, 15.0, 40.0] { emit(format!("P({m})"), family(rooms, m)) }
    for k in [9usize, 13] {
        for mouth in [0.3, 0.7, 1.2] {
            for len in [0.5, 1.5, 3.0] {
                for tip in [0.05, 0.15, 0.4] {
                    let nw = tip * (0.5 + 0.4 * r.f());
                    emit(format!("funnel k{k} mouth{mouth} len{len} tip{tip}"), funnel(k, mouth, len, tip, nw, nw * (0.8 + 0.5 * r.f()), 0.02 * nw * r.sym(), 0.05 * r.sym()));
                }
            }
        }
        for base in [0.2, 0.5, 1.0] {
            for len in [0.8, 2.0, 4.0] {
                for tipw in [0.04, 0.12] {
                    emit(format!("spike k{k} base{base} len{len} tip{tipw}"), spike(k, base, len, tipw, tipw * (0.7 + 0.6 * r.f()), 0.05 * r.sym()));
                }
            }
        }
    }
}

/// All points c inside the polygon with dist(c, P) >= lo lie in the union of the printed cells.
/// Subdivision with the 1-Lipschitz bound; f64 with a safety margin of 1e-9 * size (not interval
/// arithmetic).  Prints the bounding box of the surviving cells.
fn incentre_box(v: &[DVec2], lo: f64, tol: f64) {
    let (blo, bhi) = bbox(v);
    let size = (bhi - blo).max_element();
    let mut cells = vec![(blo + (bhi - blo) * 0.5, size * 0.5)];
    let safe = 1e-9 * size;
    loop {
        let mut next = Vec::new();
        for &(q, h) in &cells {
            // every point of the cell is within h*sqrt2 of q; dist(., P) is 1-Lipschitz; outside points have "negative" depth
            let d = if inside(v, q) { bdist(v, q) } else { -bdist(v, q) };
            if d + h * std::f64::consts::SQRT_2 + safe < lo { continue }
            if h <= tol { next.push((q, h)); continue }
            for (sx, sy) in [(-0.5, -0.5), (0.5, -0.5), (-0.5, 0.5), (0.5, 0.5)] { next.push((q + DVec2::new(sx, sy) * h, h * 0.5)); }
        }
        let done = next.iter().all(|c| c.1 <= tol);
        cells = next;
        if done || cells.len() > 4_000_000 { break }
    }
    let (mut lo2, mut hi2) = (DVec2::splat(f64::INFINITY), DVec2::splat(f64::NEG_INFINITY));
    for &(q, h) in &cells { lo2 = lo2.min(q - DVec2::splat(h)); hi2 = hi2.max(q + DVec2::splat(h)); }
    println!("points with depth >= {lo}: {} cells of half-width <= {tol}; bounding box x in [{:.6}, {:.6}], y in [{:.6}, {:.6}]", cells.len(), lo2.x, hi2.x, lo2.y, hi2.y);
}

// ------------------------------------------------------------------ exact check of the two-sweep local model
/// Exact (integer) verification of the local model of drafts/two-sweeps.md, Section 3.2.
/// All coordinates are multiplied by 10, so every quantity is an integer (i128).
fn model_check() {
    type P = (i128, i128);
    let v: [P; 12] = [(-55, -360), (55, -360), (55, 320), (123, 320), (123, -80), (125, -80), (125, 340),
        (-125, 340), (-125, -80), (-123, -80), (-123, 320), (-55, 320)];
    let n = v.len();
    let cr = |a: P, b: P, c: P| (b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0);
    let d2 = |a: P, b: P| (a.0 - b.0).pow(2) + (a.1 - b.1).pow(2);
    // signed area (counterclockwise iff positive)
    let area2: i128 = (0..n).map(|i| v[i].0 * v[(i + 1) % n].1 - v[(i + 1) % n].0 * v[i].1).sum();
    println!("signed area x 2 (scaled by 100): {area2}  ({})", if area2 > 0 { "counterclockwise" } else { "CLOCKWISE" });
    // simplicity: no two non-adjacent closed sides meet; adjacent sides meet only in the common vertex
    let on = |a: P, b: P, c: P| cr(a, b, c) == 0 && (c.0 - a.0) * (c.0 - b.0) <= 0 && (c.1 - a.1) * (c.1 - b.1) <= 0;
    let meet = |a: P, b: P, c: P, d: P| {
        let (o1, o2, o3, o4) = (cr(a, b, c).signum(), cr(a, b, d).signum(), cr(c, d, a).signum(), cr(c, d, b).signum());
        (o1 * o2 < 0 && o3 * o4 < 0) || on(a, b, c) || on(a, b, d) || on(c, d, a) || on(c, d, b)
    };
    let mut simple = true;
    for i in 0..n { for j in i + 1..n {
        let (a, b, c, d) = (v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]);
        if j == i + 1 || (i == 0 && j == n - 1) {
            // adjacent: the far end points must not lie on the other side
            let (p, q, r) = if j == i + 1 { (a, b, d) } else { (c, d, b) }; // p-q, q-r share q
            if on(p, q, r) || on(q, r, p) { simple = false; println!("adjacent sides {i},{j} overlap"); }
        } else if meet(a, b, c, d) { simple = false; println!("sides {i},{j} meet"); }
    } }
    println!("simple: {simple}");
    // depth of (0,0): squared distance to each closed side, exact as a rational num/den
    let mut best: Option<(i128, i128)> = None;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        let (ex, ey) = (b.0 - a.0, b.1 - a.1);
        let t = -(a.0 * ex + a.1 * ey); let l = ex * ex + ey * ey;
        let (num, den) = if t <= 0 { (d2(a, (0, 0)), 1) } else if t >= l { (d2(b, (0, 0)), 1) } else { (cr(a, b, (0, 0)).pow(2), l) };
        if best.map(|(bn, bd)| num * bd < bn * den).unwrap_or(true) { best = Some((num, den)); }
    }
    let (bn, bd) = best.unwrap();
    println!("squared depth of (0,0), scaled by 100: {bn}/{bd}  (= 55^2 = 3025 iff depth 11/2): {}", bn == 3025 * bd);
    // (0,0) inside: crossing number of the ray to +x (no vertex has y = 0)
    let mut cnt = 0;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.1 > 0) != (b.1 > 0) { // crossing at x = a.0 + (0 - a.1) (b.0 - a.0)/(b.1 - a.1) > 0 ?
            let num = a.0 * (b.1 - a.1) - a.1 * (b.0 - a.0); let den = b.1 - a.1;
            if (num > 0) == (den > 0) && num != 0 { cnt += 1; } } }
    println!("(0,0) inside: {}", cnt % 2 == 1);
    // the family: T = 10 t, integer T from -300 to 60 (t in steps of 1/10); the identities are polynomial in T
    let mut ok = true;
    for tt in -300..=60i128 {
        let x: [P; 4] = [(55, tt), (125, tt + 240), (-125, tt + 240), (-55, tt)];
        let sides = [1usize, 5, 7, 11];
        for k in 0..4 { let (a, b) = (v[sides[k]], v[(sides[k] + 1) % n]); if !on(a, b, x[k]) { ok = false; println!("T={tt}: x{} not on side {}", k + 1, sides[k]); } }
        if d2(x[0], x[1]) != 62500 || d2(x[1], x[2]) != 62500 || d2(x[2], x[3]) != 62500 { ok = false; println!("T={tt}: long sides"); }
        if d2(x[3], x[0]) != 12100 { ok = false; println!("T={tt}: base"); }
        if d2(x[0], x[2]) != 90000 || d2(x[1], x[3]) != 90000 { ok = false; println!("T={tt}: diagonals"); }
        // convex type: x1 x2 x3 x4 is a convex quadrilateral, counterclockwise
        for k in 0..4 { if cr(x[k], x[(k + 1) % 4], x[(k + 2) % 4]) <= 0 { ok = false; println!("T={tt}: not convex ccw at {k}"); } }
    }
    println!("for T = 10t = -300..60: corners on sides 1, 5, 7, 11 (increasing: cyclic order), a^2 = 625, b^2 = 121, diagonals^2 = 900, convex counterclockwise: {ok}");
    println!("  (the squared distances do not depend on t: (25/2 - 11/2)^2 + 24^2 = 625, 25^2 = 625, 11^2 = 121, (25/2 + 11/2)^2 + 24^2 = 900; corners on the sides iff -36 <= t <= 32 and -8 <= t + 24 <= 34, i.e. -32 <= t <= 10)");
    // sweeps
    let base0 = on((-55, 0), (55, 0), (0, 0));
    let long24 = on((125, 0), (-125, 0), (0, 0));
    println!("t = 0: (0,0) on the base [x4, x1]: {base0};  t = -24: (0,0) on the long side [x2, x3]: {long24}");
    for (name, tt) in [("t = 3", 30i128), ("t = -12", -120), ("t = -27", -270)] {
        let x: [P; 4] = [(55, tt), (125, tt + 240), (-125, tt + 240), (-55, tt)];
        let ins = (0..4).all(|k| cr(x[k], x[(k + 1) % 4], (0, 0)) > 0);
        println!("  {name}: (0,0) strictly inside the quadrilateral: {ins}; side of base line: {}; side of line x2x3: {}", cr(x[3], x[0], (0, 0)).signum(), cr(x[1], x[2], (0, 0)).signum());
    }
}

// ------------------------------------------------------------------ follow a family from a given special trapezoid
/// `follow "<poly>" x1x,x1y;x2x,x2y;x3x,x3y;x4x,x4y [h=STEP]`: Newton onto the trapezoid curve from four
/// approximate points on the boundary (in boundary order), then trace both ways; floating point.
fn follow(v: &[DVec2], pts: &[DVec2], hmax: f64) {
    let n = v.len();
    let per: f64 = (0..n).map(|i| (v[(i + 1) % n] - v[i]).length()).sum();
    let (rho, c0) = inradius(v);
    let p = Poly::new(v.iter().map(|q| [q.x / per, q.y / per]).collect());
    let cn: V = [c0.x / per, c0.y / per];
    let mut u = [0.0f64; 4];
    for (k, q) in pts.iter().enumerate() {
        let mut best = (f64::INFINITY, 0.0);
        for e in 0..n { let (a, b) = (v[e], v[(e + 1) % n]); let d = b - a; let t = ((*q - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
            let dist = (a + d * t - *q).length(); if dist < best.0 { best = (dist, p.cum[e] + t * d.length() / per); } }
        u[k] = best.1;
    }
    for k in 1..4 { while u[k] < u[k - 1] { u[k] += 1.0; } }
    let e = eval(&p, &u);
    let tan = tangent(&e.j);
    let Some(u) = correct(&p, &u, &tan) else { println!("Newton onto the curve failed (residual {:?})", e.f); return };
    let e = eval(&p, &u);
    println!("inradius {:.6} at ({:.6}, {:.6})  [floating point]", rho, c0.x, c0.y);
    println!("start: a = {:.6}, b = {:.6}, delta > 0: {}, winding vector (w1,w2,w3,w4;wT) = {:?}", e.a * per, (e.a - e.delta) * per, e.delta > 0.0, wvec(&p, &u, cn));
    for sg in [1.0, -1.0] {
        let r = trace_dir(&p, u, rho / per, cn, hmax, 3_000_000, Some(sg));
        println!("direction {:+}: end {:?} ({}), steps {}, base sweeps {}, long-side sweeps {:?}, a max {:.3} rho, b max {:.3} rho, height max {:.3} rho, end vector {:?}, vector at last point {:?}",
            sg, r.end, r.endkind, r.steps, r.sweeps, r.sweeps_long, r.amax, 2.0 * r.bmax, r.mmax, r.wv1, wvec(&p, &r.uend, cn));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("eval") => {
            let v = parse(&a[2]);
            let h = a.iter().find_map(|s| s.strip_prefix("h=")).and_then(|s| s.parse().ok()).unwrap_or(2e-4);
            report(&v, h);
        }
        Some("screen") => screen(&a[2], a.get(3).and_then(|s| s.parse().ok()).unwrap_or(8)),
        Some("gen") => gen_starts(),
        Some("model") => model_check(),
        Some("follow") => { let h = a.iter().find_map(|s| s.strip_prefix("h=")).and_then(|s| s.parse().ok()).unwrap_or(1e-4); follow(&parse(&a[2]), &parse(&a[3]), h) }
        Some("nbhd") => {
            // types of the arcs from small labellings with base sweeps, over random small perturbations
            let v = parse(&a[2]);
            let eps: f64 = a[3].parse().unwrap();
            let cnt: usize = a[4].parse().unwrap();
            let (lo, hi) = bbox(&v);
            let size = (hi - lo).max_element();
            let mut r = Rng::new(99);
            let mut tally: std::collections::BTreeMap<String, usize> = Default::default();
            for _ in 0..cnt {
                let w: Vec<DVec2> = v.iter().map(|p| *p + DVec2::new(r.sym(), r.sym()) * eps * size).collect();
                if !well_simple(&w, 2e-4) { continue }
                let Some(e) = evaluate(&w, 1e-4, 2_000_000, false) else { continue };
                // the arc from the largest small labelling (the one that carried the bad arc)
                let mut best: Option<&ArcInfo> = None;
                for x in e.arcs.iter().filter(|x| x.m0 < 1.0) { if best.map(|b| x.side > b.side).unwrap_or(true) { best = Some(x); } }
                let key = match best { Some(x) => format!("{}  [start side {:.2} rho]", arc_type(x), (x.side * 20.0).round() / 20.0), None => "no small labelling".to_string() };
                *tally.entry(key).or_default() += 1;
            }
            for (k, n) in tally { println!("{n:6}  {k}"); }
        }
        Some("incentre") => incentre_box(&parse(&a[2]), a[3].parse().unwrap(), a.get(4).and_then(|s| s.parse().ok()).unwrap_or(1e-3)),
        Some("run") => {
            let obj = match a.get(8).map(|s| s.as_str()) { Some("ld") => Obj::LD, Some("l") => Obj::L, Some("t") => Obj::T, Some("s") => Obj::S, Some("top") => Obj::Top, Some("two") => Obj::Two, Some("rec") => Obj::Rec, Some("ls") => Obj::LS, _ => Obj::D };
            run(&a[2], &a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap(), obj)
        }
        _ => eprintln!("usage: badarc eval \"<poly>\" [h=STEP] | screen FILE [threads] | gen | run FILE OUT secs threads seed nmax d|ld|l"),
    }
}
