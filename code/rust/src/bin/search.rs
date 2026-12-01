//! Test of the WIDEST-DOORWAY statement  S(P) >= c * Y_top,K(P).
//!
//! FLOATING POINT: this program proposes polygons; `exact` checks them.
//!
//! Copy of the Jordan lab's erosion_test.rs with more yardsticks.  A split (saddle of d at
//! level n) is K-significant if both component peaks are >= K n.
//!   Y_top,K = the LARGEST level n of a K-significant split (rho if there is none).
//! erosion_test's Y_K is the smallest such level; K = 1 there is r*.
//!
//!   search top "<x,y;...>"            S, rho, every split, Y_top,K and Y_A,theta
//!   search zoo data/zoo.txt           the table of known polygons
//!   YTOP=<K> [FDIV=60] search anneal <start> <chains> <seconds> <t0> <seed> [nmax]
//!        minimises S / Y_top,K with every edge and separation >= Y_top,K / FDIV.
//!
//! AREA-SHARE yardstick (added later):  Y_A,theta = the LOWEST level of a split whose smaller
//! side holds at least the fraction theta of the polygon's area (rho if there is none).
//!   YAREA=<theta> [FDIV=600] search anneal ...     minimises S / Y_A,theta
//!
//! QUASI (bounded turning, added last):  K = `fp::turning`, the three-point constant.
//!   search quasi "<x,y;...>" | <file of name|polygon lines>     S, diam, K, S K / diam
//!   QUASI=prod search anneal ...       minimises S K / diam
//!   QUASI=prodrho search anneal ...    minimises S K / rho (rho = inradius)
//!   QUASI=<K0> search anneal ...       minimises S / diam among polygons with K <= K0
//!   QUASIRHO=<K0> search anneal ...    minimises S / rho among polygons with K <= K0
//!        MSCALE=<f>: mutation scale f * rho (default 0.1).
//!   HOT=x,y,r (any anneal mode): only vertices within r of (x, y) may move, appear or vanish.
//!
//! Everything below is erosion_test.rs unless marked WIDEST, AREA-SHARE or QUASI.
//!
//! Test of the statement  S(P) >= c * r*(P).
//!
//! d(x) = distance from x to the boundary of the simple polygon P, D_r = {d >= r},
//! rho = max d (inradius), r* = first r at which D_r splits into two or more
//! pieces when r is raised from 0 (r* = rho if it never splits).  S = side of
//! the largest inscribed square (complete enumeration from floor_poly.rs).
//!
//!   erosion_test eval "<x,y;x,y;...>"      S, rho, r* (exact-candidate method and grid method)
//!   erosion_test anneal <start> <chains> <seconds> <t0> <seed> [nmax=26]
//!        start: random | star | ell | comb | spiral | dumbbell | hub3 | hub4 | hub5 | poly:<x,y;...>
//!        minimises S/r* with every edge and every non-adjacent separation >= r*/10.
//!
//! With TRANS=1 the annealer only accepts polygons near the split threshold:
//! (b) a split with r* >= 0.6 rho, or (a) no split but a "near waist": a
//! candidate segment of half-length rc <= 1.2 rho whose midpoint has
//! d >= 0.8 rc.  Moves are then absolute (start polygons should have size
//! about 2) and the bounding box is capped at 10.
//!
//! YARDSTICKS (subcommand `yard`, and the annealer with YK=<K>, optional YW=1):
//!   every split (saddle of d at level n) has two sides; the "component peak"
//!   of a side is the largest d reachable from the saddle without passing a
//!   lower saddle, the "whole peak" is the largest d anywhere on that side of
//!   the pinch segment.  Y_K = the smallest split level n whose two component
//!   peaks are both >= K n (rho if there is none); YW=1 uses whole peaks.
//!   K = 1 is r*.  Y_M (grid, `yard` only) = the lowest level r at which the
//!   component of D_r holding the deepest point has less than half the area
//!   of D_r (rho if never).
//!   With YK set the feature constraint is: every edge and separation >= rho/150.
//!
//! LOCAL FORM (subcommands `pinch`, `pinchrand`, and the annealer with PF=<form>):
//!   a pinch is a split segment pq of length w.  For every pinch the largest
//!   inscribed square "at" it is found in five senses:
//!     c1 / c2 : one corner within 1w / 2w of p and another within 1w / 2w of q
//!     cross   : a side of the square crosses or touches the segment pq
//!     w1 / w2 : at least one corner within 1w / 2w of p or of q
//!   and its side / w is reported (0 if there is no such square).
//!   CAPPED form: the target is not w but t = min(w, sqrt2 * p), p = the smaller of the two
//!   component peaks of the pinch; `pinch` and `pinchrand` also report side / t (CAP lines),
//!   and PF=c2cap|w2cap minimises it.
//!   PF=c1|c2|cross|w1|w2 makes the annealer minimise the smallest such value
//!   over the pinches of the polygon (polygons without a pinch are rejected).
//!
//! r*, method A (used by the annealer; exact up to the side test): D_r can only
//! split at a saddle of d, and a saddle is the midpoint m of a segment ab with
//! a a reflex vertex and b a reflex vertex or the foot of a on a non-adjacent
//! edge, with d(m) = |ab|/2 =: r (the disc on ab as diameter is empty).  Points
//! of ab have d <= r, so D_s for s > r cannot cross ab: it splits there exactly
//! when both sides of ab contain a point with d > r.  That is tested first
//! locally (d just off m along the bisector) and, if the local test fails on a
//! side (flat corridor), against the local maxima of d found from a coarse grid
//! by hill climbing.  r* = min(rho, smallest such r).
//!
//! r*, method B (cross-check in `eval`): d sampled on a GRID x GRID lattice,
//! superlevel sets swept downward with union-find; r* = the lowest level at
//! which two components that both rise more than 2 grid steps above it merge.
#![allow(
    missing_docs,
    dead_code,
    clippy::pedantic,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]


use doorways::fp;

use glam::DVec2;
use std::f64::consts::{PI, TAU};
use std::time::Instant;

fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
}

fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    if l2 == 0.0 {
        return p.distance(a);
    }
    let t = ((p - a).dot(d) / l2).clamp(0.0, 1.0);
    p.distance(a + d * t)
}

fn is_simple(v: &[DVec2]) -> bool {
    let n = v.len();
    let o = |a: DVec2, b: DVec2, c: DVec2| cross(b - a, c - a);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) {
                continue;
            }
            let (c, d) = (v[j], v[(j + 1) % n]);
            let (o1, o2, o3, o4) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
            if (o1 > 0.0) != (o2 > 0.0) && (o3 > 0.0) != (o4 > 0.0) {
                return false;
            }
        }
    }
    true
}

fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (b.x - a.x) * (p.y - a.y) / (b.y - a.y) {
            c = !c;
        }
    }
    c
}

/// d(p): distance to the boundary, negative outside.
fn dist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    let m = (0..n)
        .map(|i| seg_dist(p, v[i], v[(i + 1) % n]))
        .fold(f64::INFINITY, f64::min);
    if inside(v, p) { m } else { -m }
}

fn area(v: &[DVec2]) -> f64 {
    let n = v.len();
    0.5 * (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum::<f64>()
}

fn feature(v: &[DVec2]) -> f64 {
    let n = v.len();
    let mut m = f64::INFINITY;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        m = m.min(a.distance(b));
        for j in i + 2..n {
            if i == 0 && j == n - 1 {
                continue;
            }
            let (c, d) = (v[j], v[(j + 1) % n]);
            m = m
                .min(seg_dist(a, c, d))
                .min(seg_dist(b, c, d))
                .min(seg_dist(c, a, b))
                .min(seg_dist(d, a, b));
        }
    }
    m
}

fn climb(v: &[DVec2], p0: DVec2, step0: f64) -> (f64, DVec2) {
    let (mut p, mut c) = (p0, dist(v, p0));
    let mut step = step0;
    let floor = step0 * 1e-7;
    while step > floor {
        let mut moved = false;
        for k in 0..16 {
            let a = TAU * k as f64 / 16.0;
            let q = p + DVec2::new(a.cos(), a.sin()) * step;
            let cq = dist(v, q);
            if cq > c {
                c = cq;
                p = q;
                moved = true;
            }
        }
        if !moved {
            step *= 0.5;
        }
    }
    (c, p)
}

/// Local maxima of d (lower estimates): coarse grid + hill climbing, plus the
/// points equidistant from three edge lines.  Sorted, largest first.
fn maxima(v: &[DVec2], grid: usize) -> Vec<(f64, DVec2)> {
    let n = v.len();
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let ext = hi - lo;
    let h = ext / grid as f64;
    let mut dd = vec![-1.0f64; grid * grid];
    for i in 0..grid {
        for j in 0..grid {
            dd[i * grid + j] = dist(
                v,
                lo + DVec2::new(h.x * (i as f64 + 0.5), h.y * (j as f64 + 0.5)),
            );
        }
    }
    let mut out: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..grid {
        for j in 0..grid {
            let c = dd[i * grid + j];
            if c <= 0.0 {
                continue;
            }
            let mut is_max = true;
            for (di, dj) in [(-1i64, 0i64), (1, 0), (0, -1), (0, 1), (-1, -1), (1, 1), (-1, 1), (1, -1)] {
                let (a, b) = (i as i64 + di, j as i64 + dj);
                if a >= 0 && b >= 0 && (a as usize) < grid && (b as usize) < grid && dd[a as usize * grid + b as usize] > c {
                    is_max = false;
                    break;
                }
            }
            if is_max {
                let p = lo + DVec2::new(h.x * (i as f64 + 0.5), h.y * (j as f64 + 0.5));
                out.push(climb(v, p, h.max_element()));
            }
        }
    }
    // points at equal distance from three edge lines (inward side)
    let sgn = area(v).signum();
    let nrm: Vec<DVec2> = (0..n)
        .map(|i| {
            let e = (v[(i + 1) % n] - v[i]).normalize();
            DVec2::new(-e.y, e.x) * sgn
        })
        .collect();
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                // n_i.(x - v_i) = r, etc: unknowns x, y, r
                let rows = [(nrm[i], v[i]), (nrm[j], v[j]), (nrm[k], v[k])];
                let a = [
                    [rows[0].0.x, rows[0].0.y, -1.0],
                    [rows[1].0.x, rows[1].0.y, -1.0],
                    [rows[2].0.x, rows[2].0.y, -1.0],
                ];
                let b = [rows[0].0.dot(rows[0].1), rows[1].0.dot(rows[1].1), rows[2].0.dot(rows[2].1)];
                let det = |m: [[f64; 3]; 3]| {
                    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
                };
                let d0 = det(a);
                if d0.abs() < 1e-12 {
                    continue;
                }
                let mut sol = [0.0; 3];
                for c in 0..3 {
                    let mut m = a;
                    for r in 0..3 {
                        m[r][c] = b[r];
                    }
                    sol[c] = det(m) / d0;
                }
                if sol[2] <= 0.0 {
                    continue;
                }
                let p = DVec2::new(sol[0], sol[1]);
                let dp = dist(v, p);
                if dp >= sol[2] * (1.0 - 1e-9) {
                    out.push((dp, p));
                }
            }
        }
    }
    out.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    out
}

#[derive(Clone, Copy, Debug)]
struct Split {
    r: f64,
    a: DVec2,
    b: DVec2,
    ia: usize,
    ib: usize,
}

struct Ero {
    rho: f64,
    centre: DVec2,
    rstar: f64,
    split: Option<Split>,
    near: bool,
}

/// Method A.
fn erosion(v: &[DVec2], grid: usize) -> Ero {
    let n = v.len();
    let mx = maxima(v, grid);
    let (rho, centre) = mx.first().copied().unwrap_or((0.0, v[0]));
    let sgn = area(v).signum();
    let reflex: Vec<bool> = (0..n)
        .map(|i| sgn * cross(v[i] - v[(i + n - 1) % n], v[(i + 1) % n] - v[i]) < 0.0)
        .collect();
    let mut cand: Vec<Split> = Vec::new();
    for i in 0..n {
        if !reflex[i] {
            continue;
        }
        for j in i + 1..n {
            if reflex[j] {
                cand.push(Split { r: v[i].distance(v[j]) / 2.0, a: v[i], b: v[j], ia: i, ib: j });
            }
        }
        for e in 0..n {
            if e == i || (e + 1) % n == i {
                continue;
            }
            let (c, d) = (v[e], v[(e + 1) % n]);
            let dd = d - c;
            let t = (v[i] - c).dot(dd) / dd.length_squared();
            if t <= 0.0 || t >= 1.0 {
                continue;
            }
            let q = c + dd * t;
            cand.push(Split { r: v[i].distance(q) / 2.0, a: v[i], b: q, ia: i, ib: e });
        }
    }
    cand.sort_by(|x, y| x.r.partial_cmp(&y.r).unwrap());
    let mut near = false;
    for c in cand {
        if c.r <= 0.0 {
            continue;
        }
        if c.r > 1.2 * rho {
            break;
        }
        let m = (c.a + c.b) * 0.5;
        let dm = dist(v, m);
        if dm >= 0.8 * c.r {
            near = true;
        }
        if c.r >= rho || dm < c.r * (1.0 - 1e-9) {
            continue;
        }
        let u = {
            let w = (c.b - c.a).normalize();
            DVec2::new(-w.y, w.x)
        };
        let mut ok = true;
        for side in [1.0, -1.0] {
            if dist(v, m + u * (side * 0.02 * c.r)) > c.r * (1.0 + 1e-9) {
                continue;
            }
            // global test: a known maximum with d > r on this side of the line through a, b,
            // inside the same piece of P cut by ab
            let piece = piece_of(v, &c, side > 0.0);
            if !mx
                .iter()
                .take_while(|(d, _)| *d > c.r * (1.0 + 1e-6))
                .any(|(_, p)| inside(&piece, *p))
            {
                ok = false;
                break;
            }
        }
        if ok {
            return Ero { rho, centre, rstar: c.r, split: Some(c), near };
        }
    }
    Ero { rho, centre, rstar: rho, split: None, near }
}

#[derive(Clone, Debug)]
struct Saddle {
    c: Split,
    /// component peaks (left, right of a->b)
    comp: [f64; 2],
    /// whole-side peaks
    whole: [f64; 2],
}

/// All splits of the eroded sets, lowest first, with the peaks of their two sides.
fn saddles(v: &[DVec2], grid: usize) -> (f64, DVec2, Vec<Saddle>) {
    let n = v.len();
    let mx = maxima(v, grid);
    let (rho, centre) = mx.first().copied().unwrap_or((0.0, v[0]));
    let sgn = area(v).signum();
    let reflex: Vec<bool> = (0..n)
        .map(|i| sgn * cross(v[i] - v[(i + n - 1) % n], v[(i + 1) % n] - v[i]) < 0.0)
        .collect();
    let mut cand: Vec<Split> = Vec::new();
    for i in 0..n {
        if !reflex[i] {
            continue;
        }
        for j in i + 1..n {
            if reflex[j] {
                cand.push(Split { r: v[i].distance(v[j]) / 2.0, a: v[i], b: v[j], ia: i, ib: j });
            }
        }
        for e in 0..n {
            if e == i || (e + 1) % n == i {
                continue;
            }
            let (c, d) = (v[e], v[(e + 1) % n]);
            let dd = d - c;
            let t = (v[i] - c).dot(dd) / dd.length_squared();
            if t <= 0.0 || t >= 1.0 {
                continue;
            }
            let q = c + dd * t;
            cand.push(Split { r: v[i].distance(q) / 2.0, a: v[i], b: q, ia: i, ib: e });
        }
    }
    cand.sort_by(|x, y| x.r.partial_cmp(&y.r).unwrap());
    // (split, left piece, membership of every maximum in the left piece, local rise per side, whole peaks)
    let mut found: Vec<(Split, Vec<DVec2>, Vec<bool>, [f64; 2], [f64; 2])> = Vec::new();
    for c in cand {
        if c.r <= 0.0 || c.r >= rho {
            continue;
        }
        let m = (c.a + c.b) * 0.5;
        if dist(v, m) < c.r * (1.0 - 1e-9) {
            continue;
        }
        if found.iter().any(|f| ((f.0.a + f.0.b) * 0.5).distance(m) < 1e-6 * c.r) {
            continue;
        }
        let w = (c.b - c.a).normalize();
        let u = DVec2::new(-w.y, w.x);
        let left = piece_of(v, &c, true);
        let memb: Vec<bool> = mx.iter().map(|(_, p)| inside(&left, *p)).collect();
        let mut rise = [0.0; 2];
        let mut whole = [0.0; 2];
        let mut ok = true;
        for (k, side) in [1.0, -1.0].into_iter().enumerate() {
            rise[k] = dist(v, m + u * (side * 0.02 * c.r));
            let best = mx
                .iter()
                .zip(&memb)
                .filter(|&(_, &l)| l == (k == 0))
                .map(|((d, _), _)| *d)
                .fold(0.0, f64::max);
            whole[k] = best.max(rise[k]);
            if whole[k] <= c.r * (1.0 + 1e-6) && rise[k] <= c.r * (1.0 + 1e-9) {
                ok = false;
            }
        }
        if ok {
            found.push((c, left, memb, rise, whole));
        }
    }
    let mut out = Vec::new();
    for (si, f) in found.iter().enumerate() {
        let mid = (f.0.a + f.0.b) * 0.5;
        // lower splits and the side of each on which this saddle lies
        let lower: Vec<(usize, bool)> = found
            .iter()
            .enumerate()
            .filter(|(ti, t)| *ti != si && t.0.r < f.0.r)
            .map(|(ti, t)| (ti, inside(&t.1, mid)))
            .collect();
        let mut comp = [0.0; 2];
        for k in 0..2 {
            let best = mx
                .iter()
                .enumerate()
                .filter(|(mi, _)| f.2[*mi] == (k == 0))
                .filter(|(mi, _)| lower.iter().all(|&(ti, sd)| found[ti].2[*mi] == sd))
                .map(|(_, (d, _))| *d)
                .fold(0.0, f64::max);
            comp[k] = best.max(f.3[k]).max(f.0.r);
        }
        out.push(Saddle { c: f.0, comp, whole: f.4 });
    }
    (rho, centre, out)
}

/// WIDEST: largest level of a K-significant split, rho if none.
fn top_k(rho: f64, sd: &[Saddle], k: f64) -> f64 {
    sd.iter()
        .filter(|s| s.comp[0].min(s.comp[1]) >= k * s.c.r)
        .map(|s| s.c.r)
        .fold(None, |m: Option<f64>, r| Some(m.map_or(r, |x| x.max(r))))
        .unwrap_or(rho)
}

/// AREA-SHARE: lowest split whose smaller side holds at least `theta` of the polygon's
/// area (rho if there is none).  theta -> 0 gives r*; theta > 1/2 gives rho.
fn area_k(v: &[DVec2], rho: f64, sd: &[Saddle], theta: f64) -> f64 {
    let total = area(v).abs();
    for s in sd {
        let a = area(&piece_of(v, &s.c, true)).abs();
        if a.min(total - a) >= theta * total {
            return s.c.r;
        }
    }
    rho
}

/// One table row per polygon of a `name|x,y;x,y;...` file: S, rho, r*, and S over each yardstick.
fn zoo(path: &str) {
    let body = std::fs::read_to_string(path).unwrap();
    println!("{:<40} {:>3} {:>3} {:>11} {:>11} {:>7} {:>7} | S/Y_top K=2, K=3 | S/Y_A theta=0.02, 0.12, 0.2", "polygon", "n", "sq", "S", "rho", "S/rho", "S/r*");
    let mut low = [f64::INFINITY; 6];
    for line in body.lines().filter(|l| !l.starts_with('#') && l.contains('|')) {
        let (name, poly) = line.split_once('|').unwrap();
        let v = parse_poly(poly);
        let sq = fp::squares(&v);
        let s = sq.first().map_or(f64::NAN, |x| x.side);
        let (rho, _, sd) = saddles(&v, 96);
        let rstar = sd.first().map_or(rho, |x| x.c.r);
        let vals = [s / rstar, s / top_k(rho, &sd, 2.0), s / top_k(rho, &sd, 3.0), s / area_k(&v, rho, &sd, 0.02), s / area_k(&v, rho, &sd, 0.12), s / area_k(&v, rho, &sd, 0.2)];
        for (l, x) in low.iter_mut().zip(vals) {
            *l = l.min(x);
        }
        println!(
            "{:<40} {:>3} {:>3} {:>11.4} {:>11.4} {:>7.3} {:>7.3} | {:>8.3} {:>8.3} | {:>8.3} {:>8.3} {:>8.3}",
            name, v.len(), sq.len(), s, rho, s / rho, vals[0], vals[1], vals[2], vals[3], vals[4], vals[5]
        );
    }
    println!("smallest: S/r* {:.4}   S/Y_top K=2 {:.4}, K=3 {:.4}   S/Y_A 0.02 {:.4}, 0.12 {:.4}, 0.2 {:.4}", low[0], low[1], low[2], low[3], low[4], low[5]);
}

/// QUASI: S, diameter, bounded-turning constant K and S K / diameter, one row per polygon of a
/// `name|x,y;...` file (or one polygon given inline).
fn quasi(arg: &str) {
    let rows: Vec<(String, Vec<DVec2>)> = if std::path::Path::new(arg).exists() {
        let body = std::fs::read_to_string(arg).unwrap();
        body.lines()
            .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
            .map(|l| match l.split_once('|') {
                Some((name, poly)) => (name.to_string(), parse_poly(poly)),
                None => (arg.to_string(), parse_poly(l.trim_start_matches("POLY").trim())),
            })
            .collect()
    } else {
        vec![("polygon".to_string(), parse_poly(arg))]
    };
    println!("{:<40} {:>3} {:>3} {:>11} {:>11} {:>11} {:>9} {:>9} {:>9}", "polygon", "n", "sq", "S", "diam", "rho", "K", "S K/diam", "S K/rho");
    let mut low = f64::INFINITY;
    let mut lowr = f64::INFINITY;
    for (name, v) in rows {
        let sq = fp::squares(&v);
        let s = sq.first().map_or(f64::NAN, |x| x.side);
        let (k, a, b) = fp::turning(&v, 8);
        let d = fp::diameter(&v);
        let (rho, _, _) = saddles(&v, 96);
        low = low.min(s * k / d);
        lowr = lowr.min(s * k / rho);
        println!("{:<40} {:>3} {:>3} {:>11.4} {:>11.4} {:>11.4} {:>9.3} {:>9.4} {:>9.4}   K at ({:.3},{:.3})-({:.3},{:.3})", name, v.len(), sq.len(), s, d, rho, k, s * k / d, s * k / rho, a.x, a.y, b.x, b.y);
    }
    println!("smallest S K / diam: {low:.4}   smallest S K / rho: {lowr:.4}");
}

/// WIDEST: report for one polygon.
fn top(v: &[DVec2]) {
    let sq = fp::squares(v);
    let smax = sq.first().map_or(f64::NAN, |s| s.side);
    let (rho, _, sd) = saddles(v, 96);
    println!(
        "n = {}  simple = {}  feature = {:.5}  squares = {}  S = {:.5}  rho = {:.5}  S/rho = {:.4}",
        v.len(), is_simple(v), feature(v), sq.len(), smax, rho, smax / rho
    );
    for s in &sd {
        let m = (s.c.a + s.c.b) * 0.5;
        println!(
            "  split n = {:.5} at ({:.3},{:.3}): component peaks {:.4}, {:.4} (min/n = {:.3})",
            s.c.r, m.x, m.y, s.comp[0], s.comp[1], s.comp[0].min(s.comp[1]) / s.c.r
        );
    }
    for k in [1.0, 1.5, 2.0, 3.0, 5.0, 10.0] {
        let y = top_k(rho, &sd, k);
        println!("TOP K = {k:.1}: Y_top = {y:.5}  S/Y_top = {:.4}", smax / y);
    }
    let total = area(v).abs();
    for s in &sd {
        let a = area(&piece_of(v, &s.c, true)).abs();
        println!("  split n = {:.5}: smaller side holds {:.4} of the area", s.c.r, a.min(total - a) / total);
    }
    for th in [0.01, 0.022, 0.05, 0.12, 0.2, 0.35] {
        let y = area_k(v, rho, &sd, th);
        println!("AREA theta = {th}: Y_A = {y:.5}  S/Y_A = {:.4}", smax / y);
    }
}

fn yard_k(rho: f64, sd: &[Saddle], k: f64, whole: bool) -> f64 {
    for s in sd {
        let p = if whole { s.whole } else { s.comp };
        if p[0].min(p[1]) >= k * s.c.r {
            return s.c.r;
        }
    }
    rho
}

/// Y_M on a grid: lowest level at which the component of the deepest point has
/// less than half of the area of D_r.  Returns (Y_M, grid step).
fn yard_m(v: &[DVec2], grid: usize) -> (f64, f64) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let ext = hi - lo;
    let h = ext.max_element() / grid as f64;
    let (gx, gy) = ((ext.x / h).ceil() as usize + 1, (ext.y / h).ceil() as usize + 1);
    let pos = |i: usize, j: usize| lo + DVec2::new(i as f64 * h, j as f64 * h);
    let mut d = vec![-1.0f64; gx * gy];
    let threads = 8;
    let chunk = gx.div_ceil(threads);
    std::thread::scope(|sc| {
        for (t, part) in d.chunks_mut(chunk * gy).enumerate() {
            sc.spawn(move || {
                for (q, x) in part.iter_mut().enumerate() {
                    let (i, j) = (t * chunk + q / gy, q % gy);
                    *x = dist(v, pos(i, j));
                }
            });
        }
    });
    let mut order: Vec<usize> = (0..gx * gy).filter(|&q| d[q] > h).collect();
    order.sort_by(|&a, &b| d[b].partial_cmp(&d[a]).unwrap());
    let Some(&x0) = order.first() else {
        return (0.0, h);
    };
    let rho = d[x0];
    let mut parent: Vec<usize> = (0..gx * gy).collect();
    let mut size = vec![1usize; gx * gy];
    let mut added = vec![false; gx * gy];
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut ym = rho;
    for (cnt, &q) in order.iter().enumerate() {
        added[q] = true;
        let (i, j) = (q / gy, q % gy);
        let mut nb = Vec::with_capacity(4);
        if i > 0 {
            nb.push(q - gy);
        }
        if i + 1 < gx {
            nb.push(q + gy);
        }
        if j > 0 {
            nb.push(q - 1);
        }
        if j + 1 < gy {
            nb.push(q + 1);
        }
        for o in nb {
            if !added[o] || d[o] + d[q] <= h {
                continue;
            }
            let (ra, rb) = (find(&mut parent, q), find(&mut parent, o));
            if ra != rb {
                parent[ra] = rb;
                size[rb] += size[ra];
            }
        }
        let r0 = find(&mut parent, x0);
        if 2 * size[r0] < cnt + 1 {
            ym = d[q];
        }
    }
    (ym, h)
}

const FORMS: [&str; 5] = ["c1", "c2", "cross", "w1", "w2"];

fn seg_seg_dist(a: DVec2, b: DVec2, c: DVec2, d: DVec2) -> f64 {
    let o = |p: DVec2, q: DVec2, r: DVec2| cross(q - p, r - p);
    let (o1, o2, o3, o4) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
    if (o1 > 0.0) != (o2 > 0.0) && (o3 > 0.0) != (o4 > 0.0) {
        return 0.0;
    }
    seg_dist(a, c, d).min(seg_dist(b, c, d)).min(seg_dist(c, a, b)).min(seg_dist(d, a, b))
}

/// For one pinch: best side / w in each of the five senses.
fn at_pinch(sq: &[fp::Sq], c: &Split) -> [f64; 5] {
    let w = 2.0 * c.r;
    let mut best = [0.0f64; 5];
    for s in sq {
        let dp: Vec<f64> = s.c.iter().map(|x| x.distance(c.a)).collect();
        let dq: Vec<f64> = s.c.iter().map(|x| x.distance(c.b)).collect();
        let mut ok = [false; 5];
        for (k, cc) in [1.0, 2.0].into_iter().enumerate() {
            let lim = cc * w * (1.0 + 1e-9);
            ok[k] = (0..4).any(|i| dp[i] <= lim && (0..4).any(|j| j != i && dq[j] <= lim));
            ok[3 + k] = (0..4).any(|i| dp[i] <= lim || dq[i] <= lim);
        }
        ok[2] = (0..4).any(|i| seg_seg_dist(s.c[i], s.c[(i + 1) % 4], c.a, c.b) <= 1e-6 * w);
        for k in 0..5 {
            if ok[k] {
                best[k] = best[k].max(s.side / w);
            }
        }
    }
    best
}

/// w / min(w, sqrt2 * smaller component peak)
fn cap_factor(s: &Saddle) -> f64 {
    let w = 2.0 * s.c.r;
    w / w.min(std::f64::consts::SQRT_2 * s.comp[0].min(s.comp[1]))
}

static CAPMIN: std::sync::Mutex<[f64; 2]> = std::sync::Mutex::new([f64::INFINITY; 2]);
static CAPFAIL: std::sync::Mutex<[usize; 2]> = std::sync::Mutex::new([0; 2]);

fn pinch_report(v: &[DVec2], verbose: bool) -> Option<(usize, [usize; 5], [f64; 5])> {
    let sq = fp::squares(v);
    let (rho, _, sd) = saddles(v, 64);
    let smax = sq.first().map_or(f64::NAN, |s| s.side);
    let mut cnt = [0usize; 5];
    let mut mn = [f64::INFINITY; 5];
    for s in &sd {
        let b = at_pinch(&sq, &s.c);
        for k in 0..5 {
            if b[k] >= 1.0 - 1e-6 {
                cnt[k] += 1;
            }
            mn[k] = mn[k].min(b[k]);
        }
        {
            let f = cap_factor(s);
            let (c2, w2) = (b[1] * f, b[4] * f);
            let mut m = CAPMIN.lock().unwrap();
            m[0] = m[0].min(c2);
            m[1] = m[1].min(w2);
            let mut fl = CAPFAIL.lock().unwrap();
            if c2 < 1.0 - 1e-6 {
                fl[0] += 1;
            }
            if w2 < 1.0 - 1e-6 {
                fl[1] += 1;
            }
            if verbose {
                println!("  CAP target t = {:.5}: side/t  c2 {:.4}  one-corner-2w {:.4}", 2.0 * s.c.r / f, c2, w2);
            }
        }
        if verbose {
            println!(
                "  pinch w = {:.5} from ({:.3},{:.3}) to ({:.3},{:.3}), side peaks {:.4}/{:.4}: best square side/w  c1 {:.4}  c2 {:.4}  cross {:.4}  one-corner-1w {:.4}  one-corner-2w {:.4}",
                2.0 * s.c.r, s.c.a.x, s.c.a.y, s.c.b.x, s.c.b.y, s.comp[0], s.comp[1], b[0], b[1], b[2], b[3], b[4]
            );
        }
    }
    if verbose {
        println!(
            "PINCH n = {} squares = {} S = {:.5} rho = {:.5} S/rho = {:.4} pinches = {}  with a square of side >= w: c1 {} c2 {} cross {} w1 {} w2 {}  smallest side/w: c1 {:.4} c2 {:.4} cross {:.4} w1 {:.4} w2 {:.4}",
            v.len(), sq.len(), smax, rho, smax / rho, sd.len(), cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], mn[0], mn[1], mn[2], mn[3], mn[4]
        );
        for s in sq.iter().take(8) {
            println!(
                "  square side {:.5} corners {}",
                s.side,
                s.c.iter().map(|p| format!("({:.3},{:.3})", p.x, p.y)).collect::<Vec<_>>().join(" ")
            );
        }
    }
    Some((sd.len(), cnt, mn))
}

fn pinch_random(count: usize, seed: u64) {
    let mut r = Rng::new(seed);
    let (mut polys, mut with, mut total) = (0usize, 0usize, 0usize);
    let mut cnt = [0usize; 5];
    let mut mn = [f64::INFINITY; 5];
    let mut shown = 0;
    while polys < count {
        let n = 8 + r.below(13);
        let v: Vec<DVec2> = (0..n)
            .map(|i| {
                let a = TAU * (i as f64 + 0.6 * r.sym()) / n as f64;
                DVec2::new(a.cos(), a.sin()) * (3.0 + 17.0 * r.f())
            })
            .collect();
        if !is_simple(&v) || feature(&v) < 0.3 {
            continue;
        }
        polys += 1;
        let (np, c, m) = pinch_report(&v, false).unwrap();
        if np > 0 {
            with += 1;
        }
        total += np;
        for k in 0..5 {
            cnt[k] += c[k];
            mn[k] = mn[k].min(m[k]);
        }
        if np > 0 && m[4] < 1.0 - 1e-6 && shown < 3 {
            shown += 1;
            println!("EXAMPLE pinch with no square of side >= w having a corner within 2w of an endpoint (w2 = {:.4}):", m[4]);
            println!("POLY {}", enc(&v, 4));
        }
    }
    let (cm, cf) = (*CAPMIN.lock().unwrap(), *CAPFAIL.lock().unwrap());
    println!(
        "CAPPED form over all pinches: smallest side/t  c2 {:.4}  w2 {:.4};  pinches failing: c2 {}  w2 {}",
        cm[0], cm[1], cf[0], cf[1]
    );
    println!(
        "RANDOM polygons {polys}, with at least one pinch {with}, pinches {total}; pinches with a square of side >= w: c1 {} c2 {} cross {} w1 {} w2 {};  smallest side/w: c1 {:.4} c2 {:.4} cross {:.4} w1 {:.4} w2 {:.4}",
        cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], mn[0], mn[1], mn[2], mn[3], mn[4]
    );
}

const KS: [f64; 7] = [1.0, std::f64::consts::SQRT_2, 1.5, 2.0, 3.0, 5.0, 10.0];

fn yard(v: &[DVec2]) {
    let sq = fp::squares(v);
    let smax = sq.first().map_or(f64::NAN, |s| s.side);
    let (rho, centre, sd) = saddles(v, 96);
    println!(
        "n = {}  simple = {}  feature = {:.5}  squares = {}  S = {:.5}  rho = {:.5} at ({:.3},{:.3})  S/rho = {:.4}",
        v.len(),
        is_simple(v),
        feature(v),
        sq.len(),
        smax,
        rho,
        centre.x,
        centre.y,
        smax / rho
    );
    if let Some(s) = sq.first() {
        println!(
            "  largest square: corners {}  edges {:?}",
            s.c.iter().map(|p| format!("({:.3},{:.3})", p.x, p.y)).collect::<Vec<_>>().join(" "),
            s.e
        );
    }
    for s in sd.iter().take(8) {
        let m = (s.c.a + s.c.b) * 0.5;
        println!(
            "  split n = {:.5} at ({:.3},{:.3}): component peaks {:.4}, {:.4} (min/n = {:.3});  whole-side peaks {:.4}, {:.4} (min/n = {:.3})",
            s.c.r,
            m.x,
            m.y,
            s.comp[0],
            s.comp[1],
            s.comp[0].min(s.comp[1]) / s.c.r,
            s.whole[0],
            s.whole[1],
            s.whole[0].min(s.whole[1]) / s.c.r
        );
    }
    for k in KS {
        let (yc, yw) = (yard_k(rho, &sd, k, false), yard_k(rho, &sd, k, true));
        println!(
            "YARD K = {k:.3}: Y(component) = {yc:.5}  S/Y = {:.4}   Y(whole side) = {yw:.5}  S/Y = {:.4}",
            smax / yc,
            smax / yw
        );
    }
    let g: usize = std::env::var("GRID").map_or(1000, |s| s.parse().unwrap());
    let (ym, h) = yard_m(v, g);
    println!("YARD M: Y_M = {ym:.5} (grid step {h:.5})  S/Y = {:.4}", smax / ym);
}

/// The piece of P cut off by the segment ab that lies to the left (true) or right of a->b.
fn piece_of(v: &[DVec2], c: &Split, left: bool) -> Vec<DVec2> {
    let n = v.len();
    // a = vertex ia; b on edge ib (or vertex ib)
    let mut p1 = vec![c.a];
    let mut q = (c.ia + 1) % n;
    loop {
        p1.push(v[q]);
        if q == c.ib {
            break;
        }
        q = (q + 1) % n;
    }
    p1.push(c.b);
    let mut p2 = vec![c.b];
    let mut q = (c.ib + 1) % n;
    loop {
        p2.push(v[q]);
        if q == c.ia {
            break;
        }
        q = (q + 1) % n;
    }
    p2.push(c.a);
    let m = (c.a + c.b) * 0.5;
    let w = (c.b - c.a).normalize();
    let u = DVec2::new(-w.y, w.x);
    let probe = m + u * (if left { 1.0 } else { -1.0 }) * 1e-3 * c.a.distance(c.b);
    if inside(&p1, probe) { p1 } else { p2 }
}

/// Method B: grid + union-find.  Returns (rho, r*, grid step, location of the split).
fn erosion_grid(v: &[DVec2], grid: usize) -> (f64, f64, f64, Option<DVec2>) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let ext = hi - lo;
    let h = ext.max_element() / grid as f64;
    let (gx, gy) = ((ext.x / h).ceil() as usize + 1, (ext.y / h).ceil() as usize + 1);
    let pos = |i: usize, j: usize| lo + DVec2::new(i as f64 * h, j as f64 * h);
    let mut d = vec![-1.0f64; gx * gy];
    let threads = 8;
    let chunk = gx.div_ceil(threads);
    std::thread::scope(|sc| {
        for (t, part) in d.chunks_mut(chunk * gy).enumerate() {
            sc.spawn(move || {
                for (q, x) in part.iter_mut().enumerate() {
                    let (i, j) = (t * chunk + q / gy, q % gy);
                    *x = dist(v, pos(i, j));
                }
            });
        }
    });
    let mut order: Vec<usize> = (0..gx * gy).filter(|&q| d[q] > 0.0).collect();
    order.sort_by(|&a, &b| d[b].partial_cmp(&d[a]).unwrap());
    let rho = order.first().map_or(0.0, |&q| d[q]);
    let mut parent: Vec<usize> = (0..gx * gy).collect();
    let mut birth = d.clone();
    let mut added = vec![false; gx * gy];
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let tau = 2.0 * h;
    let mut rstar = rho;
    let mut at = None;
    for &q in &order {
        let lvl = d[q];
        if lvl < tau {
            break;
        }
        added[q] = true;
        let (i, j) = (q / gy, q % gy);
        let mut nb = Vec::with_capacity(4);
        if i > 0 {
            nb.push(q - gy);
        }
        if i + 1 < gx {
            nb.push(q + gy);
        }
        if j > 0 {
            nb.push(q - 1);
        }
        if j + 1 < gy {
            nb.push(q + 1);
        }
        for o in nb {
            if !added[o] || d[o] + d[q] <= h {
                continue;
            }
            let (ra, rb) = (find(&mut parent, q), find(&mut parent, o));
            if ra == rb {
                continue;
            }
            if birth[ra].min(birth[rb]) - lvl > tau {
                rstar = lvl;
                at = Some(pos(i, j));
            }
            let b = birth[ra].max(birth[rb]);
            parent[ra] = rb;
            birth[rb] = b;
        }
    }
    (rho, rstar, h, at)
}

fn parse_poly(s: &str) -> Vec<DVec2> {
    s.trim()
        .split(';')
        .filter(|t| !t.trim().is_empty())
        .map(|t| {
            let mut it = t.split(',').map(|x| x.trim().parse::<f64>().unwrap());
            DVec2::new(it.next().unwrap(), it.next().unwrap())
        })
        .collect()
}

fn enc(v: &[DVec2], dec: usize) -> String {
    v.iter()
        .map(|p| format!("{:.*},{:.*}", dec, p.x, dec, p.y))
        .collect::<Vec<_>>()
        .join(";")
}

fn describe(v: &[DVec2]) {
    let sq = fp::squares(v);
    println!(
        "n = {}  simple = {}  feature size = {:.5}  squares = {}",
        v.len(),
        is_simple(v),
        feature(v),
        sq.len()
    );
    for s in sq.iter().take(4) {
        println!(
            "  side {:9.5}  corners {}  edges {:?}",
            s.side,
            s.c.iter()
                .map(|p| format!("({:.3},{:.3})", p.x, p.y))
                .collect::<Vec<_>>()
                .join(" "),
            s.e
        );
    }
    let smax = sq.first().map_or(f64::NAN, |s| s.side);
    let e = erosion(v, 96);
    match e.split {
        Some(c) => println!(
            "A: rho = {:.5} at ({:.3},{:.3});  r* = {:.5}, split at midpoint of ({:.3},{:.3}) [vertex {}] - ({:.3},{:.3}) [edge/vertex {}]",
            e.rho, e.centre.x, e.centre.y, e.rstar, c.a.x, c.a.y, c.ia, c.b.x, c.b.y, c.ib
        ),
        None => println!(
            "A: rho = {:.5} at ({:.3},{:.3});  r* = rho (no split){}",
            e.rho,
            e.centre.x,
            e.centre.y,
            if e.near { "  [near waist]" } else { "" }
        ),
    }
    let g: usize = std::env::var("GRID").map_or(1000, |s| s.parse().unwrap());
    let (rho_g, rs_g, h, at) = erosion_grid(v, g);
    println!(
        "B: rho = {rho_g:.5}  r* = {rs_g:.5}  (grid step {h:.5}){}",
        at.map_or(String::from("  no split"), |p| format!("  split near ({:.3},{:.3})", p.x, p.y))
    );
    println!(
        "RESULT S = {smax:.5}  rho = {:.5}  r* = {:.5}  (grid r* = {rs_g:.5})  S/r* = {:.4}  S/rho = {:.4}  feature/r* = {:.4}",
        e.rho,
        e.rstar,
        smax / e.rstar,
        smax / e.rho,
        feature(v) / e.rstar
    );
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1);
        for _ in 0..12 {
            r.f();
        }
        r
    }
    fn f(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn sym(&mut self) -> f64 {
        self.f() * 2.0 - 1.0
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.f() * n as f64) as usize).min(n - 1)
    }
}

fn jitter(v: Vec<DVec2>, r: &mut Rng, amt: f64) -> Vec<DVec2> {
    v.into_iter()
        .map(|p| p + DVec2::new(r.sym(), r.sym()) * amt)
        .collect()
}

fn start_shape(spec: &str, r: &mut Rng) -> Vec<DVec2> {
    let p = |x: f64, y: f64| DVec2::new(x, y);
    if let Some(s) = spec.strip_prefix("poly:") {
        return parse_poly(s);
    }
    let u = |t: f64, rad: f64| DVec2::new(t.cos(), t.sin()) * rad;
    match spec {
        "random" => {
            let n = 5 + r.below(20);
            (0..n)
                .map(|i| u(TAU * (i as f64 + 0.6 * r.sym()) / n as f64, 4.0 + 16.0 * r.f()))
                .collect()
        }
        "star" => {
            let k = 5 + r.below(4);
            (0..2 * k)
                .map(|i| u(PI * i as f64 / k as f64, if i % 2 == 0 { 20.0 + 3.0 * r.f() } else { 7.0 + 3.0 * r.f() }))
                .collect()
        }
        "ell" => jitter(
            vec![p(0.0, 0.0), p(20.0, 0.0), p(20.0, 7.0), p(7.0, 7.0), p(7.0, 20.0), p(0.0, 20.0)],
            r,
            0.5,
        ),
        "dumbbell" => jitter(
            vec![
                p(-21.0, -10.0), p(-1.0, -9.0), p(-1.0, -1.0), p(1.0, -1.0), p(1.0, -11.0), p(22.0, -10.0),
                p(21.0, 10.0), p(1.0, 11.0), p(1.0, 1.0), p(-1.0, 1.0), p(-1.0, 9.0), p(-20.0, 10.0),
            ],
            r,
            0.3,
        ),
        "hub3" | "hub4" | "hub5" => {
            let k = match spec {
                "hub3" => 3,
                "hub4" => 4,
                _ => 5,
            };
            let mut v = Vec::new();
            for i in 0..k {
                let a = TAU * i as f64 / k as f64;
                let h = PI / k as f64;
                v.push(u(a - h, 1.0 + 0.3 * r.f()));
                v.push(u(a - 0.8 * h, 26.0 + 4.0 * r.f()));
                v.push(u(a + 0.8 * h, 26.0 + 4.0 * r.f()));
            }
            v
        }
        "comb" => jitter(
            vec![
                p(0.0, 0.0), p(14.0, 0.0), p(14.0, 6.0), p(15.0, 6.0), p(15.0, 0.0), p(29.0, 0.0), p(29.0, 6.0),
                p(30.0, 6.0), p(30.0, 0.0), p(44.0, 0.0), p(44.0, 14.0), p(30.0, 14.0), p(30.0, 8.0), p(29.0, 8.0),
                p(29.0, 14.0), p(15.0, 14.0), p(15.0, 8.0), p(14.0, 8.0), p(14.0, 14.0), p(0.0, 14.0),
            ],
            r,
            0.25,
        ),
        // rectangular spiral strip, two turns
        "spiral" => {
            let c = [
                p(0.0, 0.0), p(10.0, 0.0), p(10.0, 10.0), p(-6.0, 10.0), p(-6.0, -8.0), p(18.0, -8.0),
                p(18.0, 18.0), p(-14.0, 18.0), p(-14.0, -16.0),
            ];
            let w = 1.6;
            let rot = |d: DVec2| DVec2::new(-d.y, d.x);
            let m = c.len();
            let mut left = Vec::new();
            let mut right = Vec::new();
            for i in 0..m {
                let din = if i > 0 { (c[i] - c[i - 1]).normalize() } else { (c[1] - c[0]).normalize() };
                let dout = if i + 1 < m { (c[i + 1] - c[i]).normalize() } else { din };
                let off = if i == 0 || i + 1 == m { rot(din) * w } else { (rot(din) + rot(dout)) * w };
                left.push(c[i] + off);
                right.push(c[i] - off);
            }
            right.reverse();
            left.extend(right);
            jitter(left, r, 0.2)
        }
        _ => panic!("unknown start"),
    }
}

struct Val {
    ratio: f64,
    s: f64,
    rs: f64,
}

fn value(v: &[DVec2]) -> Option<Val> {
    if !is_simple(v) {
        return None;
    }
    if let Ok(form) = std::env::var("PF") {
        let capped = form.ends_with("cap");
        let form = form.trim_end_matches("cap").to_string();
        let fi = FORMS.iter().position(|f| *f == form).unwrap();
        let (rho, _, sd) = saddles(v, 28);
        if sd.is_empty() || feature(v) < sd[0].c.r / 5.0 {
            return None;
        }
        let (mut lo, mut hi) = (v[0], v[0]);
        for p in v {
            lo = lo.min(*p);
            hi = hi.max(*p);
        }
        if (hi - lo).max_element() > 400.0 * sd[0].c.r {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let m = sd
            .iter()
            .map(|x| at_pinch(&sq, &x.c)[fi] * if capped { cap_factor(x) } else { 1.0 })
            .fold(f64::INFINITY, f64::min);
        return Some(Val { ratio: m, s, rs: sd[0].c.r.max(rho / 50.0) });
    }
    if let Ok(k) = std::env::var("NOBOTTLE") {
        // NOBOTTLE=<kappa>: Statement N.  Minimise S / rho among polygons with g >= kappa * rho
        // (kappa close to 1: no pair closer than about rho has both arcs leaving B(a, rho)).
        let kappa: f64 = k.parse().unwrap();
        let d = fp::diameter(v);
        if !(1e-2..1e7).contains(&d) || feature(v) < d / 3000.0 {
            return None;
        }
        let (rho, _, _) = saddles(v, 28);
        if rho <= 0.0 {
            return None;
        }
        let per: usize = std::env::var("GAPSUB").map_or(24, |x| x.parse().unwrap());
        let (g, _, _) = fp::neck_width_r(v, rho, per);
        if !g.is_finite() || g < kappa * rho {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        return Some(Val { ratio: s / rho, s, rs: rho / 10.0 });
    }
    if std::env::var("GAP").is_ok() {
        // GAP=1: minimise S / (sqrt2 g), g = the neck width with the INRADIUS as threshold:
        // the smallest |x - y| such that both arcs between x and y leave the disc B(x, rho).
        let d = fp::diameter(v);
        if !(1e-2..1e7).contains(&d) || feature(v) < d / 3000.0 {
            return None;
        }
        let (rho, _, _) = saddles(v, 28);
        if rho <= 0.0 {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let per: usize = std::env::var("GAPSUB").map_or(24, |x| x.parse().unwrap());
        let (g, _, _) = fp::neck_width_r(v, rho, per);
        if !g.is_finite() || g <= 0.0 {
            return None;
        }
        return Some(Val { ratio: s / (2f64.sqrt() * g), s, rs: rho / 10.0 });
    }
    if std::env::var("NECK").is_ok() {
        // NECK=1: minimise S / nu, nu the bottleneck width of Devigili (see fp::neck_width)
        let d = fp::diameter(v);
        if !(1e-2..1e7).contains(&d) || feature(v) < d / 3000.0 {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let (nu, _, _) = fp::neck_width(v, 6);
        if !nu.is_finite() || nu <= 0.0 {
            return None;
        }
        return Some(Val { ratio: s / nu, s, rs: d / 40.0 });
    }
    if let Ok(k0) = std::env::var("QUASIRHO") {
        // QUASIRHO=<K0>: minimise S / rho among polygons with bounded-turning constant <= K0.
        // FROZEN=<m>: the first m vertices of the start polygon may not move (set by anneal).
        let k0: f64 = k0.parse().unwrap();
        let d = fp::diameter(v);
        if !(1e-2..1e7).contains(&d) {
            return None;
        }
        let (k, _, _) = fp::turning(v, 4);
        if k > k0 {
            return None;
        }
        let (rho, _, _) = saddles(v, 28);
        if rho <= 0.0 {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let ms: f64 = std::env::var("MSCALE").map_or(0.1, |x| x.parse().unwrap());
        return Some(Val { ratio: s / rho, s, rs: rho * ms });
    }
    if let Ok(mode) = std::env::var("QUASI") {
        // QUASI=prod: minimise S K / diam.  QUASI=<K0>: minimise S / diam subject to K <= K0.
        let d = fp::diameter(v);
        if !(1e-2..1e7).contains(&d) {
            return None;
        }
        let (k, _, _) = fp::turning(v, 4);
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let ratio = if mode == "prod" {
            s * k / d
        } else if mode == "prodrho" {
            // size measured by the inradius, which a long thin arm cannot inflate
            let (rho, _, _) = saddles(v, 28);
            if rho <= 0.0 {
                return None;
            }
            s * k / rho
        } else {
            let k0: f64 = mode.parse().unwrap();
            if k > k0 {
                return None;
            }
            s / d
        };
        return Some(Val { ratio, s, rs: d / 40.0 });
    }
    if let Ok(th) = std::env::var("YAREAC") {
        // AREA-SHARE, continuation form: (S / rho) * max(1, q / theta)^2 where q is the largest
        // share cut off by any split.  Equals S / Y_A,theta = S / rho once q < theta.
        let th: f64 = th.parse().unwrap();
        let fdiv: f64 = std::env::var("FDIV").map_or(600.0, |s| s.parse().unwrap());
        let (rho, _, sd) = saddles(v, 28);
        if rho <= 0.0 || !(1e-2..1e7).contains(&rho) || feature(v) < rho / fdiv {
            return None;
        }
        let total = area(v).abs();
        let q = sd
            .iter()
            .map(|x| {
                let a = area(&piece_of(v, &x.c, true)).abs();
                a.min(total - a) / total
            })
            .fold(0.0, f64::max);
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        let pen = (q / th).max(1.0);
        let floor: f64 = std::env::var("SFLOOR").map_or(0.0, |s| s.parse().unwrap());
        return Some(Val { ratio: (s / rho).max(floor) * pen * pen, s, rs: sd.first().map_or(rho, |x| x.c.r).max(rho / 500.0) });
    }
    if let Ok(th) = std::env::var("YAREA") {
        // AREA-SHARE
        let th: f64 = th.parse().unwrap();
        let fdiv: f64 = std::env::var("FDIV").map_or(600.0, |s| s.parse().unwrap());
        let (rho, _, sd) = saddles(v, 28);
        if rho <= 0.0 || !(1e-2..1e7).contains(&rho) {
            return None;
        }
        let y = area_k(v, rho, &sd, th);
        if feature(v) < y / fdiv {
            return None;
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        return Some(Val { ratio: s / y, s, rs: sd.first().map_or(rho, |x| x.c.r).max(y / 500.0) });
    }
    if let Ok(k) = std::env::var("YTOP") {
        // WIDEST
        let k: f64 = k.parse().unwrap();
        let fdiv: f64 = std::env::var("FDIV").map_or(60.0, |s| s.parse().unwrap());
        let (rho, _, sd) = saddles(v, 28);
        if rho <= 0.0 {
            return None;
        }
        let y = top_k(rho, &sd, k);
        if feature(v) < y / fdiv || !(1e-2..1e7).contains(&rho) {
            return None; // the size window stops the scale drifting to overflow
        }
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        return Some(Val { ratio: s / y, s, rs: sd.first().map_or(rho, |x| x.c.r).max(y / 20.0) });
    }
    if let Ok(k) = std::env::var("YK") {
        let k: f64 = k.parse().unwrap();
        let (rho, _, sd) = saddles(v, 28);
        if rho <= 0.0 || feature(v) < rho / 150.0 {
            return None;
        }
        let y = yard_k(rho, &sd, k, std::env::var("YW").is_ok());
        let sq = fp::squares(v);
        let s = sq.first()?.side;
        return Some(Val { ratio: s / y, s, rs: sd.first().map_or(rho, |x| x.c.r).max(rho / 50.0) });
    }
    let e = erosion(v, 28);
    if e.rstar <= 0.0 || feature(v) < e.rstar / 10.0 {
        return None;
    }
    if std::env::var("TRANS").is_ok() {
        let ok = match e.split {
            Some(_) => e.rstar >= 0.6 * e.rho,
            None => e.near,
        };
        let (mut lo, mut hi) = (v[0], v[0]);
        for p in v {
            lo = lo.min(*p);
            hi = hi.max(*p);
        }
        if !ok || (hi - lo).max_element() > 10.0 {
            return None;
        }
    }
    let sq = fp::squares(v);
    let s = sq.first()?.side;
    Some(Val { ratio: s / e.rstar, s, rs: e.rstar })
}

fn mutate(v: &[DVec2], r: &mut Rng, w: f64, nmax: usize) -> Vec<DVec2> {
    let n = v.len();
    let mut t = v.to_vec();
    let scale = if std::env::var("TRANS").is_ok() {
        0.3 * (0.003f64).powf(r.f())
    } else {
        w * 8.0 * (0.005f64).powf(r.f())
    };
    let kind = r.f();
    if kind < 0.75 || (kind < 0.88 && n >= nmax) {
        let i = r.below(n);
        let k = if r.f() < 0.75 { 1 } else { 2 };
        let d = DVec2::new(r.sym(), r.sym()) * scale;
        for j in 0..k {
            t[(i + j) % n] += d;
        }
    } else if kind < 0.88 {
        let i = r.below(n);
        let (a, b) = (v[i], v[(i + 1) % n]);
        let nrm = DVec2::new(-(b - a).y, (b - a).x).normalize();
        t.insert(i + 1, a + (b - a) * (0.15 + 0.7 * r.f()) + nrm * r.sym() * scale);
    } else if n > 5 {
        t.remove(r.below(n));
    }
    t
}

fn anneal(args: &[String]) {
    let spec = args[0].clone();
    let chains: usize = args[1].parse().unwrap();
    let secs: f64 = args[2].parse().unwrap();
    let t0: f64 = args[3].parse().unwrap();
    let seed: u64 = args[4].parse().unwrap();
    let nmax: usize = args.get(5).map_or(26, |s| s.parse().unwrap());
    let hot: Option<(DVec2, f64)> = std::env::var("HOT").ok().map(|h| {
        let x: Vec<f64> = h.split(',').map(|t| t.parse().unwrap()).collect();
        (DVec2::new(x[0], x[1]), x[2])
    });
    let begin = Instant::now();
    let mut res: Vec<(f64, Vec<DVec2>, usize, f64)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..chains)
            .map(|ch| {
                let spec = spec.clone();
                sc.spawn(move || {
                    let mut r = Rng::new(seed * 1000 + ch as u64);
                    let mut cur;
                    let mut cv;
                    let mut tries = 0;
                    loop {
                        cur = start_shape(&spec, &mut r);
                        if let Some(x) = value(&cur) {
                            cv = x;
                            break;
                        }
                        tries += 1;
                        assert!(tries < 100_000 && !spec.starts_with("poly:"), "start polygon is not admissible");
                    }
                    let first = cv.ratio;
                    let mut best = (cv.ratio, cur.clone());
                    let mut last = 0.0;
                    loop {
                        let el = begin.elapsed().as_secs_f64();
                        if el > secs {
                            break;
                        }
                        let temp = t0 * (0.004f64).powf(el / secs);
                        let cand = mutate(&cur, &mut r, cv.rs, nmax);
                        if let Some((c, rad)) = hot {
                            // HOT=x,y,r: only vertices within r of (x, y) may move, appear or vanish
                            let cold = |p: &&DVec2| p.distance(c) > rad;
                            if !cur.iter().filter(cold).eq(cand.iter().filter(cold)) {
                                continue;
                            }
                        }
                        let Some(nv) = value(&cand) else { continue };
                        if nv.ratio <= cv.ratio || r.f() < ((cv.ratio - nv.ratio) / temp).exp() {
                            cur = cand;
                            cv = nv;
                            if cv.ratio < best.0 {
                                best = (cv.ratio, cur.clone());
                            }
                        }
                        if el - last > secs / 8.0 {
                            last = el;
                            println!(
                                "TRAJ {spec:.10} chain {ch} t {el:6.1} n {} S {:.4} r* {:.4} S/r* {:.4} best {:.4}",
                                cur.len(),
                                cv.s,
                                cv.rs,
                                cv.ratio,
                                best.0
                            );
                        }
                    }
                    (best.0, best.1, ch, first)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    res.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for (ratio, v, ch, first) in &res {
        println!(
            "BEST {spec:.10} t0 {t0} chain {ch} S/r* {ratio:.5} (start {first:.4}) n {}",
            v.len()
        );
        println!("POLY {}", enc(v, 5));
    }
}

// ---------------------------------------------------------------- LAMBDA
// Staged construction: rooms in ratio 1 : lambda : lambda.
//   search lambda <m> <stages> <factor> <seconds per stage> <chains> <seed> [nmax=24]
// Start: the three-room 13-gon P(m).  Each stage scales the far vertices of the two smallest
// rooms by <factor> about the hub, then re-tunes: minimise S / rho subject to
//   (a) the rooms are frozen: same number of low splits, each area share within 5 % of its
//       value after the scaling, inradius within 10 %,
//   (b) the narrowest split stays at least kappa * rho wide (kappa = 0.9 * its value in P(m)),
//   (c) every edge and separation at least kappa * rho / 4.
// A stage SUCCEEDS if S / rho <= 3 * (the value after tuning P(m) itself).

const SPEC13: [(f64, f64, f64, f64); 13] = [
    (-8.0, 0.0, 0.0, 3.0), (0.0, 0.0, -3.0, -3.0), (-6.0, 0.0, 3.0, -1.0), (-6.0, -6.0, -2.0, 1.0),
    (0.0, -6.0, 4.0, -2.0), (0.0, 0.0, 3.0, -16.0), (0.0, -7.0, 7.0, -1.0), (6.0, -8.0, 8.0, 2.0),
    (6.0, 0.0, 5.0, 1.0), (0.0, 0.0, 9.0, 0.0), (0.0, 0.0, 0.0, 9.0), (0.0, 6.0, 4.0, 1.0), (-7.0, 6.0, -8.0, 1.0),
];

struct Meas {
    rho: f64,
    rmin: f64,
    q: f64,
    s: f64,
    nsq: usize,
    shares: Vec<f64>,
}

fn low_splits(v: &[DVec2], grid: usize) -> Option<(f64, Vec<(Split, f64, Vec<DVec2>)>)> {
    let (rho, _, sd) = saddles(v, grid);
    if rho <= 0.0 {
        return None;
    }
    let total = area(v).abs();
    let mut out = Vec::new();
    for x in sd.iter().filter(|x| x.c.r < rho / 4.0) {
        let l = piece_of(v, &x.c, true);
        let a = area(&l).abs();
        let piece = if a <= total - a { l } else { piece_of(v, &x.c, false) };
        out.push((x.c, a.min(total - a) / total, piece));
    }
    Some((rho, out))
}

fn meas(v: &[DVec2], grid: usize) -> Option<Meas> {
    if !is_simple(v) {
        return None;
    }
    let (rho, low) = low_splits(v, grid)?;
    if low.is_empty() {
        return None;
    }
    let rmin = low[0].0.r;
    let q = low.iter().map(|x| x.1).fold(0.0, f64::max);
    let sq = fp::squares(v);
    let s = sq.first()?.side;
    let mut shares: Vec<f64> = low.iter().map(|x| x.1).collect();
    shares.sort_by(|a, b| a.partial_cmp(b).unwrap());
    Some(Meas { rho, rmin, q, s, nsq: sq.len(), shares })
}

/// Scale the far vertices of the two smallest rooms by f about the hub.
fn shrink_rooms(v: &[DVec2], f: f64) -> Option<Vec<DVec2>> {
    let (rho, mut low) = low_splits(v, 60)?;
    if low.len() < 2 {
        return None;
    }
    let hub = low.iter().map(|x| (x.0.a + x.0.b) * 0.5).fold(DVec2::ZERO, |a, b| a + b) / low.len() as f64;
    low.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
    let far = |p: DVec2| p.distance(hub) > 0.15 * rho;
    let has = |piece: &[DVec2], p: DVec2| piece.iter().any(|x| *x == p);
    let first = &low[0].2;
    let second = low[1..].iter().map(|x| &x.2).find(|pc| !v.iter().any(|p| far(*p) && has(pc, *p) && has(first, *p)))?;
    let out: Vec<DVec2> = v
        .iter()
        .map(|p| if far(*p) && (has(first, *p) || has(second, *p)) { hub + (*p - hub) * f } else { *p })
        .collect();
    is_simple(&out).then_some(out)
}

fn tune(start: &[DVec2], _qmax: f64, kappa: f64, secs: f64, chains: usize, seed: u64, nmax: usize) -> Option<(f64, Vec<DVec2>)> {
    // the rooms are frozen: same number of low splits, each share within 5 %, rho within 10 %
    let target = meas(start, 28)?;
    let val = |v: &[DVec2]| -> Option<(f64, f64)> {
        let m = meas(v, 28)?;
        if m.shares.len() != target.shares.len()
            || m.shares.iter().zip(&target.shares).any(|(a, b)| (a / b - 1.0).abs() > 0.05)
            || (m.rho / target.rho - 1.0).abs() > 0.1
        {
            return None;
        }
        if m.rmin < kappa * m.rho || feature(v) < kappa * m.rho / 4.0 || !(1e-2..1e7).contains(&m.rho) {
            return None;
        }
        Some((m.s / m.rho, m.rho))
    };
    let (r0, _) = val(start)?;
    let begin = Instant::now();
    let res: Vec<(f64, Vec<DVec2>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..chains)
            .map(|ch| {
                let val = &val;
                sc.spawn(move || {
                    let mut r = Rng::new(seed * 1000 + ch as u64);
                    let mut cur = start.to_vec();
                    let (mut cv, mut rho) = (r0, val(start).unwrap().1);
                    let mut best = (cv, cur.clone());
                    loop {
                        let el = begin.elapsed().as_secs_f64();
                        if el > secs {
                            break;
                        }
                        let tau = 0.03 * (0.01f64).powf(el / secs);
                        let n = cur.len();
                        let mut t = cur.clone();
                        let scale = rho * 0.3 * (kappa * 0.02 / 0.3).powf(r.f());
                        let kind = r.f();
                        if kind < 0.8 || (kind < 0.9 && n >= nmax) {
                            let i = r.below(n);
                            t[i] += DVec2::new(r.sym(), r.sym()) * scale;
                        } else if kind < 0.9 {
                            let i = r.below(n);
                            let (a, b) = (cur[i], cur[(i + 1) % n]);
                            let nrm = DVec2::new(-(b - a).y, (b - a).x).normalize();
                            t.insert(i + 1, a + (b - a) * (0.15 + 0.7 * r.f()) + nrm * r.sym() * scale.min(a.distance(b) * 0.2));
                        } else if n > 10 {
                            t.remove(r.below(n));
                        }
                        let Some((nv, nrho)) = val(&t) else { continue };
                        if nv <= cv || r.f() < (-(nv / cv - 1.0) / tau).exp() {
                            cur = t;
                            cv = nv;
                            rho = nrho;
                            if cv < best.0 {
                                best = (cv, cur.clone());
                            }
                        }
                    }
                    best
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    res.into_iter().min_by(|a, b| a.0.partial_cmp(&b.0).unwrap())
}

fn lambda(args: &[String]) {
    let m: f64 = args[0].parse().unwrap();
    let stages: usize = args[1].parse().unwrap();
    let f: f64 = args[2].parse().unwrap();
    let secs: f64 = args[3].parse().unwrap();
    let chains: usize = args[4].parse().unwrap();
    let seed: u64 = args[5].parse().unwrap();
    let nmax: usize = args.get(6).map_or(24, |s| s.parse().unwrap());
    let p0: Vec<DVec2> = SPEC13.iter().map(|&(x, y, dx, dy)| DVec2::new(m * x + dx, m * y + dy)).collect();
    let m0 = meas(&p0, 60).expect("P(m) not admissible");
    let kappa = 0.9 * m0.rmin / m0.rho;
    println!("START m {m} rho {:.3} rmin {:.4} kappa {:.6} q {:.4} S {:.4} S/rho {:.5}", m0.rho, m0.rmin, kappa, m0.q, m0.s, m0.s / m0.rho);
    let (base, mut good) = tune(&p0, m0.q * 1.03, kappa, secs, chains, seed, nmax).expect("tune failed");
    let report = |tag: &str, k: usize, lam: f64, v: &[DVec2]| {
        let x = meas(v, 60).unwrap();
        println!(
            "{tag} stage {k} lambda {lam:.4} q {:.4} n {} squares {} S {:.4} rho {:.3} rmin {:.4} S/rho {:.5} S/rmin {:.3}",
            x.q, v.len(), x.nsq, x.s, x.rho, x.rmin, x.s / x.rho, x.s / x.rmin
        );
        println!("POLY {}", enc(v, 5));
        x.s / x.rho
    };
    let base = report("BASE", 0, 1.0, &good).min(base);
    let (mut lam_good, mut lam) = (1.0f64, 1.0f64);
    for k in 1..=stages {
        lam *= f;
        let Some(sh) = shrink_rooms(&good, lam / lam_good) else {
            println!("FAIL stage {k} lambda {lam:.4}: could not scale the rooms");
            continue;
        };
        let Some(ms) = meas(&sh, 60) else {
            println!("FAIL stage {k} lambda {lam:.4}: scaled polygon not admissible");
            continue;
        };
        println!("     stage {k} lambda {lam:.4}: after scaling S/rho {:.4} shares {:?}", ms.s / ms.rho, ms.shares.iter().map(|x| (x * 1e4).round() / 1e4).collect::<Vec<_>>());
        let mut got = None;
        for attempt in 0..2 {
            let t = secs;
            if let Some((ratio, v)) = tune(&sh, ms.q * 1.03, kappa, t, chains, seed + 17 * k as u64 + attempt, nmax) {
                got = Some((ratio, v));
                if ratio <= 3.0 * base {
                    break;
                }
            }
        }
        match got {
            Some((ratio, v)) if ratio <= 3.0 * base => {
                report("OK  ", k, lam, &v);
                good = v;
                lam_good = lam;
            }
            Some((_, v)) => {
                report("FAIL", k, lam, &v);
            }
            None => println!("FAIL stage {k} lambda {lam:.4}: scaled polygon violates the constraints (start S/rho {:.4})", ms.s / ms.rho),
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("eval") => describe(&parse_poly(&args[1])),
        Some("yard") => yard(&parse_poly(&args[1])),
        Some("gap") => {
            let v = parse_poly(&args[1]);
            let sq = fp::squares(&v);
            let (rho, _, _) = saddles(&v, 60);
            let rho = args.get(2).map_or(rho, |t| t.parse().unwrap()); // optional: threshold given
            let per: usize = args.get(3).map_or(200, |t| t.parse().unwrap());
            let (g, x, y) = fp::neck_width_r(&v, rho, per);
            let s = sq.first().map_or(f64::NAN, |q| q.side);
            println!("n {}  squares {}  S {:.6}  rho {:.6}  g {:.6}  g/rho {:.4}  S/(sqrt2 g) {:.6}  pair ({:.4},{:.4})-({:.4},{:.4})", v.len(), sq.len(), s, rho, g, g / rho, s / (2f64.sqrt() * g), x.x, x.y, y.x, y.y);
        }
        Some("neck") => {
            let v = parse_poly(&args[1]);
            let sq = fp::squares(&v);
            let (nu, x, y) = fp::neck_width(&v, 200);
            let s = sq.first().map_or(f64::NAN, |q| q.side);
            println!("n {}  squares {}  S {:.6}  diam {:.6}  nu {:.6}  S/nu {:.6}  neck ({:.4},{:.4})-({:.4},{:.4})", v.len(), sq.len(), s, fp::diameter(&v), nu, s / nu, x.x, x.y, y.x, y.y);
        }
        Some("top") => top(&parse_poly(&args[1])),
        Some("zoo") => zoo(&args[1]),
        Some("quasi") => quasi(&args[1]),
        Some("lambda") => lambda(&args[1..]),
        Some("pinch") => {
            pinch_report(&parse_poly(&args[1]), true);
        }
        Some("pinchrand") => pinch_random(args[1].parse().unwrap(), args[2].parse().unwrap()),
        Some("anneal") => anneal(&args[1..]),
        _ => eprintln!("usage: erosion_test eval|anneal ..."),
    }
}
