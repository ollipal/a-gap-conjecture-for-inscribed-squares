//! Floating-point enumeration of the inscribed squares of a polygon.
//!
//! Used by the search programs only, to propose polygons quickly.  Every polygon the notes
//! rely on is re-checked with [`crate::exact`].  `squares` is the enumerator the searches of
//! November 2026 were run with (copied unchanged from the Jordan lab's `floor_poly.rs`).
use glam::DVec2;

fn rot(v: DVec2) -> DVec2 {
    DVec2::new(-v.y, v.x)
}
fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
}

/// One inscribed square: corners, side, and the edge each corner lies on.
#[derive(Clone, Debug)]
pub struct Sq {
    pub c: [DVec2; 4],
    pub side: f64,
    pub e: [usize; 4],
}

/// All inscribed squares of the closed polygon `v` (each once).
pub fn squares(v: &[DVec2]) -> Vec<Sq> {
    let n = v.len();
    let d: Vec<DVec2> = (0..n).map(|i| v[(i + 1) % n] - v[i]).collect();
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let scale = (hi - lo).max_element();
    let tol = 1e-11;
    let eb: Vec<(DVec2, DVec2)> = (0..n)
        .map(|i| (v[i].min(v[(i + 1) % n]), v[i].max(v[(i + 1) % n])))
        .collect();
    let mut out: Vec<Sq> = Vec::new();
    let mut c3s: Vec<usize> = Vec::new();
    let mut c4s: Vec<usize> = Vec::new();
    for e1 in 0..n {
        for e2 in e1..n {
            let (a1, a2, d1, d2) = (v[e1], v[e2], d[e1], d[e2]);
            let c3 = a2 + rot(a2 - a1);
            let u3 = -rot(d1);
            let v3 = d2 + rot(d2);
            let c4 = a1 + rot(a2 - a1);
            let u4 = d1 - rot(d1);
            let v4 = rot(d2);
            let bb = |c: DVec2, u: DVec2, w: DVec2| {
                let ps = [c, c + u, c + w, c + u + w];
                let mut l = ps[0];
                let mut h = ps[0];
                for p in &ps[1..] {
                    l = l.min(*p);
                    h = h.max(*p);
                }
                (
                    l - DVec2::splat(1e-9 * scale),
                    h + DVec2::splat(1e-9 * scale),
                )
            };
            let (l3, h3) = bb(c3, u3, v3);
            let (l4, h4) = bb(c4, u4, v4);
            c3s.clear();
            c4s.clear();
            for e in e1..n {
                let (l, h) = eb[e];
                if l.x <= h3.x && h.x >= l3.x && l.y <= h3.y && h.y >= l3.y {
                    c3s.push(e);
                }
                if l.x <= h4.x && h.x >= l4.x && l.y <= h4.y && h.y >= l4.y {
                    c4s.push(e);
                }
            }
            if c3s.is_empty() || c4s.is_empty() {
                continue;
            }
            for &e3 in &c3s {
                let (a3, d3) = (v[e3], d[e3]);
                let (p, q, r) = (cross(u3, d3), cross(v3, d3), -cross(c3 - a3, d3));
                for &e4 in &c4s {
                    let (a4, d4) = (v[e4], d[e4]);
                    let (s, t, w) = (cross(u4, d4), cross(v4, d4), -cross(c4 - a4, d4));
                    let det = p * t - q * s;
                    let norm = (p.abs() + q.abs()) * (s.abs() + t.abs());
                    if det.abs() <= 1e-13 * norm || norm == 0.0 {
                        continue;
                    }
                    let t1 = (r * t - q * w) / det;
                    let t2 = (p * w - r * s) / det;
                    if !(-tol..=1.0 + tol).contains(&t1) || !(-tol..=1.0 + tol).contains(&t2) {
                        continue;
                    }
                    let p1 = a1 + d1 * t1;
                    let p2 = a2 + d2 * t2;
                    let side = (p2 - p1).length();
                    if side < 1e-9 * scale {
                        continue;
                    }
                    let p3 = p2 + rot(p2 - p1);
                    let p4 = p1 + rot(p2 - p1);
                    let t3 = (p3 - a3).dot(d3) / d3.length_squared();
                    let t4 = (p4 - a4).dot(d4) / d4.length_squared();
                    if !(-tol..=1.0 + tol).contains(&t3) || !(-tol..=1.0 + tol).contains(&t4) {
                        continue;
                    }
                    let cen = (p1 + p3) * 0.5;
                    if out.iter().any(|o| {
                        ((o.c[0] + o.c[2]) * 0.5).distance(cen) < 1e-7 * scale
                            && (o.side - side).abs() < 1e-7 * scale
                            && o.c.iter().any(|x| x.distance(p1) < 1e-7 * scale)
                    }) {
                        continue;
                    }
                    out.push(Sq {
                        c: [p1, p2, p3, p4],
                        side,
                        e: [e1, e2, e3, e4],
                    });
                }
            }
        }
    }
    out.sort_by(|a, b| b.side.partial_cmp(&a.side).unwrap());
    out
}

/// Signed clearance from large squares.
///
/// For every choice of four edge LINES there is (generically) one square with a corner on
/// each.  Among those with side at least `lmin`:
/// * if some corner misses its edge segment, the candidate's value is the largest such miss
///   (a length, positive);
/// * if all four corners are on their segments it is an inscribed square, and its value is
///   minus the smallest distance from a corner to the end of its segment (how far the square
///   is from being lost).
///
/// The result is the minimum over candidates: positive exactly when the polygon has no
/// inscribed square of side `lmin` or more, and then it says by how much.  It is continuous in
/// the vertices except where a candidate's side crosses `lmin`.
pub fn clearance(v: &[DVec2], lmin: f64) -> f64 {
    let n = v.len();
    let d: Vec<DVec2> = (0..n).map(|i| v[(i + 1) % n] - v[i]).collect();
    let len: Vec<f64> = d.iter().map(|x| x.length()).collect();
    let mut best = f64::INFINITY;
    for e1 in 0..n {
        for e2 in e1..n {
            let (a1, a2, d1, d2) = (v[e1], v[e2], d[e1], d[e2]);
            let c3 = a2 + rot(a2 - a1);
            let u3 = -rot(d1);
            let v3 = d2 + rot(d2);
            let c4 = a1 + rot(a2 - a1);
            let u4 = d1 - rot(d1);
            let v4 = rot(d2);
            for e3 in e1..n {
                let (a3, d3) = (v[e3], d[e3]);
                let (p, q, r) = (cross(u3, d3), cross(v3, d3), -cross(c3 - a3, d3));
                for e4 in e1..n {
                    let (a4, d4) = (v[e4], d[e4]);
                    let (s, t, w) = (cross(u4, d4), cross(v4, d4), -cross(c4 - a4, d4));
                    let det = p * t - q * s;
                    let norm = (p.abs() + q.abs()) * (s.abs() + t.abs());
                    if det.abs() <= 1e-13 * norm || norm == 0.0 {
                        continue;
                    }
                    let t1 = (r * t - q * w) / det;
                    let t2 = (p * w - r * s) / det;
                    let p1 = a1 + d1 * t1;
                    let p2 = a2 + d2 * t2;
                    if (p2 - p1).length() < lmin {
                        continue;
                    }
                    let p3 = p2 + rot(p2 - p1);
                    let p4 = p1 + rot(p2 - p1);
                    let t3 = (p3 - a3).dot(d3) / d3.length_squared();
                    let t4 = (p4 - a4).dot(d4) / d4.length_squared();
                    let (mut miss, mut slack) = (0.0f64, f64::INFINITY);
                    for (tt, l) in [(t1, len[e1]), (t2, len[e2]), (t3, len[e3]), (t4, len[e4])] {
                        miss = miss.max((-tt).max(tt - 1.0) * l);
                        slack = slack.min(tt.min(1.0 - tt) * l);
                    }
                    best = best.min(if miss > 0.0 { miss } else { -slack });
                }
            }
        }
    }
    best
}

/// Bounded-turning constant of a closed polygon (three-point form), with a witness.
///
/// For two boundary points `a`, `b` the curve splits into two arcs; let `rad(arc)` be the
/// largest distance from `a` to a point of the arc.  `K = sup over a, b of
/// min(rad(arc 1), rad(arc 2)) / |a - b|`.  `K >= 1`; a circle has `K = 1`; `K` is finite
/// exactly for quasicircles, and it does not change under scaling.
///
/// This is a LOWER estimate of the supremum: `a` runs over the vertices and `sub - 1` evenly
/// spaced interior points of every edge, `b` over the nearest point of every edge to `a` and
/// over all vertices.  The largest distance from `a` over a polygonal arc is attained at a
/// vertex of the arc or at `b`, so each candidate pair is evaluated exactly.
/// Returns `(K, a, b)`.
pub fn turning(v: &[DVec2], sub: usize) -> (f64, DVec2, DVec2) {
    let n = v.len();
    let mut best = (1.0f64, v[0], v[1 % n]);
    let mut dist = vec![0.0f64; n];
    let mut fwd = vec![0.0f64; n + 1];
    let mut bwd = vec![0.0f64; n + 1];
    for i in 0..n {
        for k in 0..sub {
            // a lies on edge i (from v[i] to v[i+1]) at parameter k / sub; k = 0 is the vertex
            let a = v[i] + (v[(i + 1) % n] - v[i]) * (k as f64 / sub as f64);
            for (j, d) in dist.iter_mut().enumerate() {
                *d = v[j].distance(a);
            }
            // fwd[m]: largest distance from a to the vertices v[i+1], ..., v[i+m]
            // bwd[m]: largest distance from a to the vertices v[i], v[i-1], ..., v[i-m+1]
            fwd[0] = 0.0;
            bwd[0] = 0.0;
            for m in 1..=n {
                fwd[m] = fwd[m - 1].max(dist[(i + m) % n]);
                bwd[m] = bwd[m - 1].max(dist[(i + n + 1 - m) % n]);
            }
            for e in 0..n {
                // b on edge e, between v[e] and v[e+1]
                let (c, d) = (v[e], v[(e + 1) % n]);
                let dd = d - c;
                let off = (e + n - i) % n; // edge e starts `off` vertices after v[i]
                let mut cands = [c, c, c];
                let mut nc = 1; // the vertex v[e] itself
                if !(off == 0) {
                    let t = ((a - c).dot(dd) / dd.length_squared()).clamp(0.0, 1.0);
                    if t > 0.0 && t < 1.0 {
                        cands[nc] = c + dd * t;
                        nc += 1;
                    }
                } else if k > 0 {
                    continue; // same edge as a: the arc between is a straight piece, ratio 1
                }
                for &b in &cands[..nc] {
                    let ab = a.distance(b);
                    if ab <= 1e-12 * (1.0 + dist[i]) {
                        continue;
                    }
                    // going forward from a: vertices v[i+1] .. v[e], then b
                    // going backward from a: vertices v[i], v[i-1], .., v[e+1], then b
                    let (f, g) = if off == 0 { (0.0, bwd[n]) } else { (fwd[off], bwd[n - off]) };
                    let r = f.max(ab).min(g.max(ab)) / ab;
                    if r > best.0 {
                        best = (r, a, b);
                    }
                }
            }
        }
    }
    best
}

/// Largest distance between two vertices.
pub fn diameter(v: &[DVec2]) -> f64 {
    let mut d = 0.0f64;
    for i in 0..v.len() {
        for j in i + 1..v.len() {
            d = d.max(v[i].distance(v[j]));
        }
    }
    d
}


/// Bottleneck width nu_{1/4} of F. Devigili (floating point, an estimate from above):
/// the smallest |x - y| over pairs of boundary points such that each of the two arcs between
/// them has a point at distance >= diam/4 from x.  Returns (nu, x, y).
/// For a point x, the admissible y are exactly the points between the first exit of the disc
/// B(x, r) going forward and the first exit going backward.
pub fn neck_width(v: &[DVec2], per_edge: usize) -> (f64, DVec2, DVec2) {
    neck_width_r(v, diameter(v) / 4.0, per_edge)
}

/// The same with an arbitrary threshold r: the smallest |x - y| over pairs of boundary points
/// such that each of the two arcs between them has a point at distance >= r from x.
pub fn neck_width_r(v: &[DVec2], r: f64, per_edge: usize) -> (f64, DVec2, DVec2) {
    let n = v.len();
    // first parameter t in [0,1] on segment a->b where |p - x| >= r, if any
    let exit = |x: DVec2, a: DVec2, b: DVec2| -> Option<f64> {
        if (a - x).length() >= r {
            return Some(0.0);
        }
        let d = b - a;
        let f = a - x;
        let (aa, bb, cc) = (d.length_squared(), 2.0 * f.dot(d), f.length_squared() - r * r);
        if aa == 0.0 {
            return None;
        }
        let disc = bb * bb - 4.0 * aa * cc;
        if disc < 0.0 {
            return None;
        }
        let t = (-bb + disc.sqrt()) / (2.0 * aa);
        if (0.0..=1.0).contains(&t) { Some(t) } else { None }
    };
    let seg_dist = |p: DVec2, a: DVec2, b: DVec2| -> (f64, DVec2) {
        let d = b - a;
        let l2 = d.length_squared();
        let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
        let q = a + d * t;
        ((p - q).length(), q)
    };
    // nu at the point x = v[e] + u (v[e+1] - v[e])
    let at = |e: usize, u: f64| -> Option<(f64, DVec2, DVec2)> {
        let x = v[e] + (v[(e + 1) % n] - v[e]) * u;
        // forward: rest of edge e, then edges e+1, ...
        let mut fwd: Option<(usize, DVec2)> = None; // (edge index offset k, point)
        for k in 0..n {
            let j = (e + k) % n;
            let (a, b) = (if k == 0 { x } else { v[j] }, v[(j + 1) % n]);
            if let Some(t) = exit(x, a, b) {
                fwd = Some((k, a + (b - a) * t));
                break;
            }
        }
        // backward: start of edge e back to v[e], then edges e-1, ... (traversed backwards)
        let mut bwd: Option<(usize, DVec2)> = None;
        for k in 0..n {
            let j = (e + n - k) % n;
            let (a, b) = (if k == 0 { x } else { v[(j + 1) % n] }, v[j]);
            if let Some(t) = exit(x, a, b) {
                bwd = Some((k, a + (b - a) * t));
                break;
            }
        }
        let ((kf, pf), (kb, pb)) = (fwd?, bwd?);
        // the admissible arc runs forward from pf (on edge e+kf) to pb (on edge e-kb)
        let ef = (e + kf) % n;
        let mut best = (f64::INFINITY, x);
        // going forward from pf (on edge e+kf) all the way round to pb (on edge e-kb)
        if kf + kb > n {
            return None;
        }
        let steps = n - kf - kb; // number of edge advances from edge e+kf to edge e-kb
        if steps == 0 && (pb - x).dot(pf - x) > 0.0 && (pf - x).length() > (pb - x).length() {
            return None; // both exits on one edge with no admissible point between them
        }
        for s in 0..=steps {
            let j = (ef + s) % n;
            let a = if s == 0 { pf } else { v[j] };
            let b = if s == steps { pb } else { v[(j + 1) % n] };
            let (d, q) = seg_dist(x, a, b);
            if d < best.0 {
                best = (d, q);
            }
        }
        Some((best.0, x, best.1))
    };
    let mut best = (f64::INFINITY, v[0], v[0], 0usize, 0.0f64);
    for e in 0..n {
        for i in 0..per_edge {
            let u = i as f64 / per_edge as f64;
            if let Some((d, x, y)) = at(e, u) {
                if d < best.0 {
                    best = (d, x, y, e, u);
                }
            }
        }
    }
    // local refinement along the edge of the best sample (and its neighbours through u in [-h, h])
    let (e, mut u, mut h) = (best.3, best.4, 1.0 / per_edge as f64);
    for _ in 0..40 {
        for cand in [u - h, u + h] {
            let (ee, uu) = if cand < 0.0 { ((e + n - 1) % n, 1.0 + cand) } else if cand >= 1.0 { ((e + 1) % n, cand - 1.0) } else { (e, cand) };
            if ee != e {
                continue;
            }
            if let Some((d, x, y)) = at(ee, uu) {
                if d < best.0 {
                    best = (d, x, y, e, uu);
                    u = uu;
                }
            }
        }
        h *= 0.6;
    }
    (best.0, best.1, best.2)
}
