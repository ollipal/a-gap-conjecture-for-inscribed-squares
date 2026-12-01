//! decomp: canonical cuts of a polygon, the rooms they give, and the door continuation.
//!
//!   decomp "<x,y;x,y;...>" [trace]
//!
//! FLOATING POINT throughout (f64).  Nothing printed here is a proved statement; the output is
//! labelled NUMERICAL in drafts/decomposition.md.  Squares come from `fp::squares`.
//!
//! What it prints.
//! 1. rho (inradius), g (gap, `fp::neck_width_r`), S and the largest non-local square.
//! 2. PINCHES: all local minima of the distance |a-b| over pairs of boundary points (vertex-vertex,
//!    vertex-foot, one representative of each family between parallel edges), with length, kind
//!    (interior / exterior / crossing), reach both ways and whether the pair is counted
//!    (reach >= rho).
//! 3. CANONICAL CUTS: the counted interior pinches shorter than rho whose open segment crosses
//!    no other such pinch.
//! 4. ROOMS: the pieces of the inside cut along the canonical cuts; for each its number of cuts,
//!    inradius, diameter, the inscribed squares of the closed room and how many rest on a cut.
//! 5. Where the inscribed squares of the polygon sit (rooms of the four corners).
//! 6. With `trace`: for every square of a closed room that has a corner on a cut, the
//!    one-parameter family of squares with the other three corners on the polygon is followed
//!    in both directions until the fourth corner meets the polygon (an inscribed square of the
//!    polygon), the family ends, or it closes up.
use doorways::fp;
use glam::DVec2;

fn rot(v: DVec2) -> DVec2 {
    DVec2::new(-v.y, v.x)
}
fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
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
fn area(v: &[DVec2]) -> f64 {
    let n = v.len();
    (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum::<f64>() / 2.0
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) {
            c = !c;
        }
    }
    c
}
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
/// Inradius by grid and pattern search (floating point).
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let g = 240usize;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g {
        for j in 0..=g {
            let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
            if inside(v, p) {
                cand.push((bdist(v, p), p));
            }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = (0.0f64, lo);
    let step0 = (hi - lo).max_element() / g as f64;
    for &(_, p0) in cand.iter().take(40) {
        let (mut p, mut d, mut st) = (p0, bdist(v, p0), step0);
        while st > 1e-13 * (1.0 + step0 * g as f64) {
            let mut moved = false;
            for k in 0..16 {
                let ang = k as f64 * std::f64::consts::TAU / 16.0;
                let q = p + DVec2::new(ang.cos(), ang.sin()) * st;
                if inside(v, q) {
                    let dq = bdist(v, q);
                    if dq > d {
                        p = q;
                        d = dq;
                        moved = true;
                    }
                }
            }
            if !moved {
                st *= 0.5;
            }
        }
        if d > best.0 {
            best = (d, p);
        }
    }
    best
}

/// A boundary point: on edge `e` (from v[e] to v[e+1]) at parameter `u` in [0,1).
#[derive(Clone, Copy, Debug)]
struct Bp {
    e: usize,
    u: f64,
    p: DVec2,
}
fn bp(v: &[DVec2], e: usize, u: f64) -> Bp {
    let n = v.len();
    if u >= 1.0 - 1e-12 {
        return Bp { e: (e + 1) % n, u: 0.0, p: v[(e + 1) % n] };
    }
    let u = u.max(0.0);
    Bp { e, u, p: v[e] + (v[(e + 1) % n] - v[e]) * u }
}
/// reach(a, b) = min over the two arcs from a to b of the largest distance from a.
fn reach(v: &[DVec2], a: Bp, b: Bp) -> f64 {
    let n = v.len();
    let ab = a.p.distance(b.p);
    let cnt = if a.e == b.e {
        if b.u >= a.u { 0 } else { n }
    } else {
        (b.e + n - a.e) % n
    };
    let mut f = ab;
    for m in 1..=cnt {
        f = f.max(v[(a.e + m) % n].distance(a.p));
    }
    let mut g = ab;
    for m in 0..(n - cnt) {
        g = g.max(v[(a.e + n - m) % n].distance(a.p));
    }
    f.min(g)
}
fn proper_cross(a: DVec2, b: DVec2, c: DVec2, d: DVec2, tol: f64) -> bool {
    // open segments ab and cd meet in a point interior to both
    let (r, s) = (b - a, d - c);
    let den = cross(r, s);
    if den.abs() < 1e-14 * r.length() * s.length() {
        return false;
    }
    let t = cross(c - a, s) / den;
    let u = cross(c - a, r) / den;
    let (et, eu) = (tol / r.length(), tol / s.length());
    t > et && t < 1.0 - et && u > eu && u < 1.0 - eu
}

#[derive(Clone, Debug)]
struct Pinch {
    a: Bp,
    b: Bp,
    len: f64,
    kind: &'static str,
    reach_ab: f64,
    reach_ba: f64,
}

fn pinches(v: &[DVec2], scale: f64) -> Vec<Pinch> {
    let n = v.len();
    let tol = 1e-9 * scale;
    let e = |i: usize| v[(i + 1) % n] - v[i];
    // vertex i is a one-sided local minimum of the distance to q
    let vert_ok = |i: usize, q: DVec2| -> bool {
        let nn = v[i] - q;
        let l = nn.length();
        if l < tol {
            return false;
        }
        let u1 = e(i).normalize();
        let u2 = (v[(i + n - 1) % n] - v[i]).normalize();
        u1.dot(nn) >= -1e-9 * l && u2.dot(nn) >= -1e-9 * l
    };
    let mut raw: Vec<(Bp, Bp)> = Vec::new();
    for i in 0..n {
        // vertex - vertex
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) {
                continue;
            }
            if vert_ok(i, v[j]) && vert_ok(j, v[i]) {
                raw.push((bp(v, i, 0.0), bp(v, j, 0.0)));
            }
        }
        // vertex - interior foot on edge j
        for j in 0..n {
            if j == i || (j + 1) % n == i {
                continue;
            }
            let d = e(j);
            let t = (v[i] - v[j]).dot(d) / d.length_squared();
            if t > 1e-9 && t < 1.0 - 1e-9 {
                let q = v[j] + d * t;
                if vert_ok(i, q) {
                    raw.push((bp(v, i, 0.0), bp(v, j, t)));
                }
            }
        }
        // parallel edges: midpoint of the overlap
        for j in i + 2..n {
            if i == 0 && j == n - 1 {
                continue;
            }
            let (di, dj) = (e(i), e(j));
            if cross(di, dj).abs() > 1e-9 * di.length() * dj.length() {
                continue;
            }
            let l2 = di.length_squared();
            let (t0, t1) = ((v[j] - v[i]).dot(di) / l2, (v[(j + 1) % n] - v[i]).dot(di) / l2);
            let (lo, hi) = (t0.min(t1).max(0.0), t0.max(t1).min(1.0));
            if hi - lo > 1e-9 {
                let s = (lo + hi) / 2.0;
                let p = v[i] + di * s;
                let t = (p - v[j]).dot(dj) / dj.length_squared();
                if p.distance(v[j] + dj * t) > tol {
                    raw.push((bp(v, i, s), bp(v, j, t)));
                }
            }
        }
    }
    let mut out: Vec<Pinch> = Vec::new();
    for (a, b) in raw {
        if out.iter().any(|p| (p.a.p.distance(a.p) < tol && p.b.p.distance(b.p) < tol) || (p.a.p.distance(b.p) < tol && p.b.p.distance(a.p) < tol)) {
            continue;
        }
        let mid = (a.p + b.p) / 2.0;
        let mut crosses = false;
        for k in 0..n {
            if proper_cross(a.p, b.p, v[k], v[(k + 1) % n], tol) {
                crosses = true;
            }
            // a vertex of the polygon in the open segment
            let w = v[k];
            if w.distance(a.p) > tol && w.distance(b.p) > tol && seg_dist(w, a.p, b.p) < tol {
                crosses = true;
            }
        }
        let kind = if crosses {
            "crossing"
        } else if inside(v, mid) {
            "interior"
        } else {
            "exterior"
        };
        out.push(Pinch { a, b, len: a.p.distance(b.p), kind, reach_ab: reach(v, a, b), reach_ba: reach(v, b, a) });
    }
    out.sort_by(|x, y| x.len.partial_cmp(&y.len).unwrap());
    out
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Tag {
    Wall(usize),
    Cut(usize),
}
#[derive(Clone, Debug)]
struct Room {
    pts: Vec<DVec2>,
    tag: Vec<Tag>,
}
fn locate(r: &mut Room, p: DVec2, tol: f64) -> Option<usize> {
    let n = r.pts.len();
    for k in 0..n {
        if r.pts[k].distance(p) < tol {
            return Some(k);
        }
    }
    for k in 0..n {
        if seg_dist(p, r.pts[k], r.pts[(k + 1) % n]) < tol {
            r.pts.insert(k + 1, p);
            let t = r.tag[k];
            r.tag.insert(k + 1, t);
            return Some(k + 1);
        }
    }
    None
}
fn on_boundary(r: &Room, p: DVec2, tol: f64) -> bool {
    let n = r.pts.len();
    (0..n).any(|k| seg_dist(p, r.pts[k], r.pts[(k + 1) % n]) < tol)
}
fn split(rooms: &mut Vec<Room>, a: DVec2, b: DVec2, id: usize, tol: f64) -> bool {
    let mid = (a + b) / 2.0;
    let Some(idx) = (0..rooms.len()).find(|&k| on_boundary(&rooms[k], a, tol) && on_boundary(&rooms[k], b, tol) && inside(&rooms[k].pts, mid)) else {
        return false;
    };
    let mut r = rooms.remove(idx);
    let ia = locate(&mut r, a, tol).unwrap();
    let _ = locate(&mut r, b, tol).unwrap();
    let ia = (0..r.pts.len()).find(|&k| r.pts[k].distance(a) < tol).unwrap_or(ia);
    let ib = (0..r.pts.len()).find(|&k| r.pts[k].distance(b) < tol).unwrap();
    let (lo, hi) = (ia.min(ib), ia.max(ib));
    let n = r.pts.len();
    let mut r1 = Room { pts: vec![], tag: vec![] };
    for k in lo..=hi {
        r1.pts.push(r.pts[k]);
        r1.tag.push(if k == hi { Tag::Cut(id) } else { r.tag[k] });
    }
    let mut r2 = Room { pts: vec![], tag: vec![] };
    let mut k = hi;
    loop {
        r2.pts.push(r.pts[k]);
        r2.tag.push(if k == lo { Tag::Cut(id) } else { r.tag[k] });
        if k == lo {
            break;
        }
        k = (k + 1) % n;
    }
    rooms.push(r1);
    rooms.push(r2);
    true
}
fn diam(v: &[DVec2]) -> f64 {
    fp::diameter(v)
}
/// Is the square non-local: two neighbouring corners with reach >= rho (either order)?
fn nonlocal(v: &[DVec2], c: &[Bp; 4], rho: f64) -> (bool, f64) {
    let mut best = 0.0f64;
    for i in 0..4 {
        let (a, b) = (c[i], c[(i + 1) % 4]);
        best = best.max(reach(v, a, b)).max(reach(v, b, a));
    }
    (best >= rho, best)
}
fn to_bp(v: &[DVec2], e: usize, p: DVec2) -> Bp {
    let n = v.len();
    let d = v[(e + 1) % n] - v[e];
    bp(v, e, ((p - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0))
}
fn room_of(rooms: &[Room], e: usize, p: DVec2, tol: f64) -> Option<usize> {
    for (ri, r) in rooms.iter().enumerate() {
        let n = r.pts.len();
        for k in 0..n {
            if r.tag[k] == Tag::Wall(e) && seg_dist(p, r.pts[k], r.pts[(k + 1) % n]) < tol {
                return Some(ri);
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------------------------
// The family of squares with three corners a, b, c on the polygon (b the middle one,
// c - b = rot(a - b)); the fourth corner is d = a + c - b.
#[derive(Clone, Debug)]
struct Piece {
    i: usize,
    j: usize,
    k: usize,
    st: [(f64, f64); 2], // (s, t) at the two ends
}
struct Fam<'a> {
    v: &'a [DVec2],
    pieces: Vec<Piece>,
}
impl<'a> Fam<'a> {
    fn corners(&self, p: &Piece, lam: f64) -> [DVec2; 4] {
        let n = self.v.len();
        let s = p.st[0].0 + (p.st[1].0 - p.st[0].0) * lam;
        let t = p.st[0].1 + (p.st[1].1 - p.st[0].1) * lam;
        let a = self.v[p.i] + (self.v[(p.i + 1) % n] - self.v[p.i]) * s;
        let b = self.v[p.j] + (self.v[(p.j + 1) % n] - self.v[p.j]) * t;
        let c = b + rot(a - b);
        [a, b, c, a + c - b]
    }
    fn build(v: &'a [DVec2]) -> Fam<'a> {
        let n = v.len();
        let mut pieces = Vec::new();
        for i in 0..n {
            let ei = v[(i + 1) % n] - v[i];
            for j in 0..n {
                let ej = v[(j + 1) % n] - v[j];
                let c0 = v[j] + rot(v[i] - v[j]);
                let cs = rot(ei);
                let ct = ej - rot(ej);
                for k in 0..n {
                    let ek = v[(k + 1) % n] - v[k];
                    let lk = ek.length();
                    let (f0, fs, ft) = (cross(c0 - v[k], ek) / lk, cross(cs, ek) / lk, cross(ct, ek) / lk);
                    let nn = fs * fs + ft * ft;
                    if nn < 1e-18 * (ei.length_squared() + ej.length_squared()) {
                        continue;
                    }
                    let l2 = lk * lk;
                    let (u0, us, ut) = ((c0 - v[k]).dot(ek) / l2, cs.dot(ek) / l2, ct.dot(ek) / l2);
                    // line: (s,t) = p0 + lam * dir
                    let p0 = (-f0 * fs / nn, -f0 * ft / nn);
                    let dir = (ft, -fs);
                    let (mut lo, mut hi) = (f64::NEG_INFINITY, f64::INFINITY);
                    let mut ok = true;
                    let mut clip = |base: f64, slope: f64| {
                        // 0 <= base + lam * slope <= 1
                        if slope.abs() < 1e-15 {
                            if base < -1e-12 || base > 1.0 + 1e-12 {
                                ok = false;
                            }
                        } else {
                            let (x, y) = ((0.0 - base) / slope, (1.0 - base) / slope);
                            lo = lo.max(x.min(y));
                            hi = hi.min(x.max(y));
                        }
                    };
                    clip(p0.0, dir.0);
                    clip(p0.1, dir.1);
                    clip(u0 + us * p0.0 + ut * p0.1, us * dir.0 + ut * dir.1);
                    if !ok || !(hi - lo > 1e-12) || !lo.is_finite() || !hi.is_finite() {
                        continue;
                    }
                    pieces.push(Piece { i, j, k, st: [(p0.0 + lo * dir.0, p0.1 + lo * dir.1), (p0.0 + hi * dir.0, p0.1 + hi * dir.1)] });
                }
            }
        }
        Fam { v, pieces }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: decomp \"<x,y;x,y;...>\" [trace]");
        return;
    }
    let mut v = parse_poly(&args[0]);
    if area(&v) < 0.0 {
        v.reverse();
    }
    let trace = args.iter().any(|a| a == "trace");
    let n = v.len();
    let scale = diam(&v);
    let tol = 1e-7 * scale;
    let (rho, cen) = inradius(&v);
    let (g, ga, gb) = fp::neck_width_r(&v, rho, 400);
    let sq = fp::squares(&v);
    println!("n {}  diam {:.6}  rho {:.6} at ({:.4},{:.4})  g {:.6}  g/rho {:.5}", n, scale, rho, cen.x, cen.y, g, g / rho);
    println!("gap pair ({:.4},{:.4}) - ({:.4},{:.4})  kind {}", ga.x, ga.y, gb.x, gb.y, if inside(&v, (ga + gb) / 2.0) { "interior" } else { "exterior" });

    // --- pinches
    let ps = pinches(&v, scale);
    println!("\nPINCHES (local minima of the distance), {} found; counted means reach >= rho", ps.len());
    let mut counted: Vec<&Pinch> = Vec::new();
    for p in &ps {
        let r = p.reach_ab.max(p.reach_ba);
        let c = r >= rho;
        if c || p.len < 3.0 * rho {
            println!(
                "  len {:>12.6}  {:8}  ({:.3},{:.3})[e{} u{:.3}] - ({:.3},{:.3})[e{} u{:.3}]  reach {:.4}/{:.4}  {}",
                p.len, p.kind, p.a.p.x, p.a.p.y, p.a.e, p.a.u, p.b.p.x, p.b.p.y, p.b.e, p.b.u, p.reach_ab, p.reach_ba,
                if c { "COUNTED" } else { "not counted" }
            );
        }
        if c {
            counted.push(p);
        }
    }
    let shortest = counted.first().map(|p| p.len);
    println!(
        "shortest counted pinch {:?}; g = {:.6}: gap attained at {}",
        shortest,
        g,
        match shortest {
            Some(l) if (l - g).abs() < 1e-6 * scale => "a pinch (case II)",
            _ if (g - rho).abs() < 1e-6 * scale => "g = rho (case I)",
            _ => "a threshold pair (case III)",
        }
    );

    // --- scales at which there is no narrow place: g_r = r
    let (gg, _, _) = fp::neck_width_r(&v, g, 400);
    let mut rc = 0.0f64;
    for k in 1..=200 {
        let r = rho * k as f64 / 200.0;
        let (gr, _, _) = fp::neck_width_r(&v, r, 100);
        if gr >= r * (1.0 - 1e-6) {
            rc = r;
        }
    }
    println!("g_g / g = {:.5}   largest r = k rho/200 with g_r = r (100 samples per edge): {:.5} = {:.4} g", gg / g, rc, rc / g);

    // --- pinch squares (floor lemma): vertex a0 over the edge containing its foot
    println!("\nPINCH SQUARES (floor lemma) for the counted vertex-foot pinches shorter than rho");
    for p in counted.iter().filter(|p| p.b.u > 0.0 && p.len < rho) {
        let (i, j) = (p.a.e, p.b.e);
        let ex = (v[(j + 1) % n] - v[j]).normalize();
        let mut ey = rot(ex);
        if (p.a.p - p.b.p).dot(ey) < 0.0 {
            ey = -ey;
        }
        let co = |q: DVec2| ((q - p.b.p).dot(ex), (q - p.b.p).dot(ey));
        let (f0, f1) = (co(v[j]).0, co(v[(j + 1) % n]).0);
        let (flo, fhi) = (f0.min(f1), f0.max(f1));
        // chains of strictly increasing height from the vertex, forward and backward
        let chain = |step: isize| -> Vec<(f64, f64)> {
            let mut out = vec![co(v[i])];
            let mut k = i as isize;
            loop {
                let nk = (k + step).rem_euclid(n as isize);
                // do not run onto the floor edge
                if (step == 1 && k as usize == j) || (step == -1 && nk as usize == j) {
                    break;
                }
                let q = co(v[nk as usize]);
                if q.1 <= out.last().unwrap().1 + 1e-12 * scale {
                    break;
                }
                out.push(q);
                k = nk;
                if out.len() > n {
                    break;
                }
            }
            out
        };
        let (cf, cb) = (chain(1), chain(-1));
        let xat = |c: &Vec<(f64, f64)>, y: f64| -> f64 {
            for w in c.windows(2) {
                if y <= w[1].1 {
                    return w[0].0 + (w[1].0 - w[0].0) * (y - w[0].1) / (w[1].1 - w[0].1);
                }
            }
            c.last().unwrap().0
        };
        let top = cf.last().unwrap().1.min(cb.last().unwrap().1);
        let mut ys: Vec<f64> = cf.iter().chain(cb.iter()).map(|q| q.1).filter(|&y| y <= top).collect();
        ys.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let f = |y: f64| (xat(&cf, y) - xat(&cb, y)).abs() - y;
        let mut found: Option<f64> = None;
        for w in ys.windows(2) {
            if w[1] > w[0] && f(w[0]) < 0.0 && f(w[1]) >= 0.0 {
                let (mut lo, mut hi) = (w[0], w[1]);
                for _ in 0..100 {
                    let m = (lo + hi) / 2.0;
                    if f(m) < 0.0 { lo = m } else { hi = m }
                }
                found = Some(hi);
                break;
            }
        }
        let k0 = if cf.len() > 1 && cb.len() > 1 {
            let sl = |c: &Vec<(f64, f64)>| (c[1].0 - c[0].0) / (c[1].1 - c[0].1);
            (sl(&cf) - sl(&cb)).abs()
        } else {
            0.0
        };
        match found {
            Some(y) => {
                let (xa, xb) = (xat(&cf, y), xat(&cb, y));
                let feet = xa.min(xb) >= flo - tol && xa.max(xb) <= fhi + tol;
                let known = sq.iter().any(|q| (q.side - y).abs() < 1e-6 * scale);
                println!("  pinch {:.6} ({}) at vertex {} over edge {}: opening rate k = {:.4}; square of side {:.6} = {:.5} x pinch; feet on the edge: {}; among the inscribed squares: {}", p.len, p.kind, i, j, k0, y, y / p.len, feet, known);
            }
            None => println!("  pinch {:.6} ({}) at vertex {} over edge {}: opening rate k = {:.4}; the walls never open as wide as their height (up to height {:.4}): lemma does not apply", p.len, p.kind, i, j, k0, top),
        }
    }

    // --- canonical cuts
    // a counted interior pinch shorter than rho is a canonical cut when no other such pinch crosses it
    let cand: Vec<&Pinch> = counted.iter().copied().filter(|p| p.kind == "interior" && p.len < rho).collect();
    let cuts: Vec<&Pinch> = cand.iter().copied().filter(|p| !cand.iter().any(|c| proper_cross(c.a.p, c.b.p, p.a.p, p.b.p, tol))).collect();
    let dropped = cand.len() - cuts.len();
    println!("\nCANONICAL CUTS: {} (counted interior pinches shorter than rho that cross no other such pinch; {} dropped)", cuts.len(), dropped);
    let mut rooms = vec![Room { pts: v.clone(), tag: (0..n).map(Tag::Wall).collect() }];
    for (id, c) in cuts.iter().enumerate() {
        let ok = split(&mut rooms, c.a.p, c.b.p, id, tol);
        println!("  cut {}  len {:.6}  ({:.3},{:.3}) - ({:.3},{:.3}){}", id, c.len, c.a.p.x, c.a.p.y, c.b.p.x, c.b.p.y, if ok { "" } else { "  [could not be applied]" });
    }
    println!("rooms {}  (cuts + 1 = {}; the dual graph of disjoint cross-cuts is a tree)", rooms.len(), cuts.len() + 1);

    // --- rooms
    println!("\nROOMS");
    let mut resting: Vec<(usize, fp::Sq, usize)> = Vec::new(); // (room, square, index of corner on the cut)
    for (ri, r) in rooms.iter().enumerate() {
        let m = r.pts.len();
        let cutset: Vec<usize> = r.tag.iter().filter_map(|t| if let Tag::Cut(c) = t { Some(*c) } else { None }).collect();
        let (rr, _) = inradius(&r.pts);
        let rs = fp::squares(&r.pts);
        let mut on_cut = 0;
        let mut best_off = 0.0f64;
        for q in &rs {
            let idx: Vec<usize> = (0..4).filter(|&x| matches!(r.tag[q.e[x]], Tag::Cut(_)) && {
                // corner strictly inside the cut edge
                let (p0, p1) = (r.pts[q.e[x]], r.pts[(q.e[x] + 1) % m]);
                q.c[x].distance(p0) > tol && q.c[x].distance(p1) > tol
            }).collect();
            if idx.is_empty() {
                best_off = best_off.max(q.side);
            } else {
                on_cut += 1;
                if idx.len() == 1 {
                    resting.push((ri, q.clone(), idx[0]));
                }
            }
        }
        let (gr, _, _) = if rr > 0.0 { fp::neck_width_r(&r.pts, rr, 200) } else { (f64::NAN, DVec2::ZERO, DVec2::ZERO) };
        println!(
            "  room {}  vertices {}  cuts {:?}  inradius {:.5} ({:.4} rho)  diam {:.4} ({:.3} rho)  own gap/inradius {:.4}  squares {}  largest {:.5}  resting on a cut {}  largest off the cuts {:.5}{}",
            ri, m, cutset, rr, rr / rho, diam(&r.pts), diam(&r.pts) / rho, gr / rr, rs.len(), rs.first().map_or(0.0, |q| q.side), on_cut, best_off,
            if cutset.len() >= 2 && diam(&r.pts) < rho { "   HUB (diam < rho)" } else { "" }
        );
    }

    // --- squares of the polygon
    println!("\nSQUARES OF THE POLYGON: {}   S = {:.6}   S/g = {:.6}", sq.len(), sq.first().map_or(0.0, |q| q.side), sq.first().map_or(0.0, |q| q.side) / g);
    let mut first_nl = true;
    for q in &sq {
        let c: [Bp; 4] = std::array::from_fn(|x| to_bp(&v, q.e[x], q.c[x]));
        let (nl, r) = nonlocal(&v, &c, rho);
        let rm: Vec<String> = (0..4).map(|x| room_of(&rooms, q.e[x], q.c[x], tol).map_or("?".into(), |k| k.to_string())).collect();
        let mark = if nl && first_nl { "  <- largest non-local" } else { "" };
        if nl {
            first_nl = false;
        }
        println!("  side {:>12.6}  side/g {:>8.4}  {}  best reach {:.3}  corner rooms {}  edges {:?}{}", q.side, q.side / g, if nl { "non-local" } else { "local    " }, r, rm.join(","), q.e, mark);
    }

    // --- door continuation
    if !trace {
        return;
    }
    println!("\nDOOR CONTINUATION (three corners on the polygon, the fourth free)");
    let fam = Fam::build(&v);
    println!("pieces of the three-corner family: {}", fam.pieces.len());
    // nodes: piece ends, matched by the coordinates of a, b, c
    let ends: Vec<(usize, usize, [DVec2; 4])> = fam.pieces.iter().enumerate().flat_map(|(pi, p)| [(pi, 0usize, fam.corners(p, 0.0)), (pi, 1usize, fam.corners(p, 1.0))]).collect();
    let same = |x: &[DVec2; 4], y: &[DVec2; 4]| (0..3).all(|k| x[k].distance(y[k]) < 10.0 * tol);
    let mut sorted: Vec<usize> = (0..ends.len()).collect();
    sorted.sort_by(|&x, &y| ends[x].2[0].x.partial_cmp(&ends[y].2[0].x).unwrap());
    let partners = |pi: usize, end: usize| -> Vec<(usize, usize)> {
        let me = fam.corners(&fam.pieces[pi], end as f64);
        let lo = sorted.partition_point(|&x| ends[x].2[0].x < me[0].x - 10.0 * tol);
        let mut out = vec![];
        for &x in &sorted[lo..] {
            if ends[x].2[0].x > me[0].x + 10.0 * tol {
                break;
            }
            if (ends[x].0, ends[x].1) != (pi, end) && same(&ends[x].2, &me) {
                out.push((ends[x].0, ends[x].1));
            }
        }
        out
    };
    for (ri, q, x) in &resting {
        let r = &rooms[*ri];
        let Tag::Cut(cid) = r.tag[q.e[*x]] else { continue };
        // corners in cyclic order starting after the one on the cut: a, b, c
        let mut tri = [(*x + 1) % 4, (*x + 2) % 4, (*x + 3) % 4];
        let wall = |y: usize| if let Tag::Wall(e) = r.tag[q.e[y]] { Some(e) } else { None };
        if tri.iter().any(|&y| wall(y).is_none()) {
            continue;
        }
        // orientation: need c - b = rot(a - b)
        let (a0, b0, c0) = (q.c[tri[0]], q.c[tri[1]], q.c[tri[2]]);
        if (c0 - b0 - rot(a0 - b0)).length() > 1e-6 * scale {
            tri.swap(0, 2);
        }
        let (a0, b0, c0) = (q.c[tri[0]], q.c[tri[1]], q.c[tri[2]]);
        let (ei, ej, ek) = (wall(tri[0]).unwrap(), wall(tri[1]).unwrap(), wall(tri[2]).unwrap());
        // find the piece
        let mut start: Option<(usize, f64)> = None;
        for (pi, p) in fam.pieces.iter().enumerate() {
            if (p.i, p.j, p.k) != (ei, ej, ek) {
                continue;
            }
            let (c_0, c_1) = (fam.corners(p, 0.0), fam.corners(p, 1.0));
            let den = (c_1[0] - c_0[0]).length_squared() + (c_1[1] - c_0[1]).length_squared();
            let lam = ((a0 - c_0[0]).dot(c_1[0] - c_0[0]) + (b0 - c_0[1]).dot(c_1[1] - c_0[1])) / den;
            let cc = fam.corners(p, lam);
            if lam > -1e-6 && lam < 1.0 + 1e-6 && cc[0].distance(a0) < 1e-5 * scale && cc[1].distance(b0) < 1e-5 * scale && cc[2].distance(c0) < 1e-5 * scale {
                start = Some((pi, lam.clamp(0.0, 1.0)));
            }
        }
        println!("\nroom {} square of side {:.5} ({:.4} g) with a corner on cut {} (length {:.5})", ri, q.side, q.side / g, cid, cuts[cid].len);
        let Some((p0, lam0)) = start else {
            println!("  start piece not found");
            continue;
        };
        for dirn in 0..2 {
            let (mut pi, mut lam, mut toward) = (p0, lam0, dirn);
            let mut minside = q.side;
            let mut steps = 0;
            let mut hits = 0;
            let mut outcome = String::from("step limit");
            'walk: loop {
                steps += 1;
                if steps > 200000 {
                    break;
                }
                let p = &fam.pieces[pi];
                let lam_end = toward as f64;
                // crossings of the fourth corner with the polygon between lam and lam_end
                let (d0, d1) = (fam.corners(p, lam)[3], fam.corners(p, lam_end)[3]);
                let mut ev: Vec<(f64, usize)> = Vec::new();
                for m in 0..n {
                    let (w0, w1) = (v[m], v[(m + 1) % n]);
                    let (rr, ss) = (d1 - d0, w1 - w0);
                    let den = cross(rr, ss);
                    if den.abs() < 1e-18 * (1.0 + rr.length() * ss.length()) {
                        continue;
                    }
                    let t = cross(w0 - d0, ss) / den;
                    let u = cross(w0 - d0, rr) / den;
                    if t > 1e-9 && t <= 1.0 && u >= 0.0 && u <= 1.0 {
                        ev.push((t, m));
                    }
                }
                ev.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
                for (t, m) in ev {
                    let l = lam + (lam_end - lam) * t;
                    let cs = fam.corners(p, l);
                    let side = cs[0].distance(cs[1]);
                    minside = minside.min(side);
                    if side < 1e-6 * scale {
                        continue;
                    }
                    let c: [Bp; 4] = [to_bp(&v, p.i, cs[0]), to_bp(&v, p.j, cs[1]), to_bp(&v, p.k, cs[2]), to_bp(&v, m, cs[3])];
                    let (nl, _) = nonlocal(&v, &c, rho);
                    let es = [p.i, p.j, p.k, m];
                    let rm: Vec<String> = (0..4).map(|y| room_of(&rooms, es[y], cs[y], tol).map_or("?".into(), |k| k.to_string())).collect();
                    hits += 1;
                    println!(
                        "  dir {}: after {} pieces the fourth corner meets edge {}: inscribed square of side {:.6} ({:.4} g, {:.4} of the cut), {}, corner rooms {}; smallest side on the way {:.6}",
                        dirn, steps, m, side, side / g, side / cuts[cid].len, if nl { "non-local" } else { "local" }, rm.join(","), minside
                    );
                    if hits >= 1 {
                        outcome = "stopped at the first square".into();
                        break 'walk;
                    }
                }
                let cs = fam.corners(p, lam_end);
                minside = minside.min(cs[0].distance(cs[1]));
                if cs[0].distance(cs[1]) < 1e-6 * scale {
                    outcome = format!("the family shrinks to the point ({:.3},{:.3})", cs[1].x, cs[1].y);
                    break;
                }
                let nb = partners(pi, toward);
                if nb.is_empty() {
                    outcome = format!("dead end at a=({:.3},{:.3}) b=({:.3},{:.3}) c=({:.3},{:.3}), side {:.5}", cs[0].x, cs[0].y, cs[1].x, cs[1].y, cs[2].x, cs[2].y, cs[0].distance(cs[1]));
                    break;
                }
                if nb.len() > 1 {
                    outcome = format!("branch point ({} continuations), side {:.5}", nb.len(), cs[0].distance(cs[1]));
                    break;
                }
                let (np, ne) = nb[0];
                if np == p0 && steps > 1 {
                    outcome = "the family closes up".into();
                    break;
                }
                pi = np;
                lam = ne as f64;
                toward = 1 - ne;
            }
            println!("  dir {}: end: {} ({} pieces, {} squares met, smallest side {:.6})", dirn, outcome, steps, hits, minside);
        }
    }
}
