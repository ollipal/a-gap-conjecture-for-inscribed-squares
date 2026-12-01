//! freecorner: the free-corner curve of a polygon (FLOATING POINT, illustration only).
//!
//! For a polygon P and a quarter turn J (+90 or -90 degrees) let C_J be the set of triples
//! (y1, y2, y3) of points of P with y3 = y2 + J (y1 - y2): three consecutive corners of a square
//! with y2 in the middle.  The fourth corner is y4 = y1 + y3 - y2.  On a fixed triple of sides C_J
//! is a segment and y4 moves on a line.  The program builds all segments, links them into
//! components, and reports for each component its ends (the triples degenerate to a point only at
//! vertices of P), the side of P on which y4 starts and ends, the inscribed squares on it (y4 on P)
//! and whether they are non-local, and the part of the component on which one of the pairs
//! (y1, y2), (y2, y3) has reach >= rho.
//!
//!   freecorner "<x,y;x,y;...>" [name]
//!
//! Nothing printed here is a certified statement.
use glam::DVec2;
use std::collections::HashMap;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect()
}
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c }
    }
    c
}
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - a - d * t).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn inradius(v: &[DVec2]) -> (f64, DVec2) {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 160;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g { for j in 0..g {
        let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let (mut best, mut bp) = (0.0f64, lo);
    for &(d0, p0) in cand.iter().take(12) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-11 * (hi - lo).max_element() {
            let mut moved = false;
            for k in 0..16 {
                let a = std::f64::consts::TAU * k as f64 / 16.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        if d > best { best = d; bp = p; }
    }
    (best, bp)
}
/// max distance from `a` over the closed boundary arc going forward from parameter s to t
fn arcmax(v: &[DVec2], s: f64, t: f64, a: DVec2) -> f64 {
    let n = v.len();
    let pt = |u: f64| { let e = (u.floor() as usize) % n; let f = u - u.floor(); v[e] + (v[(e + 1) % n] - v[e]) * f };
    let t = if t <= s { t + n as f64 } else { t };
    let mut best = a.distance(pt(s)).max(a.distance(pt(t)));
    let mut k = s.floor() + 1.0;
    while k < t { best = best.max(a.distance(v[(k as usize) % n])); k += 1.0; }
    best
}
/// reach of the unordered pair at parameters s, t: the larger of reach(a, b) and reach(b, a)
fn reach(v: &[DVec2], s: f64, t: f64) -> f64 {
    let n = v.len();
    let pt = |u: f64| { let e = (u.floor() as usize) % n; let f = u - u.floor(); v[e] + (v[(e + 1) % n] - v[e]) * f };
    let (a, b) = (pt(s), pt(t));
    let ra = arcmax(v, s, t, a).min(arcmax(v, t, s, a));
    let rb = arcmax(v, s, t, b).min(arcmax(v, t, s, b));
    ra.max(rb)
}

#[derive(Clone)]
struct Seg { e: [usize; 3], a: [f64; 3], b: [f64; 3] }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut v = parse(&args[1]);
    let name = args.get(2).cloned().unwrap_or_default();
    let n = v.len();
    let area: f64 = (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum::<f64>() / 2.0;
    if area < 0.0 { v.reverse(); }
    let (rho, c0) = inradius(&v);
    let scale = (0..n).map(|i| v[i].distance(v[(i + 1) % n])).fold(0.0, f64::max);
    println!("# freecorner (FLOATING POINT) {name}: n = {n}, rho = {rho:.6}, incentre ({:.4}, {:.4})", c0.x, c0.y);
    let pt = |e: usize, t: f64| v[e] + (v[(e + 1) % n] - v[e]) * t;
    for &js in &[-1.0f64, 1.0] {
        let jr = |p: DVec2| DVec2::new(-p.y, p.x) * js;
        // --- segments
        let mut segs: Vec<Seg> = Vec::new();
        for i in 0..n { for j in 0..n { for k in 0..n {
            if i == j && j == k { continue }
            let (a, u) = (v[i], v[(i + 1) % n] - v[i]);
            let (b, w) = (v[j], v[(j + 1) % n] - v[j]);
            let (c, z) = (v[k], v[(k + 1) % n] - v[k]);
            let f0 = b - jr(b) + jr(a);
            let f1 = jr(u);
            let f2 = w - jr(w);
            let (q0, q1, q2) = (cross(z, f0 - c), cross(z, f1), cross(z, f2));
            let zz = z.length_squared();
            let (d0, d1, d2) = ((f0 - c).dot(z) / zz, f1.dot(z) / zz, f2.dot(z) / zz);
            let tol = 1e-12 * scale * scale;
            let mut pts: Vec<(f64, f64)> = Vec::new();
            if q2.abs() > tol { for &t1 in &[0.0, 1.0] { let t2 = -(q0 + q1 * t1) / q2; if (-1e-12..=1.0 + 1e-12).contains(&t2) { pts.push((t1, t2.clamp(0.0, 1.0))) } } }
            if q1.abs() > tol { for &t2 in &[0.0, 1.0] { let t1 = -(q0 + q2 * t2) / q1; if (-1e-12..=1.0 + 1e-12).contains(&t1) { pts.push((t1.clamp(0.0, 1.0), t2)) } } }
            if pts.len() < 2 { continue }
            // two extreme points
            let p = pts[0];
            let q = *pts.iter().max_by(|x, y| ((x.0 - p.0).abs() + (x.1 - p.1).abs()).partial_cmp(&((y.0 - p.0).abs() + (y.1 - p.1).abs())).unwrap()).unwrap();
            if (q.0 - p.0).abs() + (q.1 - p.1).abs() < 1e-12 { continue }
            let t3 = |x: (f64, f64)| d0 + d1 * x.0 + d2 * x.1;
            let (ta, tb) = (t3(p), t3(q));
            let (mut s0, mut s1) = (0.0f64, 1.0f64);
            if (tb - ta).abs() < 1e-14 { if !(-1e-12..=1.0 + 1e-12).contains(&ta) { continue } } else {
                let (x, y) = ((0.0 - ta) / (tb - ta), (1.0 - ta) / (tb - ta));
                s0 = s0.max(x.min(y)); s1 = s1.min(x.max(y));
            }
            if s1 - s0 < 1e-11 { continue }
            let at = |s: f64| [p.0 + s * (q.0 - p.0), p.1 + s * (q.1 - p.1), (ta + s * (tb - ta)).clamp(0.0, 1.0)];
            segs.push(Seg { e: [i, j, k], a: at(s0), b: at(s1) });
        } } }
        // --- nodes
        let size = |e: [usize; 3], t: [f64; 3]| pt(e[0], t[0]).distance(pt(e[1], t[1]));
        let key = |e: [usize; 3], t: [f64; 3]| -> [i64; 3] {
            let mut k = [0i64; 3];
            for c in 0..3 { let u = e[c] as f64 + t[c]; k[c] = ((u * 1e6).round() as i64).rem_euclid(n as i64 * 1_000_000); }
            k
        };
        let mut par: Vec<usize> = (0..segs.len()).collect();
        fn find(p: &mut Vec<usize>, x: usize) -> usize { let mut r = x; while p[r] != r { r = p[r] } let mut y = x; while p[y] != r { let z = p[y]; p[y] = r; y = z } r }
        let mut nodes: HashMap<[i64; 3], Vec<usize>> = HashMap::new();
        let mut ends: Vec<(usize, bool)> = Vec::new(); // (segment, at b?)
        for (si, s) in segs.iter().enumerate() {
            for (isb, t) in [(false, s.a), (true, s.b)] {
                if size(s.e, t) < 1e-9 * scale { ends.push((si, isb)); } else { nodes.entry(key(s.e, t)).or_default().push(si); }
            }
        }
        let mut odd = 0;
        for (_, l) in nodes.iter() {
            if l.len() != 2 { odd += 1 }
            for w in l.windows(2) { let (a, b) = (find(&mut par, w[0]), find(&mut par, w[1])); if a != b { par[a] = b } }
        }
        // --- per component data
        let u_of = |e: usize, t: f64| e as f64 + t.clamp(0.0, 0.999999999);
        let nl_at = |e: [usize; 3], t: [f64; 3]| -> bool {
            reach(&v, u_of(e[0], t[0]), u_of(e[1], t[1])) >= rho || reach(&v, u_of(e[1], t[1]), u_of(e[2], t[2])) >= rho
        };
        struct Comp { segs: usize, nl: usize, ends: Vec<(usize, bool, bool, f64)>, sq: Vec<(f64, bool, bool, [usize; 4], bool)> }
        let mut comps: HashMap<usize, Comp> = HashMap::new();
        let mut seen: Vec<[i64; 4]> = Vec::new();
        for si in 0..segs.len() {
            let r = find(&mut par, si);
            let s = segs[si].clone();
            let c = comps.entry(r).or_insert(Comp { segs: 0, nl: 0, ends: vec![], sq: vec![] });
            c.segs += 1;
            let mid = [(s.a[0] + s.b[0]) / 2.0, (s.a[1] + s.b[1]) / 2.0, (s.a[2] + s.b[2]) / 2.0];
            if nl_at(s.e, mid) { c.nl += 1 }
            // squares: y4 on P
            let y4 = |t: [f64; 3]| { let (y1, y2) = (pt(s.e[0], t[0]), pt(s.e[1], t[1])); y1 + jr(y1 - y2) };
            let (g0, g1) = (y4(s.a), y4(s.b));
            for m in 0..n {
                let (a, d) = (v[m], v[(m + 1) % n] - v[m]);
                let den = cross(g1 - g0, d);
                if den.abs() < 1e-14 * scale * scale { continue }
                let sp = cross(a - g0, d) / den;
                let tm = cross(a - g0, g1 - g0) / den;
                if !(0.0..=1.0).contains(&sp) || !(0.0..1.0).contains(&tm) { continue }
                let t = [s.a[0] + sp * (s.b[0] - s.a[0]), s.a[1] + sp * (s.b[1] - s.a[1]), s.a[2] + sp * (s.b[2] - s.a[2])];
                let side = size(s.e, t);
                if side < 1e-7 * scale { continue }
                let us = [u_of(s.e[0], t[0]), u_of(s.e[1], t[1]), u_of(s.e[2], t[2]), u_of(m, tm)];
                let kq = [(us[0] * 1e5).round() as i64, (us[1] * 1e5).round() as i64, (us[2] * 1e5).round() as i64, (us[3] * 1e5).round() as i64];
                if seen.contains(&kq) { continue }
                seen.push(kq);
                // cyclic order of the four corners along P (either direction)
                let fwd = (0..4).filter(|&q| { let (x, y) = (us[q], us[(q + 1) % 4]); y < x }).count() == 1;
                let bwd = (0..4).filter(|&q| { let (x, y) = (us[q], us[(q + 1) % 4]); y > x }).count() == 1;
                let nonlocal = (0..4).any(|q| reach(&v, us[q], us[(q + 1) % 4]) >= rho);
                let here_nl = nl_at(s.e, t);
                c.sq.push((side / rho, fwd || bwd, nonlocal, [s.e[0], s.e[1], s.e[2], m], here_nl));
            }
        }
        for &(si, isb) in &ends {
            let r = find(&mut par, si);
            let s = segs[si].clone();
            let (t0, t1) = if isb { (s.b, s.a) } else { (s.a, s.b) };
            let f = 1e-3;
            let t = [t0[0] + f * (t1[0] - t0[0]), t0[1] + f * (t1[1] - t0[1]), t0[2] + f * (t1[2] - t0[2])];
            let (y1, y2) = (pt(s.e[0], t[0]), pt(s.e[1], t[1]));
            let g = y1 + jr(y1 - y2);
            // the vertex: nearest vertex to y2 at the end
            let p0 = pt(s.e[1], t0[1]);
            let vx = (0..n).min_by(|&a, &b| v[a].distance(p0).partial_cmp(&v[b].distance(p0)).unwrap()).unwrap();
            let (pv, nx) = (v[(vx + n - 1) % n], v[(vx + 1) % n]);
            let ang = (cross(nx - v[vx], pv - v[vx])).atan2((nx - v[vx]).dot(pv - v[vx])).to_degrees();
            let ang = if ang < 0.0 { ang + 360.0 } else { ang };
            comps.get_mut(&r).unwrap().ends.push((vx, inside(&v, g), nl_at(s.e, t), ang));
        }
        let (mut arcs, mut closed, mut other) = (0, 0, 0);
        let (mut ii, mut oo, mut io) = (0, 0, 0);
        let mut nsq = 0;
        for c in comps.values() {
            match c.ends.len() { 0 => closed += 1, 2 => { arcs += 1; match (c.ends[0].1, c.ends[1].1) { (true, true) => ii += 1, (false, false) => oo += 1, _ => io += 1 } }, _ => other += 1 }
            nsq += c.sq.len();
        }
        println!("\n## J = {:+} quarter turn: {} segments, {} components: {} arcs (in-in {ii}, out-out {oo}, in-out {io}), {} closed, {} with another number of ends; nodes of degree != 2: {odd}; (square, free corner) pairs: {nsq}", js as i32, segs.len(), comps.len(), arcs, closed, other);
        let mut list: Vec<&Comp> = comps.values().filter(|c| !c.sq.is_empty() || c.ends.iter().any(|e| e.2)).collect();
        list.sort_by(|a, b| b.sq.len().cmp(&a.sq.len()));
        println!("components with squares or with an end in C_nl:");
        println!("ends [vertex angle label nl] | segments (in C_nl) | squares: side/rho cyc nonlocal sides (on-C_nl)");
        for c in list {
            let e: Vec<String> = c.ends.iter().map(|x| format!("v{} {:.0}deg {} {}", x.0, x.3, if x.1 { "in" } else { "out" }, if x.2 { "NL" } else { "loc" })).collect();
            let q: Vec<String> = c.sq.iter().map(|x| format!("{:.4}{}{} {:?}{}", x.0, if x.1 { " cyc" } else { " x" }, if x.2 { " NONLOCAL" } else { " local" }, x.3, if x.4 { " @nl" } else { "" })).collect();
            println!("[{}] | {} ({}) | {}", e.join("; "), c.segs, c.nl, q.join(" ; "));
        }
        // summary relevant to the hub hypothesis
        let nl_end_arcs: Vec<&Comp> = comps.values().filter(|c| c.ends.len() == 2 && c.ends.iter().any(|e| e.2)).collect();
        let with_nl_sq = nl_end_arcs.iter().filter(|c| c.sq.iter().any(|s| s.2)).count();
        let differ = nl_end_arcs.iter().filter(|c| c.ends[0].1 != c.ends[1].1).count();
        let all_nl = nl_end_arcs.iter().filter(|c| c.nl == c.segs).count();
        println!("arcs with an end in C_nl: {}; of these with labels in-out: {differ}; wholly in C_nl (by segment midpoints): {all_nl}; carrying a non-local square: {with_nl_sq}", nl_end_arcs.len());
        let tot_nl: usize = comps.values().map(|c| c.sq.iter().filter(|s| s.2).count()).sum();
        let tot_cyc_nl: usize = comps.values().map(|c| c.sq.iter().filter(|s| s.2 && s.1).count()).sum();
        println!("(square, free corner) pairs that are non-local: {tot_nl} (cyclic: {tot_cyc_nl})");
    }
}
