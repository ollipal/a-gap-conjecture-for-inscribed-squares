//! Test of a conservation law (floating point; an experiment, not a proof).
//!
//! For a simple polygon and a radius r let tau_r(t) be the first parameter after t at which the
//! curve is at distance >= r from gamma(t).  tau_r jumps at the points p = gamma(t0) for which
//! the curve, going forward from p, touches the circle of radius r about p from inside at a
//! vertex x_a and re-emerges at x_b ("dip").  The BRIDGED first-exit loop is the graph of tau_r
//! completed by the vertical segments {t0} x [x_a, x_b].
//!
//! LAW tested:  T(r) = B(r)  (mod 2), where
//!   T(r) = number of Matschke special trapezoids [x1,x2,x3,x4] (|x1x2| = |x2x3| = |x3x4| = a,
//!          |x4x1| = b < a, equal diagonals, x1 < x2 < x3 < x4 along the curve) with x1 = t0 a
//!          jump point and x4 in the dip (x_a, x_b);
//!   B(r) = number of pairs (uncrossed inscribed square, corner c) such that the other three
//!          corners, going forward from c, come before tau_r(c)  ("labelings below the loop").
//!
//!   prove2 FILE [fractions of the diameter, comma separated]     FILE: lines name|x,y;x,y;...
use doorways::fp;
use glam::DVec2;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect()
}
fn cross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }

struct Poly { v: Vec<DVec2>, n: usize }
impl Poly {
    fn pt(&self, s: f64) -> DVec2 {
        let n = self.n as f64;
        let s = s.rem_euclid(n);
        let i = (s.floor() as usize).min(self.n - 1);
        let f = s - i as f64;
        self.v[i] + (self.v[(i + 1) % self.n] - self.v[i]) * f
    }
    /// largest distance from pt(a) over the forward arc from parameter a to parameter b (b > a, unwrapped)
    fn arcmax(&self, a: f64, b: f64) -> f64 {
        let p = self.pt(a);
        let mut m = (self.pt(b) - p).length();
        let mut k = a.floor() + 1.0;
        while k < b {
            m = m.max((self.pt(k) - p).length());
            k += 1.0;
        }
        m
    }
    /// parameter of a point known to lie on edge e
    fn param(&self, e: usize, q: DVec2) -> f64 {
        let d = self.v[(e + 1) % self.n] - self.v[e];
        e as f64 + ((q - self.v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0)
    }
}

/// uncrossed squares as sorted corner parameters
fn uncrossed(p: &Poly) -> (Vec<[f64; 4]>, usize) {
    let sq = fp::squares(&p.v);
    let mut out = Vec::new();
    let mut crossed = 0;
    for s in &sq {
        let mut ps: Vec<(f64, usize)> = (0..4).map(|k| (p.param(s.e[k], s.c[k]), k)).collect();
        ps.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        let idx: Vec<usize> = ps.iter().map(|x| x.1).collect();
        let fwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 1) % 4);
        let bwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 3) % 4);
        if fwd || bwd { out.push([ps[0].0, ps[1].0, ps[2].0, ps[3].0]) } else { crossed += 1 }
    }
    (out, crossed)
}

fn below(p: &Poly, sq: &[[f64; 4]], r: f64) -> (usize, usize, usize) {
    // (labelings below, squares with no labeling below, squares with >= 2 below)
    let n = p.n as f64;
    let (mut b, mut large, mut multi) = (0, 0, 0);
    for y in sq {
        let mut k = 0;
        for i in 0..4 {
            let a = y[i];
            let mut e = y[(i + 3) % 4];
            if e < a { e += n }
            if p.arcmax(a, e) < r { k += 1 }
        }
        b += k;
        if k == 0 { large += 1 }
        if k >= 2 { multi += 1 }
    }
    (b, large, multi)
}

struct Jump { t0: f64, xa: f64, xb: f64 } // unwrapped: t0 < xa < xb < t0 + n

fn jumps(p: &Poly, r: f64) -> (Vec<Jump>, usize) {
    let n = p.n;
    let nf = n as f64;
    let mut out = Vec::new();
    let mut skipped = 0;
    for j in 0..n {
        let vj = p.v[j];
        for k in 0..n {
            let (a, b) = (p.v[k], p.v[(k + 1) % n]);
            let d = b - a;
            let f = a - vj;
            let (aa, bb, cc) = (d.length_squared(), 2.0 * f.dot(d), f.length_squared() - r * r);
            let disc = bb * bb - 4.0 * aa * cc;
            if disc <= 0.0 { continue }
            for sgn in [-1.0, 1.0] {
                let t = (-bb + sgn * disc.sqrt()) / (2.0 * aa);
                if !(0.0..1.0).contains(&t) { continue }
                let t0 = k as f64 + t;
                let mut xa = j as f64;
                while xa <= t0 { xa += nf }
                if xa - t0 >= nf - 1e-9 { continue }
                let pp = p.pt(t0);
                // all vertices strictly between at distance < r
                let mut ok = true;
                let mut q = t0.floor() + 1.0;
                while q < xa - 1e-9 {
                    if (p.pt(q) - pp).length() >= r { ok = false; break }
                    q += 1.0;
                }
                if !ok { continue }
                // the curve turns back inside after v_j
                let nxt = p.v[(j + 1) % n] - vj;
                if nxt.dot(vj - pp) >= 0.0 { continue }
                // re-emergence
                let mut xb = None;
                let mut e = j;
                let mut base = xa;
                let mut first = true;
                while base < t0 + nf {
                    let (a2, b2) = (p.v[e], p.v[(e + 1) % n]);
                    let d2 = b2 - a2;
                    let f2 = a2 - pp;
                    let (a3, b3, c3) = (d2.length_squared(), 2.0 * f2.dot(d2), f2.length_squared() - r * r);
                    let di = b3 * b3 - 4.0 * a3 * c3;
                    if di > 0.0 {
                        let tt = (-b3 + di.sqrt()) / (2.0 * a3); // the larger root: leaving the disc
                        let lo = if first { 1e-12 } else { 0.0 };
                        if tt > lo && tt <= 1.0 { xb = Some(base + tt); break }
                    }
                    first = false;
                    e = (e + 1) % n;
                    base += 1.0;
                }
                match xb {
                    Some(x) if x < t0 + nf - 1e-9 => out.push(Jump { t0, xa, xb: x }),
                    _ => skipped += 1,
                }
            }
        }
    }
    (out, skipped)
}

/// special trapezoids with x1 = t0 and x4 in the dip
fn trapezoids(p: &Poly, jp: &Jump, samples: usize, scale: f64) -> usize {
    let n = p.n;
    let a0 = p.pt(jp.t0);
    // pieces of the arc (t0, xb): (edge, f0, f1, unwrapped base)
    let mut pieces: Vec<(usize, f64, f64, f64)> = Vec::new();
    let mut s = jp.t0;
    while s < jp.xb - 1e-12 {
        let base = s.floor();
        let e = (base as usize) % n;
        let f0 = s - base;
        let f1 = (jp.xb - base).min(1.0);
        pieces.push((e, f0, f1, base));
        s = base + 1.0;
    }
    // evaluate: given B at unwrapped parameter u, C on piece pc (root idx), signed distance of D to the line of piece pd
    let eval = |u: f64, pc: usize, idx: usize, pd: usize| -> Option<(f64, f64, f64, f64, f64)> {
        let b = p.pt(u);
        let a = (b - a0).length();
        let (ec, c0, c1, cb) = pieces[pc];
        let (q0, q1) = (p.v[ec], p.v[(ec + 1) % n]);
        let d = q1 - q0;
        let f = q0 - b;
        let (aa, bb, cc) = (d.length_squared(), 2.0 * f.dot(d), f.length_squared() - a * a);
        let disc = bb * bb - 4.0 * aa * cc;
        if disc < 0.0 { return None }
        let t = (-bb + if idx == 0 { -1.0 } else { 1.0 } * disc.sqrt()) / (2.0 * aa);
        if t < c0 || t > c1 { return None }
        let uc = cb + t;
        if uc <= u + 1e-12 { return None }
        let c = q0 + d * t;
        let w = (c - b) / (c - b).length();
        let m = (b + c) * 0.5;
        let dd = a0 - w * (2.0 * (a0 - m).dot(w));
        let (ed, _, _, db) = pieces[pd];
        let (r0, r1) = (p.v[ed], p.v[(ed + 1) % n]);
        let dir = r1 - r0;
        let g = cross(dd - r0, dir) / dir.length();
        let fd = (dd - r0).dot(dir) / dir.length_squared();
        Some((g, uc, db + fd, a, (dd - a0).length()))
    };
    let mut found: Vec<f64> = Vec::new();
    let np = pieces.len();
    for &(_, f0, f1, base) in &pieces {
        let (u0, u1) = (base + f0, base + f1);
        for pc in 0..np {
            for idx in 0..2 {
                for pd in pc..np {
                    let (_, d0, d1, dbase) = pieces[pd];
                    // D must lie in the dip
                    if dbase + d1 <= jp.xa { continue }
                    let mut prev: Option<(f64, f64)> = None;
                    let mut prev_u = u0;
                    for k in 0..=samples {
                        let u = u0 + (u1 - u0) * (k as f64 + 0.5) / (samples as f64 + 1.0);
                        let mut cur = eval(u, pc, idx, pd).map(|x| (u, x.0));
                        // the branch appears or disappears between two samples: find the end of its
                        // interval of validity and use the value there as an extra sample
                        let mut extra: Option<((f64, f64), (f64, f64))> = None;
                        if k > 0 && prev.is_some() != cur.is_some() {
                            let (mut good, mut bad) = if prev.is_some() { (prev_u, u) } else { (u, prev_u) };
                            for _ in 0..60 {
                                let mid = 0.5 * (good + bad);
                                if eval(mid, pc, idx, pd).is_some() { good = mid } else { bad = mid }
                            }
                            if let Some(x) = eval(good, pc, idx, pd) {
                                let edge = (good, x.0);
                                let inner = if prev.is_some() { prev.unwrap() } else { cur.unwrap() };
                                extra = Some(if inner.0 < edge.0 { (inner, edge) } else { (edge, inner) });
                            }
                        }
                        prev_u = u;
                        let pair = if let (Some(a), Some(b)) = (prev, cur) { Some((a, b)) } else { extra };
                        if cur.is_none() { cur = None }
                        if let Some(((ua, ga), (ub, gb))) = pair {
                            if ga * gb < 0.0 {
                                let (mut lo, mut hi, mut glo) = (ua, ub, ga);
                                let mut ok = true;
                                for _ in 0..80 {
                                    let mid = 0.5 * (lo + hi);
                                    match eval(mid, pc, idx, pd) {
                                        Some(x) => { if x.0 * glo <= 0.0 { hi = mid } else { lo = mid; glo = x.0 } }
                                        None => { ok = false; break }
                                    }
                                }
                                if ok {
                                    let mid = 0.5 * (lo + hi);
                                    if let Some((g, uc, ud, a, b)) = eval(mid, pc, idx, pd) {
                                        let in_piece = ud >= dbase + d0 - 1e-9 && ud <= dbase + d1 + 1e-9;
                                        if g.abs() < 1e-7 * scale && in_piece && ud > jp.xa + 1e-9 && ud < jp.xb - 1e-9 && ud > uc + 1e-9 && a > b * (1.0 + 1e-9) && a > 1e-9 * scale {
                                            if !found.iter().any(|&f| (f - mid).abs() < 1e-7) { found.push(mid) }
                                        }
                                    }
                                }
                            }
                        }
                        prev = cur;
                    }
                }
            }
        }
    }
    found.len()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let body = std::fs::read_to_string(&args[1]).expect("file");
    let fracs: Vec<f64> = args.get(2).map_or(vec![0.03, 0.06, 0.1, 0.15, 0.2, 0.27, 0.35, 0.42], |s| s.split(',').map(|x| x.parse().unwrap()).collect());
    let samples: usize = std::env::var("SAMPLES").map_or(3000, |s| s.parse().unwrap());
    let (mut agree, mut total) = (0, 0);
    for line in body.lines() {
        let Some((name, poly)) = line.split_once('|') else { continue };
        if line.starts_with('#') { continue }
        let v = parse(poly);
        if v.len() > 45 { continue }
        let p = Poly { n: v.len(), v };
        let diam = fp::diameter(&p.v);
        let (sq, crossed) = uncrossed(&p);
        print!("{name}: n {} uncrossed {} crossed {} |", p.n, sq.len(), crossed);
        for &fr in &fracs {
            let r = fr * diam;
            let (b, large, multi) = below(&p, &sq, r);
            let (js, skipped) = jumps(&p, r);
            let t: usize = js.iter().map(|j| trapezoids(&p, j, samples, diam)).sum();
            let ok = (t + b) % 2 == 0;
            total += 1;
            if ok { agree += 1 }
            print!(" r={fr}: J{} T{} B{} L{} M{}{}{}", js.len(), t, b, large, multi, if skipped > 0 { " skip!" } else { "" }, if ok { "" } else { " XX" });
        }
        println!();
    }
    println!("LAW T = B (mod 2): holds in {agree} of {total} cases");
}
