//! Statement (K*): is there an admissible loop on or above first exit at the inradius that meets
//! no special trapezoid?  FLOATING POINT throughout: a decision procedure for experiments, not a proof.
//!
//! For a simple polygon J, a direction and r = f * rho:
//!   * the pair (x1, x4) of first and last corner of a quadruple is a point of the cylinder
//!     {(w, lambda)}: w = arc length of x1, lambda = arc length from x1 forward to x4;
//!   * Z = set of pairs of Matschke special trapezoids (|x1x2| = |x2x3| = |x3x4| = a > b = |x4x1|,
//!     equal diagonals, corners in order), a union of curves in the 4-dimensional space of corners;
//!   * a loop is a function L >= first exit; its hypograph must contain every connected piece of Z
//!     that it meets (Theorem nb:V, hypothesis (c)).  The least such L is the SATURATION:
//!         start from the bridged first exit; the pieces of Z through the bridge trapezoids are
//!         followed by pseudo-arclength continuation (exact piecewise-quadratic equations, edge
//!         changes located by Newton) until they end: at a square (a = b), below first exit
//!         (another bridge), at the top (b -> 0), or closed; L is raised to their upper envelope;
//!         then every piece of Z that has a point under the raised loop is found (fibres of first
//!         corners in the raised stretch), followed, and, if it comes out above L, added; repeat.
//!   * (K*) holds for this direction iff the saturated L is admissible: no two arcs
//!     A(p) = [p, p + L(p)] cover J (pair criterion, note statement-K.md, Theorem A).
//!
//!   kstar one FILE NAME [f]            both directions, verbose   (FILE: lines name|x,y;x,y;...)
//!   kstar poly "x,y;..." [f]
//!   kstar screen FILE [threads] [f]    one line per polygon and direction
//!   kstar search FILE OUT secs threads seed [nmax]   annealing: maximise min over directions of the cover excess
//!        (temperature from TEMP0 to TEMP1, default 0.05 to 0.002, on a score of size about 0.5; TEMP0=0: pure descent)
//! Environment: M (grid, default 4000), S (samples per side for bridge trapezoids, 1500),
//!   S2 (samples per side for fibres under the raised loop, 400), COLS (fibres per round, 240),
//!   NOSEC=1 (no second rounds), DUMP=path.
use doorways::fp;
use glam::DVec2;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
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
fn area2(v: &[DVec2]) -> f64 { let n = v.len(); (0..n).map(|i| cross(v[i], v[(i + 1) % n])).sum() }
/// Inradius by best-first branch and bound on squares (as in kstat.rs).  Relative precision 1e-7.
fn inradius(v: &[DVec2]) -> f64 {
    #[derive(PartialEq)]
    struct C(f64, f64, DVec2, f64);
    impl Eq for C {}
    impl PartialOrd for C { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { self.0.partial_cmp(&o.0) } }
    impl Ord for C { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.partial_cmp(o).unwrap_or(std::cmp::Ordering::Equal) } }
    let sd = |p: DVec2| { let d = bdist(v, p); if inside(v, p) { d } else { -d } };
    let (lo, hi) = bbox(v);
    let size = (hi - lo).max_element();
    let mut heap = std::collections::BinaryHeap::new();
    let g = 8;
    let h0 = size / (2.0 * g as f64);
    let mut best = 0.0f64;
    for i in 0..g {
        for j in 0..g {
            let c = lo + DVec2::new((2 * i + 1) as f64, (2 * j + 1) as f64) * h0;
            let d = sd(c);
            best = best.max(d);
            heap.push(C(d + h0 * std::f64::consts::SQRT_2, d, c, h0));
        }
    }
    let mut it = 0;
    while let Some(C(bound, _, c, h)) = heap.pop() {
        it += 1;
        if bound <= best * (1.0 + 1e-7) || it > 400_000 { break }
        let h2 = h / 2.0;
        for (dx, dy) in [(-1.0, -1.0), (1.0, -1.0), (-1.0, 1.0), (1.0, 1.0)] {
            let c2 = c + DVec2::new(dx, dy) * h2;
            let d = sd(c2);
            best = best.max(d);
            let b = d + h2 * std::f64::consts::SQRT_2;
            if b > best * (1.0 + 1e-7) { heap.push(C(b, d, c2, h2)) }
        }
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
    let mut v: Vec<DVec2> = s.split(';').filter(|p| !p.trim().is_empty()).map(|p| {
        let (x, y) = p.split_once(',').expect("x,y");
        DVec2::new(x.trim().parse().expect("x"), y.trim().parse().expect("y"))
    }).collect();
    if area2(&v) < 0.0 { v.reverse() }
    v
}
fn enc(v: &[DVec2]) -> String { v.iter().map(|p| format!("{},{}", p.x, p.y)).collect::<Vec<_>>().join(";") }

// ------------------------------------------------------------------ the polygon, two parameters
// u: side index + fraction (as in oddcase.rs);  w: arc length.

struct Poly { v: Vec<DVec2>, n: usize, len: Vec<f64>, cum: Vec<f64>, dir: Vec<DVec2>, per: f64 }
impl Poly {
    fn new(v: Vec<DVec2>) -> Poly {
        let n = v.len();
        let len: Vec<f64> = (0..n).map(|i| (v[(i + 1) % n] - v[i]).length()).collect();
        let mut cum = vec![0.0; n + 1];
        for i in 0..n { cum[i + 1] = cum[i] + len[i] }
        let dir: Vec<DVec2> = (0..n).map(|i| (v[(i + 1) % n] - v[i]) / len[i]).collect();
        Poly { n, len, per: cum[n], cum, dir, v }
    }
    fn pt(&self, s: f64) -> DVec2 {
        let n = self.n as f64;
        let s = s.rem_euclid(n);
        let i = (s.floor() as usize).min(self.n - 1);
        let f = s - i as f64;
        self.v[i] + (self.v[(i + 1) % self.n] - self.v[i]) * f
    }
    fn u2w(&self, u: f64) -> f64 {
        let nf = self.n as f64;
        let lap = (u / nf).floor();
        let x = u - lap * nf;
        let e = (x.floor() as usize).min(self.n - 1);
        lap * self.per + self.cum[e] + (x - e as f64) * self.len[e]
    }
    fn w2u(&self, w: f64) -> f64 {
        let lap = (w / self.per).floor();
        let x = w - lap * self.per;
        let e = match self.cum.binary_search_by(|c| c.partial_cmp(&x).unwrap()) { Ok(i) => i.min(self.n - 1), Err(i) => i - 1 };
        lap * self.n as f64 + e as f64 + ((x - self.cum[e]) / self.len[e]).clamp(0.0, 1.0)
    }
    fn ptw(&self, w: f64) -> DVec2 { self.pt(self.w2u(w)) }
    /// largest distance from pt(a) on the arc of u-parameters [a, b]
    fn arcmax(&self, a: f64, b: f64) -> f64 {
        let p = self.pt(a);
        let mut m = (self.pt(b) - p).length();
        let mut k = a.floor() + 1.0;
        while k < b { m = m.max((self.pt(k) - p).length()); k += 1.0; }
        m
    }
    fn param(&self, e: usize, q: DVec2) -> f64 {
        let d = self.v[(e + 1) % self.n] - self.v[e];
        e as f64 + ((q - self.v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0)
    }
    /// first u-parameter after x (unwrapped) at which the curve is at distance >= r from pt(x)
    fn first_exit(&self, x: f64, r: f64) -> f64 {
        let n = self.n;
        let a0 = self.pt(x);
        let mut base = x.floor();
        let mut lo = x - base;
        while base < x + n as f64 {
            let e = (base.rem_euclid(n as f64)) as usize % n;
            let (q0, q1) = (self.v[e], self.v[(e + 1) % n]);
            let d = q1 - q0;
            let f = q0 - a0;
            let (aa, bb, cc) = (d.length_squared(), 2.0 * f.dot(d), f.length_squared() - r * r);
            let disc = bb * bb - 4.0 * aa * cc;
            if disc > 0.0 {
                let tt = (-bb + disc.sqrt()) / (2.0 * aa);
                if tt > lo + 1e-13 && tt <= 1.0 { return base + tt }
            }
            lo = -1.0;
            base += 1.0;
        }
        x + n as f64
    }
}

// ------------------------------------------------------------------ fibres (from oddcase.rs, with an upper limit)

#[derive(Clone, Copy)]
struct Sol { x2: f64, x3: f64, lam: f64, a: f64, b: f64 }

/// all special trapezoids with first corner x1 (u-parameter), lam_min < x4 - x1, x4 < umax
fn fibre(p: &Poly, x1: f64, lam_min: f64, s_per: usize, umax: f64) -> Vec<Sol> {
    let n = p.n;
    let nf = n as f64;
    let a0 = p.pt(x1);
    let end = (x1 + nf).min(umax);
    let fl = x1.floor();
    let nk = 2 * (n + 2);
    let eval = |u: f64, cb: f64, idx: usize| -> Option<(DVec2, f64, f64, DVec2)> {
        let b = p.pt(u);
        let a = (b - a0).length();
        let e = (cb.rem_euclid(nf)) as usize % n;
        let (q0, q1) = (p.v[e], p.v[(e + 1) % n]);
        let d = q1 - q0;
        let f = q0 - b;
        let (aa, bb, cc) = (d.length_squared(), 2.0 * f.dot(d), f.length_squared() - a * a);
        let disc = bb * bb - 4.0 * aa * cc;
        if disc < 0.0 { return None }
        let t = (-bb + if idx == 0 { -1.0 } else { 1.0 } * disc.sqrt()) / (2.0 * aa);
        if !(0.0..=1.0).contains(&t) { return None }
        let uc = cb + t;
        if uc <= u + 1e-12 || uc >= end { return None }
        let c = q0 + d * t;
        let l = (c - b).length();
        if l == 0.0 { return None }
        let w = (c - b) / l;
        let m = (b + c) * 0.5;
        Some((a0 - w * (2.0 * (a0 - m).dot(w)), uc, a, c))
    };
    let mut out: Vec<Sol> = Vec::new();
    let mut cands: Vec<(f64, usize, f64, f64, f64)> = Vec::new();
    let gval = |u: f64, cb: f64, idx: usize, dbase: f64| -> Option<f64> {
        let e = (dbase.rem_euclid(nf)) as usize % n;
        let (r0, r1) = (p.v[e], p.v[(e + 1) % n]);
        eval(u, cb, idx).map(|x| cross(x.0 - r0, r1 - r0))
    };
    let mut base = fl;
    while base < end {
        let u0 = if base == fl { x1 + 1e-9 } else { base };
        let u1 = (base + 1.0).min(end - 1e-9);
        if u1 <= u0 { base += 1.0; continue }
        let mut prev: Vec<Option<(DVec2, f64)>> = vec![None; nk];
        let mut prev2: Vec<Option<(DVec2, f64)>> = vec![None; nk];
        let mut prev_u = u0;
        let mut prev2_u = u0;
        for k in 0..=s_per {
            let u = u0 + (u1 - u0) * k as f64 / s_per as f64;
            let mut cur: Vec<Option<(DVec2, f64)>> = vec![None; nk];
            let mut cb = base;
            while cb < end {
                let ci = (cb - fl) as usize;
                for idx in 0..2 {
                    if let Some((d, uc, _, _)) = eval(u, cb, idx) { cur[2 * ci + idx] = Some((d, uc)) }
                }
                cb += 1.0;
            }
            if k > 0 {
                for key in 0..nk {
                    let cb = fl + (key / 2) as f64;
                    let idx = key % 2;
                    let seg: Option<(f64, DVec2, f64, DVec2, f64)> = match (prev[key], cur[key]) {
                        (Some((da, uca)), Some((db, _))) => Some((prev_u, da, u, db, uca)),
                        (Some((da, uca)), None) | (None, Some((da, uca))) => {
                            let (mut good, mut bad) = if prev[key].is_some() { (prev_u, u) } else { (u, prev_u) };
                            for _ in 0..50 {
                                let mid = 0.5 * (good + bad);
                                if eval(mid, cb, idx).is_some() { good = mid } else { bad = mid }
                            }
                            let ug = if prev[key].is_some() { prev_u } else { u };
                            eval(good, cb, idx).map(|x| if ug < good { (ug, da, good, x.0, uca.min(x.1)) } else { (good, x.0, ug, da, uca.min(x.1)) })
                        }
                        _ => None,
                    };
                    let Some((ua, da, ub, db, ucmin)) = seg else { continue };
                    let triple = if k > 1 { if let (Some((d2, _)), Some(_), Some(_)) = (prev2[key], prev[key], cur[key]) { Some(d2) } else { None } } else { None };
                    let mut dbase = ucmin.floor();
                    while dbase < end {
                        let e = (dbase.rem_euclid(nf)) as usize % n;
                        let (r0, r1) = (p.v[e], p.v[(e + 1) % n]);
                        let dir = r1 - r0;
                        let (ga, gb) = (cross(da - r0, dir), cross(db - r0, dir));
                        if ga * gb < 0.0 {
                            let s = ga / (ga - gb);
                            let x = da + (db - da) * s;
                            let fd = (x - r0).dot(dir) / dir.length_squared();
                            if (-0.5..=1.5).contains(&fd) { cands.push((cb, idx, dbase, ua, ub)) }
                        } else if let Some(d2) = triple {
                            let g2 = cross(d2 - r0, dir);
                            if g2 * ga > 0.0 && ga.abs() < g2.abs() && ga.abs() < gb.abs() && ga.abs() < 3.0 * (g2 - ga).abs().max((gb - ga).abs()) {
                                let fd = (da - r0).dot(dir) / dir.length_squared();
                                if (-0.5..=1.5).contains(&fd) {
                                    let sg = ga.signum();
                                    let (mut lo, mut hi) = (prev2_u, u);
                                    let mut okk = true;
                                    for _ in 0..60 {
                                        let (m1, m2) = (lo + (hi - lo) / 3.0, hi - (hi - lo) / 3.0);
                                        match (gval(m1, cb, idx, dbase), gval(m2, cb, idx, dbase)) {
                                            (Some(a), Some(b)) => { if a * sg < b * sg { hi = m2 } else { lo = m1 } }
                                            _ => { okk = false; break }
                                        }
                                    }
                                    let um = 0.5 * (lo + hi);
                                    if okk { if let Some(gm) = gval(um, cb, idx, dbase) { if gm * sg < 0.0 { cands.push((cb, idx, dbase, prev2_u, um)); cands.push((cb, idx, dbase, um, u)); } } }
                                }
                            }
                        }
                        dbase += 1.0;
                    }
                }
            }
            prev2 = prev;
            prev2_u = prev_u;
            prev = cur;
            prev_u = u;
        }
        base += 1.0;
    }
    for (cb, idx, dbase, ua, ub) in cands {
        let Some(mut glo) = gval(ua, cb, idx, dbase) else { continue };
        let (mut lo, mut hi) = (ua, ub);
        let mut ok = true;
        for _ in 0..70 {
            let mid = 0.5 * (lo + hi);
            match gval(mid, cb, idx, dbase) {
                Some(g) => { if g * glo <= 0.0 { hi = mid } else { lo = mid; glo = g } }
                None => { ok = false; break }
            }
        }
        if !ok { continue }
        let mid = 0.5 * (lo + hi);
        let e = (dbase.rem_euclid(nf)) as usize % n;
        let (r0, r1) = (p.v[e], p.v[(e + 1) % n]);
        let dir = r1 - r0;
        if let Some((dd, uc, a, _c)) = eval(mid, cb, idx) {
            let fd = (dd - r0).dot(dir) / dir.length_squared();
            let ud = dbase + fd;
            let b = (dd - a0).length();
            if (-1e-9..=1.0 + 1e-9).contains(&fd) && ud > uc + 1e-10 && ud < end - 1e-10 && a > b * (1.0 + 1e-9) && ud - x1 > lam_min {
                if !out.iter().any(|o| (o.x2 - mid).abs() < 1e-7 && (o.x3 - uc).abs() < 1e-6 && (o.lam - (ud - x1)).abs() < 1e-6) {
                    out.push(Sol { x2: mid, x3: uc, lam: ud - x1, a, b });
                }
            }
        }
    }
    out
}

struct Jump { t0: f64, xa: f64, xb: f64 } // u-parameters, unwrapped: t0 < xa < xb < t0 + n

/// jump points of first exit at radius r (from oddcase.rs / bottleneck.rs)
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
                let mut ok = true;
                let mut q = t0.floor() + 1.0;
                while q < xa - 1e-9 {
                    if (p.pt(q) - pp).length() >= r { ok = false; break }
                    q += 1.0;
                }
                if !ok { continue }
                let nxt = p.v[(j + 1) % n] - vj;
                if nxt.dot(vj - pp) >= 0.0 { continue }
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
                        let tt = (-b3 + di.sqrt()) / (2.0 * a3);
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

// ------------------------------------------------------------------ continuation along Z

/// a quadruple: corner k on side e[k] at distance s[k] from its first vertex; base[k] + s[k] is
/// the unwrapped arc length (so that base[k] + s[k] increases with k and stays within one lap)
#[derive(Clone, Copy)]
struct St { e: [usize; 4], s: [f64; 4], base: [f64; 4] }
impl St {
    fn w(&self, k: usize) -> f64 { self.base[k] + self.s[k] }
    fn ws(&self) -> [f64; 4] { [self.w(0), self.w(1), self.w(2), self.w(3)] }
}
fn pts(p: &Poly, st: &St) -> [DVec2; 4] { [0, 1, 2, 3].map(|k| p.v[st.e[k]] + p.dir[st.e[k]] * st.s[k]) }
/// F = (|12|^2 - |23|^2, |23|^2 - |34|^2, |13|^2 - |24|^2), its Jacobian in s, a^2 and b^2
fn fj(p: &Poly, st: &St) -> ([f64; 3], [[f64; 4]; 3], f64, f64) {
    let q = pts(p, st);
    let u = [0, 1, 2, 3].map(|k| p.dir[st.e[k]]);
    let (d12, d23, d34, d13, d24) = (q[1] - q[0], q[2] - q[1], q[3] - q[2], q[2] - q[0], q[3] - q[1]);
    let f = [d12.length_squared() - d23.length_squared(), d23.length_squared() - d34.length_squared(), d13.length_squared() - d24.length_squared()];
    let j = [
        [-2.0 * d12.dot(u[0]), 2.0 * d12.dot(u[1]) + 2.0 * d23.dot(u[1]), -2.0 * d23.dot(u[2]), 0.0],
        [0.0, -2.0 * d23.dot(u[1]), 2.0 * d23.dot(u[2]) + 2.0 * d34.dot(u[2]), -2.0 * d34.dot(u[3])],
        [-2.0 * d13.dot(u[0]), 2.0 * d24.dot(u[1]), 2.0 * d13.dot(u[2]), -2.0 * d24.dot(u[3])],
    ];
    (f, j, d12.length_squared(), (q[3] - q[0]).length_squared())
}
fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn tangent(j: &[[f64; 4]; 3]) -> Option<[f64; 4]> {
    let mut t = [0.0; 4];
    for i in 0..4 {
        let mut m = [[0.0; 3]; 3];
        for r in 0..3 { let mut c2 = 0; for c in 0..4 { if c != i { m[r][c2] = j[r][c]; c2 += 1 } } }
        t[i] = if i % 2 == 0 { det3(m) } else { -det3(m) };
    }
    let l = (t[0] * t[0] + t[1] * t[1] + t[2] * t[2] + t[3] * t[3]).sqrt();
    if !(l > 0.0) || !l.is_finite() { return None }
    Some([t[0] / l, t[1] / l, t[2] / l, t[3] / l])
}
/// Gaussian elimination with partial pivoting; None if singular
fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Option<Vec<f64>> {
    let n = b.len();
    for c in 0..n {
        let mut piv = c;
        for r in c + 1..n { if a[r][c].abs() > a[piv][c].abs() { piv = r } }
        if a[piv][c].abs() < 1e-300 { return None }
        a.swap(c, piv); b.swap(c, piv);
        for r in c + 1..n {
            let f = a[r][c] / a[c][c];
            if f != 0.0 { for k in c..n { a[r][k] -= f * a[c][k] } b[r] -= f * b[c] }
        }
    }
    let mut x = vec![0.0; n];
    for c in (0..n).rev() {
        let mut s = b[c];
        for k in c + 1..n { s -= a[c][k] * x[k] }
        x[c] = s / a[c][c];
        if !x[c].is_finite() { return None }
    }
    Some(x)
}
/// Newton on F = 0 with the coordinates in `fixed` held; the others free (3 free, or 4 with the
/// extra equation t . (s - s0) = 0).  Returns the converged state.
fn newton(p: &Poly, st: &St, fixed: Option<usize>, plane: Option<(&[f64; 4], &[f64; 4])>, maxstep: f64) -> Option<St> {
    let mut x = *st;
    for _ in 0..14 {
        let (f, j, a2, _) = fj(p, &x);
        let scale2 = a2.max(1e-300);
        let free: Vec<usize> = (0..4).filter(|k| Some(*k) != fixed).collect();
        let mut a: Vec<Vec<f64>> = (0..3).map(|r| free.iter().map(|&c| j[r][c]).collect()).collect();
        let mut b: Vec<f64> = f.iter().map(|x| -x).collect();
        if let Some((t, s0)) = plane {
            a.push(free.iter().map(|&c| t[c]).collect());
            b.push(-(0..4).map(|k| t[k] * (x.s[k] - s0[k])).sum::<f64>());
        }
        if a.len() != free.len() { return None }
        let d = solve(a, b)?;
        let dn = d.iter().fold(0.0f64, |m, x| m.max(x.abs()));
        if dn > maxstep { return None }
        for (i, &c) in free.iter().enumerate() { x.s[c] += d[i] }
        if dn <= 1e-12 * scale2.sqrt() {
            let (f2, _, a2b, _) = fj(p, &x);
            if f2.iter().all(|v| v.abs() <= 1e-9 * a2b) { return Some(x) }
            return None;
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum End { Square, Bottom, Top, Closed, Stuck, Long, Order }
#[derive(Clone, Copy)]
struct Sam { w: [f64; 4], a: f64, b: f64 }
struct Half { pts: Vec<Sam>, end: End }

struct Ctx<'a> { p: &'a Poly, r: f64, hmax: f64, maxsteps: usize }

/// first exit (arc length from w1) at radius r
fn tau_w(p: &Poly, w: f64, r: f64) -> f64 { let u = p.w2u(w); p.u2w(p.first_exit(u, r)) - w }

fn sample(p: &Poly, st: &St) -> Sam { let (_, _, a2, b2) = fj(p, st); Sam { w: st.ws(), a: a2.sqrt(), b: b2.sqrt() } }

/// follow Z from `start` in the direction `sgn` * (tangent at start)
fn trace(c: &Ctx, start: &St, sgn: f64) -> Half {
    let p = c.p;
    let mut cur = *start;
    let mut out = vec![sample(p, &cur)];
    let (_, j0, _, _) = fj(p, &cur);
    let Some(mut t) = tangent(&j0) else { return Half { pts: out, end: End::Stuck } };
    for k in 0..4 { t[k] *= sgn }
    let w0 = start.ws();
    let mut h = (0.01 * out[0].a).min(c.hmax);
    let hmin = 1e-13 * p.per;
    let mut steps = 0usize;
    let mut travelled = 0.0f64;
    loop {
        steps += 1;
        if steps > c.maxsteps { return Half { pts: out, end: End::Long } }
        if h < hmin { return Half { pts: out, end: End::Stuck } }
        let prev = *out.last().unwrap();
        // predictor / corrector
        let mut pred = cur;
        for k in 0..4 { pred.s[k] += h * t[k] }
        let Some(mut nx) = newton(p, &pred, None, Some((&t, &pred.s)), 4.0 * h) else { h *= 0.5; continue };
        // a corner left its side: stop at the vertex and change sides
        let mut sw: Option<(usize, f64, bool)> = None; // corner, fraction, upwards
        for k in 0..4 {
            let l = p.len[cur.e[k]];
            let (s0, s1) = (cur.s[k], nx.s[k]);
            if s1 < 0.0 && s0 > 0.0 { let th = s0 / (s0 - s1); if sw.map_or(true, |x| th < x.1) { sw = Some((k, th, false)) } }
            else if s1 > l && s0 < l { let th = (l - s0) / (s1 - s0); if sw.map_or(true, |x| th < x.1) { sw = Some((k, th, true)) } }
            else if (s1 < 0.0 && s0 <= 0.0) || (s1 > l && s0 >= l) {
                // already at the vertex and moving out: the tangent sign was wrong for this chart
                sw = Some((k, 0.0, s1 > l));
            }
        }
        let mut switched = None;
        if let Some((k, th, up)) = sw {
            let l = p.len[cur.e[k]];
            let mut g = cur;
            for q in 0..4 { g.s[q] = cur.s[q] + th * (nx.s[q] - cur.s[q]) }
            g.s[k] = if up { l } else { 0.0 };
            let Some(vx) = (if th == 0.0 { Some(g) } else { newton(p, &g, Some(k), None, 4.0 * h) }) else { h *= 0.5; continue };
            // the other corners must still be on their sides
            let tolv = 1e-11 * p.per;
            if (0..4).any(|q| q != k && (vx.s[q] < -tolv || vx.s[q] > p.len[cur.e[q]] + tolv)) { h *= 0.5; continue }
            nx = vx;
            for q in 0..4 { if q != k { nx.s[q] = nx.s[q].clamp(0.0, p.len[cur.e[q]]) } }
            switched = Some((k, up));
        }
        // checks at nx
        let sm = sample(p, &nx);
        let w = sm.w;
        let ordered = w[0] < w[1] && w[1] < w[2] && w[2] < w[3];
        if !ordered { if h > 1e-9 * p.per { h *= 0.5; continue } return Half { pts: out, end: End::Order } }
        if w[3] >= w[0] + p.per * (1.0 - 1e-9) || sm.b < 1e-9 * sm.a {
            if h > 1e-9 * p.per && sm.b > 1e-6 * sm.a { h *= 0.5; continue }
            out.push(sm);
            return Half { pts: out, end: End::Top };
        }
        if sm.a <= sm.b {
            // crossed a = b: a square.  Halve the step until the crossing is located.
            if h > (1e-10 * sm.a).max(8.0 * hmin) && (sm.b - sm.a) > 1e-9 * sm.a { h *= 0.5; continue }
            out.push(sm);
            return Half { pts: out, end: End::Square };
        }
        // accept
        travelled += (0..4).map(|k| (w[k] - prev.w[k]).abs()).fold(0.0, f64::max);
        cur = nx;
        out.push(sm);
        if let Some((k, up)) = switched {
            let n = p.n;
            if up { cur.base[k] += p.len[cur.e[k]]; cur.e[k] = (cur.e[k] + 1) % n; cur.s[k] = 0.0 }
            else { cur.e[k] = (cur.e[k] + n - 1) % n; cur.base[k] -= p.len[cur.e[k]]; cur.s[k] = p.len[cur.e[k]] }
            let (_, jn, _, _) = fj(p, &cur);
            let Some(mut tn) = tangent(&jn) else { return Half { pts: out, end: End::Stuck } };
            if tn[k].abs() < 1e-12 { return Half { pts: out, end: End::Stuck } }
            if (tn[k] > 0.0) != up { for q in 0..4 { tn[q] = -tn[q] } }
            t = tn;
        } else {
            let (_, jn, _, _) = fj(p, &cur);
            let Some(mut tn) = tangent(&jn) else { return Half { pts: out, end: End::Stuck } };
            let d: f64 = (0..4).map(|q| tn[q] * t[q]).sum();
            if d < 0.0 { for q in 0..4 { tn[q] = -tn[q] } }
            t = tn;
            h = (h * 1.5).min(c.hmax).min(0.1 * sm.a);
        }
        // below first exit?
        if w[3] - w[0] <= tau_w(p, w[0], c.r) * (1.0 - 1e-12) && out.len() > 2 { return Half { pts: out, end: End::Bottom } }
        // closed?
        if out.len() > 30 && travelled > 20.0 * h {
            let sh = ((w[0] - w0[0]) / p.per).round() * p.per;
            let d = (0..4).map(|k| (w[k] - sh - w0[k]).abs()).fold(0.0, f64::max);
            if d < 1.5 * h { return Half { pts: out, end: End::Closed } }
        }
    }
}

struct Arc { pts: Vec<Sam>, ends: [End; 2], seed: bool, in_k: bool }

fn full_arc(c: &Ctx, st: &St, seed: bool) -> Arc {
    let f = trace(c, st, 1.0);
    if f.end == End::Closed { return Arc { pts: f.pts, ends: [End::Closed, End::Closed], seed, in_k: false } }
    let b = trace(c, st, -1.0);
    let mut pts: Vec<Sam> = b.pts.iter().rev().cloned().collect();
    pts.extend(f.pts.iter().skip(1).cloned());
    Arc { pts, ends: [b.end, f.end], seed, in_k: false }
}

fn state_from(p: &Poly, w: [f64; 4]) -> St {
    let mut st = St { e: [0; 4], s: [0.0; 4], base: [0.0; 4] };
    for k in 0..4 {
        let lap = (w[k] / p.per).floor();
        let x = w[k] - lap * p.per;
        let e = match p.cum.binary_search_by(|c| c.partial_cmp(&x).unwrap()) { Ok(i) => i.min(p.n - 1), Err(i) => i - 1 };
        st.e[k] = e; st.base[k] = lap * p.per + p.cum[e]; st.s[k] = (x - p.cum[e]).clamp(0.0, p.len[e]);
    }
    st
}

// ------------------------------------------------------------------ the loop on a grid

struct Grid { m: usize, dx: f64, per: f64, e: Vec<f64> } // e[i] = absolute end of the loop arc of x_i = (i + 0.5) dx
impl Grid {
    fn x(&self, i: usize) -> f64 { (i as f64 + 0.5) * self.dx }
    /// absolute end at the unwrapped column index J
    fn end(&self, j: i64) -> f64 { let m = self.m as i64; self.e[j.rem_euclid(m) as usize] + j.div_euclid(m) as f64 * self.per }
    /// (least, largest) loop end near w1: the two neighbouring columns
    fn near(&self, w1: f64) -> (f64, f64) {
        let j = (w1 / self.dx - 0.5).floor() as i64;
        let (a, b) = (self.end(j), self.end(j + 1));
        (a.min(b), a.max(b))
    }
    fn raise(&mut self, a: &Sam, b: &Sam) -> bool {
        let (lo, hi) = (a.w[0].min(b.w[0]), a.w[0].max(b.w[0]));
        let top = a.w[3].max(b.w[3]);
        let (j0, j1) = ((lo / self.dx - 0.5).floor() as i64, (hi / self.dx - 0.5).ceil() as i64);
        let m = self.m as i64;
        let mut ch = false;
        for j in j0..=j1 {
            let v = top - j.div_euclid(m) as f64 * self.per;
            let i = j.rem_euclid(m) as usize;
            if v > self.e[i] { self.e[i] = v; ch = true }
        }
        ch
    }
    /// cover margin: min over i of (x_i + per) - max{ end(j) : x_i < x_j <= end(i) }; <= 0 iff two arcs cover
    fn margin(&self) -> f64 {
        let m = self.m;
        let mut best = f64::INFINITY;
        for i in 0..m {
            let xi = self.x(i);
            let lim = self.e[i];
            let mut mx = f64::NEG_INFINITY;
            let mut j = i as i64 + 1;
            while j < (i + m) as i64 && (j as f64 + 0.5) * self.dx <= lim { mx = mx.max(self.end(j)); j += 1 }
            if mx > f64::NEG_INFINITY { best = best.min(xi + self.per - mx) }
        }
        best
    }
}

struct Res {
    rho: f64, njump: usize, nseed: usize, narcs_k: usize, rounds: usize, ends: Vec<End>,
    reach0: f64, reach: f64, margin0: f64, margin: f64, maxlam: f64,
    below: usize, below_amb: usize, outside: usize, nsq: usize, harmless: usize, checked_cols: usize, missed: usize, vcols: usize,
    verdict: &'static str, log: Vec<String>,
}

struct Opt { m: usize, s_seed: usize, s2: usize, cols: usize, sec: bool, squares: bool, verbose: bool, verify: usize, maxrounds: usize }

fn decide(v: &[DVec2], rho: f64, f: f64, o: &Opt) -> Res {
    let p = Poly::new(v.to_vec());
    let n = p.n;
    let nf = n as f64;
    let r = f * rho;
    let m = o.m;
    let dx = p.per / m as f64;
    let mut log: Vec<String> = Vec::new();
    // first exit on the grid, bridged
    let tau: Vec<f64> = (0..m).map(|i| tau_w(&p, (i as f64 + 0.5) * dx, r)).collect();
    let mut e0 = vec![0.0; m];
    for i in 0..m {
        let x = (i as f64 + 0.5) * dx;
        let (a, b) = ((i + m - 1) % m, (i + 1) % m);
        let ea = (a as f64 + 0.5) * dx + tau[a] - if a > i { p.per } else { 0.0 };
        let eb = (b as f64 + 0.5) * dx + tau[b] + if b < i { p.per } else { 0.0 };
        e0[i] = (x + tau[i]).max(ea).max(eb);
    }
    let g0 = Grid { m, dx, per: p.per, e: e0.clone() };
    let mut g = Grid { m, dx, per: p.per, e: e0.clone() };
    let reach_of = |g: &Grid| -> f64 { (0..m).map(|i| { let x = g.x(i); p.arcmax(p.w2u(x), p.w2u(x) + (p.w2u(g.e[i].min(x + p.per * (1.0 - 1e-12))) - p.w2u(x)).max(0.0)) }).fold(0.0, f64::max) };
    let ctx = Ctx { p: &p, r, hmax: 0.5 * dx, maxsteps: 600_000 };
    // seeds: special trapezoids on the bridges
    let (js, skipped) = jumps(&p, r);
    let mut arcs: Vec<Arc> = Vec::new();
    let mut nseed = 0;
    // known points, bucketed by the column of x1: (arc, index of the segment start)
    let mut bucket: Vec<Vec<(usize, usize)>> = vec![Vec::new(); m];
    let register = |arcs: &Vec<Arc>, ai: usize, bucket: &mut Vec<Vec<(usize, usize)>>| {
        let a = &arcs[ai];
        for k in 0..a.pts.len().saturating_sub(1) {
            let (lo, hi) = (a.pts[k].w[0].min(a.pts[k + 1].w[0]), a.pts[k].w[0].max(a.pts[k + 1].w[0]));
            let (j0, j1) = ((lo / dx).floor() as i64 - 1, (hi / dx).floor() as i64 + 1);
            for j in j0..=j1 { bucket[j.rem_euclid(m as i64) as usize].push((ai, k)) }
        }
    };
    let known = |arcs: &Vec<Arc>, bucket: &Vec<Vec<(usize, usize)>>, w: [f64; 4], a: f64| -> bool {
        let cell = ((w[0] / dx).floor() as i64).rem_euclid(m as i64) as usize;
        for &(ai, k) in &bucket[cell] {
            let (s, t) = (&arcs[ai].pts[k], &arcs[ai].pts[k + 1]);
            // distance (sup norm, modulo laps) from w to the segment s-t
            let sh = ((s.w[0] - w[0]) / p.per).round() * p.per;
            let mut num = 0.0; let mut den = 0.0;
            for q in 0..4 { let d = t.w[q] - s.w[q]; num += (w[q] + sh - s.w[q]) * d; den += d * d }
            let th = if den > 0.0 { (num / den).clamp(0.0, 1.0) } else { 0.0 };
            let d = (0..4).map(|q| (s.w[q] + th * (t.w[q] - s.w[q]) - w[q] - sh).abs()).fold(0.0, f64::max);
            let seg = (0..4).map(|q| (t.w[q] - s.w[q]).abs()).fold(0.0, f64::max);
            if d <= 0.05 * seg + 1e-6 * a { return true }
        }
        false
    };
    for j in &js {
        let sols = fibre(&p, j.t0, j.xa - j.t0 + 1e-9, o.s_seed, j.xb);
        for s in sols {
            if j.t0 + s.lam >= j.xb - 1e-9 { continue }
            let w = [p.u2w(j.t0), p.u2w(s.x2), p.u2w(s.x3), p.u2w(j.t0 + s.lam)];
            let Some(st) = newton(&p, &state_from(&p, w), Some(0), None, 1e-3 * s.a) else { continue };
            nseed += 1;
            if known(&arcs, &bucket, st.ws(), s.a) { continue }
            let mut a = full_arc(&ctx, &st, true);
            a.in_k = true;
            arcs.push(a);
            let ai = arcs.len() - 1;
            register(&arcs, ai, &mut bucket);
        }
    }
    for a in arcs.iter().filter(|a| a.in_k) { for k in 0..a.pts.len() - 1 { g.raise(&a.pts[k], &a.pts[k + 1]); } }
    // second rounds: pieces of Z with a point under the raised loop
    let mut rounds = 0;
    let mut checked_cols = 0;
    let mut harmless = 0;
    let nt = std::thread::available_parallelism().map_or(4, |x| x.get()).min(8);
    let mut clean = 0;
    while o.sec && rounds < o.maxrounds && clean < env("CLEAN", 2) {
        let cand: Vec<usize> = (0..m).filter(|&i| g.e[i] > e0[i] + 1e-9 * p.per).collect();
        if cand.is_empty() { break }
        rounds += 1;
        let stride = (cand.len() + o.cols - 1) / o.cols;
        let pick: Vec<usize> = cand.iter().cloned().enumerate().filter(|(k, _)| k % stride == (rounds * 7) % stride).map(|x| x.1).collect();
        let frac = 0.5 + 0.45 * (((rounds * 5) % 7) as f64 - 3.0) / 3.0; // position inside the cell
        let sper = if rounds % 2 == 1 { o.s2 } else { 2 * o.s2 + 37 };
        checked_cols += pick.len();
        let res: Mutex<Vec<(usize, Vec<Sol>)>> = Mutex::new(Vec::new());
        let next = AtomicUsize::new(0);
        std::thread::scope(|sc| {
            for _ in 0..nt {
                sc.spawn(|| loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= pick.len() { break }
                    let i = pick[k];
                    let x = (i as f64 + frac) * dx;
                    let u1 = p.w2u(x);
                    let lam_min = p.first_exit(u1, r) - u1;
                    let umax = p.w2u(g.near(x).1.min(x + p.per * (1.0 - 1e-9)));
                    let umax = if umax <= u1 { umax + nf } else { umax };
                    let s = fibre(&p, u1, lam_min + 1e-9, sper, umax + 1e-9);
                    res.lock().unwrap().push((i, s));
                });
            }
        });
        let mut newarc = false;
        let mut found = res.into_inner().unwrap();
        found.sort_by_key(|x| x.0);
        for (i, sols) in found {
            let x = (i as f64 + frac) * dx;
            let u1 = p.w2u(x);
            for s in sols {
                let w = [x, p.u2w(s.x2), p.u2w(s.x3), p.u2w(u1 + s.lam)];
                if w[3] > g.near(x).1 { continue }
                let Some(st) = newton(&p, &state_from(&p, w), Some(0), None, 1e-3 * s.a) else { continue };
                if known(&arcs, &bucket, st.ws(), s.a) { continue }
                newarc = true;
                let mut a = full_arc(&ctx, &st, false);
                // does it come out above the loop?
                let above = a.pts.iter().any(|q| { let sh = (q.w[0] / p.per).floor() * p.per; q.w[3] - sh > g.near(q.w[0] - sh).1 + 1e-9 * p.per });
                let bad_end = a.ends.iter().any(|e| matches!(e, End::Stuck | End::Long | End::Order | End::Top));
                if above || bad_end { a.in_k = true } else { harmless += 1 }
                arcs.push(a);
                let ai = arcs.len() - 1;
                register(&arcs, ai, &mut bucket);
                if arcs[ai].in_k { for k in 0..arcs[ai].pts.len() - 1 { let (s0, s1) = (arcs[ai].pts[k], arcs[ai].pts[k + 1]); g.raise(&s0, &s1); } }
            }
        }
        if newarc { clean = 0 } else { clean += 1 }
    }
    // a piece that was harmless when found may stick out no longer / the loop only grows: re-test
    for a in arcs.iter_mut() { if !a.in_k { let above = a.pts.iter().any(|q| { let sh = (q.w[0] / p.per).floor() * p.per; q.w[3] - sh > g.near(q.w[0] - sh).1 + 1e-9 * p.per }); if above { a.in_k = true } } }
    // independent check of the final loop: fibres at other columns of the raised stretch, finer sampling
    let mut missed = 0;
    let mut late = 0;
    let mut vcols = 0;
    if o.verify > 0 {
        let cand: Vec<usize> = (0..m).filter(|&i| g.e[i] > e0[i] + 1e-9 * p.per).collect();
        if !cand.is_empty() {
            let stride = (cand.len() + o.verify - 1) / o.verify;
            let pick: Vec<usize> = cand.iter().cloned().enumerate().filter(|(k, _)| k % stride == stride / 2).map(|x| x.1).collect();
            vcols = pick.len();
            let res: Mutex<Vec<(usize, Vec<Sol>)>> = Mutex::new(Vec::new());
            let next = AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..nt {
                    sc.spawn(|| loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= pick.len() { break }
                        let i = pick[k];
                        let x = (i as f64 + 0.37) * dx;
                        let u1 = p.w2u(x);
                        let lam_min = p.first_exit(u1, r) - u1;
                        let top = g.near(x).1.min(x + p.per * (1.0 - 1e-9));
                        let umax = p.w2u(top);
                        let umax = if umax <= u1 { umax + nf } else { umax };
                        let s = fibre(&p, u1, lam_min + 1e-9, 2 * o.s2 + 37, umax + 1e-9);
                        res.lock().unwrap().push((i, s));
                    });
                }
            });
            for (i, sols) in res.into_inner().unwrap() {
                let x = (i as f64 + 0.37) * dx;
                let u1 = p.w2u(x);
                for s in sols {
                    let w = [x, p.u2w(s.x2), p.u2w(s.x3), p.u2w(u1 + s.lam)];
                    if w[3] > g.near(x).0 { continue }
                    let Some(st) = newton(&p, &state_from(&p, w), Some(0), None, 1e-3 * s.a) else { continue };
                    if known(&arcs, &bucket, st.ws(), s.a) { continue }
                    // follow it: harmless if it stays under the loop and ends properly
                    let a = full_arc(&ctx, &st, false);
                    let above = a.pts.iter().any(|q| { let sh = (q.w[0] / p.per).floor() * p.per; q.w[3] - sh > g.near(q.w[0] - sh).1 + 1e-9 * p.per });
                    let bad_end = a.ends.iter().any(|e| matches!(e, End::Stuck | End::Long | End::Order | End::Top));
                    if above || bad_end { missed += 1 } else { late += 1 }
                    arcs.push(a);
                    let ai = arcs.len() - 1;
                    register(&arcs, ai, &mut bucket);
                }
            }
        }
    }
    // report
    harmless += late;
    let karcs: Vec<&Arc> = arcs.iter().filter(|a| a.in_k).collect();
    let mut ends: Vec<End> = Vec::new();
    for a in &karcs { ends.push(a.ends[0]); ends.push(a.ends[1]); }
    let maxlam = (0..m).map(|i| g.e[i] - g.x(i)).fold(0.0, f64::max) / p.per;
    let (margin0, margin) = (g0.margin() / p.per, g.margin() / p.per);
    let (reach0, reach) = (reach_of(&g0) / rho, reach_of(&g) / rho);
    if o.verbose {
        log.push(format!("   n {n}  rho {rho:.6}  r/rho {f}  perimeter {:.2} rho  grid {m}  jump points {}{}  bridge trapezoids {nseed}", p.per / rho, js.len(), if skipped > 0 { " (some skipped)" } else { "" }));
        for (ai, a) in arcs.iter().enumerate() {
            if !a.in_k { continue }
            let far = a.pts.iter().map(|q| { let u = p.w2u(q.w[0]); p.arcmax(u, u + (p.w2u(q.w[3]) - u).rem_euclid(nf)) }).fold(0.0, f64::max);
            let (amin, bmin) = (a.pts.iter().map(|q| q.a).fold(f64::INFINITY, f64::min), a.pts.iter().map(|q| q.b).fold(f64::INFINITY, f64::min));
            let lmax = a.pts.iter().map(|q| q.w[3] - q.w[0]).fold(0.0, f64::max);
            let e = |k: usize| -> String { let q = if k == 0 { a.pts[0] } else { *a.pts.last().unwrap() }; format!("{:?}[x1 {:.5}, a {:.5} rho, b/a {:.7}]", a.ends[k], p.w2u(q.w[0]).rem_euclid(nf), q.a / rho, q.b / q.a) };
            log.push(format!("   arc {ai} ({}): {} points, reach {:.4} rho, max lambda {:.4} perimeter, a >= {:.4} rho, b >= {:.4} rho; ends {} / {}", if a.seed { "bridge" } else { "under the raised loop" }, a.pts.len(), far / rho, lmax / p.per, amin / rho, bmin / rho, e(0), e(1)));
        }
    }
    // squares and labellings
    let (mut below, mut below_amb, mut outside, mut nsq) = (0, 0, 0, 0);
    if o.squares {
        let sq = fp::squares(&p.v);
        let sqends: Vec<[f64; 4]> = karcs.iter().flat_map(|a| { let mut v = Vec::new(); if a.ends[0] == End::Square { v.push(a.pts[0].w) } if a.ends[1] == End::Square { v.push(a.pts.last().unwrap().w) } v }).collect();
        let mut info: Vec<String> = Vec::new();
        for s in &sq {
            let mut ps: Vec<(f64, usize)> = (0..4).map(|k| (p.u2w(p.param(s.e[k], s.c[k])), k)).collect();
            ps.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
            let idx: Vec<usize> = ps.iter().map(|x| x.1).collect();
            let fwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 1) % 4);
            let bwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 3) % 4);
            if !(fwd || bwd) { continue }
            nsq += 1;
            let y = [ps[0].0, ps[1].0, ps[2].0, ps[3].0];
            let mut under = 0;
            let mut pat = String::new();
            for i in 0..4 {
                let a = y[i];
                let mut e = y[(i + 3) % 4];
                if e < a { e += p.per }
                let (lo, hi) = g.near(a);
                let at_end = sqends.iter().any(|w| { let sh = (w[0] / p.per).floor() * p.per; (w[0] - sh - a).abs() < 1e-6 * p.per && (w[3] - sh - e).abs() < 1e-6 * p.per });
                if at_end || e <= lo { under += 1; pat.push(if at_end { 'E' } else { '*' }) } else if e <= hi { below_amb += 1; pat.push('?') } else { pat.push('.') }
            }
            below += under;
            if under == 0 { outside += 1 }
            info.push(format!("{:.4}[{pat}]", s.side / rho));
        }
        if o.verbose { log.push(format!("   cyclic squares (side/rho; per corner: * arc T_i under the loop, E end of a followed piece, ? at grid resolution, . outside): {}", info.join(" "))) }
    }
    let unexplained = ends.iter().any(|e| matches!(e, End::Stuck | End::Long | End::Order));
    let top = ends.iter().any(|e| *e == End::Top);
    let verdict = if unexplained { "UNRESOLVED" }
        else if missed > 0 { "UNRESOLVED(a piece of Z under the loop was not followed)" }
        else if margin <= 0.0 || top { "INADMISSIBLE" }
        else if o.squares && (outside % 2 == 0 || below_amb > 0) { "ADMISSIBLE?parity" }
        else { "ADMISSIBLE" };
    Res { rho, njump: js.len(), nseed, narcs_k: karcs.len(), rounds, ends, reach0, reach, margin0, margin, maxlam, below, below_amb, outside, nsq, harmless, checked_cols, verdict, log, missed, vcols }
}

fn envf(k: &str, d: f64) -> f64 { std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d) }
fn env(k: &str, d: usize) -> usize { std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d) }
fn opts(verbose: bool) -> Opt { Opt { m: env("M", 4000), s_seed: env("S", 1500), s2: env("S2", 400), cols: env("COLS", 240), sec: std::env::var("NOSEC").is_err(), squares: true, verbose, verify: env("VER", 150), maxrounds: env("ROUNDS", 60) } }

fn line(name: &str, dir: &str, n: usize, r: &Res) -> String {
    let cnt = |e: End| r.ends.iter().filter(|x| **x == e).count();
    format!("{name}\t{dir}\tn {n}\tJ {}\tT {}\tK-arcs {}\tends sq {} bottom {} top {} closed {} bad {}\trounds {}\tcols {}\tharmless {}\tverify {}/{}\treach/rho {:.4} -> {:.4}\tmaxlam {:.4}\tmargin {:.4} -> {:.4}\tsquares {} outside {} below {} amb {}\t{}",
        r.njump, r.nseed, r.narcs_k, cnt(End::Square), cnt(End::Bottom), cnt(End::Top), cnt(End::Closed), cnt(End::Stuck) + cnt(End::Long) + cnt(End::Order), r.rounds, r.checked_cols, r.harmless, r.missed, r.vcols, r.reach0, r.reach, r.maxlam, r.margin0, r.margin, r.nsq, r.outside, r.below, r.below_amb, r.verdict)
}

fn read_starts(file: &str) -> Vec<(String, Vec<DVec2>)> {
    let text = std::fs::read_to_string(file).expect("file");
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
/// score = min over the two directions of the cover excess (- margin); > 0 means (K*) fails in
/// both directions at this resolution.  None if not simple or a direction is unresolved.
fn score(v: &[DVec2], o: &Opt) -> Option<(f64, [f64; 2], [f64; 2])> {
    if !well_simple(v, 2e-4) { return None }
    let rho = inradius(v);
    if !(rho > 0.0) { return None }
    let mut sc = [0.0; 2];
    let mut re = [0.0; 2];
    for d in 0..2 {
        let mut w = v.to_vec();
        if d == 1 { w.reverse() }
        let r = decide(&w, rho, 1.0, o);
        if r.verdict.starts_with("UNRESOLVED") { return None }
        sc[d] = if r.ends.iter().any(|e| *e == End::Top) { 0.5 } else { -r.margin };
        re[d] = r.reach;
    }
    Some((sc[0].min(sc[1]) + 0.002 * re[0].min(re[1]).min(20.0), sc, re))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args[1].as_str() {
        "one" | "poly" => {
            let (name, v, fi) = if args[1] == "poly" { ("polygon".to_string(), parse(&args[2]), 3) } else {
                let st = read_starts(&args[2]);
                let (nm, v) = st.into_iter().find(|x| x.0 == args[3]).expect("name not found");
                (nm, v, 4)
            };
            let f: f64 = args.get(fi).map_or(1.0, |s| s.parse().unwrap());
            let rho = inradius(&v);
            let o = opts(true);
            for d in 0..2 {
                let mut w = v.clone();
                if d == 1 { w.reverse() }
                let t0 = Instant::now();
                let r = decide(&w, rho, f, &o);
                let dir = if d == 0 { "fwd" } else { "rev" };
                println!("== {name} {dir}");
                for l in &r.log { println!("{l}") }
                println!("   first exit: reach {:.4} rho, cover margin {:.4} of the perimeter;  saturated loop: reach {:.4} rho, longest arc {:.4} of the perimeter, cover margin {:.4}", r.reach0, r.margin0, r.reach, r.maxlam, r.margin);
                println!("   {}", line(&name, dir, v.len(), &r));
                println!("   VERDICT {name} {dir}: {}   ({:.1} s)", r.verdict, t0.elapsed().as_secs_f64());
            }
        }
        "screen" => {
            let st = read_starts(&args[2]);
            let nt: usize = args.get(3).map_or(4, |s| s.parse().unwrap());
            let f: f64 = args.get(4).map_or(1.0, |s| s.parse().unwrap());
            let next = AtomicUsize::new(0);
            let out = Mutex::new(std::io::stdout());
            let o = opts(false);
            std::thread::scope(|sc| {
                for _ in 0..nt {
                    sc.spawn(|| loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= st.len() { break }
                        let (name, v) = &st[k];
                        if v.len() > env("NMAX", 60) || !well_simple(v, 1e-9) { continue }
                        let rho = inradius(v);
                        let mut s = String::new();
                        for d in 0..2 {
                            let mut w = v.clone();
                            if d == 1 { w.reverse() }
                            let r = decide(&w, rho, f, &o);
                            s.push_str(&line(name, if d == 0 { "fwd" } else { "rev" }, v.len(), &r));
                            s.push('\n');
                        }
                        let mut h = out.lock().unwrap();
                        write!(h, "{s}").unwrap();
                        h.flush().unwrap();
                    });
                }
            });
        }
        "search" => {
            let st = read_starts(&args[2]);
            let out = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&args[3]).unwrap());
            let secs: f64 = args[4].parse().unwrap();
            let nt: usize = args[5].parse().unwrap();
            let seed: u64 = args[6].parse().unwrap();
            let nmax: usize = args.get(7).map_or(40, |s| s.parse().unwrap());
            let o = Opt { m: env("M", 1200), s_seed: env("S", 300), s2: 200, cols: 60, sec: std::env::var("NOSEC").is_err(), squares: false, verbose: false, verify: 0, maxrounds: env("ROUNDS", 8) };
            let next = AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..nt {
                    sc.spawn(|| loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= st.len() { break }
                        let (name, start) = &st[k];
                        if start.len() > nmax { continue }
                        let mut r = Rng::new(seed + 7919 * k as u64);
                        let t0 = Instant::now();
                        let Some((c0, _, _)) = score(start, &o) else { let mut h = out.lock().unwrap(); writeln!(h, "{name}\tNA").unwrap(); continue };
                        let (mut cur, mut fcur) = (start.clone(), c0);
                        let (mut best, mut fbest) = (cur.clone(), fcur);
                        let mut evals = 0u64;
                        while t0.elapsed().as_secs_f64() < secs {
                            let el = t0.elapsed().as_secs_f64();
                            let (th, tc) = (envf("TEMP0", 0.05), envf("TEMP1", 0.002)); // TEMP0=TEMP1=0 is pure descent
                            let temp = if th <= 0.0 { 1e-300 } else { th * (tc / th).powf(el / secs) };
                            let (lo, hi) = bbox(&cur);
                            let cand = mutate(&cur, &mut r, (hi - lo).max_element(), nmax);
                            let Some((fc, _, _)) = score(&cand, &o) else { continue };
                            evals += 1;
                            if fc >= fcur || r.f() < ((fc - fcur) / temp).exp() {
                                cur = cand;
                                fcur = fc;
                                if fc > fbest { fbest = fc; best = cur.clone(); }
                            }
                        }
                        let (_, sc2, re) = score(&best, &o).unwrap();
                        let mut h = out.lock().unwrap();
                        writeln!(h, "{name}\t{c0:.5}\t{fbest:.5}\t{:.5}\t{:.5}\t{:.3}\t{:.3}\t{evals}\t{}\t{}", sc2[0], sc2[1], re[0], re[1], best.len(), enc(&best)).unwrap();
                        h.flush().unwrap();
                    });
                }
            });
        }
        _ => eprintln!("modes: one FILE NAME [f] | poly \"...\" [f] | screen FILE [threads] [f] | search FILE OUT secs threads seed [nmax]"),
    }
}
