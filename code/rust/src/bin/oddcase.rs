//! The case left open by Theorem U (floating point; an experiment, not a proof).
//!
//! For a simple polygon, a radius r (default 0.999 * inradius) and an orientation, compute on a
//! grid of first corners x1 the whole set Z of Matschke special trapezoids (x1,x2,x3,x4)
//! (|x1x2| = |x2x3| = |x3x4| = a > b = |x4x1|, equal diagonals, corners in order along the curve)
//! with x4 beyond the first exit from the disc of radius r about x1, link the points of Z into
//! arcs, and SATURATE the bridged first-exit loop: K = all arcs of Z that the loop, raised as
//! little as possible while remaining a graph over x1, cannot avoid.  L(x1) = the raised loop.
//! If L is bounded by 1/2 in some parametrisation, Theorem loc:Mprime applied to loops just above
//! L gives a square with no labeling below L, hence an r-large square (note odd-case.md).
//!
//!   oddcase FILE NAME [f] [MTOT] [S]     FILE: lines name|x,y;x,y;...   radius r = f * rho
//!   oddcase poly "x,y;..." [f] [MTOT] [S]
//!   oddcase rscan FILE [f1,f2,...] [name@name@...]    radius scan (jump finder taken from bottleneck.rs)
//! Environment: DUMP=path writes the points of Z (x1, lambda, a, b, component, in K).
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
    /// first parameter after x (unwrapped) at which the curve is at distance >= r from pt(x)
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
fn inradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 44;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..g {
        for j in 0..g {
            let p = lo + (hi - lo) * DVec2::new((i as f64 + 0.5) / g as f64, (j as f64 + 0.5) / g as f64);
            if inside(v, p) { cand.push((bdist(v, p), p)); }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(5) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-7 * (hi - lo).max_element() {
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

#[derive(Clone, Copy)]
struct Sol { x2: f64, x3: f64, lam: f64, a: f64, b: f64, pb: DVec2, pc: DVec2, pd: DVec2 }

/// all special trapezoids with first corner x1 and x4 - x1 > lam_min
fn fibre(p: &Poly, x1: f64, lam_min: f64, s_per: usize) -> Vec<Sol> {
    let n = p.n;
    let nf = n as f64;
    let a0 = p.pt(x1);
    let end = x1 + nf;
    let fl = x1.floor();
    let nk = 2 * (n + 2);
    // C on the edge with unwrapped base cb, root idx; returns (D, uc, a, C)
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
    // candidates: (cb, idx, dbase, lo, hi) with a sign change of the signed distance of D to the line of edge dbase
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
                            // no sign change over (prev2, prev, cur), but |g| has a local minimum at prev:
                            // look for a pair of roots between the samples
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
        if let Some((dd, uc, a, c)) = eval(mid, cb, idx) {
            let fd = (dd - r0).dot(dir) / dir.length_squared();
            let ud = dbase + fd;
            let b = (dd - a0).length();
            if (-1e-9..=1.0 + 1e-9).contains(&fd) && ud > uc + 1e-10 && ud < end - 1e-10 && a > b * (1.0 + 1e-9) && ud - x1 > lam_min {
                if !out.iter().any(|o| (o.x2 - mid).abs() < 1e-7 && (o.x3 - uc).abs() < 1e-6 && (o.lam - (ud - x1)).abs() < 1e-6) {
                    out.push(Sol { x2: mid, x3: uc, lam: ud - x1, a, b, pb: p.pt(mid), pc: c, pd: dd });
                }
            }
        }
    }
    out
}

fn find(uf: &mut Vec<usize>, mut x: usize) -> usize { while uf[x] != x { uf[x] = uf[uf[x]]; x = uf[x]; } x }
fn union(uf: &mut Vec<usize>, a: usize, b: usize) { let (a, b) = (find(uf, a), find(uf, b)); if a != b { uf[a] = b } }

fn sdist(s: &Sol, t: &Sol) -> f64 { (s.pb - t.pb).length().max((s.pc - t.pc).length()).max((s.pd - t.pd).length()) }

/// min over probability measures on the cells of the largest mass of an arc (multiplicative weights)
fn minmax_mass(m: usize, last: &[usize], len: &[f64]) -> f64 {
    // arc i covers cells i..=last[i] (indices unwrapped, last[i] < i + m)
    let tot: f64 = len.iter().sum();
    let mut w: Vec<f64> = len.iter().map(|l| l / tot).collect();
    let mut avg = vec![0.0f64; m];
    let mut best = f64::INFINITY;
    let mut pre = vec![0.0f64; 2 * m + 1];
    let eta = 0.03;
    let mass_max = |w: &[f64], pre: &mut Vec<f64>| -> (f64, usize) {
        for i in 0..2 * m { pre[i + 1] = pre[i] + w[i % m] }
        let mut bm = (0.0, 0);
        for i in 0..m { let v = pre[last[i] + 1] - pre[i]; if v > bm.0 { bm = (v, i) } }
        bm
    };
    let iters = 6000;
    for it in 1..=iters {
        let (v, i) = mass_max(&w, &mut pre);
        best = best.min(v);
        for c in i..=last[i] { w[c % m] *= 1.0 - eta }
        let s: f64 = w.iter().sum();
        for x in w.iter_mut() { *x /= s }
        for c in 0..m { avg[c] += w[c] }
        if it % 200 == 0 {
            let s: f64 = avg.iter().sum();
            let a: Vec<f64> = avg.iter().map(|x| x / s).collect();
            best = best.min(mass_max(&a, &mut pre).0);
        }
    }
    best
}

fn run(name: &str, v: Vec<DVec2>, f: f64, mtot: usize, s_per: usize, rho: f64, g: f64) {
    let p = Poly { n: v.len(), v };
    let n = p.n;
    let nf = n as f64;
    let r = f * rho;
    let (sq, crossed) = uncrossed(&p);
    // grid of first corners
    let lens: Vec<f64> = (0..n).map(|i| (p.v[(i + 1) % n] - p.v[i]).length()).collect();
    let per: f64 = lens.iter().sum();
    let mtot = if mtot == 0 { ((20.0 * per / g) as usize).clamp(3000, 250000) } else { mtot };
    let mut xs: Vec<f64> = Vec::new();
    let mut cell: Vec<f64> = Vec::new();
    // FINE=lo:hi:count refines the grid on the parameter interval [lo, hi] (within one edge)
    let fine: Vec<(f64, f64, usize)> = std::env::var("FINE").ok().map_or(Vec::new(), |s| s.split(',').map(|t| { let v: Vec<f64> = t.split(':').map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2] as usize) }).collect());
    for e in 0..n {
        let me = ((lens[e] / per * mtot as f64).ceil() as usize).clamp(24, 100000);
        for k in 0..me {
            let x = e as f64 + (k as f64 + 0.5) / me as f64;
            if fine.iter().any(|&(lo, hi, _)| x > lo && x < hi) { continue }
            xs.push(x); cell.push(lens[e] / me as f64)
        }
        for &(lo, hi, c) in &fine { if lo.floor() as usize == e { for k in 0..c { xs.push(lo + (hi - lo) * (k as f64 + 0.5) / c as f64); cell.push(lens[e] * (hi - lo) / c as f64) } } }
    }
    { let mut idx: Vec<usize> = (0..xs.len()).collect(); idx.sort_by(|&a, &b| xs[a].partial_cmp(&xs[b]).unwrap()); xs = idx.iter().map(|&i| xs[i]).collect(); cell = idx.iter().map(|&i| cell[i]).collect(); }
    let m = xs.len();
    let tau: Vec<f64> = xs.iter().map(|&x| p.first_exit(x, r) - x).collect();
    // fibres in parallel
    let nt = std::thread::available_parallelism().map_or(8, |x| x.get()).min(16);
    let mut fib: Vec<Vec<Sol>> = vec![Vec::new(); m];
    std::thread::scope(|sc| {
        let mut hs = Vec::new();
        for t in 0..nt {
            let (p, xs, tau) = (&p, &xs, &tau);
            hs.push(sc.spawn(move || { let mut o = Vec::new(); let mut i = t; while i < m { o.push((i, fibre(p, xs[i], tau[i] + 1e-9, s_per))); i += nt } o }));
        }
        for h in hs { for (i, s) in h.join().unwrap() { fib[i] = s } }
    });
    // global ids
    let mut off = vec![0usize; m + 1];
    for i in 0..m { off[i + 1] = off[i] + fib[i].len() }
    let tot = off[m];
    let mut uf: Vec<usize> = (0..tot).collect();
    let mut link = vec![[usize::MAX; 2]; tot]; // [-, +] neighbours
    for i in 0..m {
        let j = (i + 1) % m;
        let (fa, fb) = (&fib[i], &fib[j]);
        if fa.is_empty() || fb.is_empty() { continue }
        let na: Vec<(usize, f64)> = fa.iter().map(|s| { let mut b = (0, f64::INFINITY); for (k, t) in fb.iter().enumerate() { let d = sdist(s, t); if d < b.1 { b = (k, d) } } b }).collect();
        let nb: Vec<(usize, f64)> = fb.iter().map(|s| { let mut b = (0, f64::INFINITY); for (k, t) in fa.iter().enumerate() { let d = sdist(s, t); if d < b.1 { b = (k, d) } } b }).collect();
        for (k, &(q, d)) in na.iter().enumerate() {
            if nb[q].0 == k && d <= 0.1 * fa[k].a.min(fb[q].a) {
                link[off[i] + k][1] = off[j] + q;
                link[off[j] + q][0] = off[i] + k;
                union(&mut uf, off[i] + k, off[j] + q);
            }
        }
    }
    // an arc that ends because a - b reaches 0: 1 - b/a decreases towards the loose end fast enough
    let sol = |id: usize, off: &Vec<usize>, fib: &Vec<Vec<Sol>>| -> Sol { let i = match off.binary_search(&id) { Ok(mut i) => { while off[i + 1] == off[i] { i += 1 } i } Err(i) => i - 1 }; fib[i][id - off[i]] };
    let sq_end = |id: usize, side: usize, link: &Vec<[usize; 2]>| -> bool {
        let s0 = sol(id, &off, &fib);
        let d0 = 1.0 - s0.b / s0.a;
        let q = link[id][1 - side];
        if q == usize::MAX { return d0 < 1e-6 }
        let s1 = sol(q, &off, &fib);
        let d1 = 1.0 - s1.b / s1.a;
        d0 < d1 && d0 <= 3.0 * (d1 - d0)
    };
    // folds: two dangling ends on the same side, in the same fibre or within 3 fibres
    let mut fold = vec![false; tot];
    for side in 0..2 {
        for i in 0..m {
            for k in 0..fib[i].len() {
                let id = off[i] + k;
                if link[id][side] != usize::MAX || fold[id] || sq_end(id, side, &link) { continue }
                let mut bestq = (usize::MAX, f64::INFINITY);
                for dj in 0..4 {
                    let j = if side == 1 { (i + m - dj) % m } else { (i + dj) % m };
                    for q in 0..fib[j].len() {
                        let jd = off[j] + q;
                        if jd == id || link[jd][side] != usize::MAX || fold[jd] || sq_end(jd, side, &link) { continue }
                        let d = sdist(&fib[i][k], &fib[j][q]);
                        if d < bestq.1 { bestq = (jd, d) }
                    }
                }
                if bestq.0 != usize::MAX && bestq.1 <= 0.1 * fib[i][k].a {
                    fold[id] = true; fold[bestq.0] = true;
                    union(&mut uf, id, bestq.0);
                }
            }
        }
    }
    let root: Vec<usize> = (0..tot).map(|x| find(&mut uf, x)).collect();
    let mut fid = vec![0usize; tot];
    for i in 0..m { for k in 0..fib[i].len() { fid[off[i] + k] = i } }
    // classify the remaining dangling ends
    let nb_abs = |i: usize, s: usize, lam: &Vec<f64>| -> f64 {
        // absolute parameter of the loop value at the neighbouring fibre, unwrapped near xs[i]
        let j = if s == 1 { (i + 1) % m } else { (i + m - 1) % m };
        let mut xj = xs[j];
        if s == 1 && xj < xs[i] { xj += nf }
        if s == 0 && xj > xs[i] { xj -= nf }
        xj + lam[j]
    };
    // square labelings: (square, corner, first corner param, lambda, points)
    let mut labs: Vec<(usize, usize, f64, f64, [DVec2; 4])> = Vec::new();
    for (k, y) in sq.iter().enumerate() {
        for i in 0..4 {
            let a = y[i];
            let mut e = y[(i + 3) % 4];
            if e < a { e += nf }
            labs.push((k, i, a, e - a, [p.pt(y[i]), p.pt(y[(i + 1) % 4]), p.pt(y[(i + 2) % 4]), p.pt(y[(i + 3) % 4])]));
        }
    }
    #[derive(Clone, Copy, PartialEq)]
    enum End { Square(usize, usize), NewSquare, Bottom, Top, Unexplained }
    let mut ends: Vec<(usize, End)> = Vec::new();
    for i in 0..m {
        for k in 0..fib[i].len() {
            let id = off[i] + k;
            for side in 0..2 {
                if link[id][side] != usize::MAX || fold[id] { continue }
                let s = &fib[i][k];
                let a0 = p.pt(xs[i]);
                let mut bsq = (usize::MAX, f64::INFINITY);
                for (li, l) in labs.iter().enumerate() {
                    let d = (l.4[0] - a0).length().max((l.4[1] - s.pb).length()).max((l.4[2] - s.pc).length()).max((l.4[3] - s.pd).length());
                    if d < bsq.1 { bsq = (li, d) }
                }
                let e = if xs[i] + s.lam <= nb_abs(i, side, &tau) + 1e-9 { End::Bottom }
                    else if bsq.1 <= 0.25 * s.a && s.b / s.a > 0.8 && sq_end(id, side, &link) { End::Square(labs[bsq.0].0, labs[bsq.0].1) }
                    else if sq_end(id, side, &link) && s.b > 0.98 * s.a { End::NewSquare }
                    else if s.lam > nf - 0.05 { End::Top }
                    else { End::Unexplained };
                ends.push((id, e));
            }
        }
    }
    // saturation
    let mut lam = tau.clone();
    let mut in_k = vec![false; tot];
    let mut k_init: Vec<usize> = Vec::new();
    let mut rounds = 0;
    loop {
        rounds += 1;
        let mut hit: Vec<usize> = Vec::new();
        for i in 0..m {
            for k in 0..fib[i].len() {
                let id = off[i] + k;
                let root = root[id];
                if in_k[root] { continue }
                let s = &fib[i][k];
                if s.lam <= lam[i] { continue }
                let xp = xs[i] + s.lam;
                for side in 0..2 {
                    let la = nb_abs(i, side, &lam);
                    let q = link[id][side];
                    if xp <= la { hit.push(root) }
                    else if q != usize::MAX {
                        let j = fid[q];
                        if fib[j][q - off[j]].lam <= lam[j] { hit.push(root) }
                    }
                }
            }
        }
        hit.sort(); hit.dedup();
        if hit.is_empty() { break }
        for &h in &hit { in_k[h] = true }
        if rounds == 1 { k_init = hit.clone() }
        for i in 0..m {
            for k in 0..fib[i].len() {
                let root = root[off[i] + k];
                if in_k[root] && fib[i][k].lam > lam[i] { lam[i] = fib[i][k].lam }
            }
        }
        if rounds > 200 { break }
    }
    // report
    let ncomp = { let mut r = root.clone(); r.sort(); r.dedup(); r.len() };
    let kroots: Vec<usize> = { let mut r: Vec<usize> = (0..tot).filter_map(|x| { let f = root[x]; if in_k[f] { Some(f) } else { None } }).collect(); r.sort(); r.dedup(); r };
    println!("== {name}: n {n}  rho {:.6}  r/rho {f}  g/rho {:.4}  perimeter {:.1} g  grid {m}  samples/edge {s_per}", rho, g / rho, per / g);
    println!("   squares: uncrossed {} (crossed {})", sq.len(), crossed);
    let interp = |x: f64, lam: &Vec<f64>| -> (f64, f64) {
        // loop value (as lambda) at parameter x: the two neighbouring grid values, moved to x
        let j = match xs.binary_search_by(|a| a.partial_cmp(&x).unwrap()) { Ok(j) => j, Err(j) => j % m };
        let i = (j + m - 1) % m;
        let mut xi = xs[i]; if xi > x { xi -= nf }
        let mut xj = xs[j]; if xj < x { xj += nf }
        let (a, b) = (xi + lam[i] - x, xj + lam[j] - x);
        (a.min(b), a.max(b))
    };
    let kend: Vec<(usize, usize)> = ends.iter().filter_map(|e| if let End::Square(k, i) = e.1 { if in_k[root[e.0]] { Some((k, i)) } else { None } } else { None }).collect();
    let newsq_k = ends.iter().filter(|e| e.1 == End::NewSquare && in_k[root[e.0]]).count();
    let mut n_rlarge = 0;
    let mut n_above = 0;
    let mut b_tau = 0;
    let mut b_l = 0;
    let (mut smin, mut smax) = (f64::INFINITY, 0.0f64);
    let mut ambiguous = 0;
    let mut sqinfo: Vec<String> = Vec::new();
    for (k, y) in sq.iter().enumerate() {
        let side = (p.pt(y[1]) - p.pt(y[0])).length();
        let mut pat = String::new();
        let (mut small, mut under) = (0, 0);
        for i in 0..4 {
            let a = y[i];
            let mut e = y[(i + 3) % 4];
            if e < a { e += nf }
            let fw = p.arcmax(a, e);
            // gap arc from y_{i+3} forward to y_i, distances from y_i
            let pa = p.pt(a);
            let mut bw = 0.0f64;
            let mut q = e.floor() + 1.0;
            while q < a + nf { bw = bw.max((p.pt(q) - pa).length()); q += 1.0; }
            let (l0, l1) = interp(a, &lam);
            let below_l = e - a < l0 || kend.contains(&(k, i));
            if e - a >= l0 && e - a < l1 { ambiguous += 1 }
            if fw < r { small += 1; pat.push('s') } else if bw < r { pat.push('g') } else { pat.push('U') }
            if below_l { under += 1; pat.push('*') }
        }
        b_tau += small; b_l += under;
        if small == 0 { n_rlarge += 1 }
        if under == 0 { n_above += 1; smin = smin.min(side); smax = smax.max(side) }
        sqinfo.push(format!("{k}:{:.4}g[{pat}]", side / g));
    }
    println!("   labelings (s small, g gap-local, U both arcs reach r, * below the raised loop): {}", sqinfo.join(" "));
    println!("   r-large squares {n_rlarge} of {};  small labelings B {b_tau}", sq.len());
    let unexp = ends.iter().filter(|e| e.1 == End::Unexplained).count();
    println!("   Z above first exit: points {tot}, arcs {ncomp}, loose ends: square {} bottom {} top {} unexplained {}", ends.iter().filter(|e| matches!(e.1, End::Square(..) | End::NewSquare)).count(), ends.iter().filter(|e| e.1 == End::Bottom).count(), ends.iter().filter(|e| e.1 == End::Top).count(), unexp);
    println!("   arcs attached to the bridged loop (first round) {} ; after saturation {} (rounds {})", k_init.len(), kroots.len(), rounds - 1);
    for &kr in &kroots {
        let mut pts = 0; let mut lmax = 0.0f64; let mut rmax = 0.0f64; let (mut bmin, mut amin, mut bamax) = (f64::INFINITY, f64::INFINITY, 0.0f64);
        let (mut x_lo, mut x_hi) = (f64::INFINITY, f64::NEG_INFINITY);
        let mut low: (f64, String) = (f64::INFINITY, String::new());
        for i in 0..m { for k in 0..fib[i].len() { if root[off[i] + k] == kr {
            let s = &fib[i][k];
            pts += 1; lmax = lmax.max(s.lam); bmin = bmin.min(s.b); amin = amin.min(s.a); bamax = bamax.max(s.b / s.a);
            rmax = rmax.max(p.arcmax(xs[i], xs[i] + s.lam));
            x_lo = x_lo.min(xs[i]); x_hi = x_hi.max(xs[i]);
            if s.lam - tau[i] < low.0 {
                let ed = |x: f64| (x.rem_euclid(nf)) as usize % n;
                let (e1, e2, e3, e4) = (ed(xs[i]), ed(s.x2), ed(s.x3), ed(xs[i] + s.lam));
                let (d1, d4) = (p.v[(e1 + 1) % n] - p.v[e1], p.v[(e4 + 1) % n] - p.v[e4]);
                let al = (cross(d1, d4).abs() / (d1.length() * d4.length())).asin();
                low = (s.lam - tau[i], format!("nearest the loop: corners on sides {e1},{e2},{e3},{e4}, a {:.4} g, b/a {:.4}{}", s.a / g, s.b / s.a, if e1 == e2 && e3 == e4 && e1 != e4 { format!(" (two walls at {:.2} degrees: 1 - 2 sin(alpha/2) = {:.4})", al.to_degrees(), 1.0 - 2.0 * (al / 2.0).sin()) } else { String::new() }));
            }
        } } }
        let es: Vec<String> = ends.iter().filter(|e| root[e.0] == kr).map(|e| { let (fi, t) = (fid[e.0], fib[fid[e.0]][e.0 - off[fid[e.0]]]); format!("[x1 {:.4}, {:.4} above first exit, a {:.4} g, b/a {:.5}] ", xs[fi], t.lam - tau[fi], t.a / g, t.b / t.a) + &match e.1 {
            End::Square(k, i) => { let y = sq[k]; format!("square {k} (side {:.4} g, corner {i})", (p.pt(y[1]) - p.pt(y[0])).length() / g) }
            End::NewSquare => format!("A SQUARE NOT IN THE LIST (side about {:.4} g)", fib[fid[e.0]][e.0 - off[fid[e.0]]].a / g), End::Bottom => "bridge".to_string(), End::Top => "top".to_string(), End::Unexplained => "UNEXPLAINED".to_string() } }).collect();
        println!("      arc{}: points {pts}, x1 in [{:.3},{:.3}], max lambda {:.3} of {n}, farthest point of its loop arcs {:.3} rho, a >= {:.4} g, b >= {:.4} g, max b/a {:.4}; {}; ends: {}", if k_init.contains(&kr) { " (bridge)" } else { " (hit by the raised loop)" }, x_lo, x_hi, lmax, rmax / rho, amin / g, bmin / g, bamax, low.1, if es.is_empty() { "none (closed, or cut by a fold)".to_string() } else { es.join(", ") });
    }
    // the raised loop
    let raised = (0..m).filter(|&i| lam[i] > tau[i] + 1e-12).count();
    let mut far = 0.0f64;
    for i in 0..m { far = far.max(p.arcmax(xs[i], xs[i] + lam[i])) }
    let lastcell = |lam: &Vec<f64>| -> Vec<usize> { (0..m).map(|i| { let e = xs[i] + lam[i]; let mut j = i; while j + 1 < i + m && { let mut x = xs[(j + 1) % m]; if j + 1 >= m { x += nf } x <= e } { j += 1 } j }).collect() };
    let covers = |last: &Vec<usize>| -> bool { (0..m).any(|i| (i..=last[i]).any(|j| last[j % m] + (if j >= m { m } else { 0 }) >= i + m - 1)) };
    let (l0, l1) = (lastcell(&tau), lastcell(&lam));
    println!("   raised loop: {} of {m} grid points raised; farthest point of a loop arc {:.3} rho; two loop arcs cover the curve: first exit {} / raised {}", raised, far / rho, covers(&l0), covers(&l1));
    println!("   least possible largest mass of a loop arc (should be < 0.5): first exit {:.4} / raised {:.4}", minmax_mass(m, &l0, &cell), minmax_mass(m, &l1, &cell));
    let b_l = b_l + newsq_k;
    println!("   labelings below the raised loop {b_l} (parity {}; includes {newsq_k} at squares missing from the list); squares with none below it {n_above}, sides {:.4} g .. {:.4} g; ambiguous at grid resolution {ambiguous}", if b_l % 2 == 0 { "even" } else { "ODD" }, smin / g, smax / g);
    println!("   VERDICT {name}: {}", if unexp > 0 && kroots.iter().any(|&r| ends.iter().any(|e| e.1 == End::Unexplained && root[e.0] == r)) { "UNRESOLVED (an arc of K has an unexplained end)" } else if covers(&l1) { "raised loop arcs cover the curve: no admissible loop of this kind" } else if b_l % 2 == 1 { "INCONSISTENT (odd number of labelings below the raised loop: an arc or a square was missed)" } else { "trapezoid-free raised loop exists (numerically)" });
    if let Ok(path) = std::env::var("DUMP") {
        let mut s = String::new();
        for i in 0..m { s.push_str(&format!("L {:.6} {:.6} {:.6}\n", xs[i], tau[i], lam[i])); for k in 0..fib[i].len() { let id = off[i] + k; let rt = root[id]; let t = &fib[i][k]; s.push_str(&format!("Z {:.6} {:.6} {:.6} {:.6} {} {}\n", xs[i], t.lam, t.a / g, t.b / g, rt, in_k[rt] as u8)) } }
        for l in &labs { s.push_str(&format!("Q {} {} {:.6} {:.6}\n", l.0, l.1, l.2, l.3)) }
        std::fs::write(format!("{path}_{}.txt", name.replace(|c: char| !c.is_alphanumeric(), "_")), s).unwrap();
    }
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


/// rscan mode: for each polygon, orientation and radius f * rho: jump points, special trapezoids
/// on the bridges (T), r-large squares, and the least possible largest mass of an arc of the
/// bridged first-exit loop (a parametrisation with all loop arcs < 1/2 exists iff this is < 1/2).
fn rscan(file: &str, fr: &[f64], only: Option<&str>) {
    let body = std::fs::read_to_string(file).expect("file");
    for line in body.lines() {
        if line.starts_with('#') { continue }
        let Some((name, poly)) = line.split_once('|') else { continue };
        if let Some(o) = only { if !o.split('@').any(|x| x == name) { continue } }
        let v0 = parse(poly);
        if v0.len() > 45 || v0.len() < 3 { continue }
        let rho = inradius(&v0);
        let g = fp::neck_width_r(&v0, rho, 100).0;
        let diam = fp::diameter(&v0);
        for rev in [false, true] {
            let mut v = v0.clone();
            if rev { v.reverse() }
            let p = Poly { n: v.len(), v };
            let n = p.n;
            let nf = n as f64;
            let (sq, _) = uncrossed(&p);
            let lens: Vec<f64> = (0..n).map(|i| (p.v[(i + 1) % n] - p.v[i]).length()).collect();
            let per: f64 = lens.iter().sum();
            let mut xs: Vec<f64> = Vec::new();
            let mut cell: Vec<f64> = Vec::new();
            for e in 0..n {
                let me = ((lens[e] / per * 2500.0).ceil() as usize).clamp(24, 2000);
                for k in 0..me { xs.push(e as f64 + (k as f64 + 0.5) / me as f64); cell.push(lens[e] / me as f64) }
            }
            let m = xs.len();
            let mut cols: Vec<String> = Vec::new();
            for &f in fr {
                let r = f * rho;
                if r >= 0.5 * diam { cols.push(format!("{f}:r>=diam/2")); continue }
                let (js, skipped) = jumps(&p, r);
                let mut t = 0;
                for j in &js { t += fibre(&p, j.t0, j.xa - j.t0 + 1e-9, 1500).iter().filter(|s| j.t0 + s.lam < j.xb - 1e-9).count() }
                let mut large = 0;
                let (mut smin, mut smax) = (f64::INFINITY, 0.0f64);
                for y in &sq {
                    let mut small = false;
                    for i in 0..4 { let a = y[i]; let mut e = y[(i + 3) % 4]; if e < a { e += nf } if p.arcmax(a, e) < r { small = true } }
                    if !small { large += 1; let sd = (p.pt(y[1]) - p.pt(y[0])).length(); smin = smin.min(sd); smax = smax.max(sd) }
                }
                let tau: Vec<f64> = xs.iter().map(|&x| p.first_exit(x, r) - x).collect();
                // bridged: the upper envelope over the two neighbours
                let lam: Vec<f64> = (0..m).map(|i| { let (a, b) = ((i + m - 1) % m, (i + 1) % m); let mut xa = xs[a]; if xa > xs[i] { xa -= nf } let mut xb = xs[b]; if xb < xs[i] { xb += nf } tau[i].max(xa + tau[a] - xs[i]).max(xb + tau[b] - xs[i]) }).collect();
                let last: Vec<usize> = (0..m).map(|i| { let e = xs[i] + lam[i]; let mut j = i; while j + 1 < i + m && { let mut x = xs[(j + 1) % m]; if j + 1 >= m { x += nf } x <= e } { j += 1 } j }).collect();
                let mass = minmax_mass(m, &last, &cell);
                cols.push(format!("{f}:J{}{},T{t},large{large},S/g[{:.3},{:.3}],mass{:.3}", js.len(), if skipped > 0 { "!" } else { "" }, smin / g, smax / g, mass));
            }
            println!("{name}\t{}\tn {n}\tN {}\tg/rho {:.4}\tdiam/rho {:.2}\t{}", if rev { "rev" } else { "fwd" }, sq.len(), g / rho, diam / rho, cols.join("\t"));
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "rscan" {
        let fr: Vec<f64> = args.get(3).map_or(vec![0.999, 1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0], |s| s.split(',').map(|x| x.parse().unwrap()).collect());
        rscan(&args[2], &fr, args.get(4).map(|s| s.as_str()));
        return;
    }
    let (name, poly) = if args[1] == "poly" { ("polygon".to_string(), args[2].clone()) } else {
        let body = std::fs::read_to_string(&args[1]).expect("file");
        let l = body.lines().find(|l| l.split_once('|').map_or(false, |x| x.0 == args[2])).expect("name not found");
        (args[2].clone(), l.split_once('|').unwrap().1.to_string())
    };
    let f: f64 = args.get(3).map_or(0.999, |s| s.parse().unwrap());
    let mtot: usize = args.get(4).map_or(3000, |s| s.parse().unwrap());
    let s_per: usize = args.get(5).map_or(60, |s| s.parse().unwrap());
    let v0 = parse(&poly);
    let rho = inradius(&v0);
    let g = fp::neck_width_r(&v0, rho, 100).0;
    for rev in [false, true] {
        let mut v = v0.clone();
        if rev { v.reverse() }
        run(&format!("{name} {}", if rev { "rev" } else { "fwd" }), v, f, mtot, s_per, rho, g);
    }
}
