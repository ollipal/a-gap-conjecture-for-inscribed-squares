//! zset: the set of special trapezoids of a polygon as a curve (floating point).
//!
//! Cyclic quadruples (x1,x2,x3,x4) on a polygon, parametrised by arc length / perimeter.
//! M = { d12 = d23 = d34, d13 = d24 }  (a 1-dimensional set for a generic polygon),
//! delta = d34 - d41 on M;  squares: delta = 0,  special trapezoids Z~: delta > 0.
//! The program traces all components of M it can find (seeds: random Newton), splits them at
//! delta = 0 into arcs of Z~, and reports for each arc its ends, its range of
//! lambda = x4 - x1 and of the reach m = max |x - x1| over the arc [x1,x4] in units of rho.
//! Then it runs the saturation of the bridged first exit at rho by the arcs of Z (graph
//! criterion) and tests the pair-cover condition for the resulting loop.
//!
//! usage: zset "<x,y;x,y;...>" <rho> [rev] [seeds=N] [dump=FILE]
//! Everything is f64; nothing here is certified.

use std::collections::HashMap;

type V = [f64; 2];
fn sub(a: V, b: V) -> V { [a[0] - b[0], a[1] - b[1]] }
fn dot(a: V, b: V) -> f64 { a[0] * b[0] + a[1] * b[1] }
fn norm(a: V) -> f64 { dot(a, a).sqrt() }

struct Poly { v: Vec<V>, cum: Vec<f64>, n: usize }
impl Poly {
    fn new(mut v: Vec<V>, rev: bool) -> (Poly, f64) {
        if rev { v.reverse(); }
        let n = v.len();
        let mut per = 0.0;
        for i in 0..n { per += norm(sub(v[(i + 1) % n], v[i])); }
        for p in v.iter_mut() { p[0] /= per; p[1] /= per; }
        let mut cum = vec![0.0; n + 1];
        for i in 0..n { cum[i + 1] = cum[i] + norm(sub(v[(i + 1) % n], v[i])); }
        cum[n] = 1.0;
        (Poly { v, cum, n }, per)
    }
    fn edge(&self, s: f64) -> usize {
        let s = s.rem_euclid(1.0);
        let (mut lo, mut hi) = (0, self.n);
        while hi - lo > 1 { let mid = (lo + hi) / 2; if self.cum[mid] <= s { lo = mid } else { hi = mid } }
        lo
    }
    /// point and unit tangent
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
    /// first exit from the open disc of radius r about X(s): smallest lam with |X(s+lam)-X(s)| >= r
    fn first_exit(&self, s: f64, r: f64) -> f64 {
        let (x1, _) = self.pt(s);
        let s0 = s.rem_euclid(1.0);
        let e0 = self.edge(s0);
        let mut start = s0;
        for k in 0..=self.n {
            let e = (e0 + k) % self.n;
            let a = self.v[e]; let b = self.v[(e + 1) % self.n];
            let l = self.cum[e + 1] - self.cum[e];
            let t = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
            let w0 = if k == 0 { s0 - self.cum[e] } else { 0.0 };
            let w1 = if k == self.n { s0 - self.cum[e] } else { l };
            // |a + t w - x1|^2 = r^2
            let q = sub(a, x1);
            let bq = dot(q, t); let cq = dot(q, q) - r * r;
            let disc = bq * bq - cq;
            if disc >= 0.0 {
                let sq = disc.sqrt();
                for w in [-bq - sq, -bq + sq] {
                    if w >= w0 - 1e-15 && w <= w1 + 1e-15 {
                        // leaving: derivative of distance^2 >= 0
                        if bq + w >= 0.0 && (k > 0 || w > w0 + 1e-13) {
                            return (self.cum[e] + w - s0).rem_euclid(1.0);
                        }
                    }
                }
            }
            let _ = start; start = self.cum[e + 1];
        }
        1.0
    }
}

struct Ev { f: [f64; 3], j: [[f64; 4]; 3], delta: f64, a: f64, jd: [f64; 4] }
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
    Ev { f: [d12 - d23, d23 - d34, d13 - d24], j, delta: d34 - d41, a: d12, jd }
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

/// Newton corrector on F = 0 in the hyperplane through u0 orthogonal to tan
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

#[derive(Clone)]
struct Rec { u: [f64; 4], delta: f64, a: f64, lam: f64, m: f64 }
fn rec(p: &Poly, u: &[f64; 4], rho: f64) -> Rec {
    let e = eval(p, u);
    let lam = u[3] - u[0];
    Rec { u: *u, delta: e.delta, a: e.a, lam, m: p.reach(u[0], lam) / rho }
}
fn endkind(u: &[f64; 4]) -> String {
    let g = gaps(u);
    let big: Vec<usize> = (0..4).filter(|&i| g[i] > 0.2).collect();
    let tiny = |i: usize| g[i] < 1e-5;
    if tiny(3) && !tiny(0) && !tiny(1) && !tiny(2) { return "top-triangle".into(); }
    if tiny(0) && tiny(1) && tiny(2) { return "collapse(lam->0)".into(); }
    if tiny(0) && tiny(2) && tiny(3) && big == vec![1] { return "top-vertex".into(); }
    format!("end(gaps {:.1e},{:.1e},{:.1e},{:.1e})", g[0], g[1], g[2], g[3])
}

/// trace from u in direction dir; returns records and the end description
fn trace(p: &Poly, u0: [f64; 4], dir: f64, rho: f64, hmax: f64, start: Option<&[f64; 4]>) -> (Vec<Rec>, String) {
    let mut u = u0;
    let mut tan = tangent(&eval(p, &u).j);
    for c in 0..4 { tan[c] *= dir; }
    let mut out = vec![];
    let mut steps = 0usize;
    loop {
        let g = mingap(&u);
        if g < 2e-8 { return (out, endkind(&u)); }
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
            // a kink of M where a corner passes a vertex and the curve turns by more than a right angle:
            // put that corner just beyond the vertex and solve for the other three
            let mut best = (9usize, 0usize, 1.0f64);
            for i in 0..4 { let si = u[i].rem_euclid(1.0); for k in 0..=p.n { let d = (si - p.cum[k]).abs(); if d < best.2 { best = (i, k, d); } } }
            if best.2 > 1e-7 { return (out, format!("stuck({})", endkind(&u))); }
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
            if !ok || jump > 1e-5 { return (out, format!("stuck-at-vertex({})", endkind(&u))); }
            forced = Some((i, -sgn));
            w
        } };
        let mut nt = tangent(&eval(p, &v).j);
        let mut dl = [0.0; 4]; for c in 0..4 { dl[c] = v[c] - u[c]; }
        let s: f64 = match forced { Some((i, sg)) => nt[i] * sg, None => (0..4).map(|c| nt[c] * dl[c]).sum() };
        if s < 0.0 { for c in 0..4 { nt[c] = -nt[c]; } }
        u = v; tan = nt; steps += 1;
        out.push(rec(p, &u, rho));
        { let k = out.len(); if k >= 2 && out[k - 1].delta < 0.0 && out[k - 2].delta < 0.0 { return (out, "beyond-square".into()); } }
        if let Some(st) = start {
            if steps > 20 {
                let k = (u[0] - st[0]).round();
                let d: f64 = (0..4).map(|c| (u[c] - k - st[c]).powi(2)).sum::<f64>().sqrt();
                if d < 1.2 * h { return (out, "closed".into()); }
            }
        }
        if steps > 400_000 { return (out, "maxsteps".into()); }
    }
}

fn add_comp(p: &Poly, u: [f64; 4], rho: f64, hmax: f64, g: f64, hash: &mut HashMap<(i64, i64), Vec<[f64; 4]>>, comps: &mut Vec<(Vec<Rec>, String, String)>) {
    let (fw, e1) = trace(p, u, 1.0, rho, hmax, Some(&u));
    let (recs, ea, eb) = if e1 == "closed" { (fw, "closed".to_string(), "closed".to_string()) } else {
        let (mut bw, e2) = trace(p, u, -1.0, rho, hmax, None);
        bw.reverse(); bw.push(rec(p, &u, rho)); bw.extend(fw); (bw, e2, e1)
    };
    for r in &recs { hash.entry(key(&r.u, g)).or_default().push(r.u); }
    hash.entry(key(&u, g)).or_default().push(u);
    comps.push((recs, ea, eb));
}
struct Rng(u64);
impl Rng { fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } }

fn key(u: &[f64; 4], g: f64) -> (i64, i64) { ((u[0].rem_euclid(1.0) * g) as i64, ((u[3] - u[0]) * g) as i64) }
fn near(h: &HashMap<(i64, i64), Vec<[f64; 4]>>, u: &[f64; 4], g: f64, tol: f64) -> bool {
    let (a, b) = key(u, g);
    let gi = g as i64;
    for da in -1..=1 { for db in -1..=1 {
        if let Some(l) = h.get(&((a + da).rem_euclid(gi), b + db)) {
            for w in l {
                let mut d0 = (u[0] - w[0]).rem_euclid(1.0); if d0 > 0.5 { d0 -= 1.0; }
                let d = d0 * d0 + ((u[1] - u[0]) - (w[1] - w[0])).powi(2) + ((u[2] - u[0]) - (w[2] - w[0])).powi(2)
                    + ((u[3] - u[0]) - (w[3] - w[0])).powi(2);
                if d.sqrt() < tol { return true; }
            }
        }
    } }
    false
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let v: Vec<V> = args[1].split(';').filter(|s| !s.trim().is_empty()).map(|s| {
        let mut it = s.split(','); [it.next().unwrap().trim().parse().unwrap(), it.next().unwrap().trim().parse().unwrap()]
    }).collect();
    let rho_in: f64 = args[2].parse().unwrap();
    let rev = args.iter().any(|a| a == "rev");
    let mut nseed = 40000usize; let mut dump: Option<String> = None;
    for a in &args[3..] {
        if let Some(x) = a.strip_prefix("seeds=") { nseed = x.parse().unwrap(); }
        if let Some(x) = a.strip_prefix("dump=") { dump = Some(x.to_string()); }
    }
    let (p, per) = Poly::new(v, rev);
    let rho = rho_in / per;
    println!("# zset: n = {}, perimeter {:.6}, rho/perimeter {:.6}, direction {}", p.n, per, rho, if rev { "reversed" } else { "as given" });
    let hmax = 4e-4; let g = 1.0 / (2.0 * hmax);
    let mut hash: HashMap<(i64, i64), Vec<[f64; 4]>> = HashMap::new();
    let mut comps: Vec<(Vec<Rec>, String, String)> = vec![];
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let mut conv = 0usize;
    for _ in 0..nseed {
        let mut s = [rng.f(), rng.f(), rng.f(), rng.f()];
        s.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let mut u = s; let mut ok = false;
        for _ in 0..40 {
            let e = eval(&p, &u);
            // minimal-norm Newton step: J^T (J J^T)^{-1} F
            let mut m = [[0.0; 3]; 3];
            for r in 0..3 { for c in 0..3 { m[r][c] = (0..4).map(|k| e.j[r][k] * e.j[c][k]).sum(); } }
            let dt = det3(m); if dt.abs() < 1e-18 { break; }
            let mut y = [0.0; 3];
            for c in 0..3 { let mut mm = m; for r in 0..3 { mm[r][c] = e.f[r]; } y[c] = det3(mm) / dt; }
            let mut d = [0.0; 4]; let mut dl = 0.0;
            for k in 0..4 { d[k] = -(0..3).map(|r| e.j[r][k] * y[r]).sum::<f64>(); dl += d[k] * d[k]; }
            let dl = dl.sqrt(); let sc = if dl > 0.03 { 0.03 / dl } else { 1.0 };
            for k in 0..4 { u[k] += sc * d[k]; }
            if mingap(&u) < 1e-3 { break; }
            if dl < 1e-13 && e.f.iter().map(|x| x.abs()).fold(0.0, f64::max) < 1e-11 { ok = true; break; }
        }
        if !ok { continue; }
        conv += 1;
        if eval(&p, &u).delta <= 0.0 { continue; }
        if near(&hash, &u, g, 2.5 * hmax) { continue; }
        add_comp(&p, u, rho, hmax, g, &mut hash, &mut comps);
    }
    // every labelling of every square found so far is a point of M: use them as seeds, repeatedly
    let mut done = 0usize; let mut extra = 0usize;
    loop {
        let mut newseeds: Vec<[f64; 4]> = vec![];
        for (recs, ea, _) in comps[done..].iter() {
            let n = recs.len(); let closed = ea == "closed";
            let lim = if closed { n } else { n.saturating_sub(1) };
            for i in 0..lim {
                let (a, b) = (&recs[i], &recs[(i + 1) % n]);
                if (a.delta > 0.0) == (b.delta > 0.0) { continue; }
                let w = a.delta / (a.delta - b.delta);
                let mut u = [0.0; 4]; for c in 0..4 { u[c] = a.u[c] + w * (b.u[c] - a.u[c]); }
                for _ in 0..20 {
                    let e = eval(&p, &u);
                    let mut m = [[0.0; 5]; 4];
                    for r in 0..3 { for c in 0..4 { m[r][c] = e.j[r][c]; } m[r][4] = -e.f[r]; }
                    for c in 0..4 { m[3][c] = e.jd[c]; } m[3][4] = -e.delta;
                    match solve4(m) { Some(d) => { for c in 0..4 { u[c] += d[c]; } } None => break }
                }
                let e = eval(&p, &u);
                if e.delta.abs() > 1e-10 || e.f.iter().any(|x| x.abs() > 1e-10) || mingap(&u) <= 1e-9 { continue; }
                let mut r = u;
                for _ in 0..3 { r = [r[1], r[2], r[3], r[0] + 1.0]; newseeds.push(r); }
            }
        }
        done = comps.len();
        for u in newseeds { if !near(&hash, &u, g, 2.5 * hmax) { add_comp(&p, u, rho, hmax, g, &mut hash, &mut comps); extra += 1; } }
        if comps.len() == done { break; }
    }
    println!("# components added from the other labellings of squares: {}", extra);
    println!("# seeds {} converged {} components of M {}", nseed, conv, comps.len());

    // labelled squares = zeros of delta; arcs of Z~ = runs with delta > 0
    let mut sqid: HashMap<Vec<i64>, usize> = HashMap::new();
    struct Arc { pts: Vec<(f64, f64, f64)>, e0: String, e1: String, top: bool, wind: (f64, f64) }
    let mut arcs: Vec<Arc> = vec![];
    let mut nlab = 0usize;
    let mut sqinfo: Vec<String> = vec![];
    for (ci, (recs, ea, eb)) in comps.iter().enumerate() {
        let closed = ea == "closed";
        let n = recs.len(); if n < 2 { continue; }
        let w0 = recs[n - 1].u[0] - recs[0].u[0]; let w3 = recs[n - 1].u[3] - recs[0].u[3];
        println!("M-component {}: {} points, ends [{}] [{}], net change of x1 {:+.3}, of x4 {:+.3}, delta range [{:.3e}, {:.3e}]",
            ci, n, ea, eb, w0, w3, recs.iter().map(|r| r.delta).fold(f64::INFINITY, f64::min), recs.iter().map(|r| r.delta).fold(f64::NEG_INFINITY, f64::max));
        let mut label = |i: usize, sqid: &mut HashMap<Vec<i64>, usize>, sqinfo: &mut Vec<String>| -> String {
            let (a, b) = (&recs[i], &recs[(i + 1) % n]);
            let w = a.delta / (a.delta - b.delta);
            let mut u = [0.0; 4]; for c in 0..4 { u[c] = a.u[c] + w * (b.u[c] - a.u[c]); }
            let mut cs: Vec<f64> = u.iter().map(|x| x.rem_euclid(1.0)).collect();
            let first = cs[0];
            cs.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let k: Vec<i64> = cs.iter().map(|x| (x * 2000.0).round() as i64).collect();
            let m = sqid.len();
            let id = *sqid.entry(k).or_insert(m);
            let lab = cs.iter().position(|x| (*x - first).abs() < 1e-12).unwrap();
            let r = rec(&p, &u, rho);
            sqinfo.push(format!("square {} labelling {}: side/rho {:.4}  x1 {:.5}  lambda {:.5}  threshold m {:.4} ({})", id, lab, r.a / rho, first, r.lam, r.m, if r.m < 1.0 { "below first exit at rho: rho-small" } else { "above" }));
            format!("square {} lab {} (m {:.3})", id, lab, r.m)
        };
        // find sign changes
        let lim = if closed { n } else { n - 1 };
        let mut cuts: Vec<usize> = vec![];
        for i in 0..lim { if (recs[i].delta > 0.0) != (recs[(i + 1) % n].delta > 0.0) { cuts.push(i); } }
        nlab += cuts.len();
        let names: Vec<String> = cuts.iter().map(|&i| label(i, &mut sqid, &mut sqinfo)).collect();
        let mk = |a: usize, b: usize, e0: String, e1: String| -> Arc {
            // points a..=b (indices may wrap for closed)
            let mut pts = vec![]; let mut i = a;
            loop { let r = &recs[i % n]; pts.push((r.u[0], r.lam, r.m)); if i == b { break; } i += 1; }
            let top = e0.starts_with("top") || e1.starts_with("top") || e0.starts_with("end") || e1.starts_with("end") || e0.starts_with("stuck") || e1.starts_with("stuck");
            Arc { wind: (pts[pts.len() - 1].0 - pts[0].0, 0.0), pts, e0, e1, top }
        };
        if cuts.is_empty() {
            if recs[0].delta > 0.0 { arcs.push(mk(0, n - 1, ea.clone(), eb.clone())); }
        } else if closed {
            for q in 0..cuts.len() {
                let a = cuts[q] + 1; let b = cuts[(q + 1) % cuts.len()] + if q + 1 == cuts.len() { n } else { 0 };
                if recs[a % n].delta > 0.0 { arcs.push(mk(a, b, names[q].clone(), names[(q + 1) % cuts.len()].clone())); }
            }
        } else {
            if recs[0].delta > 0.0 { arcs.push(mk(0, cuts[0], ea.clone(), names[0].clone())); }
            for q in 0..cuts.len() - 1 { if recs[cuts[q] + 1].delta > 0.0 { arcs.push(mk(cuts[q] + 1, cuts[q + 1], names[q].clone(), names[q + 1].clone())); } }
            let l = cuts.len() - 1;
            if recs[n - 1].delta > 0.0 { arcs.push(mk(cuts[l] + 1, n - 1, names[l].clone(), eb.clone())); }
        }
    }
    sqinfo.sort(); sqinfo.dedup();
    let nl = { let mut k: Vec<&str> = sqinfo.iter().map(|x| x.split(':').next().unwrap()).collect(); k.dedup(); k.len() };
    for s in &sqinfo { println!("{}", s); }
    println!("# labelled squares found on M: {} distinct of {} crossings ({} distinct squares, so {} labellings expected)", nl, nlab, sqid.len(), 4 * sqid.len());

    // first exit at rho on a grid, bridged (upper envelope over neighbours)
    let nt = 6000usize;
    let raw: Vec<f64> = (0..nt).map(|i| p.first_exit((i as f64 + 0.5) / nt as f64, rho)).collect();
    let l0: Vec<f64> = (0..nt).map(|i| raw[(i + nt - 1) % nt].max(raw[i]).max(raw[(i + 1) % nt])).collect();
    let cell = |t: f64| ((t.rem_euclid(1.0) * nt as f64) as usize).min(nt - 1);
    println!("# arcs of Z~ (special trapezoids): {}", arcs.len());
    for (i, a) in arcs.iter().enumerate() {
        let lmin = a.pts.iter().map(|x| x.1).fold(f64::INFINITY, f64::min); let lmax = a.pts.iter().map(|x| x.1).fold(0.0, f64::max);
        let mmin = a.pts.iter().map(|x| x.2).fold(f64::INFINITY, f64::min); let mmax = a.pts.iter().map(|x| x.2).fold(0.0, f64::max);
        let mut cross = 0; for w in a.pts.windows(2) { if (w[0].2 < 1.0) != (w[1].2 < 1.0) { cross += 1; } }
        println!("Z-arc {}: [{}] -- [{}]  points {}  lambda [{:.4}, {:.4}]  reach/rho [{:.3}, {:.3}]  crossings of first exit at rho: {}  net x1 {:+.3}",
            i, a.e0, a.e1, a.pts.len(), lmin, lmax, mmin, mmax, cross, a.wind.0);
    }
    // saturation (graph criterion)
    let mut l = l0.clone();
    let mut low = vec![false; arcs.len()];
    let tol = 1.5 / nt as f64;
    loop {
        let mut changed = false;
        for (i, a) in arcs.iter().enumerate() {
            if low[i] { continue; }
            if a.pts.iter().any(|x| x.1 <= l[cell(x.0)] + tol) {
                low[i] = true; changed = true;
                for w in a.pts.windows(2) {
                    let (c0, c1) = (cell(w[0].0), cell(w[1].0));
                    let top = w[0].1.max(w[1].1) + tol;
                    let mut c = c0; loop { if l[c] < top { l[c] = top; } if c == c1 { break; }
                        // walk the short way round
                        let fwd = (c1 + nt - c) % nt; c = if fwd <= nt / 2 { (c + 1) % nt } else { (c + nt - 1) % nt }; }
                }
                if a.top { for x in &a.pts { let c = cell(x.0); if x.1 > 0.999 { l[c] = 1.0; } } }
            }
        }
        if !changed { break; }
    }
    let lowlist: Vec<usize> = (0..arcs.len()).filter(|&i| low[i]).collect();
    let blocked_top = lowlist.iter().any(|&i| arcs[i].top);
    let mut maxreach = 0.0f64; let mut maxlam = 0.0f64;
    for i in 0..nt { let t = (i as f64 + 0.5) / nt as f64; maxlam = maxlam.max(l[i]); if l[i] < 1.0 { maxreach = maxreach.max(p.reach(t, l[i]) / rho); } }
    let mut r0 = 0.0f64; for i in 0..nt { r0 = r0.max(l0[i]); }
    // pair cover: exists i<j with (tj - ti) <= l[i] and 1 - (tj - ti) <= l[j]
    let mut cover = false; let mut worst = f64::INFINITY;
    for i in 0..nt { for j in 0..nt { if i == j { continue; }
        let d = ((j + nt - i) % nt) as f64 / nt as f64;
        let slack = (d - l[i]).max(1.0 - d - l[j]);
        if slack < worst { worst = slack; }
        if slack <= 0.0 { cover = true; } } }
    println!("# saturation: arcs below the loop: {:?}", lowlist);
    println!("# saturation: max lambda of first exit {:.4}; of the saturated loop {:.4}; its reach/rho {:.3}; reaches the top: {}", r0, maxlam, maxreach, blocked_top);
    println!("# pair-cover of the saturated loop: {} (smallest slack {:.4})", if cover { "TWO ARCS COVER - inadmissible" } else { "no two arcs cover - admissible" }, worst);
    println!("RESULT {}", if blocked_top || cover { "no admissible Z-free graph loop found by saturation (BLOCKED)" } else { "admissible Z-free graph loop exists (saturation)" });
    if let Some(f) = dump {
        let mut s = String::new();
        for (i, a) in arcs.iter().enumerate() { for x in a.pts.iter().step_by(4) { s.push_str(&format!("{} {:.6} {:.6} {:.4}\n", i, x.0.rem_euclid(1.0), x.1, x.2)); } s.push('\n'); }
        for i in 0..nt { s.push_str(&format!("L {:.6} {:.6} {:.6}\n", (i as f64 + 0.5) / nt as f64, l0[i], l[i])); }
        std::fs::write(f, s).unwrap();
    }
}
