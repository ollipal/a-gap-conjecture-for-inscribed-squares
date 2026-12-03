//! Floating-point descent on S / g_mid (S = largest inscribed square, g_mid the midpoint gap of
//! gapmid.rs).  FLOATING POINT, UNCONFIRMED: the objective only proposes polygons; every
//! reported number must be certified afterwards with `gapmid` (exact g_mid, rho, squares).
//! The qualification of a candidate (simple polygon) is decided EXACTLY on the rational
//! (decimal, 9 digits) vertices that are written out.
//!
//!   midsearch eval FILE...                       float S, rho, g_mid, ratio of each file
//!   midsearch search FILE SEED ITERS OUT [P]      descent from FILE, best polygon to OUT
//!   midsearch gen KIND N PARAM OUT               seeds: ngon, ellipse, superellipse, reuleaux
use doorways::exact::{is_simple, parse_poly, parse_q, f, Pt, Q};
use doorways::fp;
use glam::DVec2;

fn dd(a: DVec2, b: DVec2) -> f64 { (a - b).length() }

fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a; let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - (a + d * t)).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len(); (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len(); let mut c = false;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) * (b.x - a.x) / (b.y - a.y) { c = !c; } }
    c
}
/// float inradius: grid, then pattern search from the best grid points.
fn rho(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 40; let mut cand: Vec<(f64, DVec2)> = vec![];
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); } } }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-12 {
            let mut moved = false;
            for k in 0..8 { let a = k as f64 * std::f64::consts::PI / 4.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if inside(v, q) { let e = bdist(v, q); if e > d { d = e; p = q; moved = true; } } }
            if !moved { h *= 0.5; }
        }
        best = best.max(d);
    }
    best
}
/// float g_mid (an estimate from above by sampling, then refined): smallest |a-b| with
/// reachm(a,b) >= r.  Same proposal as gapmid.rs, returning the length.
fn gmid(v: &[DVec2], r: f64, per_edge: usize) -> f64 { gcen(v, r, per_edge, false) }
/// at_a = false: g_mid (disc centred at the midpoint); at_a = true: the paper's g (disc at a).
fn gcen(v: &[DVec2], r: f64, per_edge: usize, at_a: bool) -> f64 {
    let n = v.len();
    let pt = |e: usize, t: f64| v[e] + (v[(e + 1) % n] - v[e]) * t;
    let reach = |i: usize, s: f64, j: usize, t: f64| -> (f64, f64) {
        let (a, b) = (pt(i, s), pt(j, t)); let d = dd(a, b); let (m, h) = if at_a { (a, d) } else { ((a + b) * 0.5, d / 2.0) };
        if i == j { return (d, h) }
        let (mut fw, mut bw) = (h, h);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(v[k], m)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(v[k], m)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        (d, fw.min(bw))
    };
    let mut cands: Vec<(f64, usize, f64, usize, f64)> = vec![];
    for i in 0..n { for j in 0..n { if i == j { continue }
        let mut bestij: Option<(f64, f64, f64)> = None;
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (s, t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
            let (d, rr) = reach(i, s, j, t);
            if d > 0.0 && rr >= r && bestij.map_or(true, |b| d < b.0) { bestij = Some((d, s, t)); }
        }}
        if let Some((d, s, t)) = bestij { cands.push((d, i, s, j, t)); }
    }}
    cands.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let mut g = f64::INFINITY;
    for &(d0, i, s0, j, t0) in cands.iter().take(30) {
        let (mut bd, mut s, mut t, mut h) = (d0, s0, t0, 2.0 / per_edge as f64);
        while h > 1e-10 {
            let mut moved = false;
            for a in -4i32..=4 { for b in -4i32..=4 {
                let (s2, t2) = (s + a as f64 * h / 4.0, t + b as f64 * h / 4.0);
                if !(0.0..=1.0).contains(&s2) || !(0.0..=1.0).contains(&t2) { continue }
                let (d, rr) = reach(i, s2, j, t2);
                if d > 0.0 && rr >= r && d < bd { bd = d; s = s2; t = t2; moved = true; }
            }}
            if !moved { h /= 3.0; }
        }
        g = g.min(bd);
    }
    g
}
struct Ev { s: f64, rho: f64, g: f64 }
fn eval(v: &[DVec2], per_edge: usize) -> Ev {
    let s = fp::squares(v).first().map_or(0.0, |q| q.side);
    let r = rho(v);
    Ev { s, rho: r, g: gmid(v, r, per_edge) }
}
fn rnd(x: f64) -> String { format!("{:.9}", x) }
fn to_text(v: &[DVec2]) -> String { v.iter().map(|p| format!("{},{}", rnd(p.x), rnd(p.y))).collect::<Vec<_>>().join(";") }
/// exact qualification on the rational polygon actually written out.
fn exact_ok(v: &[DVec2]) -> Option<Vec<DVec2>> {
    let e: Vec<Pt> = parse_poly(&to_text(v)).ok()?;
    if !is_simple(&e) { return None }
    // also require positive orientation-free nondegeneracy: no repeated vertex (is_simple covers touching)
    Some(e.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect())
}
fn read(path: &str) -> Vec<DVec2> {
    let b = std::fs::read_to_string(path).expect("read");
    let l = b.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).expect("empty");
    parse_poly(l).expect("parse").iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect()
}
struct Rng(u64);
impl Rng { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn n(&mut self) -> f64 { let (a, b) = (self.u().max(1e-300), self.u()); (-2.0 * a.ln()).sqrt() * (6.283185307179586 * b).cos() } }

fn validation() {
    println!("validation: midsearch float evaluator (FLOAT, proposals only) against exact answers");
    let mut fail = 0;
    for (nm, txt, s, r, g) in [("3-4-5 triangle", "0,0;4,0;0,3", f64::NAN, 1.0, 2.0 / 3.0), ("2x2 square", "0,0;2,0;2,2;0,2", 2.0, 1.0, 2.0),
        ("dumbbell", doorways::selfcheck::DUMBBELL, f64::NAN, 2.0, 1.0)] {
        let v: Vec<DVec2> = parse_poly(txt).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect();
        let e = eval(&v, 16);
        let ok = (e.rho - r).abs() < 1e-6 && (e.g - g).abs() < 1e-4 && (s.is_nan() || (e.s - s).abs() < 1e-6);
        if !ok { fail += 1 }
        println!("validation: {nm}: expected rho {r} g_mid {g:.6} S {s} (tol 1e-4 on g_mid), got rho {:.6} g_mid {:.6} S {:.6}: {}", e.rho, e.g, e.s, if ok { "PASS" } else { "FAIL" });
    }
    { let v: Vec<DVec2> = vec![DVec2::new(0., 0.), DVec2::new(4., 0.), DVec2::new(0., 3.)]; let g = gcen(&v, rho(&v), 16, true);
      let ok = (g - 0.6).abs() < 1e-4; if !ok { fail += 1 }
      println!("validation: paper g (disc at a) of 3-4-5 triangle: expected 0.6 (gapx), got {g:.6}: {}", if ok { "PASS" } else { "FAIL" }); }
    let ok = exact_ok(&[DVec2::new(0., 0.), DVec2::new(1., 1.), DVec2::new(1., 0.), DVec2::new(0., 1.)]).is_none();
    println!("validation: NEGATIVE bow-tie refused by exact qualification: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { fail += 1 }
    if fail > 0 { println!("validation FAILED"); std::process::exit(1) }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    validation();
    match a[0].as_str() {
        "eval" => for p in &a[1..] { let v = read(p); let e = eval(&v, 24);
            println!("EVAL\t{p}\tn {}\tS {:.6}\trho {:.6}\tg_mid {:.6}\tS/g_mid {:.6}\t(float, unconfirmed)", v.len(), e.s, e.rho, e.g, e.s / e.g) },
        "gen" => {
            let (n, par): (usize, f64) = (a[2].parse().unwrap(), a[3].parse().unwrap());
            let pi = std::f64::consts::PI;
            let v: Vec<DVec2> = match a[1].as_str() {
                "ngon" => (0..n).map(|k| { let t = 2.0 * pi * k as f64 / n as f64 + par; DVec2::new(t.cos(), t.sin()) }).collect(),
                "ellipse" => (0..n).map(|k| { let t = 2.0 * pi * k as f64 / n as f64; DVec2::new(par * t.cos(), t.sin()) }).collect(),
                "superellipse" => (0..n).map(|k| { let t = 2.0 * pi * k as f64 / n as f64; let (c, s) = (t.cos(), t.sin());
                    DVec2::new(c.signum() * c.abs().powf(2.0 / par), s.signum() * s.abs().powf(2.0 / par)) }).collect(),
                "reuleaux" => { let m = n / 3; let c: Vec<DVec2> = (0..3).map(|k| { let t = 2.0 * pi * k as f64 / 3.0 + pi / 2.0; DVec2::new(t.cos(), t.sin()) }).collect();
                    let w = 3f64.sqrt(); let mut out = vec![];
                    for k in 0..3 { let o = c[(k + 2) % 3]; // arc from c[k] to c[k+1] centred at opposite
                        let (a0, a1) = ((c[k] - o).to_angle(), (c[(k + 1) % 3] - o).to_angle());
                        let mut da = a1 - a0; while da < 0.0 { da += 2.0 * pi } while da > pi { da -= 2.0 * pi }
                        for j in 0..m { let t = a0 + da * j as f64 / m as f64; out.push(o + DVec2::new(t.cos(), t.sin()) * w); } }
                    out }
                "star" => (0..n).map(|k| { let t = 2.0 * pi * k as f64 / n as f64; let r = if k % 2 == 0 { 1.0 } else { par }; DVec2::new(r * t.cos(), r * t.sin()) }).collect(),
                "gear" => { let m = n / 4; let mut o = vec![]; for k in 0..m { for (j, r) in [(0.0, 1.0), (0.4, 1.0), (0.5, par), (0.9, par)] {
                    let t = 2.0 * pi * (k as f64 + j) / m as f64; o.push(DVec2::new(r * t.cos(), r * t.sin())); } } o }
                "notch" => (0..n).map(|k| { let t = 2.0 * pi * k as f64 / n as f64 - pi; let r = 1.0 - par * (-(t / 0.4).powi(2)).exp(); DVec2::new(r * t.cos(), r * t.sin()) }).collect(),
                "cshape" => { let m = n / 2; let th = 5.0 * pi / 3.0; let mut o: Vec<DVec2> = (0..=m).map(|k| { let t = th * k as f64 / m as f64; DVec2::new(t.cos(), t.sin()) }).collect();
                    for k in (0..=m).rev() { let t = th * k as f64 / m as f64; o.push(DVec2::new(par * t.cos(), par * t.sin())); } o }
                "L" => parse_poly(&format!("0,0;2,0;2,{par};{par},{par};{par},2;0,2")).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect(),
                "T" => { let h = par / 2.0; parse_poly(&format!("-1.5,0;1.5,0;1.5,{par};{h},{par};{h},2;-{h},2;-{h},{par};-1.5,{par}")).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect() }
                "U" => parse_poly(&format!("0,0;3,0;3,3;{},3;{},{par};{par},{par};{par},3;0,3", 3.0 - par, 3.0 - par)).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect(),
                "plus" => { let h = par / 2.0; parse_poly(&format!("{h},-1.5;{h},-{h};1.5,-{h};1.5,{h};{h},{h};{h},1.5;-{h},1.5;-{h},{h};-1.5,{h};-1.5,-{h};-{h},-{h};-{h},-1.5")).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect() }
                "comb" => { let mut o = vec![DVec2::new(0.0, 0.0), DVec2::new(3.0, 0.0)]; let w = 3.0 / n as f64;
                    for k in (0..n).rev() { let x = k as f64 * w; o.push(DVec2::new(x + w, 1.0 + par)); o.push(DVec2::new(x + w * 0.5, 1.0 + par)); o.push(DVec2::new(x + w * 0.5, 1.0)); o.push(DVec2::new(x, 1.0)); }
                    o.pop(); o.push(DVec2::new(0.0, 1.0 + par)); o.retain(|p| true); o }
                "dumbbell" => { let h = par / 2.0; parse_poly(&format!("0,0;2,0;2,{a};3,{a};3,0;5,0;5,2;3,2;3,{b};2,{b};2,2;0,2", a = 1.0 - h, b = 1.0 + h)).unwrap().iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect() }
                "arm" => { let h = par / 2.0; let a0 = h.asin(); let mut o: Vec<DVec2> = (0..=n).map(|k| { let t = a0 + (2.0 * pi - 2.0 * a0) * k as f64 / n as f64; DVec2::new(t.cos(), t.sin()) }).collect();
                    o.push(DVec2::new(3.0, -h)); o.push(DVec2::new(3.0, h)); o }
                "random" => { let mut r = Rng(par as u64 * 7919 + 17); let mut ts: Vec<f64> = (0..n).map(|_| r.u() * 2.0 * pi).collect(); ts.sort_by(|a, b| a.partial_cmp(b).unwrap());
                    ts.iter().map(|&t| { let q = 0.5 + 0.5 * r.u(); DVec2::new(q * t.cos(), q * t.sin()) }).collect() }
                "spiral" => { let w = par; let turns = 1.5; let m = n / 2; let c = |th: f64| { let r = 0.6 + 1.6 * w * th / (2.0 * pi); (DVec2::new(r * th.cos(), r * th.sin()), r) };
                    let mut o = vec![]; let mut inn = vec![];
                    for k in 0..=m { let th = 2.0 * pi * turns * k as f64 / m as f64; let (p, r) = c(th); let nrm = p / r; o.push(p + nrm * w / 2.0); inn.push(p - nrm * w / 2.0); }
                    inn.reverse(); o.extend(inn); o }
                _ => panic!("kind"),
            };
            std::fs::write(&a[4], to_text(&v) + "\n").unwrap();
        }
        "search" => {
            let mut v = exact_ok(&read(&a[1])).expect("seed not simple");
            let mut rng = Rng(a[2].parse::<u64>().unwrap() * 2654435761 + 12345);
            let iters: usize = a[3].parse().unwrap();
            let per: usize = a.get(5).map_or(12, |x| x.parse().unwrap());
            let mode = a.get(6).cloned().unwrap_or("ratio".into());
            let obj = |v: &[DVec2], per: usize| -> f64 { match mode.as_str() {
                "ratio" => { let e = eval(v, per); e.s / e.g }
                "srho" => { let e = eval(v, per); e.s / e.rho + 100.0 * ((1.99 * e.rho - e.g) / e.rho).max(0.0) }
                "gg" => { let r = rho(v); gcen(v, r, per, false) / gcen(v, r, per, true) }
                _ => panic!("objective") } };
            let fine = 3 * per;
            let obj1 = |v: &[DVec2]| obj(v, per);
            let mut cur = obj(&v, fine);
            let start = cur;
            let scale = { let r = rho(&v); r };
            let mut sig = 0.03 * scale;
            let (mut acc, mut evals) = (0, 0);
            for it in 0..iters {
                let mut w = v.clone();
                let n = w.len();
                match (rng.u() * 5.0) as usize {
                    3 if n < 70 => { let k = (rng.u() * n as f64) as usize % n; let p = (w[k] + w[(k + 1) % n]) * 0.5 + DVec2::new(rng.n(), rng.n()) * sig * 0.5; w.insert(k + 1, p); }
                    4 if n > 5 => { let k = (rng.u() * n as f64) as usize % n; w.remove(k); }
                    3 | 4 => continue,
                    0 => { let k = (rng.u() * n as f64) as usize % n; w[k] += DVec2::new(rng.n(), rng.n()) * sig; }
                    1 => { for p in w.iter_mut() { *p += DVec2::new(rng.n(), rng.n()) * sig * 0.2; } }
                    _ => { // smooth bump: move a run of vertices radially-ish
                        let k = (rng.u() * n as f64) as usize % n; let d = DVec2::new(rng.n(), rng.n()) * sig;
                        for j in 0..n { let o = ((j + n - k) % n).min((k + n - j) % n) as f64; w[j] += d * (-(o * o) / 4.0).exp(); } }
                }
                let Some(w) = exact_ok(&w) else { continue };
                evals += 1;
                let o1 = obj1(&w);
                if !(o1 < cur) { continue }
                let o = obj(&w, fine); // confirm with 3x finer sampling (still float)
                if o.is_finite() && o < cur { cur = o; v = w; acc += 1; std::fs::write(&a[4], to_text(&v) + "\n").unwrap(); }
                if it % 200 == 199 { if acc < 5 { sig *= 0.7 } else if acc > 40 { sig *= 1.3 } acc = 0; sig = sig.max(1e-5 * scale); }
            }
            std::fs::write(&a[4], to_text(&v) + "\n").unwrap();
            println!("SEARCH\t{mode}\t{}\tseed {}\tstart {:.6}\tbest {:.6}\tevals {}\t(float, unconfirmed)", a[1], a[2], start, cur, evals);
        }
        _ => panic!("mode"),
    }
    let _ = parse_q("0");
}
#[allow(dead_code)]
fn _unused() {}
