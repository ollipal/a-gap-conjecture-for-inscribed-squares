//! nearsq: search for polygons with small squares (S << rho) whose near-square rectangles of
//! size rho are pushed to aspect well above 1 (large k0(rho) - 1).  Test of statement T_S
//! (drafts/open-case-near-squares.md, section 7).
//!
//! Floating point PROPOSES, exact arithmetic QUALIFIES:
//!  * objective (floating point, unconfirmed): k0f = least aspect s on a ladder
//!    s_i = 1 + 1e-6 * 1.12^i (s <= 3) at which the floating enumeration of inscribed rectangles
//!    of aspect s (all ordered edge quadruples, 4 x 4 solve, corners on closed edges with
//!    relative tolerance 1e-9) has one with long side >= rho_f, refined by 40 bisection steps on
//!    the same predicate between the last miss and the first hit; rho_f = floating inradius
//!    (grid + pattern search).  Phi = (k0f - 1) / (S/rho)^alpha.
//!  * qualification of every ACCEPTED polygon (exact, doorways::exact): integer vertices;
//!    is_simple; inscribed_squares complete (no family) -> S exactly (side^2 rational);
//!    rho^2 >= lo2 by enclose_rho (eps 1e-4) -> S <= cap * rho decided as S^2 <= cap^2 lo2
//!    (sufficient, since rho >= sqrt(lo2)).  A polygon failing any exact test is rejected.
//!  * certification of the final candidates: rectx sweep (separate step, see summary.txt).
//!
//!   nearsq validate
//!   nearsq eval FILE.fam M                  (float k0, S, rho of one family file at m = M)
//!   nearsq search SEED.fam M CAP ALPHA SECONDS RNGSEED OUTPREFIX
//! Run from code/.  Validation is printed first and aborts on failure.
use doorways::exact::{enclose_rho, inscribed_squares, is_simple, parse_q, sqrt_down, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::ToPrimitive;

fn load_family(path: &str, m: &Q) -> Result<Vec<Pt>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut v = vec![];
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let w: Vec<Q> = l.split_whitespace().map(parse_q).collect::<Result<_, _>>()?;
        if w.len() != 4 { return Err(format!("bad line {l}")) }
        v.push((m * &w[0] + &w[2], m * &w[1] + &w[3]));
    }
    Ok(v)
}
fn ff(x: &Q) -> f64 { x.to_f64().unwrap() }
fn tofl(v: &[Pt]) -> Vec<DVec2> { v.iter().map(|p| DVec2::new(ff(&p.0), ff(&p.1))).collect() }

// ------------------------------------------------------------------ floating rectangles
struct Ed { a: DVec2, d: DVec2, n: DVec2, c: f64, l2: f64 }
fn edges(v: &[DVec2]) -> Vec<Ed> {
    let k = v.len();
    (0..k).map(|i| { let a = v[i]; let d = v[(i + 1) % k] - a; let n = DVec2::new(d.y, -d.x); Ed { a, d, n, c: n.dot(a), l2: d.dot(d) } }).collect()
}
const AB: [(f64, f64); 4] = [(0., 0.), (1., 0.), (1., 1.), (0., 1.)];
/// rectangle of aspect s on quadruple e, if its corners lie on the closed edges: (corners, long side)
fn rect(es: &[Ed], e: [usize; 4], s: f64) -> Option<([DVec2; 4], f64)> {
    let mut m = [[0f64; 5]; 4];
    for j in 0..4 {
        let ed = &es[e[j]];
        let (al, be) = (AB[j].0, AB[j].1 * s);
        m[j] = [ed.n.x, ed.n.y, al * ed.n.x + be * ed.n.y, al * ed.n.y - be * ed.n.x, ed.c];
    }
    // gaussian elimination with partial pivoting
    let scale: f64 = m.iter().flat_map(|r| r[..4].iter()).fold(0f64, |a, x| a.max(x.abs()));
    for col in 0..4 {
        let p = (col..4).max_by(|&a, &b| m[a][col].abs().partial_cmp(&m[b][col].abs()).unwrap()).unwrap();
        if m[p][col].abs() < 1e-12 * scale { return None }
        m.swap(col, p);
        for r in 0..4 { if r != col { let fct = m[r][col] / m[col][col]; if fct != 0.0 { for k in col..5 { m[r][k] -= fct * m[col][k]; } } } }
    }
    let x: [f64; 4] = std::array::from_fn(|i| m[i][4] / m[i][i]);
    let (p, v) = (DVec2::new(x[0], x[1]), DVec2::new(x[2], x[3]));
    let rv = DVec2::new(-v.y, v.x);
    let c: [DVec2; 4] = std::array::from_fn(|j| p + AB[j].0 * v + AB[j].1 * s * rv);
    for j in 0..4 {
        let ed = &es[e[j]];
        let t = (c[j] - ed.a).dot(ed.d) / ed.l2;
        if !(t >= -1e-9 && t <= 1.0 + 1e-9) { return None }
    }
    let l = s * v.length();
    if !(l > 0.0) { return None }
    Some((c, l))
}
fn quads(n: usize) -> Vec<[usize; 4]> {
    let mut q = vec![];
    for a in 0..n { for b in 0..n { for c in 0..n { for d in 0..n { if a == b && b == c && c == d { continue } q.push([a, b, c, d]); } } } }
    q
}
fn has_large(es: &[Ed], qs: &[[usize; 4]], s: f64, r: f64) -> bool { qs.iter().any(|&e| rect(es, e, s).map_or(false, |x| x.1 >= r)) }
fn det4(m: &[[f64; 4]; 4]) -> f64 {
    let mut a = *m; let mut d = 1.0;
    for c in 0..4 { let p = (c..4).max_by(|&x, &y| a[x][c].abs().partial_cmp(&a[y][c].abs()).unwrap()).unwrap(); if a[p][c] == 0.0 { return 0.0 } if p != c { a.swap(p, c); d = -d; } d *= a[c][c]; for r in c + 1..4 { let f = a[r][c] / a[c][c]; for k in c..4 { a[r][k] -= f * a[c][k]; } } }
    d
}
/// quadruple as rational functions of s: D and N_k quadratic, interpolated from s = 0, 1, 2
struct QF { e: [usize; 4], d: [f64; 3], nn: [[f64; 3]; 4] }
fn interp(y: [f64; 3]) -> [f64; 3] { let c0 = y[0]; let c2 = (y[2] - 2.0 * y[1] + y[0]) / 2.0; [c0, y[1] - y[0] - c2, c2] }
fn qf(es: &[Ed], e: [usize; 4]) -> QF {
    let mut dv = [0.0; 3]; let mut nv = [[0.0; 3]; 4];
    for (i, s) in [0.0, 1.0, 2.0].iter().enumerate() {
        let mut m = [[0f64; 4]; 4]; let mut rhs = [0f64; 4];
        for j in 0..4 { let ed = &es[e[j]]; let (al, be) = (AB[j].0, AB[j].1 * s); m[j] = [ed.n.x, ed.n.y, al * ed.n.x + be * ed.n.y, al * ed.n.y - be * ed.n.x]; rhs[j] = ed.c; }
        dv[i] = det4(&m);
        for k in 0..4 { let mut mm = m; for j in 0..4 { mm[j][k] = rhs[j]; } nv[k][i] = det4(&mm); }
    }
    QF { e, d: interp(dv), nn: std::array::from_fn(|k| interp(nv[k])) }
}
fn qf_large(es: &[Ed], q: &QF, s: f64, r: f64) -> bool {
    let ev = |c: &[f64; 3]| c[0] + s * (c[1] + s * c[2]);
    let d = ev(&q.d);
    let sc = q.d.iter().fold(0f64, |a, x| a.max(x.abs()));
    if d.abs() < 1e-9 * sc { return rect(es, q.e, s).map_or(false, |x| x.1 >= r) }
    let (vx, vy) = (ev(&q.nn[2]) / d, ev(&q.nn[3]) / d);
    if s * (vx * vx + vy * vy).sqrt() < r { return false }
    let p = DVec2::new(ev(&q.nn[0]) / d, ev(&q.nn[1]) / d);
    let (v, rv) = (DVec2::new(vx, vy), DVec2::new(-vy, vx));
    for j in 0..4 { let ed = &es[q.e[j]]; let c = p + AB[j].0 * v + AB[j].1 * s * rv; let t = (c - ed.a).dot(ed.d) / ed.l2; if !(t >= -1e-9 && t <= 1.0 + 1e-9) { return false } }
    true
}
/// distinct rectangles at aspect s (dedup by corner set)
fn rects_at(v: &[DVec2], s: f64) -> Vec<f64> {
    let es = edges(v);
    let mut out: Vec<([DVec2; 4], f64)> = vec![];
    for e in quads(v.len()) {
        if let Some((c, l)) = rect(&es, e, s) {
            let tol = 1e-6 * (1.0 + l);
            if !out.iter().any(|(c2, _)| c.iter().all(|p| c2.iter().any(|q| (*p - *q).length() < tol))) { out.push((c, l)); }
        }
    }
    let mut ls: Vec<f64> = out.into_iter().map(|x| x.1).collect();
    ls.sort_by(|a, b| b.partial_cmp(a).unwrap());
    ls
}
/// floating k0(r): least aspect with an inscribed rectangle of long side >= r (ladder + bisection)
fn k0f(v: &[DVec2], r: f64) -> f64 {
    let es = edges(v);
    // a rectangle of long side >= r (aspect <= 3) has diagonal >= r and every side >= r/3, so
    // corners on edges (a, b) need max distance between the two edges >= that (proved filter)
    let n = v.len();
    let md = |a: usize, b: usize| -> f64 { let (p, q) = (&es[a], &es[b]); [p.a, p.a + p.d].iter().flat_map(|x| [q.a, q.a + q.d].map(|y| (*x - y).length())).fold(0.0, f64::max) };
    let dm: Vec<Vec<f64>> = (0..n).map(|a| (0..n).map(|b| md(a, b)).collect()).collect();
    let qs: Vec<[usize; 4]> = quads(n).into_iter().filter(|e| dm[e[0]][e[2]] >= r * 0.999 && dm[e[1]][e[3]] >= r * 0.999 && (0..4).all(|j| dm[e[j]][e[(j + 1) % 4]] >= r / 3.0 * 0.999)).collect();
    let qfs: Vec<QF> = qs.iter().map(|&e| qf(&es, e)).collect();
    let has_large = |_es: &[Ed], _qs: &[[usize; 4]], s: f64, r: f64| qfs.iter().any(|q| qf_large(&es, q, s, r));
    if has_large(&es, &qs, 1.0, r) { return 1.0 }
    let mut prev = 1.0;
    let mut i = 0;
    loop {
        let s = 1.0 + 1e-6 * 1.12f64.powi(i);
        if s > 3.0 { return f64::INFINITY }
        if has_large(&es, &qs, s, r) {
            let (mut lo, mut hi) = (prev, s);
            for _ in 0..40 { let mid = 0.5 * (lo + hi); if has_large(&es, &qs, mid, r) { hi = mid } else { lo = mid } }
            return hi;
        }
        prev = s;
        i += 1;
    }
}
// ------------------------------------------------------------------ floating inradius
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let mut c = false;
    let n = v.len();
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]); if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) * (b.x - a.x) / (b.y - a.y) { c = !c; } }
    c
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| { let (a, b) = (v[i], v[(i + 1) % n]); let d = b - a; let t = ((p - a).dot(d) / d.dot(d)).clamp(0.0, 1.0); (p - a - t * d).length() }).fold(f64::INFINITY, f64::min)
}
fn rhof(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 70;
    let mut cand: Vec<(f64, DVec2)> = vec![];
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0f64;
    for &(d0, p0) in cand.iter().take(60) {
        let (mut d, mut p) = (d0, p0);
        let mut h = (hi - lo).max_element() / g as f64;
        while h > 1e-7 * (hi - lo).max_element() {
            let mut moved = false;
            for kd in 0..32 {
                let an = kd as f64 * std::f64::consts::PI / 16.0;
                let q = p + h * DVec2::new(an.cos(), an.sin());
                if inside(v, q) { let dq = bdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5 }
        }
        best = best.max(d);
    }
    best
}
// ------------------------------------------------------------------ exact qualification
struct Exact { s: f64, rho_lo: f64, nsq: usize }
fn exact_qualify(v: &[(i64, i64)], cap: &Q) -> Result<Exact, String> {
    let p: Vec<Pt> = v.iter().map(|&(x, y)| (Q::from_integer(x.into()), Q::from_integer(y.into()))).collect();
    if !is_simple(&p) { return Err("not simple".into()) }
    let sq = inscribed_squares(&p);
    if !sq.families.is_empty() { return Err("square family".into()) }
    let s2 = sq.squares.iter().map(|s| s.side2.clone()).max().unwrap_or_else(|| Q::from_integer(0.into()));
    let lo2 = enclose_rho(&p, &Q::new(1.into(), 10000.into()), 20_000_000)?;
    if s2 > cap * cap * &lo2 { return Err("S > cap rho".into()) }
    Ok(Exact { s: ff(&s2).sqrt(), rho_lo: ff(&sqrt_down(&lo2)), nsq: sq.squares.len() })
}
// ------------------------------------------------------------------ validation
fn check(ok: bool, msg: String, fails: &mut usize) { println!("  [{}] {msg}", if ok { "ok" } else { "FAIL" }); if !ok { *fails += 1; } }
fn validate() -> Result<(), String> {
    println!("== VALIDATION (floating tools against exact answers of results/rectangles/; exact qualification)");
    let mut fails = 0;
    let p100 = load_family("data/rooms13.txt", &Q::from_integer(100.into()))?;
    let vf = tofl(&p100);
    let rho = rhof(&vf);
    check((rho - 300.8846).abs() < 0.01, format!("P(100): floating rho = {rho:.6} in the proved enclosure [300.881591797, 300.884600613] up to 0.01"), &mut fails);
    let sq = fp::squares(&vf);
    check(sq.len() == 1 && (sq[0].side - 31.469394).abs() < 1e-5, format!("P(100): floating squares {} (side {:.6}); exact: 1, 31.469394", sq.len(), sq.first().map_or(0.0, |s| s.side)), &mut fails);
    let r101 = rects_at(&vf, 1.01);
    check(r101.len() == 16 && (r101[0] - 855.657811).abs() < 1e-5, format!("P(100), aspect 1.01: floating {} rectangles, largest long side {:.6}; exact (S4): 16, 855.657811", r101.len(), r101[0]), &mut fails);
    let r1001 = rects_at(&vf, 1.001);
    check(r1001.len() == 4 && (r1001[0] - 848.673285).abs() < 1e-5, format!("P(100), aspect 1.001: floating {} rectangles, largest {:.6}; exact: 4, 848.673285", r1001.len(), r1001[0]), &mut fails);
    let k = k0f(&vf, 300.884600613);
    check((k - 1.000317248).abs() < 1e-9, format!("P(100): floating k0(rho_hi) = {k:.12}; exact 1.000317248415230 (bracket [1.000317248045456, 1.000317248415230])"), &mut fails);
    // exact qualification of P(100) (integer) at cap 1/5
    let pi: Vec<(i64, i64)> = p100.iter().map(|p| (p.0.to_integer().to_i64().unwrap(), p.1.to_integer().to_i64().unwrap())).collect();
    let cap = Q::new(1.into(), 5.into());
    match exact_qualify(&pi, &cap) { Ok(x) => check(x.nsq == 1 && (x.s - 31.469394).abs() < 1e-5, format!("exact qualification of P(100) at cap 1/5: passes, {} square, S = {:.6}, rho >= {:.6}", x.nsq, x.s, x.rho_lo), &mut fails), Err(e) => check(false, format!("P(100) rejected: {e}"), &mut fails) }
    // NEGATIVE: P(100; t = -2) (v11 moved by -2) has one square of side 848.52 > rho: must be REJECTED, float k0 must be 1
    let mut neg = pi.clone();
    neg[11].0 -= 2;
    let nk = k0f(&neg.iter().map(|&(x, y)| DVec2::new(x as f64, y as f64)).collect::<Vec<_>>(), 300.9);
    match exact_qualify(&neg, &cap) { Ok(_) => check(false, "NEGATIVE P(100; t=-2) was accepted".into(), &mut fails), Err(e) => check(e == "S > cap rho" && nk == 1.0, format!("NEGATIVE: P(100; t = -2) rejected by the exact qualification ({e}); floating k0 = {nk} (large square)"), &mut fails) }
    // NEGATIVE: self-intersecting polygon rejected
    let mut bad = pi.clone();
    bad.swap(3, 4);
    check(exact_qualify(&bad, &cap).err().as_deref() == Some("not simple"), "NEGATIVE: P(100) with vertices 3, 4 swapped rejected as not simple".into(), &mut fails);
    if fails > 0 { return Err(format!("VALIDATION FAILED ({fails})")) }
    println!("VALIDATION PASSED");
    Ok(())
}
// ------------------------------------------------------------------ search
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn unif(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 } fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }
struct Eval { k0m1: f64, s: f64, rho: f64, phi: f64 }
fn feval(v: &[(i64, i64)], alpha: f64, capf: f64) -> Option<Eval> {
    let vf: Vec<DVec2> = v.iter().map(|&(x, y)| DVec2::new(x as f64, y as f64)).collect();
    let rho = rhof(&vf);
    let s = fp::squares(&vf).iter().map(|q| q.side).fold(0.0, f64::max);
    if s > capf * rho * 1.001 { return None }
    let k = k0f(&vf, rho);
    if !k.is_finite() { return None }
    let x = (s / rho).max(1e-9);
    Some(Eval { k0m1: k - 1.0, s, rho, phi: (k - 1.0) / x.powf(alpha) })
}
fn write_fam(path: &str, v: &[(i64, i64)], note: &str) {
    let mut t = format!("# {note}\n# x y dx dy (m = 1): vertex = (dx, dy)\n");
    for &(x, y) in v { t += &format!("0 0 {x} {y}\n"); }
    std::fs::write(path, t).unwrap();
}
fn search(seed: &str, m: i64, cap: Q, alpha: f64, secs: f64, rs: u64, out: &str) -> Result<(), String> {
    let v0 = load_family(seed, &Q::from_integer(m.into()))?;
    // scale to integers: multiply by 4 (all seeds have integer or quarter coordinates; rational denominators cleared)
    let den: i64 = v0.iter().flat_map(|p| [p.0.denom().to_i64().unwrap(), p.1.denom().to_i64().unwrap()]).fold(1, |a, b| num_integer::lcm(a, b));
    let sc = 4 * den;
    let mut cur: Vec<(i64, i64)> = v0.iter().map(|p| ((&p.0 * Q::from_integer(sc.into())).to_integer().to_i64().unwrap(), (&p.1 * Q::from_integer(sc.into())).to_integer().to_i64().unwrap())).collect();
    let capf = cap.to_f64().unwrap();
    let mut rng = Rng(rs.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let ex0 = exact_qualify(&cur, &cap).map_err(|e| format!("seed fails qualification: {e}"))?;
    let mut ce = feval(&cur, alpha, capf).ok_or("seed float eval failed")?;
    let mut log = format!("# nearsq search seed {seed} m {m} (scaled by {sc}) cap {cap} alpha {alpha} rngseed {rs}\n# seed: exact S {:.6}, rho >= {:.6}, squares {}; float k0-1 {:.6e}, S/rho {:.6}\n# the chain moves on floating evaluation; every RECORD (new best phi or new Pareto point) is exactly qualified (simple, complete squares, S <= cap rho) before it is recorded, and a failure reverts the chain to the last qualified state; k0 floating point, unconfirmed\n# step accepted k0-1(float) S(exact) rho_f S/rho phi n\n", ex0.s, ex0.rho_lo, ex0.nsq, ce.k0m1, ce.s / ce.rho);
    let mut best = (ce.phi, cur.clone(), ce.k0m1, ex0.s, ce.rho);
    let mut pareto: Vec<(f64, f64, Vec<(i64, i64)>)> = vec![(ce.s / ce.rho, ce.k0m1, cur.clone())];
    let t0 = std::time::Instant::now();
    let diam = { let xs: Vec<f64> = cur.iter().map(|p| p.0 as f64).collect(); xs.iter().cloned().fold(f64::MIN, f64::max) - xs.iter().cloned().fold(f64::MAX, f64::min) };
    let mut step = 0;
    let mut temp = 0.3;
    let (mut nexact, mut nfail) = (0usize, 0usize);
    let mut last_ok = (cur.clone(),);
    while t0.elapsed().as_secs_f64() < secs {
        step += 1;
        let mut cand = cur.clone();
        let n = cand.len();
        let r = rng.unif();
        let scale = diam * [1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2][rng.below(6)];
        if r < 0.75 {
            let i = rng.below(n);
            cand[i].0 += ((rng.unif() * 2.0 - 1.0) * scale).round() as i64;
            cand[i].1 += ((rng.unif() * 2.0 - 1.0) * scale).round() as i64;
        } else if r < 0.85 { // rotate a wall: move both ends of edge i perpendicular, opposite
            let i = rng.below(n); let j = (i + 1) % n;
            let (dx, dy) = ((cand[j].0 - cand[i].0) as f64, (cand[j].1 - cand[i].1) as f64);
            let l = (dx * dx + dy * dy).sqrt().max(1.0);
            let a = (rng.unif() * 2.0 - 1.0) * scale;
            cand[i].0 += (a * dy / l).round() as i64; cand[i].1 -= (a * dx / l).round() as i64;
            cand[j].0 -= (a * dy / l).round() as i64; cand[j].1 += (a * dx / l).round() as i64;
        } else if r < 0.93 && n < 20 { // insert
            let i = rng.below(n); let j = (i + 1) % n;
            let mid = ((cand[i].0 + cand[j].0) / 2 + ((rng.unif() * 2.0 - 1.0) * scale).round() as i64, (cand[i].1 + cand[j].1) / 2 + ((rng.unif() * 2.0 - 1.0) * scale).round() as i64);
            cand.insert(j, mid);
        } else if n > 6 { cand.remove(rng.below(n)); } else { continue }
        if cand == cur { continue }
        let Some(e) = feval(&cand, alpha, capf) else { continue };
        let accept = e.phi >= ce.phi || rng.unif() < ((e.phi - ce.phi) / (temp * ce.phi.abs().max(1e-12))).exp();
        if !accept { continue }
        cur = cand; ce = e;
        let xf = ce.s / ce.rho;
        let record = ce.phi > best.0 || !pareto.iter().any(|p| p.0 <= xf && p.1 >= ce.k0m1);
        if !record { continue }
        nexact += 1;
        let ex = match exact_qualify(&cur, &cap) {
            Ok(ex) => ex,
            Err(er) => { log += &format!("{step} RECORD CANDIDATE FAILED EXACT QUALIFICATION ({er}); chain reverted to the last exactly qualified state\n"); nfail += 1; cur = last_ok.0.clone(); ce = feval(&cur, alpha, capf).unwrap(); continue }
        };
        last_ok = (cur.clone(),);
        let x = ex.s / ce.rho;
        log += &format!("{step} rec {:.6e} {:.6} {:.6} {:.6} {:.6e} {}\n", ce.k0m1, ex.s, ce.rho, x, ce.phi, cur.len());
        if !pareto.iter().any(|p| p.0 <= x && p.1 >= ce.k0m1) { pareto.retain(|p| !(x <= p.0 && ce.k0m1 >= p.1)); pareto.push((x, ce.k0m1, cur.clone())); }
        if ce.phi > best.0 { best = (ce.phi, cur.clone(), ce.k0m1, ex.s, ce.rho); }
        temp = (temp * 0.999).max(0.02);
    }
    pareto.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    log += &format!("# exact qualifications run {nexact}, failed {nfail}\n");
    log += &format!("# steps {step}; best phi {:.6e}: k0-1 {:.6e} (float), S {:.6} (exact), rho_f {:.6}, S/rho {:.6}\n# PARETO (S/rho, k0-1 float) of accepted, exactly qualified polygons:\n", best.0, best.2, best.3, best.4, best.3 / best.4);
    for (i, p) in pareto.iter().enumerate() { log += &format!("PARETO {:.6} {:.6e}\n", p.0, p.1); write_fam(&format!("{out}_pareto{i}.fam"), &p.2, &format!("pareto point S/rho {:.6} k0-1 {:.6e} (float)", p.0, p.1)); }
    write_fam(&format!("{out}_best.fam"), &best.1, &format!("best phi alpha {alpha} cap {cap}: k0-1 {:.6e} S {:.6} S/rho {:.6} (k0 float)", best.2, best.3, best.3 / best.4));
    std::fs::write(format!("{out}.txt"), log).map_err(|e| e.to_string())?;
    println!("done {out}: best phi {:.4e} k0-1 {:.4e} S/rho {:.4}", best.0, best.2, best.3 / best.4);
    Ok(())
}
fn run() -> Result<(), String> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    validate()?;
    match a.first().map(String::as_str) {
        Some("validate") => Ok(()),
        Some("eval") if a.len() == 3 => {
            let v = load_family(&a[1], &parse_q(&a[2])?)?;
            let vf = tofl(&v);
            let t0 = std::time::Instant::now();
            let rho = rhof(&vf);
            let t1 = t0.elapsed().as_secs_f64();
            let s = fp::squares(&vf).iter().map(|q| q.side).fold(0.0, f64::max);
            let t2 = t0.elapsed().as_secs_f64();
            let k = k0f(&vf, rho);
            println!("timing: rho_f {t1:.3}s squares_f {:.3}s k0f {:.3}s", t2 - t1, t0.elapsed().as_secs_f64() - t2);
            println!("EVAL {} n {} rho_f {:.6} S_f {:.6} S/rho {:.6} k0f-1 {:.6e} (all floating point, unconfirmed)", a[1], v.len(), rho, s, s / rho, k - 1.0);
            Ok(())
        }
        Some("search") if a.len() == 8 => search(&a[1], a[2].parse().map_err(|_| "m")?, parse_q(&a[3])?, a[4].parse().map_err(|_| "alpha")?, a[5].parse().map_err(|_| "secs")?, a[6].parse().map_err(|_| "seed")?, &a[7]),
        _ => Err("usage: nearsq validate | eval FILE M | search SEED M CAP ALPHA SECONDS RNGSEED OUTPREFIX".into()),
    }
}
fn main() { if let Err(e) = run() { println!("ERROR: {e}"); std::process::exit(1); } }
