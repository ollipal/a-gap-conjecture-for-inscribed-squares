//! PROVED enclosures of the midpoint gap at radius sigma, and the test "does the scale theorem
//! (paper C, Corollary mid:scale) already prove S >= min(sqrt2 rho, G) for this polygon?".
//!
//!   reachm(a, b)  = min over the two arcs A from a to b of mrad(A),  mrad(A) = max_{x in A} |x - m|,
//!                   m = (a + b) / 2;
//!   G_sigma       = inf { |a - b| : reachm(a, b) >= sigma }   (0 < sigma <= rho);  G = G_rho.
//!
//! The branch and bound is that of gapmid (copied, gapmid.rs is not changed), with the radius
//! a parameter: an exact rational sigma (sig_lo = sig_hi = sigma), or the enclosure of rho.
//!  lower(T, sigma)   PROVES  "no pair with |a - b| < T has reachm >= sigma", i.e. G_sigma >= T:
//!                    every cell of pairs of sub-segments is closed by FAR (distance >= T) or by
//!                    SHORT (an upper bound of the midpoint radius of one arc < sig_lo).  Pairs on
//!                    one edge have reachm = |a - b| / 2 < T / 2 <= sigma (T <= 2 sig_lo checked).
//!                    Or it returns an exact pair with |a - b| < T and reachm >= sig_hi (a
//!                    certified witness that G_sigma < T), or "stuck" (undecided).
//!  enclose(sigma)    g_hi = |a - b| of an exact admissible pair (floating-point proposal, then
//!                    checked exactly), g_lo = (1 - eps) g_hi proved by lower().
//!
//! Scale test (Task A).  rho in [rho_lo, rho_hi], G in [G_lo, G_hi] (both PROVED).
//!  T = (1 - eps/2) G_lo, sigma = min(T sqrt5_down / 2, rho_lo (1 - 10^-6)) rational, and exactly
//!  4 sigma^2 < 5 T^2, sigma < rho_lo.  If lower(T, sigma) is proved, then
//!  G_sigma >= T > (2/sqrt5) sigma with sigma < rho, so Theorem mid:B(1) gives
//!  S >= min(sqrt2 rho, T), and T >= (1 - eps/2) G_lo >= (1 - eps) G (checked exactly with G_hi).
//!  Otherwise the witness pair (|a - b| < T < G, reachm >= sigma) is printed: NOT COVERED at
//!  tolerance eps; if moreover reachm >= (sqrt5/2) G_hi (exact), then G* <= |a - b| < G
//!  (certified): for sigma' <= reachm, G_sigma' <= |a - b|; for sigma' > reachm >= 1.118 G the
//!  hypothesis would need G_sigma' > (2/sqrt5) sigma' > G >= G_sigma'.
//!  Profile: G_sigma enclosed at sigma_k = rho_lo k / K; certified lower bound for
//!  G* = sup{G_sigma : G_sigma >= (2/sqrt5) sigma} is the largest g_lo(sigma_k) with
//!  5 g_lo^2 > 4 sigma_k^2 (then G_sigma_k >= g_lo > (2/sqrt5) sigma_k).
//!
//!   gapscale [--eps 1/100] [--profile K] [--threads N] [--max-cells N] [--squares] [--deadline SECONDS]
//!            --list FILE      (lines "name|polygon" or a path to a .poly file)
//! Validation first; exit code 1 if it fails.  One block and one ROW line per polygon.
use doorways::exact::{enclose_rho, f, inscribed_squares, inside, is_simple, area2, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Signed, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }

/// Largest squared distance from `c` to the corners of the forward arc (v[i+1..=j]) and of the
/// backward arc (v[i], v[i-1], ..., v[j+1]).  (copied from gapmid)
fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

/// reachm(a, b)^2, exactly.  (copied from gapmid)
fn reachm2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let h = d2(&a, &b) / q(4);
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &mid(&a, &b));
    fw.max(h.clone()).min(bw.max(h))
}

#[derive(Clone)]
enum Outcome { Proved { cells: u64 }, Better(usize, Q, usize, Q), Stuck(String) }

/// Proves G_sigma >= target for every sigma in [sig_lo, ...] (cells closed by FAR or SHORT), or
/// returns an exact pair with |a-b|^2 < better2 and reachm^2 >= sig_hi2, or gives up.
fn lower(v: &[Pt], target: &Q, sig_lo: &Q, sig_hi2: &Q, better2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    if *target > q(2) * sig_lo { return Outcome::Stuck("target above 2 sigma (same-edge pairs not covered)".into()); }
    let t2 = target * target;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    let mut stuck: Option<String> = None;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Outcome::Stuck(format!("more than {max_cells} cells")); }
        let (a0, a1, b0, b1) = (point(v, i, &s0), point(v, i, &s1), point(v, j, &t0), point(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= t2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (point(v, i, &sm), point(v, j, &tm));
        let mc = mid(&ac, &bc);
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let dm = (sqrt_up(&da2) + sqrt_up(&db2)) / &two; // |m - m_c| <= dm
        let (fw, bw) = arc_maxima(v, i, j, &mc);
        let ab2 = d2(&ac, &bc);
        let half_up = sqrt_up(&ab2) / &two + &dm; // >= |a - b| / 2 in the cell
        if sqrt_up(&fw).max(half_up.clone()) + &dm < *sig_lo { continue }
        if sqrt_up(&bw).max(half_up) + &dm < *sig_lo { continue }
        if depth >= 70 {
            let h = &ab2 / q(4);
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *sig_hi2 && ab2 < *better2 { return Outcome::Better(i, sm, j, tm); }
            if stuck.is_none() { stuck = Some(format!("cell on edges ({i}, {j}) undecided at depth {depth}: |a-b| about {:.9}, reachm about {:.9}", f(&ab2).sqrt(), f(&r2).sqrt())); }
            continue;
        }
        // a cheap early witness: the centre is already admissible and closer than asked
        if depth >= 8 && ab2 < *better2 && ab2 < t2 {
            let h = &ab2 / q(4);
            let r2 = fw.clone().max(h.clone()).min(bw.clone().max(h));
            if r2 >= *sig_hi2 { return Outcome::Better(i, sm, j, tm); }
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    match stuck { Some(w) => Outcome::Stuck(w), None => Outcome::Proved { cells } }
}

/// Floating-point proposal (not part of any proof; copied from gapmid).
fn propose(v: &[Pt], r: f64, per_edge: usize) -> Option<(usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let reach = |i: usize, j: usize, a: (f64, f64), b: (f64, f64)| {
        let d = dd(a, b);
        let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
        let (mut fw, mut bw) = (d / 2.0, d / 2.0);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], m)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], m)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        fw.min(bw)
    };
    let mut best: Option<(f64, usize, usize, usize, usize)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (a, b) = (pt(i, ks as f64 / per_edge as f64), pt(j, kt as f64 / per_edge as f64));
            let d = dd(a, b);
            if d == 0.0 || best.map_or(false, |x| d >= x.0) { continue }
            if reach(i, j, a, b) >= r { best = Some((d, i, ks, j, kt)); }
        }}
    }}
    let (mut bd, i, ks, j, kt) = best?;
    let qual = |s: f64, t: f64| -> Option<f64> {
        if !(0.0..=1.0).contains(&s) || !(0.0..=1.0).contains(&t) { return None }
        let (a, b) = (pt(i, s), pt(j, t));
        if reach(i, j, a, b) >= r { Some(dd(a, b)) } else { None }
    };
    let (mut s, mut t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
    let mut h = 2.0 / per_edge as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 {
            let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0);
            if let Some(d) = qual(s2, t2) { if d < bd { bd = d; s = s2; t = t2; moved = true; } }
        }}
        if !moved { h /= 4.0; }
    }
    let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
    Some((i, ex(s), j, ex(t)))
}

#[derive(Clone)]
struct Encl { g_lo: Q, g_hi: Q, pair: (usize, Q, usize, Q) }

/// PROVED enclosure of G_sigma for every sigma in [sig_lo, sig_hi] being the same number (an
/// exact sigma: sig_lo = sig_hi) or of G_rho (sig_lo = rho_lo, sig_hi = rho_hi).
fn enclose(v: &[Pt], sig_lo: &Q, sig_hi: &Q, eps: &Q, max_cells: u64) -> Result<Encl, String> {
    let sig_hi2 = sig_hi * sig_hi;
    let mut fac = 1.0 + 1e-7;
    let (mut ei, mut s, mut ej, mut t) = loop {
        let p = propose(v, f(sig_hi) * fac, 64).ok_or("no proposal")?;
        if reachm2(v, p.0, &p.1, p.2, &p.3) >= sig_hi2 { break p }
        fac += 1e-5;
        if fac > 1.01 { return Err("proposal did not qualify exactly".into()) }
    };
    let mut rounds = 0;
    loop {
        rounds += 1;
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * q(2) * sig_lo);
        match lower(v, &g_lo, sig_lo, &sig_hi2, &g_hi2, max_cells) {
            Outcome::Proved { .. } => return Ok(Encl { g_lo, g_hi: sqrt_up(&g_hi2), pair: (ei, s, ej, t) }),
            Outcome::Better(i2, s2n, j2, t2n) if rounds < 2000 => { ei = i2; s = s2n; ej = j2; t = t2n; }
            Outcome::Better(..) => return Err("kept finding better pairs".into()),
            Outcome::Stuck(w) => return Err(format!("lower bound NOT proved: {w}")),
        }
    }
}

/// Description of the feature cut off by the pair (geometry; the angle is printed in floating
/// point for orientation only).
fn classify(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> String {
    let n = v.len();
    let kf = (j + n - i) % n; // corners v[i+1..=j]
    let kb = n - kf;
    let (a, b) = (point(v, i, s), point(v, j, t));
    let m = mid(&a, &b);
    let side = if inside(v, &m) { "interior" } else { "exterior" };
    let k = kf.min(kb);
    if k == 1 {
        let w = if kf == 1 { (i + 1) % n } else { (j + 1) % n };
        let (p, c, r) = (&v[(w + n - 1) % n], &v[w], &v[(w + 1) % n]);
        let (u, z) = ((&p.0 - &c.0, &p.1 - &c.1), (&r.0 - &c.0, &r.1 - &c.1));
        let ang = (f(&(&u.0 * &z.0 + &u.1 * &z.1)) / (f(&d2(p, c)).sqrt() * f(&d2(r, c)).sqrt())).acos().to_degrees();
        let turn = (&c.0 - &p.0) * (&r.1 - &c.1) - (&c.1 - &p.1) * (&r.0 - &c.0);
        let convex = turn.is_positive() == area2(v).is_positive();
        let interior = if convex { ang } else { 360.0 - ang };
        format!("wedge at corner {w} ({}, interior angle {:.3} deg [float]), midpoint {side}", if convex { "convex" } else { "reflex" }, interior)
    } else if side == "interior" {
        format!("finger/neck: chord across the interior, {k} corners on the shorter arc")
    } else {
        format!("notch/slit: chord through the exterior, {k} corners on the shorter arc")
    }
}

struct Cfg { eps: Q, profile: usize, max_cells: u64, squares: bool }

/// The scale test of one polygon.  Returns (block text, verdict word).
fn scale_test(v: &[Pt], name: &str, cfg: &Cfg) -> (String, String) {
    let mut out = String::new();
    macro_rules! w { ($($a:tt)*) => {{ out.push_str(&format!($($a)*)); out.push('\n'); }} }
    if !is_simple(v) { w!("{name}: NOT SIMPLE (refused)"); return (out, "NOTSIMPLE".into()); }
    let rho_eps = Q::new(1.into(), 100000.into());
    let lo2 = match enclose_rho(v, &rho_eps, 40_000_000) { Ok(x) => x, Err(e) => { w!("{name}: rho UNDECIDED: {e}"); return (out, "UNDECIDED".into()) } };
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + &rho_eps);
    let eps = &cfg.eps;
    let geps = eps / q(4);
    let gr = match enclose(v, &rho_lo, &rho_hi, &geps, cfg.max_cells) { Ok(x) => x, Err(e) => { w!("{name}: G UNDECIDED: {e}"); return (out, "UNDECIDED".into()) } };
    let (glo, ghi) = (gr.g_lo.clone(), gr.g_hi.clone());
    let above = q(5) * &glo * &glo > q(4) * &rho_hi * &rho_hi;
    let below = q(5) * &ghi * &ghi <= q(4) * &rho_lo * &rho_lo;
    let regime = if above { "G > (2/sqrt5) rho PROVED (theorem mid:B(2) applies directly)" } else if below { "G <= (2/sqrt5) rho PROVED (open case)" } else { "G vs (2/sqrt5) rho UNDECIDED" };
    let sline = if cfg.squares {
        let sq = inscribed_squares(v);
        let s2 = sq.squares.first().map(|s| s.side2.clone()).unwrap_or_else(Q::zero);
        format!("  S {:.9} (exact square list, {} squares, {} families)", f(&s2).sqrt(), sq.squares.len(), sq.families.len())
    } else { String::new() };
    w!("{name}: n {}  rho in [{:.9}, {:.9}]  G in [{:.9}, {:.9}] PROVED  G/rho in [{:.6}, {:.6}]  {regime}{sline}", v.len(), f(&rho_lo), f(&rho_hi), f(&glo), f(&ghi), f(&(&glo / &rho_hi)), f(&(&ghi / &rho_lo)));
    // the scale test
    let tt = (Q::one() - eps / q(2)) * &glo;
    let s5 = sqrt_down(&q(5));
    let mut sigma = &tt * &s5 / q(2);
    let rcap = &rho_lo * (Q::one() - Q::new(1.into(), 1000000.into()));
    if sigma > rcap { sigma = rcap; }
    let hyp = q(4) * &sigma * &sigma < q(5) * &tt * &tt && sigma < rho_lo;
    let ratio = &tt / &ghi;
    let mut verdict;
    if above {
        verdict = "ABOVE".to_string();
        w!("  scale test not needed: theorem mid:B(2) gives S >= min(sqrt2 rho, G) >= {:.9}", f(&(sqrt_down(&(q(2) * &lo2)).min(glo.clone()))));
    } else if !hyp {
        verdict = "UNDECIDED".into();
        w!("  UNDECIDED: sigma {:.9} does not satisfy 4 sigma^2 < 5 T^2 and sigma < rho_lo (T {:.9})", f(&sigma), f(&tt));
    } else {
        let s2 = &sigma * &sigma;
        let tt2 = &tt * &tt;
        // a floating-point proposal first (checked exactly before use), then the branch and bound
        let pre = propose(v, f(&sigma) * (1.0 + 1e-7), 64).filter(|p| {
            reachm2(v, p.0, &p.1, p.2, &p.3) >= s2 && d2(&point(v, p.0, &p.1), &point(v, p.2, &p.3)) < tt2 });
        let res = match pre { Some(p) => Outcome::Better(p.0, p.1, p.2, p.3), None => lower(v, &tt, &sigma, &s2, &tt2, cfg.max_cells) };
        match res {
            Outcome::Proved { cells } => {
                verdict = "PROVED".into();
                w!("  PROVED BY THE SCALE THEOREM: sigma = {sigma} (= {:.9} = {:.6} G_lo < rho), G_sigma >= T = {:.9} PROVED ({cells} cells), 4 sigma^2 < 5 T^2 exact,", f(&sigma), f(&(&sigma / &glo)), f(&tt));
                w!("    so S >= min(sqrt2 rho, T) >= {:.9}, and T/G >= T/G_hi = {:.6} >= 1 - eps = {:.4}: {}", f(&(sqrt_down(&(q(2) * &lo2)).min(tt.clone()))), f(&ratio), f(&(Q::one() - eps)), ratio >= Q::one() - eps);
            }
            Outcome::Better(i, s, j, t) => {
                let (a, b) = (point(v, i, &s), point(v, j, &t));
                let ab2 = d2(&a, &b);
                let r2 = reachm2(v, i, &s, j, &t);
                let cert = q(4) * &r2 >= q(5) * &ghi * &ghi;
                verdict = "NOTCOVERED".into();
                w!("  NOT COVERED at sigma = {:.9} (= 1.118 T, T = (1 - eps/2) G_lo = {:.9}): exact pair a = ({:.9}, {:.9}) on edge {i}, b = ({:.9}, {:.9}) on edge {j},", f(&sigma), f(&tt), f(&a.0), f(&a.1), f(&b.0), f(&b.1));
                w!("    |a-b| in [{:.9}, {:.9}] < T, reachm in [{:.9}, {:.9}] >= sigma (exact), |a-b|/G_hi <= {:.6}", f(&sqrt_down(&ab2)), f(&sqrt_up(&ab2)), f(&sqrt_down(&r2)), f(&sqrt_up(&r2)), f(&(sqrt_up(&ab2) / &ghi)));
                w!("    feature: {}", classify(v, i, &s, j, &t));
                if cert { verdict = "NOTCOVERED*".into(); w!("    reachm >= (sqrt5/2) G_hi (exact): G* <= |a-b| < G CERTIFIED (the scale theorem cannot give G for this polygon)"); }
                else {
                    // second try: a pair closer than T that is admissible at a radius >= (sqrt5/2) G_hi
                    let sc = sqrt_up(&(q(5) * &ghi * &ghi / q(4)));
                    let c2 = propose(v, f(&sc) * (1.0 + 1e-7), 64).filter(|p| {
                        q(4) * reachm2(v, p.0, &p.1, p.2, &p.3) >= q(5) * &ghi * &ghi && d2(&point(v, p.0, &p.1), &point(v, p.2, &p.3)) < tt2 });
                    match c2 {
                        Some((i, s, j, t)) => {
                            let ab2 = d2(&point(v, i, &s), &point(v, j, &t));
                            let r2 = reachm2(v, i, &s, j, &t);
                            verdict = "NOTCOVERED*".into();
                            w!("    second pair on edges {i}, {j}: |a-b| <= {:.9}, reachm >= {:.9} >= (sqrt5/2) G_hi (exact): G* <= {:.9} < G CERTIFIED ({})", f(&sqrt_up(&ab2)), f(&sqrt_down(&r2)), f(&sqrt_up(&ab2)), classify(v, i, &s, j, &t));
                        }
                        None => w!("    no pair closer than T found admissible at (sqrt5/2) G_hi: G* < G not certified"),
                    }
                }
            }
            Outcome::Stuck(e) => { verdict = "UNDECIDED".into(); w!("  UNDECIDED at sigma = {:.9}: {e}", f(&sigma)); }
        }
    }
    // the profile
    if cfg.profile > 0 {
        let k = cfg.profile;
        let mut gstar: Option<(Q, Q)> = None;
        let mut undec = 0;
        w!("  profile sigma -> G_sigma (PROVED enclosures, eps {}), sigma_k = rho_lo k/{k}:", eps);
        for kk in 1..=k {
            let sg = &rho_lo * Q::new((kk as i64).into(), (k as i64).into());
            match enclose(v, &sg, &sg, eps, cfg.max_cells) {
                Ok(e) => {
                    let ok = q(5) * &e.g_lo * &e.g_lo > q(4) * &sg * &sg;
                    if ok && gstar.as_ref().map_or(true, |x| e.g_lo > x.0) { gstar = Some((e.g_lo.clone(), sg.clone())); }
                    w!("    sigma/rho_lo {:.4}  G_sigma in [{:.9}, {:.9}]  G_sigma/sigma in [{:.6}, {:.6}]  {}", f(&(&sg / &rho_lo)), f(&e.g_lo), f(&e.g_hi), f(&(&e.g_lo / &sg)), f(&(&e.g_hi / &sg)), if ok { "> 2/sqrt5 (theorem applies)" } else { "" });
                }
                Err(e) => { undec += 1; w!("    sigma/rho_lo {:.4}  UNDECIDED: {e}", f(&(&sg / &rho_lo))); }
            }
        }
        if verdict == "PROVED" && gstar.as_ref().map_or(true, |x| tt > x.0) { gstar = Some((tt.clone(), sigma.clone())); }
        match gstar {
            Some((g, sg)) => w!("  G* >= {:.9} PROVED (at sigma {:.9}); G*/G_hi >= {:.6}; theorem: S >= min(sqrt2 rho, G*) >= {:.9}{}", f(&g), f(&sg), f(&(&g / &ghi)), f(&(sqrt_down(&(q(2) * &lo2)).min(g.clone()))), if undec > 0 { format!(" ({undec} radii undecided)") } else { String::new() }),
            None => w!("  G*: no grid radius certified with G_sigma > (2/sqrt5) sigma"),
        }
    }
    w!("ROW\t{name}\t{}\t{verdict}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.6}\t{:.6}\t{}", v.len(), f(&rho_lo), f(&rho_hi), f(&glo), f(&ghi), f(&(&glo / &rho_hi)), f(&ratio), if above { "above" } else if below { "below" } else { "threshold-undecided" });
    (out, verdict)
}

fn validation() {
    use doorways::selfcheck::{poly, rat, Checks, BOWTIE, DUMBBELL, TRI345};
    let mut c = Checks::new("gapscale");
    c.library();
    let eps = rat(1, 1000);
    let mut known = |c: &mut Checks, nm: &str, txt: &str, sigma: Q, g: Q| match enclose(&poly(txt), &sigma, &sigma, &eps, 20_000_000) {
        Ok(p) => { let ok = p.g_lo <= g && g <= p.g_hi && f(&(&p.g_hi - &p.g_lo)) < 0.004;
            c.case(nm, &format!("G_sigma {g} inside, width < 0.004"), &format!("[{:.6}, {:.6}]", f(&p.g_lo), f(&p.g_hi)), ok) }
        Err(e) => c.case(nm, "enclosure", &format!("error {e}"), false),
    };
    // 2 x 2 square, rho = 1.  Adjacent sides: the short arc is a, corner A, b, and the corner is
    // a right angle, so A lies on the circle with diameter ab: mrad = |a - b| / 2 < sigma when
    // |a - b| < 2 sigma.  Opposite sides: |a - b| >= 2 >= 2 sigma.  And G_sigma <= 2 sigma always
    // (a pair at distance 2 sigma across the square: arcs leave B(m, sigma) at a and b).  So G_sigma = 2 sigma.
    let sq = "0,0;2,0;2,2;0,2";
    known(&mut c, "square 2 x 2, sigma 1/4 (G_sigma = 2 sigma = 1/2: right-angle corners, Thales)", sq, rat(1, 4), rat(1, 2));
    known(&mut c, "square 2 x 2, sigma 1 = rho (G_sigma = 2)", sq, rat(1, 1), rat(2, 1));
    // 3-4-5, rho = 1.  A pair near the corner A with |a - A| = p, |b - A| = q has the short arc
    // a, A, b; its midpoint radius is max(|A - m|, |a - b|/2); |A - m| >= sigma at least |a - b|
    // costs p = q, |a - b| = 2 sigma tan(A/2) (median vs base of an isosceles triangle).
    // tan(A/2) = 1/3 at (4,0) (tan A = 3/4), 1/2 at (0,3), 1 at (0,0).  The long arcs contain
    // two corners at distance >= 3 - (small) from m, so they leave the disc for sigma <= 1;
    // pairs with two corners on each arc are at distance >= 2 rho tan-free bounds (> 2/3 sigma
    // checked by the enclosure itself).  So G_sigma = (2/3) sigma for 0 < sigma <= 1.
    known(&mut c, "3-4-5, sigma 1/10 (G_sigma = 2 sigma tan(A/2) = 1/15)", TRI345, rat(1, 10), rat(1, 15));
    known(&mut c, "3-4-5, sigma 1/2 (G_sigma = 1/3)", TRI345, rat(1, 2), rat(1, 3));
    known(&mut c, "3-4-5, sigma 1 = rho (G_sigma = 2/3 = g_mid, as gapmid)", TRI345, rat(1, 1), rat(2, 3));
    // dumbbell (rho 2, corridor width 1, rooms 4 x 4).  Every corner is a right angle (convex or
    // reflex), so a pair whose short arc has <= 1 corner has mrad = |a - b|/2.  Pairs whose short
    // arcs both have >= 2 corners and |a - b| < 1: none except across the corridor, |a - b| = 1,
    // m in the corridor, both arcs go round a room (mrad > 2).  So G_sigma = 1 for 1/2 < sigma <= 2
    // (the corridor pair is admissible, nothing closer), and G_sigma = 2 sigma for sigma <= 1/2.
    known(&mut c, "dumbbell, sigma 1/4 (G_sigma = 2 sigma = 1/2)", DUMBBELL, rat(1, 4), rat(1, 2));
    known(&mut c, "dumbbell, sigma 3/4 (G_sigma = 1, the corridor)", DUMBBELL, rat(3, 4), rat(1, 1));
    known(&mut c, "dumbbell, sigma 2 = rho (G_sigma = 1)", DUMBBELL, rat(2, 1), rat(1, 1));
    // NEGATIVE: lower() must not prove a false bound: dumbbell, sigma 1, target 11/10 > G_sigma = 1.
    let db = poly(DUMBBELL);
    let r = lower(&db, &rat(11, 10), &rat(1, 1), &rat(1, 1), &rat(121, 100), 20_000_000);
    let got = match &r { Outcome::Proved { .. } => "PROVED".to_string(), Outcome::Better(i, s, j, t) => format!("witness |a-b|^2 = {}", d2(&point(&db, *i, s), &point(&db, *j, t))), Outcome::Stuck(e) => format!("stuck {e}") };
    c.case("NEGATIVE dumbbell sigma 1, claim G_sigma >= 11/10 (false: corridor width 1) must not be proved", "a witness pair or stuck", &got, !matches!(r, Outcome::Proved { .. }));
    let sqp = poly(sq);
    c.eq("reachm^2 of a = (1,0), b = (1,2) on the 2 x 2 square (corners at distance sqrt 2 from m)", rat(2, 1), reachm2(&sqp, 0, &rat(1, 2), 2, &rat(1, 2)));
    // scale test end to end: dumbbell (G = 1, rho = 2, 1.118 G < rho; G_sigma = 1 for sigma > 1/2): PROVED.
    let cfg = Cfg { eps: rat(1, 100), profile: 0, max_cells: 20_000_000, squares: false };
    let (_, vd) = scale_test(&db, "dumbbell", &cfg);
    c.case("scale test, dumbbell (G_sigma = G = 1 at sigma = 1.118 < rho = 2)", "PROVED", &vd, vd == "PROVED");
    // NEGATIVE end to end: 3-4-5 (G = 2/3 < (2/sqrt5) rho; G_sigma = (2/3) sigma < (2/sqrt5) sigma
    // for every sigma, the wedge at (4,0)): the scale theorem never applies.
    let (_, vd) = scale_test(&poly(TRI345), "3-4-5", &cfg);
    c.case("NEGATIVE scale test, 3-4-5 triangle (wedge of 36.87 deg: G_sigma = (2/3) sigma for all sigma)", "NOTCOVERED or NOTCOVERED* (G* < G certified)", &vd, vd.starts_with("NOTCOVERED"));
    let (_, vd) = scale_test(&poly(BOWTIE), "bow-tie", &cfg);
    c.case("NEGATIVE bow-tie (not simple: must be refused)", "NOTSIMPLE", &vd, vd == "NOTSIMPLE");
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut cfg = Cfg { eps: Q::new(1.into(), 100.into()), profile: 0, max_cells: 30_000_000, squares: false };
    let (mut list, mut threads, mut deadline) = (None, 1usize, u64::MAX);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--eps" => { cfg.eps = parse_q(&args[i + 1])?; i += 1 }
            "--profile" => { cfg.profile = args[i + 1].parse().map_err(|_| "profile")?; i += 1 }
            "--max-cells" => { cfg.max_cells = args[i + 1].parse().map_err(|_| "max-cells")?; i += 1 }
            "--threads" => { threads = args[i + 1].parse().map_err(|_| "threads")?; i += 1 }
            "--deadline" => { deadline = args[i + 1].parse().map_err(|_| "deadline")?; i += 1 }
            "--squares" => cfg.squares = true,
            "--list" => { list = Some(args[i + 1].clone()); i += 1 }
            o => return Err(format!("unknown argument {o}")),
        }
        i += 1;
    }
    validation();
    let list = list.ok_or("usage: gapscale --list FILE")?;
    let text = std::fs::read_to_string(&list).map_err(|e| e.to_string())?;
    let mut jobs: Vec<(String, String)> = vec![];
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        if let Some((nm, p)) = l.split_once('|') { jobs.push((nm.to_string(), p.to_string())); }
        else {
            let b = std::fs::read_to_string(l).map_err(|e| format!("{l}: {e}"))?;
            let p = b.lines().find(|x| !x.trim().is_empty() && !x.starts_with('#')).ok_or(format!("{l}: empty"))?.to_string();
            jobs.push((l.to_string(), p));
        }
    }
    println!("gapscale: {} polygons, eps {}, profile {}, threads {threads}", jobs.len(), cfg.eps, cfg.profile);
    let jobs = Arc::new(jobs);
    let cfg = Arc::new(cfg);
    let next = Arc::new(AtomicUsize::new(0));
    let lock = Arc::new(Mutex::new(()));
    let start = std::time::Instant::now();
    let hs: Vec<_> = (0..threads).map(|_| { let (jobs, cfg, next, lock) = (jobs.clone(), cfg.clone(), next.clone(), lock.clone()); std::thread::spawn(move || loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= jobs.len() { break }
        if start.elapsed().as_secs() > deadline { let _g = lock.lock().unwrap(); println!("SKIPPED (deadline)\t{}", jobs[k].0); continue }
        let (nm, p) = &jobs[k];
        let t0 = std::time::Instant::now();
        let txt = match parse_poly(p) { Ok(v) => scale_test(&v, nm, &cfg).0, Err(e) => format!("{nm}: UNPARSABLE {e}\n") };
        let _g = lock.lock().unwrap();
        print!("{txt}");
        println!("  ({:.1} s)", t0.elapsed().as_secs_f64());
    }) }).collect();
    for h in hs { h.join().map_err(|_| "thread panicked")?; }
    Ok(())
}

fn main() { if let Err(e) = run() { println!("ERROR {e}"); std::process::exit(1); } }
