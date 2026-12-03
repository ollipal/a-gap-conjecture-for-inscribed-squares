//! Figures for the MIDPOINT gap g_mid: a neck, a sharp turn, no neck.
//!
//!   figmid [neck|ellipse|noneck|all] [--out DIR]     (default: all, DIR = results/figmid)
//!
//! For each figure it writes DIR/NAME.svg, DIR/NAME.tex (standalone TikZ; build with tectonic),
//! and DIR/NAME.txt (the polygon and every certified number).
//!
//! Definitions (as in gapmid): rho the inradius; for a, b on the boundary with midpoint m,
//!   reachm(a, b) = min over the two arcs A from a to b of max_{x in A} |x - m|;
//! the pair is ADMISSIBLE if reachm(a, b) >= rho (both arcs leave the open disc of radius rho
//! about m), and g_mid = inf |a - b| over admissible pairs.
//!
//! Everything drawn is computed exactly or certified:
//!  * squares: `exact::inscribed_squares` (complete list, must report no family);
//!  * rho: `exact::enclose_rho`; the blue disc has a rational centre with exact depth
//!    d(c)^2 >= rho_lo^2 (1 - 10^-4), drawn with radius sqrt_down(d(c)^2);
//!  * g_mid: the branch and bound of gapmid (copied here so that the realising pair is returned):
//!    g_mid in [g_lo, g_hi], with an explicit rational pair a, b, |a - b| <= g_hi and
//!    reachm(a, b)^2 >= rho_hi^2 checked exactly (so the red pair is admissible);
//!  * the grey pair a', b': rational points on edges with |a'b'|^2 < g_lo^2 and
//!    reachm(a', b')^2 < rho_lo^2, exactly (closer than g_mid and NOT admissible).
//! Floating point is used only to propose (pairs, centres) and to place the drawing and labels.
//! A validation block runs first; the program stops if it fails.
use doorways::exact::{bd2, enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, seg_d2, sqrt_down, sqrt_up, witness_depth, Pt, Q, Square};
use doorways::selfcheck::{poly, rat, Checks, BOWTIE, DUMBBELL, TRI345};
use num_traits::{One, Signed, Zero};
use std::fmt::Write as _;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn pf(p: &Pt) -> (f64, f64) { (f(&p.0), f(&p.1)) }

// ------------------------------------------------------------ g_mid (as in gapmid.rs)

/// Largest squared distance from `c` to the corners of the forward arc (v[i+1..=j]) and of the
/// backward arc (v[i], v[i-1], ..., v[j+1]).
fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

/// reachm(a, b)^2 exactly, a = point(i, s), b = point(j, t).  The largest distance from m over a
/// polygonal arc is attained at a corner of the arc or at an end (where it is |a - b| / 2).
fn reachm2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let h = d2(&a, &b) / q(4);
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &mid(&a, &b));
    fw.max(h.clone()).min(bw.max(h))
}

enum Outcome { Proved, Better(usize, Q, usize, Q), Stuck(String) }

fn lower(v: &[Pt], g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> (Outcome, u64) {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return (Outcome::Stuck(format!("more than {max_cells} cells")), cells); }
        let (a0, a1, b0, b1) = (point(v, i, &s0), point(v, i, &s1), point(v, j, &t0), point(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= g_lo2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (point(v, i, &sm), point(v, j, &tm));
        let mc = mid(&ac, &bc);
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let dm = (sqrt_up(&da2) + sqrt_up(&db2)) / &two;
        let (fw, bw) = arc_maxima(v, i, j, &mc);
        let ab2 = d2(&ac, &bc);
        let half_up = sqrt_up(&ab2) / &two + &dm;
        if sqrt_up(&fw).max(half_up.clone()) + &dm < *rho_lo { continue }
        if sqrt_up(&bw).max(half_up) + &dm < *rho_lo { continue }
        if depth >= 70 {
            let h = &ab2 / q(4);
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return (Outcome::Better(i, sm, j, tm), cells); }
            return (Outcome::Stuck(format!("cell on edges ({i}, {j}) undecided at depth {depth}")), cells);
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    (Outcome::Proved, cells)
}

/// Floating-point proposal (not part of any proof): the closest pair on a grid whose float
/// reachm is >= r, refined locally.  Returns exact parameters.
fn propose(v: &[Pt], r: f64, per_edge: usize) -> Option<(usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(pf).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let qual = |i: usize, s: f64, j: usize, t: f64| -> Option<f64> {
        if !(0.0..=1.0).contains(&s) || !(0.0..=1.0).contains(&t) { return None }
        let (a, b) = (pt(i, s), pt(j, t));
        let d = dd(a, b);
        if d == 0.0 { return None }
        let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
        let (mut fw, mut bw) = (d / 2.0, d / 2.0);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], m)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], m)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        if fw.min(bw) >= r { Some(d) } else { None }
    };
    let mut best: Option<(f64, usize, f64, usize, f64)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (s, t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
            if let Some(d) = qual(i, s, j, t) { if best.map_or(true, |x| d < x.0) { best = Some((d, i, s, j, t)); } }
        }}
    }}
    let (mut bd, i, mut s, j, mut t) = best?;
    let mut h = 2.0 / per_edge as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 {
            let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0);
            if let Some(d) = qual(i, s2, j, t2) { if d < bd { bd = d; s = s2; t = t2; moved = true; } }
        }}
        if !moved { h /= 4.0; }
    }
    let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
    Some((i, ex(s), j, ex(t)))
}

struct Gmid { lo2: Q, rho_lo: Q, rho_hi: Q, g_lo: Q, g_hi: Q, pair: (usize, Q, usize, Q), cells: u64, rounds: u32 }

fn gmid(v: &[Pt], eps: &Q, rho_eps: &Q) -> Result<Gmid, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let lo2 = enclose_rho(v, rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    let (mut ei, mut s, mut ej, mut t) = propose(v, f(&rho_hi) * (1.0 + 1e-7), 64).ok_or("no proposal")?;
    if reachm2(v, ei, &s, ej, &t) < rho_hi2 { return Err("proposal did not qualify exactly".into()); }
    let mut rounds = 0;
    loop {
        rounds += 1;
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * q(2) * &rho_lo);
        match lower(v, &g_lo, &rho_lo, &rho_hi2, &g_hi2, 400_000_000) {
            (Outcome::Proved, cells) => return Ok(Gmid { lo2, rho_lo, rho_hi, g_lo, g_hi: sqrt_up(&g_hi2), pair: (ei, s, ej, t), cells, rounds }),
            (Outcome::Better(i2, s2, j2, t2), _) if rounds < 5000 => { ei = i2; s = s2; ej = j2; t = t2; }
            (Outcome::Better(..), _) => return Err("kept finding better pairs".into()),
            (Outcome::Stuck(w), _) => return Err(format!("lower bound NOT proved: {w}")),
        }
    }
}

fn validation() {
    let mut c = Checks::new("figmid");
    c.library();
    let t = poly(TRI345);
    let sq = inscribed_squares(&t);
    c.eq("right triangle 3-4-5: number of inscribed squares", 2usize, sq.squares.len());
    c.eq("right triangle 3-4-5: largest side^2 = 144/49", rat(144, 49), sq.squares[0].side2.clone());
    let (eps, re) = (rat(1, 1000), rat(1, 100000));
    let mut known = |c: &mut Checks, nm: &str, txt: &str, rho: Q, g: Q| match gmid(&poly(txt), &eps, &re) {
        Ok(p) => {
            let (a, b) = (point(&poly(txt), p.pair.0, &p.pair.1), point(&poly(txt), p.pair.2, &p.pair.3));
            let ok = p.rho_lo <= rho && rho <= p.rho_hi && p.g_lo <= g && g <= p.g_hi && f(&(&p.g_hi - &p.g_lo)) < 0.004
                && d2(&a, &b) <= &p.g_hi * &p.g_hi;
            c.case(nm, &format!("rho {rho}, g_mid {g} inside, width < 0.004, pair within g_hi"), &format!("rho [{:.6},{:.6}] g_mid [{:.6},{:.6}]", f(&p.rho_lo), f(&p.rho_hi), f(&p.g_lo), f(&p.g_hi)), ok)
        }
        Err(e) => c.case(nm, "enclosure", &format!("error {e}"), false),
    };
    // 3-4-5: pair at the corner of angle A symmetric about the bisector: |A - m| >= 1 at least |a-b| = 2 tan(A/2);
    // tan(A/2) = 1/3, 1/2, 1, so g_mid = 2/3.
    known(&mut c, "right triangle 3-4-5 (rho 1, g_mid = 2 tan(A/2) = 2/3)", TRI345, rat(1, 1), rat(2, 3));
    known(&mut c, "square 2 x 2 (rho 1, g_mid = 2 = 2 rho, pairs straight across)", "0,0;2,0;2,2;0,2", rat(1, 1), rat(2, 1));
    known(&mut c, "dumbbell (rho 2, g_mid = 1, the corridor)", DUMBBELL, rat(2, 1), rat(1, 1));
    let sqp = poly("0,0;2,0;2,2;0,2");
    c.eq("reachm^2 of a = (1,0), b = (1,2) on the 2 x 2 square (m = (1,1), corners at distance sqrt 2)", rat(2, 1), reachm2(&sqp, 0, &rat(1, 2), 2, &rat(1, 2)));
    // a pair round the corner (1,0)-(2,0)-(2,1) of the 2 x 2 square: m = (3/2, 1/2), corner at distance sqrt(1/2) < 1
    c.eq("NEGATIVE reachm^2 of a = (1,0), b = (2,1) on the 2 x 2 square = 1/2 < rho^2 = 1 (not admissible)", rat(1, 2), reachm2(&sqp, 0, &rat(1, 2), 1, &rat(1, 2)));
    match gmid(&poly(BOWTIE), &eps, &re) {
        Err(e) => c.case("NEGATIVE bow-tie (not simple: must be refused)", "error NOT SIMPLE", &format!("error {e}"), e == "NOT SIMPLE"),
        Ok(_) => c.case("NEGATIVE bow-tie (not simple: must be refused)", "error NOT SIMPLE", "an enclosure", false),
    }
    c.finish();
}

// ------------------------------------------------------------ the figures

#[derive(Clone)]
enum Grey { Points(usize, Q, usize, Q), AtVertex(usize, Q, Q) }

struct Spec {
    name: &'static str,
    title: &'static str,
    poly: String,
    general: bool,
    grey: Grey,
    disc_hint: Option<Vec<(f64, f64)>>,
    scale: f64,
    tip: bool,
    eps: Q,
    note: String,
    red_edge: Option<usize>,
    /// explicit red pair (edge, param, edge, param)
    red: Option<(usize, Q, usize, Q)>,
    /// exact inradius r: the polygon lies in the strip |y| <= r and the given centre has depth exactly r
    rho_exact: Option<(Q, Pt)>,
    /// if set, rho is proved by containment in this triangle (inradius r) instead of the strip
    tri: Option<[Pt; 3]>,
}

fn rq(x: f64, den: i64) -> Q { Q::new(((x * den as f64).round() as i64).into(), den.into()) }

/// A rational point of the unit circle near angle th (via t = tan(th/2) rounded to 1/den).
fn unit(th: f64, den: i64) -> Pt {
    let wrap = |a: f64| { let mut a = a; while a > std::f64::consts::PI { a -= 2.0 * std::f64::consts::PI } while a <= -std::f64::consts::PI { a += 2.0 * std::f64::consts::PI } a };
    let th = wrap(th);
    let far = th.abs() > std::f64::consts::FRAC_PI_2;
    let phi = if far { wrap(std::f64::consts::PI - th) } else { th };
    let t = rq((phi / 2.0).tan(), den);
    let d = Q::one() + &t * &t;
    let x = (Q::one() - &t * &t) / &d;
    let y = q(2) * &t / &d;
    (if far { -x } else { x }, y)
}

fn ptxt(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

fn ellipse_poly(a: &Q, nv: usize) -> String {
    let tau = 2.0 * std::f64::consts::PI;
    let mut v = Vec::new();
    for k in 0..nv {
        let base = tau * k as f64 / nv as f64;
        let th = if k == 0 || 2 * k == nv { base } else { base + 0.18 * (tau / nv as f64) * (1.7 * k as f64 + 0.3).sin() };
        let u = unit(th, 4000);
        v.push((a * &u.0, u.1));
    }
    ptxt(&v)
}

/// A bent band: inner and outer chains on circles of radii r1 and r1 + 2 (the outer chain turned
/// by a tiny irregular angle so that no two sides are parallel), closed at each end by a
/// polygonal half-circle of radius rc about the midline point, with `cap` inner vertices.
fn band_poly(r1: &Q, th0: f64, th1: f64, steps: usize, cap: usize, rc: &Q) -> String {
    let r2 = r1 + q(2);
    let rm = r1 + q(1);
    let ang = |k: usize| th0 + (th1 - th0) * k as f64 / steps as f64;
    let us: Vec<Pt> = (0..=steps).map(|k| unit(ang(k), 100000)).collect();
    let mut v: Vec<Pt> = (0..=steps).map(|k| { let w = unit(ang(k) + 3e-4 * (1.3 * k as f64 + 0.7).sin(), 100000); (&r2 * &w.0, &r2 * &w.1) }).collect();
    let psi: Vec<Pt> = (1..=cap).map(|k| unit(std::f64::consts::PI * k as f64 / (cap + 1) as f64 + 0.01 * (k as f64).sin(), 100000)).collect();
    // cap at th1: from the outer corner to the inner corner, bulging along +t1
    let (u1, e1) = (&us[steps], (&rm * &us[steps].0, &rm * &us[steps].1));
    let t1 = (-&u1.1, u1.0.clone());
    for c in &psi { v.push((&e1.0 + rc * (&c.0 * &u1.0 + &c.1 * &t1.0), &e1.1 + rc * (&c.0 * &u1.1 + &c.1 * &t1.1))); }
    for u in us.iter().rev() { v.push((r1 * &u.0, r1 * &u.1)); }
    // cap at th0: from the inner corner to the outer corner, bulging along -t0
    let (u0, e0) = (&us[0], (&rm * &us[0].0, &rm * &us[0].1));
    let t0 = (-&u0.1, u0.0.clone());
    for c in &psi { v.push((&e0.0 - rc * (&c.0 * &u0.0 + &c.1 * &t0.0), &e0.1 - rc * (&c.0 * &u0.1 + &c.1 * &t0.1))); }
    ptxt(&v)
}

/// Floating-point proposal of a deep point near `h` (nested grids); checked exactly by the caller.
fn deep_near(vf: &[(f64, f64)], h: (f64, f64), size: f64) -> (f64, f64) {
    let n = vf.len();
    let depth = |p: (f64, f64)| {
        let mut ins = false;
        for i in 0..n {
            let (a, b) = (vf[i], vf[(i + 1) % n]);
            if (a.1 > p.1) != (b.1 > p.1) && p.0 < a.0 + (p.1 - a.1) * (b.0 - a.0) / (b.1 - a.1) { ins = !ins; }
        }
        if !ins { return -1.0; }
        (0..n).map(|i| dseg(p, vf[i], vf[(i + 1) % n])).fold(f64::MAX, f64::min)
    };
    let (mut c, mut s) = (h, size);
    for _ in 0..10 {
        let mut best = (depth(c), c);
        for i in -20..=20 { for j in -20..=20 {
            let p = (c.0 + s * i as f64 / 20.0, c.1 + s * j as f64 / 20.0);
            let d = depth(p);
            if d > best.0 { best = (d, p); }
        }}
        c = best.1;
        s /= 5.0;
    }
    c
}

struct Res {
    v: Vec<Pt>,
    big: Square,
    nsq: usize,
    s_lo: Q,
    s_hi: Q,
    g: Gmid,
    cen: Pt,
    rdraw: Q,
    a: Pt,
    b: Pt,
    m: Pt,
    ap: Pt,
    bp: Pt,
    mp: Pt,
    tip: Option<Pt>,
    txt: String,
}

fn certify(sp: &Spec) -> Res {
    let mut txt = String::new();
    macro_rules! out { ($($t:tt)*) => {{ let l = format!($($t)*); println!("{l}"); txt.push_str(&l); txt.push('\n'); }} }
    out!("== figure {}: {}", sp.name, sp.title);
    if !sp.note.is_empty() { out!("{}", sp.note); }
    let v = parse_poly(&sp.poly).expect("polygon");
    let n = v.len();
    out!("polygon ({n} vertices): {}", sp.poly);
    assert!(is_simple(&v), "polygon not simple");
    let e: Vec<(Q, Q)> = (0..n).map(|i| (&v[(i + 1) % n].0 - &v[i].0, &v[(i + 1) % n].1 - &v[i].1)).collect();
    let (mut par, mut right) = (vec![], vec![]);
    for i in 0..n {
        for j in i + 1..n { if (&e[i].0 * &e[j].1 - &e[i].1 * &e[j].0).is_zero() { par.push((i, j)); } }
        let k = (i + 1) % n;
        if (&e[i].0 * &e[k].0 + &e[i].1 * &e[k].1).is_zero() { right.push(k); }
    }
    if sp.general { assert!(par.is_empty() && right.is_empty(), "not in general position: parallel {par:?}, right angles {right:?}"); }
    out!("simple (exact); parallel side pairs: {}; right angles at vertices: {:?}{}", if par.is_empty() { "none".to_string() } else { format!("{par:?}") }, right,
        if sp.general { " (general position required and checked)" } else { "" });

    let sq = inscribed_squares(&v);
    // A family reported by inscribed_squares (it works with the LINES of the edges) is harmless if
    // its four corners use only two parallel edges and one of them is shorter than the distance w
    // between their lines: a square with its corners on two parallel lines has two corners on each
    // (diagonal corners on one line would put the centre on both lines), so one side lies on each
    // line and the side is w; both edges would have to contain two points at distance w.
    for fam in &sq.families {
        let mut es: Vec<usize> = fam.to_vec(); es.sort(); es.dedup();
        let ok = es.len() == 2 && {
            let (i, j) = (es[0], es[1]);
            let (ei, ej) = (&e[i], &e[j]);
            let par = (&ei.0 * &ej.1 - &ei.1 * &ej.0).is_zero();
            // squared distance of v[j] from the line of edge i
            let cr = &ei.0 * (&v[j].1 - &v[i].1) - &ei.1 * (&v[j].0 - &v[i].0);
            let li2 = &ei.0 * &ei.0 + &ei.1 * &ei.1;
            let lj2 = &ej.0 * &ej.0 + &ej.1 * &ej.1;
            let w2 = &cr * &cr / &li2;
            par && !w2.is_zero() && (li2 < w2 || lj2 < w2)
        };
        assert!(ok, "one-parameter family of inscribed squares on edges {fam:?}: list not complete");
        out!("family on edges {fam:?} (lines only): the edges {es:?} are parallel and one is shorter than the distance between their lines, so no square of the family has its corners on the closed edges (exact)");
    }
    let big = sq.squares.first().expect("a square").clone();
    let (s_lo, s_hi) = (sqrt_down(&big.side2), sqrt_up(&big.side2));
    out!("inscribed squares: {} (complete list; no genuine family; exact)", sq.squares.len());
    out!("largest square: side^2 = {} , S in [{:.9}, {:.9}]; corners on edges {:?}", big.side2, f(&s_lo), f(&s_hi), big.edges);
    out!("  corners (exact): {}", big.corners.iter().map(|p| format!("({}, {})", p.0, p.1)).collect::<Vec<_>>().join(", "));

    let mut g = gmid(&v, &sp.eps, &rat(1, 100000)).unwrap_or_else(|e| panic!("g_mid: {e}"));
    out!("rho in [{:.9}, {:.9}] (PROVED, enclose_rho)", f(&g.rho_lo), f(&g.rho_hi));
    if let Some((r, c)) = &sp.rho_exact {
        let depth_ok = inside(&v, c) && bd2(&v, c) == r * r;
        if let Some(t) = &sp.tri {
            // every vertex in the closed triangle (same side of each edge as the third corner)
            let side = |p: &Pt, a: &Pt, b: &Pt| (&b.0 - &a.0) * (&p.1 - &a.1) - (&b.1 - &a.1) * (&p.0 - &a.0);
            let in_tri = v.iter().all(|p| (0..3).all(|k| { let (a, b, o) = (&t[k], &t[(k + 1) % 3], &t[(k + 2) % 3]); let s0 = side(o, a, b); let sp_ = side(p, a, b); sp_.is_zero() || (sp_ > Q::zero()) == (s0 > Q::zero()) }));
            let len = |a: &Pt, b: &Pt| { let l2 = d2(a, b); let l = sqrt_down(&l2); assert!(&l * &l == l2, "triangle side not rational"); l };
            let per = len(&t[0], &t[1]) + len(&t[1], &t[2]) + len(&t[2], &t[0]);
            let area2 = side(&t[2], &t[0], &t[1]).abs();
            let inr = &area2 / &per;
            assert!(in_tri && depth_ok && inr == *r && g.rho_lo <= *r && *r <= g.rho_hi, "exact rho proof (triangle) failed");
            out!("rho = {r} EXACTLY: every vertex lies in the closed triangle ({}, {}), ({}, {}), ({}, {}) (exact), so the polygon lies in it and every disc inside has radius <= its inradius 2 area / perimeter = {} / {} = {inr} (rho <= {r});",
                t[0].0, t[0].1, t[1].0, t[1].1, t[2].0, t[2].1, area2, per);
        } else {
        let in_strip = v.iter().all(|p| p.1.abs() <= *r);
        assert!(in_strip && depth_ok && g.rho_lo <= *r && *r <= g.rho_hi, "exact rho proof failed");
        out!("rho = {r} EXACTLY: every vertex has |y| <= {r} (exact), so the polygon lies in the strip |y| <= {r} and no disc of radius > {r} fits (rho <= {r});");
        }
        out!("  the point ({}, {}) is inside and its exact distance^2 to the boundary is {} = rho^2 (rho >= {r}); consistent with the enclosure above", c.0, c.1, bd2(&v, c));
        g.rho_lo = r.clone(); g.rho_hi = r.clone(); g.lo2 = r * r;
        out!("g_mid / rho in [{:.6}, {:.6}] (PROVED, with rho exact)", f(&(&g.g_lo / r)), f(&(&g.g_hi / r)));
    }
    out!("g_mid in [{:.9}, {:.9}] (PROVED, branch and bound: {} cells, {} rounds, eps {})", f(&g.g_lo), f(&g.g_hi), g.cells, g.rounds, sp.eps);
    out!("g_mid / rho in [{:.6}, {:.6}] (PROVED)", f(&(&g.g_lo / &g.rho_hi)), f(&(&g.g_hi / &g.rho_lo)));
    let (ei, s, ej, t) = match sp.red_edge {
        None if sp.red.is_some() => {
            out!("drawn red pair: CHOSEN (not the pair found by the branch and bound, which is a = ({:.6}, {:.6}), b = ({:.6}, {:.6}))",
                f(&point(&v, g.pair.0, &g.pair.1).0), f(&point(&v, g.pair.0, &g.pair.1).1), f(&point(&v, g.pair.2, &g.pair.3).0), f(&point(&v, g.pair.2, &g.pair.3).1));
            sp.red.clone().unwrap()
        }
        None => g.pair.clone(),
        Some(k) => {
            // drawn pair chosen straight across: a = midpoint of edge k, b = foot of the
            // perpendicular on the nearest other edge (floating point proposes, exact checks below)
            let half = rat(1, 2);
            let af = pf(&point(&v, k, &half));
            let mut best: Option<(f64, usize, f64)> = None;
            for j in 0..n { if j == k || j + 1 == k || j == k + 1 { continue }
                let (p0, p1) = (pf(&v[j]), pf(&v[(j + 1) % n]));
                let (ux, uy) = (p1.0 - p0.0, p1.1 - p0.1);
                let tt = ((af.0 - p0.0) * ux + (af.1 - p0.1) * uy) / (ux * ux + uy * uy);
                if !(0.0..=1.0).contains(&tt) { continue }
                let dd = dseg(af, p0, p1);
                if best.map_or(true, |b| dd < b.0) { best = Some((dd, j, tt)); }
            }
            let (_, j, tt) = best.expect("no foot");
            out!("drawn red pair: CHOSEN straight across (midpoint of edge {k} and the foot of the perpendicular on edge {j}); the pair realising g_mid found by the branch and bound is a = ({:.6}, {:.6}), b = ({:.6}, {:.6}) (not drawn)",
                f(&point(&v, g.pair.0, &g.pair.1).0), f(&point(&v, g.pair.0, &g.pair.1).1), f(&point(&v, g.pair.2, &g.pair.3).0), f(&point(&v, g.pair.2, &g.pair.3).1));
            (k, half, j, rq(tt, 1_000_000))
        }
    };
    let (a, b) = (point(&v, ei, &s), point(&v, ej, &t));
    let m = mid(&a, &b);
    let ab2 = d2(&a, &b);
    let r2 = reachm2(&v, ei, &s, ej, &t);
    let rho_hi2 = &g.rho_hi * &g.rho_hi;
    assert!(r2 >= rho_hi2 && ab2 >= &g.g_lo * &g.g_lo);
    if sp.red.is_some() {
        let r = &g.rho_lo;
        assert!(ab2 == q(4) * r * r && r2 == r * r, "red pair: |a-b| = 2 rho or reach = rho fails");
        let (fw, bw) = arc_maxima(&v, ei, ej, &m);
        let short_max = fw.clone().min(bw.clone());
        assert!(short_max < r * r, "a corner of the short arc is not strictly inside the disc");
        out!("  |a-b|^2 = 4 rho^2 EXACTLY; reachm(a,b)^2 = rho^2 EXACTLY (attained at a and b only: every corner of the short arc has distance^2 to m at most {} < rho^2, exact;", short_max);
        out!("  along an edge the distance from m is convex, so every other point of the short arc is strictly inside the open disc). The arc is inside the CLOSED disc but meets the circle at a, b: ADMISSIBLE (reachm = rho)");
    } else if sp.red_edge.is_none() { assert!(ab2 <= &g.g_hi * &g.g_hi); } else {
        let two_rho = q(2) * &g.rho_hi;
        assert!(ab2 <= &two_rho * &two_rho, "drawn pair longer than 2 rho_hi");
        out!("  drawn pair: |a-b| in [g_lo, 2 rho_hi] (exact), so |a-b| - g_mid <= {:.6} = {:.3}% of rho", f(&(sqrt_up(&ab2) - &g.g_lo)), 100.0 * f(&(sqrt_up(&ab2) - &g.g_lo)) / f(&g.rho_lo));
    }
    out!("red pair (exact): a = ({}, {}) on edge {ei}, b = ({}, {}) on edge {ej}", a.0, a.1, b.0, b.1);
    out!("  m = ({}, {}); |a-b|^2 = {}; reachm(a,b)^2 = {} >= rho_hi^2 (exact): ADMISSIBLE{}", m.0, m.1, ab2, r2,
        if sp.red_edge.is_none() && sp.red.is_none() { "; |a-b|^2 in [g_lo^2, g_hi^2]: realises g_mid within the enclosure" } else { "" });
    out!("  approx: a = ({:.6}, {:.6}), b = ({:.6}, {:.6}), |a-b| ~ {:.6}", f(&a.0), f(&a.1), f(&b.0), f(&b.1), f(&ab2).sqrt());
    let dm = sqrt_down(&bd2(&v, &m));
    out!("  distance from m to the curve >= {:.9} (exact depth, rounded down); so the disc of radius rho about m reaches at most {:.6} = {:.4}% of rho_lo beyond the curve{}",
        f(&dm), f(&(&g.rho_hi - &dm)).max(0.0), 100.0 * f(&(&g.rho_hi - &dm)).max(0.0) / f(&g.rho_lo), if dm >= g.rho_hi { " (it lies inside)" } else { "" });
    assert!(big.side2.clone() * q(2) >= &g.g_hi * &g.g_hi, "S >= g_mid / sqrt 2 not established");
    out!("S^2 >= g_hi^2 / 2 (exact): S >= g_mid / sqrt 2 holds; S / g_mid >= {:.6}", f(&(&s_lo / &g.g_hi)));

    // the tip x on the short arc (the arc whose corner maximum is smaller)
    let tip = if sp.tip {
        let (fw, bw) = arc_maxima(&v, ei, ej, &m);
        let fwd = fw <= bw;
        let mut ks = vec![];
        let mut k = if fwd { (ei + 1) % n } else { ei };
        loop { ks.push(k); if fwd { if k == ej { break } k = (k + 1) % n } else { if k == (ej + 1) % n { break } k = (k + n - 1) % n } }
        let x = ks.iter().copied().max_by(|p, r| d2(&v[*p], &m).cmp(&d2(&v[*r], &m))).unwrap();
        let rho_lo2 = &g.rho_lo * &g.rho_lo;
        let others: Vec<usize> = ks.iter().copied().filter(|k| *k != x && d2(&v[*k], &m) >= rho_lo2).collect();
        let h = &ab2 / q(4);
        out!("short arc: {} corners; farthest from m is vertex {x} = ({}, {}) at |x-m|^2 = {}; every other corner and a, b at distance^2 < rho_lo^2 (exact): {}",
            ks.len(), v[x].0, v[x].1, d2(&v[x], &m), others.is_empty() && h < rho_lo2);
        out!("  so the short arc leaves the open disc of radius rho about m only near the tip x (the distance from m along an edge is convex: it exceeds rho_lo only on the two edges at x)");
        Some(v[x].clone())
    } else { None };

    // grey pair
    let (ap, bp, gi, gs, gj, gt) = match &sp.grey {
        Grey::Points(i, s, j, t) => (point(&v, *i, s), point(&v, *j, t), *i, s.clone(), *j, t.clone()),
        Grey::AtVertex(k, fa, fb) => {
            let i = (k + n - 1) % n;
            let s = Q::one() - fa;
            (point(&v, i, &s), point(&v, *k, fb), i, s, *k, fb.clone())
        }
    };
    assert!(gs >= Q::zero() && gs <= Q::one() && gt >= Q::zero() && gt <= Q::one());
    let apbp2 = d2(&ap, &bp);
    let gr2 = reachm2(&v, gi, &gs, gj, &gt);
    let rho_lo2 = &g.rho_lo * &g.rho_lo;
    assert!(apbp2 < &g.g_lo * &g.g_lo, "grey pair not closer than g_lo");
    assert!(gr2 < rho_lo2, "grey pair admissible?");
    let mp = mid(&ap, &bp);
    out!("grey pair (exact): a' = ({}, {}) on edge {gi}, b' = ({}, {}) on edge {gj}", ap.0, ap.1, bp.0, bp.1);
    out!("  |a'-b'|^2 = {} < g_lo^2 (exact; |a'-b'| ~ {:.6}); reachm(a',b')^2 = {} < rho_lo^2 (exact): one arc stays in the open disc about m', NOT admissible",
        apbp2, f(&apbp2).sqrt(), gr2);

    // the blue disc
    let vf: Vec<(f64, f64)> = v.iter().map(pf).collect();
    let r2_want = &g.lo2 * (Q::one() - rat(1, 10000));
    let (cen, d2c) = if let Some((r, c)) = &sp.rho_exact { (c.clone(), r * r) } else { match &sp.disc_hint {
        Some(hs) => {
            // floating point proposes deep points near each hint; each is checked exactly; the
            // admissible one farthest from m is drawn (so the blue disc is apart from the red one)
            let mut best: Option<(f64, Pt, Q)> = None;
            for h in hs {
                let h = deep_near(&vf, h.clone(), 0.3);
                let p: Pt = (rq(h.0, 1_000_000), rq(h.1, 1_000_000));
                if !inside(&v, &p) { continue }
                let dd = bd2(&v, &p);
                if dd < r2_want { continue }
                let dist = f(&d2(&p, &m));
                if best.as_ref().map_or(true, |b| dist > b.0) { best = Some((dist, p, dd)); }
            }
            let (_, p, dd) = best.expect("no hint gave a centre with depth^2 >= rho_lo^2 (1 - 1e-4)");
            (p, dd)
        }
        None => witness_depth(&v, &v, &r2_want, &vf).expect("deep centre"),
    } };
    assert!(inside(&v, &cen) && bd2(&v, &cen) == d2c && d2c >= r2_want);
    let rdraw = sqrt_down(&d2c);
    out!("blue disc: centre ({}, {}), exact depth^2 = {} >= rho_lo^2 (1 - 10^-4) (checked); drawn radius {:.9}", cen.0, cen.1, d2c, f(&rdraw));
    out!("CAPTION rho ~ {:.4}, g_mid ~ {:.4}, S ~ {:.4}, |a'-b'| ~ {:.4}", f(&g.rho_lo), f(&g.g_hi), f(&s_lo), f(&apbp2).sqrt());
    out!("drawn in floating point from the exact data above (coordinates rounded to 1e-4); label positions chosen in floating point");
    Res { v, big, nsq: sq.squares.len(), s_lo, s_hi, g, cen, rdraw, a, b, m, ap, bp, mp, tip, txt }
}

// ------------------------------------------------------------ drawing

type P2 = (f64, f64);
fn dseg(p: P2, a: P2, b: P2) -> f64 {
    let (ux, uy) = (b.0 - a.0, b.1 - a.1);
    let l = ux * ux + uy * uy;
    let t = if l == 0.0 { 0.0 } else { (((p.0 - a.0) * ux + (p.1 - a.1) * uy) / l).clamp(0.0, 1.0) };
    ((p.0 - a.0 - t * ux).powi(2) + (p.1 - a.1 - t * uy).powi(2)).sqrt()
}

struct Scene { segs: Vec<(P2, P2)>, circles: Vec<(P2, f64)>, dots: Vec<P2>, placed: Vec<(P2, f64)> }
impl Scene {
    fn clear(&self, p: P2) -> f64 {
        let mut d = f64::MAX;
        for (a, b) in &self.segs { d = d.min(dseg(p, *a, *b)); }
        for (c, r) in &self.circles { d = d.min((((p.0 - c.0).powi(2) + (p.1 - c.1).powi(2)).sqrt() - r).abs()); }
        for c in &self.dots { d = d.min(((p.0 - c.0).powi(2) + (p.1 - c.1).powi(2)).sqrt()); }
        for (c, r) in &self.placed { d = d.min(((p.0 - c.0).powi(2) + (p.1 - c.1).powi(2)).sqrt() - r); }
        d
    }
    /// Best free spot near `anchor` (distance between rmin and rmax); returns position.
    fn place(&mut self, anchor: P2, rmin: f64, rmax: f64, size: f64) -> P2 {
        let mut best = (f64::MIN, anchor);
        for ri in 0..=6 {
            let r = rmin + (rmax - rmin) * ri as f64 / 6.0;
            for k in 0..48 {
                let th = k as f64 * std::f64::consts::PI / 24.0;
                let p = (anchor.0 + r * th.cos(), anchor.1 + r * th.sin());
                let c = self.clear(p).min(2.0 * size) - 0.15 * (r - rmin);
                if c > best.0 { best = (c, p); }
            }
        }
        self.placed.push((best.1, size));
        best.1
    }
}

struct Lab { pos: P2, text_tex: &'static str, text_svg: &'static str, col: &'static str }

fn draw(sp: &Spec, r: &Res, dir: &str) {
    let vf: Vec<P2> = r.v.iter().map(pf).collect();
    let n = vf.len();
    let rho = f(&r.g.rho_lo);
    let (a, b, m, ap, bp, mp) = (pf(&r.a), pf(&r.b), pf(&r.m), pf(&r.ap), pf(&r.bp), pf(&r.mp));
    let cen = pf(&r.cen);
    let rd = f(&r.rdraw);
    let sqc: Vec<P2> = r.big.corners.iter().map(pf).collect();
    let tip = r.tip.as_ref().map(pf);
    let s = sp.scale; // cm per unit
    let u = |cm: f64| cm / s; // cm -> units
    let mut sc = Scene { segs: vec![], circles: vec![], dots: vec![], placed: vec![] };
    for i in 0..n { sc.segs.push((vf[i], vf[(i + 1) % n])); }
    for i in 0..4 { sc.segs.push((sqc[i], sqc[(i + 1) % 4])); }
    sc.segs.push((a, b)); sc.segs.push((ap, bp));
    sc.circles.push((cen, rd)); sc.circles.push((m, rho)); sc.circles.push((mp, rho));
    sc.dots.extend([a, b, m, ap, bp, mp]);
    if let Some(x) = tip { sc.dots.push(x); }
    // the radius line of the blue disc: direction with the most room
    let mut best = (f64::MIN, 0.0);
    for k in 0..36 {
        let th = k as f64 * std::f64::consts::PI / 18.0;
        let e = (cen.0 + rd * th.cos(), cen.1 + rd * th.sin());
        let mut c = f64::MAX;
        for t in 1..10 { let p = (cen.0 + (e.0 - cen.0) * t as f64 / 10.0, cen.1 + (e.1 - cen.1) * t as f64 / 10.0);
            let mut sc2 = Scene { segs: sc.segs.clone(), circles: sc.circles.iter().skip(1).cloned().collect(), dots: sc.dots.clone(), placed: vec![] };
            sc2.segs.truncate(sc.segs.len());
            c = c.min(sc2.clear(p)); }
        if c > best.0 { best = (c, th); }
    }
    let th = best.1;
    let rend = (cen.0 + rd * th.cos(), cen.1 + rd * th.sin());
    sc.segs.push((cen, rend));
    sc.dots.push(cen);
    let ls = u(0.17);
    let mut labs: Vec<Lab> = vec![];
    // red labels first (most important), then grey, rho, S
    let pa = sc.place(a, u(0.3), u(0.6), ls); labs.push(Lab { pos: pa, text_tex: "$a$", text_svg: "a", col: "pairC" });
    let pb = sc.place(b, u(0.3), u(0.6), ls); labs.push(Lab { pos: pb, text_tex: "$b$", text_svg: "b", col: "pairC" });
    let ep = sp.name == "endpoint";
    if !ep { let pm = sc.place(m, u(0.25), u(0.55), ls); labs.push(Lab { pos: pm, text_tex: "$m$", text_svg: "m", col: "pairC" }); }
    if let Some(x) = tip { let px = sc.place(x, u(0.28), u(0.55), ls); labs.push(Lab { pos: px, text_tex: "$x$", text_svg: "x", col: "pairC" }); }
    let pap = sc.place(ap, u(0.3), u(0.6), ls * 1.2); labs.push(Lab { pos: pap, text_tex: "$a'$", text_svg: "a′", col: "greyC" });
    let pbp = sc.place(bp, u(0.3), u(0.6), ls * 1.2); labs.push(Lab { pos: pbp, text_tex: "$b'$", text_svg: "b′", col: "greyC" });
    let rm = ((cen.0 + rend.0) / 2.0, (cen.1 + rend.1) / 2.0);
    let prho = sc.place(rm, u(0.22), u(0.45), ls); labs.push(Lab { pos: prho, text_tex: "$\\rho$", text_svg: "ρ", col: "discC" });
    // S: next to the middle of a side of the square, on either side
    let mut best_s = (f64::MIN, (0.0, 0.0));
    for i in 0..4 {
        let (p, q2) = (sqc[i], sqc[(i + 1) % 4]);
        let mm = ((p.0 + q2.0) / 2.0, (p.1 + q2.1) / 2.0);
        let (dx, dy) = (q2.0 - p.0, q2.1 - p.1);
        let l = (dx * dx + dy * dy).sqrt();
        for sgn in [-1.0, 1.0] { for along in [-0.3, -0.15, 0.0, 0.15, 0.3] { for off in [0.3, 0.42, 0.55] {
            let c = (mm.0 + along * dx + sgn * u(off) * (-dy / l), mm.1 + along * dy + sgn * u(off) * (dx / l));
            let cl = sc.clear(c).min(2.0 * ls) - 0.02 * along.abs() - 0.1 * u(off);
            if cl > best_s.0 { best_s = (cl, c); }
        }}}
    }
    sc.placed.push((best_s.1, ls)); labs.push(Lab { pos: best_s.1, text_tex: "$S$", text_svg: "S", col: "squareC" });
    for l in &labs {
        let mut sc2 = Scene { segs: sc.segs.clone(), circles: sc.circles.clone(), dots: sc.dots.clone(), placed: sc.placed.iter().filter(|p| p.0 != l.pos).cloned().collect() };
        let c = sc2.clear(l.pos);
        sc2.placed.clear();
        println!("  label {:>4}: at ({:.3}, {:.3}), clearance {:.3} cm (label half-size about {:.2} cm)", l.text_svg, l.pos.0, l.pos.1, c * s, ls * s);
    }

    // bounding box
    let mut pts: Vec<P2> = vf.clone();
    for (c, rr) in [(cen, rd), (m, rho), (mp, rho)] { pts.push((c.0 - rr, c.1 - rr)); pts.push((c.0 + rr, c.1 + rr)); }
    pts.extend(sqc.iter().copied());
    for l in &labs { pts.push((l.pos.0 - ls, l.pos.1 - ls)); pts.push((l.pos.0 + ls, l.pos.1 + ls)); }
    let (x0, x1) = pts.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.0), m.1.max(p.0)));
    let (y0, y1) = pts.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
    let width_cm = (x1 - x0) * s;
    let legend = legend_lines(sp, r);

    // ---- TikZ
    let mut t = String::new();
    let c2 = |p: P2| format!("({:.4},{:.4})", p.0, p.1);
    writeln!(t, "% figure {} written by figmid (code/rust/src/bin/figmid.rs); certified numbers in {}.txt", sp.name, sp.name).unwrap();
    writeln!(t, "\\documentclass[tikz,border=6pt]{{standalone}}\n\\usepackage{{amsmath}}").unwrap();
    writeln!(t, "\\definecolor{{discC}}{{HTML}}{{2A7DE1}}\\definecolor{{squareC}}{{HTML}}{{2E8B57}}\\definecolor{{pairC}}{{HTML}}{{D1342F}}\\definecolor{{greyC}}{{HTML}}{{808080}}").unwrap();
    writeln!(t, "\\begin{{document}}\n\\begin{{tikzpicture}}[scale={s},line cap=round,line join=round]").unwrap();
    writeln!(t, "% the curve, first").unwrap();
    writeln!(t, "\\draw[line width=1.1pt] {} -- cycle;", vf.iter().map(|p| c2(*p)).collect::<Vec<_>>().join(" -- ")).unwrap();
    writeln!(t, "% largest disc (outline only) and its radius").unwrap();
    writeln!(t, "\\draw[discC,line width=0.8pt] {} circle ({:.4});", c2(cen), rd).unwrap();
    writeln!(t, "\\draw[discC,line width=0.6pt] {} -- {};", c2(cen), c2(rend)).unwrap();
    writeln!(t, "% largest inscribed square").unwrap();
    writeln!(t, "\\draw[squareC,line width=1.1pt] {} -- cycle;", sqc.iter().map(|p| c2(*p)).collect::<Vec<_>>().join(" -- ")).unwrap();
    writeln!(t, "% pair that does not count").unwrap();
    writeln!(t, "\\draw[greyC,dashed,line width=0.6pt] {} circle ({:.4});", c2(mp), rho).unwrap();
    writeln!(t, "\\draw[greyC,line width=1.1pt] {} -- {};", c2(ap), c2(bp)).unwrap();
    writeln!(t, "% admissible pair realising g_mid").unwrap();
    writeln!(t, "\\draw[pairC,dashed,line width=0.7pt] {} circle ({:.4});", c2(m), rho).unwrap();
    writeln!(t, "\\draw[pairC,line width=1.1pt] {} -- {};", c2(a), c2(b)).unwrap();
    writeln!(t, "% dots on top (radii given in pt, converted to picture units)").unwrap();
    let pt = |x: f64| format!("{:.4}", x * 0.03515 / s);
    writeln!(t, "\\fill[discC] {} circle ({});", c2(cen), pt(1.3)).unwrap();
    if ep {
        writeln!(t, "\\fill[greyC] {} circle ({}) {} circle ({});", c2(ap), pt(1.8), c2(bp), pt(1.8)).unwrap();
        writeln!(t, "\\fill[pairC] {} circle ({}) {} circle ({});", c2(a), pt(1.8), c2(b), pt(1.8)).unwrap();
    } else {
    writeln!(t, "\\fill[greyC] {} circle ({}) {} circle ({}); \\fill[greyC] {} circle ({});", c2(ap), pt(1.8), c2(bp), pt(1.8), c2(mp), pt(1.2)).unwrap();
    writeln!(t, "\\fill[pairC] {} circle ({}) {} circle ({}); \\fill[pairC] {} circle ({});", c2(a), pt(1.8), c2(b), pt(1.8), c2(m), pt(1.3)).unwrap();
    }
    if let Some(x) = tip { writeln!(t, "\\fill[pairC] {} circle ({});", c2(x), pt(1.8)).unwrap(); }
    writeln!(t, "% labels, in free space").unwrap();
    for l in &labs { writeln!(t, "\\node[{},font=\\small,inner sep=0pt] at {} {{{}}};", l.col, c2(l.pos), l.text_tex).unwrap(); }
    let tw = width_cm.max(9.0) - 0.2;
    writeln!(t, "\\node[anchor=north west,text width={tw:.2}cm,font=\\footnotesize,align=left] at ({:.4},{:.4}) {{%", x0, y0 - u(0.35)).unwrap();
    let samples = [
        "\\tikz[baseline=-0.6ex]{\\draw[line width=1.1pt] (0,0)--(0.45,0);}",
        "\\tikz[baseline=-0.6ex]{\\draw[discC,line width=0.8pt] (0,0)--(0.45,0);}",
        "\\tikz[baseline=-0.6ex]{\\draw[pairC,line width=1.1pt] (0,0)--(0.45,0);\\fill[pairC] (0,0) circle (1.6pt) (0.45,0) circle (1.6pt);}",
        "\\tikz[baseline=-0.6ex]{\\draw[greyC,line width=1.1pt] (0,0)--(0.45,0);\\fill[greyC] (0,0) circle (1.6pt) (0.45,0) circle (1.6pt);}",
        "\\tikz[baseline=-0.6ex]{\\draw[squareC,line width=1.1pt] (0,0)--(0.45,0);}",
    ];
    let mut lines = vec![];
    for (i, (tex, _)) in legend.iter().enumerate() {
        if i < 5 { lines.push(format!("{} {}", samples[i], tex)); } else { lines.push(tex.clone()); }
    }
    writeln!(t, "{}}};", lines.join("\\\\\n")).unwrap();
    writeln!(t, "\\end{{tikzpicture}}\n\\end{{document}}").unwrap();
    std::fs::write(format!("{dir}/{}.tex", sp.name), t).unwrap();

    // ---- SVG
    let k = s * 40.0; // px per unit
    let pad = 12.0;
    let wd = (x1 - x0) * k + 2.0 * pad;
    let wd = wd.max(9.0 * 40.0 + 2.0 * pad);
    let tx = |x: f64| (x - x0) * k + pad;
    let ty = |y: f64| (y1 - y) * k + pad;
    let p2 = |p: P2| format!("{:.2},{:.2}", tx(p.0), ty(p.1));
    let lw = 1.1 * 40.0 / 28.35; // 1.1pt in px at 40 px/cm
    let mut wrapped: Vec<(Option<usize>, String)> = vec![];
    let maxc = ((wd - 2.0 * pad - 40.0) / 6.6) as usize;
    for (i, (_, txt)) in legend.iter().enumerate() {
        let mut line = String::new();
        let mut first = true;
        for w in txt.split(' ') {
            if line.chars().count() + w.chars().count() + 1 > maxc { wrapped.push((if first && i < 5 { Some(i) } else { None }, line.clone())); line.clear(); first = false; }
            if !line.is_empty() { line.push(' '); }
            line.push_str(w);
        }
        wrapped.push((if first && i < 5 { Some(i) } else { None }, line));
    }
    let ht = (y1 - y0) * k + 2.0 * pad + 18.0 * wrapped.len() as f64 + 12.0;
    let mut g = String::new();
    writeln!(g, r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {wd:.0} {ht:.0}" width="{:.0}" height="{:.0}" font-family="Times New Roman, serif">"##, 2.0 * wd, 2.0 * ht).unwrap();
    writeln!(g, r##"<rect width="100%" height="100%" fill="white"/>"##).unwrap();
    writeln!(g, r##"<polygon points="{}" fill="none" stroke="black" stroke-width="{lw:.2}" stroke-linejoin="round"/>"##, vf.iter().map(|p| p2(*p)).collect::<Vec<_>>().join(" ")).unwrap();
    writeln!(g, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#2A7DE1" stroke-width="{:.2}"/>"##, tx(cen.0), ty(cen.1), rd * k, lw * 0.73).unwrap();
    writeln!(g, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#2A7DE1" stroke-width="{:.2}"/>"##, tx(cen.0), ty(cen.1), tx(rend.0), ty(rend.1), lw * 0.55).unwrap();
    writeln!(g, r##"<polygon points="{}" fill="none" stroke="#2E8B57" stroke-width="{lw:.2}" stroke-linejoin="round"/>"##, sqc.iter().map(|p| p2(*p)).collect::<Vec<_>>().join(" ")).unwrap();
    writeln!(g, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#808080" stroke-width="{:.2}" stroke-dasharray="5 4"/>"##, tx(mp.0), ty(mp.1), rho * k, lw * 0.55).unwrap();
    writeln!(g, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#808080" stroke-width="{lw:.2}" stroke-linecap="round"/>"##, tx(ap.0), ty(ap.1), tx(bp.0), ty(bp.1)).unwrap();
    writeln!(g, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#D1342F" stroke-width="{:.2}" stroke-dasharray="5 4"/>"##, tx(m.0), ty(m.1), rho * k, lw * 0.64).unwrap();
    writeln!(g, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#D1342F" stroke-width="{lw:.2}" stroke-linecap="round"/>"##, tx(a.0), ty(a.1), tx(b.0), ty(b.1)).unwrap();
    let dot = |g: &mut String, p: P2, rr: f64, col: &str| { writeln!(g, r##"<circle cx="{:.2}" cy="{:.2}" r="{rr:.2}" fill="{col}"/>"##, tx(p.0), ty(p.1)).unwrap(); };
    dot(&mut g, cen, 2.0, "#2A7DE1");
    dot(&mut g, ap, 2.6, "#808080"); dot(&mut g, bp, 2.6, "#808080"); if !ep { dot(&mut g, mp, 1.8, "#808080"); }
    dot(&mut g, a, 2.6, "#D1342F"); dot(&mut g, b, 2.6, "#D1342F"); if !ep { dot(&mut g, m, 2.0, "#D1342F"); }
    if let Some(x) = tip { dot(&mut g, x, 2.6, "#D1342F"); }
    for l in &labs {
        let col = match l.col { "pairC" => "#D1342F", "greyC" => "#808080", "discC" => "#2A7DE1", _ => "#2E8B57" };
        writeln!(g, r##"<text x="{:.2}" y="{:.2}" font-size="13" font-style="italic" fill="{col}" text-anchor="middle" dominant-baseline="central">{}</text>"##, tx(l.pos.0), ty(l.pos.1), l.text_svg).unwrap();
    }
    let mut ly = (y1 - y0) * k + 2.0 * pad + 14.0;
    for (smp, line) in &wrapped {
        let x = pad + 30.0;
        if let Some(i) = smp {
            let col = ["#000000", "#2A7DE1", "#D1342F", "#808080", "#2E8B57"][*i];
            writeln!(g, r##"<line x1="{:.1}" y1="{ly:.1}" x2="{:.1}" y2="{ly:.1}" stroke="{col}" stroke-width="{lw:.2}"/>"##, pad + 2.0, pad + 20.0).unwrap();
            if *i == 2 || *i == 3 { for xx in [pad + 2.0, pad + 20.0] { writeln!(g, r##"<circle cx="{xx:.1}" cy="{ly:.1}" r="2.4" fill="{col}"/>"##).unwrap(); } }
        }
        writeln!(g, r##"<text x="{x:.1}" y="{ly:.1}" font-size="12" fill="black" dominant-baseline="central">{}</text>"##, line.replace('&', "&amp;").replace('<', "&lt;")).unwrap();
        ly += 18.0;
    }
    writeln!(g, "</svg>").unwrap();
    std::fs::write(format!("{dir}/{}.svg", sp.name), g).unwrap();
}

/// (TeX, plain text) per legend line: disc, red pair, grey pair, square, [extra].
fn legend_lines(sp: &Spec, r: &Res) -> Vec<(String, String)> {
    let rho = f(&r.g.rho_lo);
    let g = f(&r.g.g_hi);
    let sl = f(&r.s_lo);
    let gp = f(&d2(&r.ap, &r.bp)).sqrt();
    let gab = f(&d2(&r.a, &r.b)).sqrt();
    let nv = r.v.len();
    let curve = if sp.name == "noneck_ramp" {
        (format!("The curve (a polygon with {nv} vertices). The body narrows to the right, so $a,b$ is the only vertical cross-section of width exactly $2\\rho$."),
         format!("The curve (a polygon with {nv} vertices). The body narrows to the right, so a, b is the only vertical cross-section of width exactly 2ρ."))
    } else { (format!("The curve (a polygon with {nv} vertices)."), format!("The curve (a polygon with {nv} vertices).")) };
    let mut out = legend_body(sp, r, rho, g, sl, gp, gab, rp(sp, r, rho));
    out.insert(0, curve);
    out
}

fn rp(_sp: &Spec, r: &Res, rho: f64) -> f64 { (100.0 * f(&(&r.g.rho_hi - &sqrt_down(&bd2(&r.v, &r.m)))) / rho).max(0.0) }

#[allow(clippy::too_many_arguments)]
fn legend_body(sp: &Spec, r: &Res, rho: f64, g: f64, sl: f64, gp: f64, gab: f64, pr: f64) -> Vec<(String, String)> {
    let _pr0 = (100.0 * f(&(&r.g.rho_hi - &sqrt_down(&bd2(&r.v, &r.m)))) / rho).max(0.0);
    match sp.name {
        "neck" => vec![
            (format!("The largest disc inside the curve, radius $\\rho\\approx{rho:.3}$."), format!("The largest disc inside the curve, radius ρ ≈ {rho:.3}.")),
            (format!("The pair $a,b$ with midpoint $m$. Both arcs from $a$ to $b$ leave the dashed disc of radius $\\rho$ about $m$, so the pair counts: it is a neck, and $g=|a-b|\\approx{g:.3}$."),
             format!("The pair a, b with midpoint m. Both arcs from a to b leave the dashed disc of radius ρ about m, so the pair counts: it is a neck, and g = |a − b| ≈ {g:.3}.")),
            (format!("The pair $a',b'$ is closer ($|a'-b'|\\approx{gp:.2}$), but the arc round the small chamber stays inside the dashed disc of radius $\\rho$ about its midpoint, so it does not count."),
             format!("The pair a′, b′ is closer (|a′ − b′| ≈ {gp:.2}), but the arc round the small chamber stays inside the dashed disc of radius ρ about its midpoint, so it does not count.")),
            (format!("The largest inscribed square, side $S\\approx{sl:.3}$. It lies in the other room: its corners only have to lie on the curve."),
             format!("The largest inscribed square, side S ≈ {sl:.3}. It lies in the other room: its corners only have to lie on the curve.")),
        ],
        "endpoint" => vec![
            (format!("The largest disc inside the curve, radius $\\rho\\approx{rho:.3}$."), format!("The largest disc inside the curve, radius ρ ≈ {rho:.3}.")),
            ("The pair $a,b$. Both arcs from $a$ to $b$ leave the dashed disc of radius $\\rho$ about $a$, so the pair counts for the endpoint gap, and $g_{\\mathrm{end}}=|a-b|\\approx2$.".to_string(),
             "The pair a, b. Both arcs from a to b leave the dashed disc of radius ρ about a, so the pair counts for the endpoint gap, and g_end = |a − b| ≈ 2.".to_string()),
            ("The pair $a',b'$ is closer, but the short arc between them stays inside the dashed disc of radius $\\rho$ about $a'$, so it does not count.".to_string(),
             "The pair a′, b′ is closer, but the short arc between them stays inside the dashed disc of radius ρ about a′, so it does not count.".to_string()),
            (format!("The largest inscribed square, side $S\\approx{sl:.3}$."), format!("The largest inscribed square, side S ≈ {sl:.3}.")),
        ],
        "ellipse" => vec![
            (format!("The largest disc inside the curve, radius $\\rho\\approx{rho:.3}$."), format!("The largest disc inside the curve, radius ρ ≈ {rho:.3}.")),
            (format!("The pair $a,b$ with midpoint $m$. The short arc from $a$ round the tip to $b$ leaves the dashed disc of radius $\\rho$ about $m$ only near the tip $x$. So the pair just counts, and $g=|a-b|\\approx{g:.3}$."),
             format!("The pair a, b with midpoint m. The short arc from a round the tip to b leaves the dashed disc of radius ρ about m only near the tip x. So the pair just counts, and g = |a − b| ≈ {g:.3}.")),
            (format!("For the closer pair $a',b'$ ($|a'-b'|\\approx{gp:.2}$) the other tip lies inside the dashed disc about its midpoint, so the short arc never leaves it and the pair does not count."),
             format!("For the closer pair a′, b′ (|a′ − b′| ≈ {gp:.2}) the other tip lies inside the dashed disc about its midpoint, so the short arc never leaves it and the pair does not count.")),
            (format!("The largest inscribed square, side $S\\approx{sl:.3}$."), format!("The largest inscribed square, side S ≈ {sl:.3}.")),
        ],
        "noneck" | "noneck_ramp" => vec![
            if sp.name == "noneck_ramp" { (format!("The largest disc inside the curve (the incircle of the triangle the body is cut from), radius $\\rho={}$ (exact).", r.g.rho_lo), format!("The largest disc inside the curve (the incircle of the triangle the body is cut from), radius ρ = {} (exact).", r.g.rho_lo)) } else {
            (format!("The largest disc inside the curve, radius $\\rho={}$ (exact).", r.g.rho_lo), format!("The largest disc inside the curve, radius ρ = {} (exact).", r.g.rho_lo)) },
            ("The pair $a,b$ with midpoint $m$, at distance exactly $2\\rho$. The arc from $a$ round the end to $b$ stays inside the dashed disc of radius $\\rho$ about $m$, but $a$ and $b$ themselves lie on the dashed circle, so the arc is not inside the open disc and the pair counts. Every pair at distance $2\\rho$ counts in this way, so $g\\le2\\rho$ always.".to_string(),
             "The pair a, b with midpoint m, at distance exactly 2ρ. The arc from a round the end to b stays inside the dashed disc of radius ρ about m, but a and b themselves lie on the dashed circle, so the arc is not inside the open disc and the pair counts. Every pair at distance 2ρ counts in this way, so g ≤ 2ρ always.".to_string()),
            (format!("A slightly closer pair $a',b'$ ($|a'-b'|\\approx{gp:.2}$): the arc between them lies strictly inside the dashed disc about its midpoint, so it does not count."),
             format!("A slightly closer pair a′, b′ (|a′ − b′| ≈ {gp:.2}): the arc between them lies strictly inside the dashed disc about its midpoint, so it does not count.")),
            (format!("The largest inscribed square, side $S\\approx{sl:.3}$."), format!("The largest inscribed square, side S ≈ {sl:.3}.")),
            (format!("For this polygon $g/\\rho\\in[{:.4},{:.4}]$ (certified).", f(&(&r.g.g_lo / &r.g.rho_hi)), f(&(&r.g.g_hi / &r.g.rho_lo))),
             format!("For this polygon g/ρ ∈ [{:.4}, {:.4}] (certified).", f(&(&r.g.g_lo / &r.g.rho_hi)), f(&(&r.g.g_hi / &r.g.rho_lo)))),
        ],
        _ => vec![
            (format!("A largest disc inside the curve, radius $\\rho\\approx{rho:.3}$. The band has width about $2\\rho$ all along, so this disc can slide along it."),
             format!("A largest disc inside the curve, radius ρ ≈ {rho:.3}. The band has width about 2ρ all along, so this disc can slide along it.")),
            (format!("The pair $a,b$ straight across the band, with midpoint $m$. The dashed disc of radius $\\rho$ about $m$ lies inside the curve and touches it only at $a$ and $b$ (to within {:.2}\\% of $\\rho$); both arcs leave it at once, so the pair counts, at distance $|a-b|\\approx{gab:.3}\\approx2\\rho$.", pr),
             format!("The pair a, b straight across the band, with midpoint m. The dashed disc of radius ρ about m lies inside the curve and touches it only at a and b (to within {:.2}% of ρ); both arcs leave it at once, so the pair counts, at distance |a − b| ≈ {gab:.3} ≈ 2ρ.", pr)),
            (format!("A closer pair $a',b'$ ($|a'-b'|\\approx{gp:.2}$): the short arc round the end stays inside the dashed disc about its midpoint, so it does not count. No pair closer than about $2\\rho$ counts."),
             format!("A closer pair a′, b′ (|a′ − b′| ≈ {gp:.2}): the short arc round the end stays inside the dashed disc about its midpoint, so it does not count. No pair closer than about 2ρ counts.")),
            (format!("The largest inscribed square, side $S\\approx{sl:.3}$; only its corners lie on the curve."), format!("The largest inscribed square, side S ≈ {sl:.3}; only its corners lie on the curve.")),
            (format!("So the curve has no neck: $g\\ge{:.4}\\,\\rho$ (certified), and always $g\\le2\\rho$.", f(&(&r.g.g_lo / &r.g.rho_hi))),
             format!("So the curve has no neck: g ≥ {:.4} ρ (certified), and always g ≤ 2ρ.", f(&(&r.g.g_lo / &r.g.rho_hi)))),
        ],
    }
}

fn specs() -> Vec<Spec> {
    let neck = "0,2;7,0;9,4;63/5,31/10;137/10,-3/10;96/5,8/5;243/10,1/5;113/5,43/10;25,17/5;263/10,53/10;249/10,33/5;45/2,28/5;24,103/10;94/5,83/10;139/10,10;62/5,69/10;9,6;6,10;1,9".to_string();
    let a_ell = rat(12, 5);
    let ell = ellipse_poly(&a_ell, 40);
    let band = band_poly(&q(2), 0.25, std::f64::consts::PI - 0.25, 10, 11, &rat(1, 1));
    // blunt band: a = (0,1), b = (0,-1); top and bottom edges on y = +-1 for x in [-l, 0]; a flat cap on the
    // right inside the unit disc about (0,0); a tapered left end with tip (-l - tl, yt)
    let env = |k: &str, d: &str| std::env::var(k).unwrap_or(d.to_string()).parse::<Q>().unwrap();
    let (l, tl, yt) = (env("FIGMID_L", "8/5"), env("FIGMID_T", "4/5"), env("FIGMID_YT", "0"));
    let bx = env("FIGMID_BX", "-11/10");
    let mut bl: Vec<Pt> = vec![(q(0), q(-1))];
    // the cap: an arc through a and b of a circle of radius R = FIGMID_CAPR > 1 centred at (-c, 0), c^2 = R^2 - 1
    // (FIGMID_CAPC = c must make this exact, default c = 5/12, R = 13/12); it lies inside the unit disc about m.
    // FIGMID_CAPC = 0 gives the earlier cap: a half circle of radius FIGMID_RCAP about m.
    let rcap = env("FIGMID_RCAP", "49/50");
    let (capc, capr) = (env("FIGMID_CAPC", "5/12"), env("FIGMID_CAPR", "13/12"));
    let flat = capc != q(0);
    if flat { assert!(&capr * &capr == &capc * &capc + q(1), "FIGMID_CAPR^2 must equal FIGMID_CAPC^2 + 1"); }
    let th0 = if flat { (1.0 / f(&capr)).asin().to_degrees() } else { 90.0 };
    let ncap = 33usize;
    for k in 1..=ncap {
        let deg = -th0 + 2.0 * th0 * k as f64 / (ncap + 1) as f64 + 0.6 * (1.7 * k as f64).sin() * th0 / 90.0;
        let u = unit(deg.to_radians(), 100000);
        if flat { bl.push((&capr * &u.0 - &capc, &capr * &u.1)); } else { bl.push((&rcap * &u.0, &rcap * &u.1)); }
    }
    bl.extend([(q(0), q(1)), (-l.clone(), q(1)), (-&l - &tl, yt), (-l.clone(), q(-1))]);
    let blunt = ptxt(&bl);
    // ramp: triangle (-1,-2), (5/3,0), (-1,2) with the apex replaced by a nose about m = (1/3, 0)
    // the left end: tangent lines u.x = 1 to the incircle, from the upper side (u = (3/5, 4/5)) round to the lower side
    let mut tang: Vec<Pt> = vec![(rat(3, 5), rat(4, 5))];
    for deg in [95.0f64, 137.0, 180.0, 223.0, 265.0] { tang.push(unit(deg.to_radians(), 1000)); }
    tang.push((rat(3, 5), rat(-4, 5)));
    let meet = |u: &Pt, w: &Pt| -> Pt { let det = &u.0 * &w.1 - &u.1 * &w.0; ((&w.1 - &u.1) / &det, (&u.0 - &w.0) / &det) };
    let chain: Vec<Pt> = (0..tang.len() - 1).map(|k| meet(&tang[k], &tang[k + 1])).collect();
    let (p_up, p_low) = (chain[0].clone(), chain[chain.len() - 1].clone());
    let mut rp: Vec<Pt> = vec![p_low.clone(), (q(1), rat(-1, 2))];
    let rn = env("FIGMID_RNOSE", "4/5");
    for deg in [-26.0f64, -13.0, 1.0, 14.0, 27.0] { let u = unit(deg.to_radians(), 1000); rp.push((rat(1, 3) + &rn * &u.0, &rn * &u.1)); }
    rp.extend([(q(1), rat(1, 2)), p_up.clone()]);
    for c in &chain[1..chain.len() - 1] { rp.push(c.clone()); }
    let ia = rp.iter().position(|p| *p == (q(1), rat(1, 2))).unwrap();
    let ta = (q(1) - rat(1, 3)) / (q(1) - &p_up.0);
    let tb = (rat(1, 3) - &p_low.0) / (q(1) - &p_low.0);
    let (gta, gtb) = ((q(1) - rat(3, 5)) / (q(1) - &p_up.0), (rat(3, 5) - &p_low.0) / (q(1) - &p_low.0));
    let ramp = ptxt(&rp);
    let hints: Vec<(f64, f64)> = (0..60).map(|k| { let a = 0.3 + 2.54 * k as f64 / 59.0; (3.0 * a.cos(), 3.0 * a.sin()) }).collect();
    vec![
        Spec { name: "neck", title: "a neck; the largest square in the other room", poly: neck, general: true,
            grey: Grey::Points(7, Q::zero(), 11, Q::zero()), disc_hint: None, scale: 0.42, tip: false, eps: rat(1, 1000), note: String::new(), red_edge: None, red: None, rho_exact: None, tri: None },
        Spec { name: "ellipse", title: "no neck: the limit is set by a sharp turn", poly: ell, general: true,
            grey: Grey::Points(16, Q::zero(), 24, Q::zero()), disc_hint: None, scale: 2.3, tip: true, eps: rat(1, 1000),
            note: "polygon: 40 rational points ON the ellipse x^2/(12/5)^2 + y^2 = 1 (semi-axes 2.4 and 1), angles jittered so that no two sides are parallel; all numbers below are for the POLYGON. For the true ellipse (by formula, not certified here): rho = 1, the symmetric pair at x = 1.4 gives |a-b| = 2 sqrt(1 - 1.4^2/2.4^2) = 1.6245, largest square side 2/sqrt(1 + 1/2.4^2) = 1.8462.".to_string(), red_edge: None, red: None, rho_exact: None, tri: None },
        Spec { name: "noneck", title: "a pair at distance exactly 2 rho counts although its arc stays inside the closed disc (band with a cap)", poly: blunt, general: false,
            grey: Grey::Points(26, Q::zero(), 8, Q::zero()), disc_hint: None, scale: 2.2, tip: false, eps: rat(1, 1000),
            note: "polygon: inside the strip |y| <= 1; top and bottom edges on y = 1 and y = -1 for x in [-8/5, 0] (length 8/5 < 2, so no square of side 2 slides along them); the right end is a polygonal arc through a and b: 33 rational points (angles jittered) on the circle of radius 13/12 about (-5/12, 0), which passes through a = (0,1) and b = (0,-1); the points are strictly inside the unit disc about m = (0,0) (default cap; see FIGMID_CAPC); the left end is a short point at (-12/5, 0).".to_string(),
            red_edge: None, red: Some((33, Q::one(), 0, Q::zero())), rho_exact: Some((Q::one(), (bx, Q::zero()))), tri: None },
        Spec { name: "noneck_ramp", title: "a ramp: the pair at distance exactly 2 rho counts although its arc stays inside the closed disc", poly: ramp, general: true,
            grey: Grey::Points(ia, gta, 0, gtb), disc_hint: None, scale: 2.2, tip: false, eps: rat(1, 1000),
            note: "polygon: the isosceles triangle (-1,-2), (5/3,0), (-1,2) (sides 3x +- 4y = 5 and x = -1, tan of the half-angle 3/4, incircle radius 1 about (0,0)) with the apex cut off at (1, +-1/2) and replaced by 5 rational points at distance 4/5 from m = (1/3, 0), and the two left corners replaced by a polygon circumscribed about the incircle (tangent at 5 rational unit vectors near 95, 137, 180, 223, 265 degrees), still inside the triangle; a, b = (1/3, +-1) are where the vertical width is exactly 2.".to_string(),
            red_edge: None, red: Some((ia, ta, 0, tb)), rho_exact: Some((Q::one(), (q(0), q(0)))),
            tri: Some([(q(-1), q(-2)), (rat(5, 3), q(0)), (q(-1), q(2))]) },
        Spec { name: "noneck_band", title: "no neck at all: g_mid = 2 rho up to eps", poly: band, general: true,
            grey: Grey::Points(12, Q::zero(), 16, Q::zero()), disc_hint: Some(hints), scale: 1.25, tip: false, eps: rat(1, 1000),
            note: "polygon: a bent band, inner and outer chains on circles of radii 2 and 4 at the same rational unit vectors (11 each; the outer ones turned by about 3e-4 rad so that no sides are parallel), closed at each end by 11 rational points on the half-circle of radius 1 about the end of the midline.".to_string(), red_edge: Some(8), red: None, rho_exact: None, tri: None },
    ]
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut which = "all".to_string();
    let mut dir = "results/figmid".to_string();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() { "--out" => { i += 1; dir = args[i].clone(); } x => which = x.to_string() }
        i += 1;
    }
    validation();
    std::fs::create_dir_all(&dir).unwrap();
    if which == "endpoint" || which == "all" { endpoint(&dir); }
    for sp in specs() {
        if which != "all" && which != sp.name { continue }
        let r = certify(&sp);
        std::fs::write(format!("{dir}/{}.txt", sp.name), &r.txt).unwrap();
        let _ = (r.nsq, &r.s_hi, &r.g.rho_hi);
        draw(&sp, &r, &dir);
        println!("wrote {dir}/{}.svg, .tex, .txt", sp.name);
    }
}

#[allow(dead_code)]
fn _unused(x: &Q) -> bool { x.is_positive() }

// ------------------------------------------------------------ the ENDPOINT gap (version-1 figure, new style)

/// reach(a, b)^2 measured from a: min over the two arcs of the largest |x - a|^2 (corners, and b).
fn reacha2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let h = d2(&a, &b);
    let (fw, bw) = arc_maxima(v, i, j, &a);
    fw.max(h.clone()).min(bw.max(h))
}

fn dec(x: &str) -> Q { x.trim_matches(|c: char| c == '(' || c == ')' || c == ',').parse::<f64>().map(|y| rq(y, 1_000_000_000)).expect("number") }

fn endpoint(dir: &str) {
    const POLY: &str = "0,2;7,0;9,4;13,3;18,1;21,6;17,12;12,7;9,6;6,10;1,9";
    let sp = Spec { name: "endpoint", title: "the ENDPOINT gap g of the version-1 11-gon", poly: POLY.to_string(), general: true,
        grey: Grey::Points(4, rat(9, 10), 5, rat(1, 10)), disc_hint: None, scale: 0.42, tip: false, eps: rat(1, 1000), note: String::new(),
        red_edge: None, red: None, rho_exact: None, tri: None };
    let mut txt = String::new();
    macro_rules! out { ($($t:tt)*) => {{ let l = format!($($t)*); println!("{l}"); txt.push_str(&l); txt.push('\n'); }} }
    out!("== figure endpoint: {}", sp.title);
    let v = parse_poly(POLY).unwrap();
    let n = v.len();
    out!("polygon ({n} vertices): {POLY}");
    assert!(is_simple(&v));
    let e: Vec<(Q, Q)> = (0..n).map(|i| (&v[(i + 1) % n].0 - &v[i].0, &v[(i + 1) % n].1 - &v[i].1)).collect();
    for i in 0..n { for j in i + 1..n { assert!(!(&e[i].0 * &e[j].1 - &e[i].1 * &e[j].0).is_zero()); }
        let k = (i + 1) % n; assert!(!(&e[i].0 * &e[k].0 + &e[i].1 * &e[k].1).is_zero()); }
    out!("simple, no two sides parallel, no right angle (exact)");
    let sq = inscribed_squares(&v);
    assert!(sq.families.is_empty());
    let big = sq.squares[0].clone();
    let (s_lo, s_hi) = (sqrt_down(&big.side2), sqrt_up(&big.side2));
    out!("inscribed squares: {} (complete list, no family; exact); largest side^2 = {} (exact), S in [{:.6}, {:.6}] (rounded outwards)", sq.squares.len(), big.side2, f(&s_lo) - 1e-6, f(&s_hi) + 1e-6);
    // the endpoint gap g from gapx (as figgap does), eps 1/100000
    let exe = std::env::current_exe().unwrap().with_file_name("gapx");
    let o = std::process::Command::new(&exe).args([POLY, "--name", "endpoint", "--eps", "1/100000"]).output().expect("run gapx");
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    assert!(o.status.success(), "gapx failed");
    let row: Vec<&str> = text.lines().find(|l| l.starts_with("ROW")).expect("ROW").split('\t').collect();
    let gline = text.lines().find(|l| l.starts_with("g <=")).unwrap().to_string();
    out!("gapx (eps 1/100000): {}", text.lines().find(|l| l.starts_with("inradius")).unwrap_or(""));
    out!("gapx: {gline}");
    let ulp = rat(1, 1_000_000_000);
    let (rho_lo, rho_hi) = (dec(row[5]) - &ulp, dec(row[6]) + &ulp);
    let (g_lo, g_hi) = (dec(row[7]) - &ulp, dec(row[8]) + &ulp);
    out!("rho in [{:.6}, {:.6}] and g in [{:.6}, {:.6}] (PROVED by gapx; its 9-decimal output widened by 1e-9, here rounded outwards to 6 decimals)",
        (f(&rho_lo) * 1e6).floor() / 1e6, (f(&rho_hi) * 1e6).ceil() / 1e6, (f(&g_lo) * 1e6).floor() / 1e6, (f(&g_hi) * 1e6).ceil() / 1e6);
    let w: Vec<&str> = gline.split_whitespace().collect();
    let ia = w.iter().position(|s| *s == "a").unwrap();
    let ib = w.iter().position(|s| *s == "b").unwrap();
    let ea: usize = w[ia + 6].trim_matches(',').parse().unwrap();
    let eb: usize = w[ib + 6].trim_matches(',').parse().unwrap();
    let (ax, ay, bx, by) = (dec(w[ia + 2]), dec(w[ia + 3]), dec(w[ib + 2]), dec(w[ib + 3]));
    let par = |k: usize, x: &Q, y: &Q| -> Q { let (p, r) = (&v[k], &v[(k + 1) % n]); let (dx, dy) = (&r.0 - &p.0, &r.1 - &p.1);
        ((x - &p.0) * &dx + (y - &p.1) * &dy) / (&dx * &dx + &dy * &dy) };
    let (sa, tb) = (par(ea, &ax, &ay), par(eb, &bx, &by));
    let (a, b) = (point(&v, ea, &sa), point(&v, eb, &tb));
    assert!(a == (ax.clone(), ay.clone()) && b == (bx.clone(), by.clone()), "gapx pair not on its edges exactly");
    let ra2 = reacha2(&v, ea, &sa, eb, &tb);
    let ab2 = d2(&a, &b);
    assert!(ra2 >= &rho_hi * &rho_hi && ab2 >= &g_lo * &g_lo && ab2 <= &g_hi * &g_hi);
    out!("red pair (exact): a = ({}, {}), b = ({}, {}); |a-b|^2 = {} (exact); reach from a: {} >= rho_hi^2 (exact): both arcs leave the disc of radius rho about a; realises g", a.0, a.1, b.0, b.1, ab2, ra2);
    // grey pair as in figgap: a' on (18,1)-(21,6), b' on (21,6)-(17,12)
    let (ap, bp) = (point(&v, 4, &rat(9, 10)), point(&v, 5, &rat(1, 10)));
    let apbp2 = d2(&ap, &bp);
    let gr2 = reacha2(&v, 4, &rat(9, 10), 5, &rat(1, 10));
    assert!(apbp2 < &g_lo * &g_lo && gr2 < &rho_lo * &rho_lo);
    out!("grey pair (exact): a' = ({}, {}), b' = ({}, {}); |a'-b'|^2 = {} < g_lo^2; reach from a' (short arc a' -> (21,6) -> b') ^2 = {} < rho_lo^2 (exact): NOT admissible", ap.0, ap.1, bp.0, bp.1, apbp2, gr2);
    // the blue disc
    let vf: Vec<(f64, f64)> = v.iter().map(pf).collect();
    let lo2 = &rho_lo * &rho_lo;
    let (cen, d2c) = witness_depth(&v, &v, &(&lo2 * (Q::one() - rat(1, 10000))), &vf).expect("centre");
    let rdraw = sqrt_down(&d2c);
    out!("blue disc: centre ({}, {}), exact depth^2 = {} >= rho_lo^2 (1 - 10^-4) (checked); drawn radius {:.6}", cen.0, cen.1, d2c, f(&rdraw));
    assert!(big.side2.clone() * q(2) >= &g_hi * &g_hi);
    // the midpoint gap of the same polygon
    let gm = gmid(&v, &rat(1, 1000), &rat(1, 100000)).expect("g_mid");
    out!("MIDPOINT gap of the same polygon: g_mid in [{:.6}, {:.6}] (PROVED, eps 1/1000; rounded outwards), g_mid/rho in [{:.6}, {:.6}]; realised at a = ({:.4}, {:.4}), b = ({:.4}, {:.4})",
        (f(&gm.g_lo) * 1e6).floor() / 1e6, (f(&gm.g_hi) * 1e6).ceil() / 1e6, (f(&(&gm.g_lo / &gm.rho_hi)) * 1e6).floor() / 1e6, (f(&(&gm.g_hi / &gm.rho_lo)) * 1e6).ceil() / 1e6,
        f(&point(&v, gm.pair.0, &gm.pair.1).0), f(&point(&v, gm.pair.0, &gm.pair.1).1), f(&point(&v, gm.pair.2, &gm.pair.3).0), f(&point(&v, gm.pair.2, &gm.pair.3).1));
    out!("drawn in floating point from the exact data above; label positions chosen in floating point");
    let g = Gmid { lo2: lo2.clone(), rho_lo: rho_lo.clone(), rho_hi: rho_hi.clone(), g_lo, g_hi, pair: (ea, sa, eb, tb), cells: 0, rounds: 0 };
    let r = Res { v, big, nsq: sq.squares.len(), s_lo, s_hi, g, cen, rdraw, m: a.clone(), a, b, mp: ap.clone(), ap, bp, tip: None, txt };
    std::fs::write(format!("{dir}/endpoint.txt"), &r.txt).unwrap();
    draw(&sp, &r, dir);
    println!("wrote {dir}/endpoint.svg, .tex, .txt");
}
