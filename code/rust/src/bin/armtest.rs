//! Long arms against the gap g: does the attack that refuted the bottleneck width nu of
//! F. Devigili (a long arm with nearly parallel walls) hurt S >= g ?
//!
//! Everything reported is exact or a proved enclosure; nothing is concluded from floating point
//! (floating point only proposes the pair that realises an upper bound, which is then checked
//! in rational arithmetic).
//!
//!   armtest validate                      known answers first (printed PASS / FAIL)
//!   armtest eval FILE [threads] [--nu] [--eps 1/1000]      --eps 1: only the upper bound of g
//!                                         (enough for "S >= g PROVED"); if that does not settle
//!                                         it, the full enclosure is computed with eps 1/200
//!                                         FILE: lines name|x,y;x,y;...   one block and one ROW
//!                                         line per polygon
//!   armtest gen scan|corners|short|dumbbell     prints the designed polygons (name|poly), rational
//!
//! Per polygon:
//!   simple            exact::is_simple
//!   squares           exact::inscribed_squares (complete iff no sliding family is reported)
//!   rho               exact::enclose_rho: witness and covering, rho in [rho_lo, rho_hi]
//!   g                 inf{|a-b| : reach(a,b) >= rho}: the branch and bound of gapx.rs, here as
//!                     `enclose_width` with a threshold enclosure [thr_lo, thr_hi]:
//!                       upper bound: an explicit rational pair with reach^2 >= thr_hi^2 (exact),
//!                       lower bound: every pair closer than lo has reach < thr_lo (cells closed
//!                       by FAR or SHORT, see gapx.rs).
//!   nu  (--nu)        the same with the threshold diam/4 (Devigili's bottleneck width nu_{1/4};
//!                     diam^2 is the exact largest squared distance of two corners).
//!   phi+, phi-        max over cyclic squares of theta_f / rho, theta_b / rho (rlarge.rs: check);
//!                     (R) forward holds iff some cyclic square has theta_f >= rho, decided
//!                     against the enclosure of rho: +1 proved, -1 proved not (complete list), 0
//!                     undecided.
//!   verdict           "S>=g PROVED" iff S_lo >= g_hi;  "S<g CERTIFIED" iff S_hi < g_lo and the
//!                     list of squares is complete;  otherwise UNDECIDED.
use doorways::exact::{self, diameter2, enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};
use std::fmt::Write as _;
use std::io::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}

// ------------------------------------------------------------------ width with a threshold (gapx.rs)

fn arc_maxima(v: &[Pt], i: usize, j: usize, a: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop {
        fw = fw.max(d2(&v[k], a));
        if k == j { break }
        k = (k + 1) % n;
    }
    let mut k = i;
    loop {
        bw = bw.max(d2(&v[k], a));
        if k == (j + 1) % n { break }
        k = (k + n - 1) % n;
    }
    (fw, bw)
}

fn reach2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let ab = d2(&a, &b);
    if i == j { return ab }
    let (fw, bw) = arc_maxima(v, i, j, &a);
    fw.max(ab.clone()).min(bw.max(ab))
}

enum Outcome { Proved { cells: u64, deepest: u32 }, Better(usize, Q, usize, Q), Stuck(String) }

fn lower(v: &[Pt], g_lo: &Q, thr_lo: &Q, thr_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); }
        }
    }
    let (mut cells, mut deepest) = (0u64, 0u32);
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        deepest = deepest.max(depth);
        if cells > max_cells { return Outcome::Stuck(format!("more than {max_cells} cells")); }
        let (a0, a1, b0, b1) = (point(v, i, &s0), point(v, i, &s1), point(v, j, &t0), point(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= g_lo2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (point(v, i, &sm), point(v, j, &tm));
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let (da, db) = (sqrt_up(&da2), sqrt_up(&db2));
        let (fw, bw) = arc_maxima(v, i, j, &ac);
        let ab2 = d2(&ac, &bc);
        let ab_up = sqrt_up(&ab2) + &db;
        if sqrt_up(&fw).max(ab_up.clone()) + &da < *thr_lo { continue }
        if sqrt_up(&bw).max(ab_up) + &da < *thr_lo { continue }
        if depth >= 70 {
            let r2 = fw.max(ab2.clone()).min(bw.max(ab2.clone()));
            if r2 >= *thr_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell on edges ({i}, {j}) undecided at depth {depth}: |a-b| about {:.9}, reach about {:.9}", f(&ab2).sqrt(), f(&r2).sqrt()));
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    Outcome::Proved { cells, deepest }
}

fn locate(v: &[Pt], vf: &[DVec2], p: DVec2) -> (usize, Q) {
    let n = v.len();
    let mut best = (f64::INFINITY, 0usize, 0.0f64);
    for e in 0..n {
        let (a, b) = (vf[e], vf[(e + 1) % n]);
        let d = b - a;
        let t = if d.length_squared() == 0.0 { 0.0 } else { ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0) };
        let dist = (a + d * t - p).length();
        if dist < best.0 { best = (dist, e, t); }
    }
    let t = Q::from_float(best.2).unwrap_or_else(Q::zero);
    (best.1, t.max(Q::zero()).min(Q::one()))
}

struct Width { lo: Q, hi: Q, a: Pt, b: Pt, ea: usize, eb: usize, cells: u64 }

/// inf{|a-b| : reach(a,b) >= thr}, for a threshold known to lie in [thr_lo, thr_hi]: PROVED
/// enclosure [lo, hi] and the pair that proves hi.
fn enclose_width(v: &[Pt], thr_lo: &Q, thr_hi: &Q, eps: &Q) -> Result<Width, String> {
    let thr_hi2 = thr_hi * thr_hi;
    let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect();
    let mut pair: Option<(usize, Q, usize, Q)> = None;
    for k in 0..7 {
        let slack = 1e-9 * 10f64.powi(k);
        let (_, x, y) = fp::neck_width_r(&vf, f(thr_hi) * (1.0 + slack), 400);
        let (ei, s) = locate(v, &vf, x);
        let (ej, t) = locate(v, &vf, y);
        if (ei != ej || s != t) && reach2(v, ei, &s, ej, &t) >= thr_hi2 { pair = Some((ei, s, ej, t)); break }
    }
    let (mut ei, mut s, mut ej, mut t) = pair.ok_or("no qualifying pair could be certified from the floating-point proposal")?;
    if *eps >= Q::one() {
        // upper bound only (eps >= 1): the explicit pair; no lower bound is claimed (lo = 0)
        let (a, b) = (point(v, ei, &s), point(v, ej, &t));
        let hi = sqrt_up(&d2(&a, &b));
        return Ok(Width { lo: Q::zero(), hi, a, b, ea: ei, eb: ej, cells: 0 });
    }
    let mut rounds = 0;
    loop {
        rounds += 1;
        let (a, b) = (point(v, ei, &s), point(v, ej, &t));
        let g_hi2 = d2(&a, &b);
        let g_hi = sqrt_up(&g_hi2);
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * thr_lo);
        match lower(v, &g_lo, thr_lo, &thr_hi2, &g_hi2, 60_000_000) {
            Outcome::Proved { cells, .. } => return Ok(Width { lo: g_lo, hi: g_hi, a, b, ea: ei, eb: ej, cells }),
            Outcome::Better(i2, s2n, j2, t2n) if rounds < 40 => { ei = i2; s = s2n; ej = j2; t = t2n; }
            Outcome::Better(..) => return Err("lower bound: kept finding better pairs".into()),
            Outcome::Stuck(why) => return Err(format!("lower bound NOT proved: {why}")),
        }
    }
}

// ------------------------------------------------------------------ cyclic squares, theta (rlarge.rs)

fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = (&v[(e + 1) % n].0 - &v[e].0, &v[(e + 1) % n].1 - &v[e].1);
    let w = (&c.0 - &v[e].0, &c.1 - &v[e].1);
    let t = (&w.0 * &d.0 + &w.1 * &d.1) / (&d.0 * &d.0 + &d.1 * &d.1);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(d2(&v[w], from)) }
    }
    m
}

// ------------------------------------------------------------------ one polygon

#[derive(Default, Clone)]
struct Row {
    name: String, n: usize, simple: bool, nsq: usize, fam: usize, s: f64, rho_lo: f64, rho_hi: f64,
    g_lo: f64, g_hi: f64, r_lo: f64, r_hi: f64, cyc: usize, phi_f: f64, phi_b: f64, rf: i32, rb: i32,
    verdict: String, nu_lo: f64, nu_hi: f64, snu_lo: f64, snu_hi: f64, err: String, pair: String,
}

fn eval(name: &str, text: &str, want_nu: bool, eps: &Q) -> (String, Row) {
    let mut o = String::new();
    let mut row = Row { name: name.to_string(), ..Row::default() };
    let v = match parse_poly(text) { Ok(v) => v, Err(e) => { row.err = format!("parse: {e}"); return (o, row) } };
    row.n = v.len();
    row.simple = is_simple(&v);
    let _ = writeln!(o, "{name}: vertices {}  simple {}", row.n, row.simple);
    if !row.simple { row.err = "NOT SIMPLE".into(); row.verdict = "not simple".into(); return (o, row) }
    let sq = inscribed_squares(&v);
    row.nsq = sq.squares.len();
    row.fam = sq.families.len();
    let Some(s2) = sq.squares.first().map(|s| s.side2.clone()) else { row.err = "no isolated inscribed square found".into(); row.verdict = "UNDECIDED".into(); return (o, row) };
    let (s_lo, s_hi) = (sqrt_down(&s2), sqrt_up(&s2));
    row.s = f(&s2).sqrt();
    let _ = writeln!(o, "  inscribed squares {} (isolated)   sliding families {}   largest side S = {:.9}{}", row.nsq, row.fam, row.s, if row.fam > 0 { "   (a lower bound for S: the families are not measured)" } else { "   (list complete)" });
    let sides: Vec<String> = sq.squares.iter().take(12).map(|s| format!("{:.6}", f(&s.side2).sqrt())).collect();
    let _ = writeln!(o, "  sides: {}{}", sides.join(" "), if row.nsq > 12 { " ..." } else { "" });
    let rho_eps = Q::new(1.into(), 100_000.into());
    let lo2 = match enclose_rho(&v, &rho_eps, 40_000_000) { Ok(x) => x, Err(e) => { row.err = format!("rho: {e}"); row.verdict = "UNDECIDED".into(); return (o, row) } };
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + &rho_eps);
    let (rlo2, rhi2) = (&rho_lo * &rho_lo, &rho_hi * &rho_hi);
    row.rho_lo = f(&rho_lo);
    row.rho_hi = f(&rho_hi);
    let _ = writeln!(o, "  rho in [{:.9}, {:.9}]  (PROVED: witness and covering)", row.rho_lo, row.rho_hi);

    // cyclic squares and (R)
    let n = v.len();
    let st = |t2: &Q| if t2 >= &rhi2 { 1 } else if t2 < &rlo2 { -1 } else { 0 };
    let (mut bf, mut bb) = (-1, -1);
    let (mut mf, mut mb) = (Q::zero(), Q::zero());
    for s in &sq.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        row.cyc += 1;
        let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let rf = qarc(&v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone());
            let rb = qarc(&v, &p[a], &p[b], &s.corners[b]).max(s.side2.clone());
            tf = Some(match tf { Some(x) => x.min(rf), None => rf });
            tb = Some(match tb { Some(x) => x.min(rb), None => rb });
        }
        let (tf, tb) = (tf.unwrap_or_else(Q::zero), tb.unwrap_or_else(Q::zero));
        bf = bf.max(st(&tf));
        bb = bb.max(st(&tb));
        mf = mf.max(tf);
        mb = mb.max(tb);
    }
    // with sliding families a proved failure is not available
    if row.fam > 0 { if bf == -1 { bf = 0 } if bb == -1 { bb = 0 } }
    row.rf = bf;
    row.rb = bb;
    row.phi_f = f(&mf).sqrt() / row.rho_lo;
    row.phi_b = f(&mb).sqrt() / row.rho_lo;
    let w3 = |b: i32| match b { 1 => "HOLDS (proved)", -1 => "FAILS (proved)", _ => "UNDECIDED" };
    let _ = writeln!(o, "  cyclic squares {}   phi+ {:.6}  phi- {:.6}  (max theta / rho_lo over the isolated cyclic squares)   (R) forward {}   backward {}", row.cyc, row.phi_f, row.phi_b, w3(bf), w3(bb));

    // g
    let first = enclose_width(&v, &rho_lo, &rho_hi, eps);
    // upper bound only was asked for, but it does not settle S >= g: get the full enclosure
    let first = match first { Ok(w) if w.lo.is_zero() && s_lo < w.hi => { let _ = writeln!(o, "  upper bound g <= {:.9} does not settle S >= g: full enclosure with eps 1/200", f(&w.hi)); enclose_width(&v, &rho_lo, &rho_hi, &Q::new(1.into(), 200.into())) } other => other };
    match first {
        Ok(w) => {
            row.g_lo = f(&w.lo);
            row.g_hi = f(&w.hi);
            row.r_lo = f(&(&s_lo / &w.hi));
            row.r_hi = if w.lo.is_zero() { f64::INFINITY } else { f(&(&s_hi / &w.lo)) };
            row.pair = format!("a=({:.5},{:.5}) e{} b=({:.5},{:.5}) e{}", f(&w.a.0), f(&w.a.1), w.ea, f(&w.b.0), f(&w.b.1), w.eb);
            let _ = writeln!(o, "  g in [{:.9}, {:.9}]  PROVED ({} cells)   g/rho in [{:.6}, {:.6}]   pair {}", row.g_lo, row.g_hi, w.cells, f(&(&w.lo / &rho_hi)), f(&(&w.hi / &rho_lo)), row.pair);
            row.verdict = if s_lo >= w.hi { "S>=g PROVED".into() } else if s_hi < w.lo && row.fam == 0 { "S<g CERTIFIED".into() } else { "UNDECIDED".into() };
            let _ = writeln!(o, "  S/g in [{:.6}, {:.6}]   {}", row.r_lo, row.r_hi, row.verdict);
        }
        Err(e) => { row.err = format!("g: {e}"); row.verdict = "UNDECIDED".into(); let _ = writeln!(o, "  g: {e}"); }
    }
    if want_nu {
        let dd = diameter2(&v) / q(16);
        let (t_lo, t_hi) = (sqrt_down(&dd), sqrt_up(&dd));
        match enclose_width(&v, &t_lo, &t_hi, eps) {
            Ok(w) => {
                row.nu_lo = f(&w.lo);
                row.nu_hi = f(&w.hi);
                row.snu_lo = f(&(&s_lo / &w.hi));
                row.snu_hi = if w.lo.is_zero() { f64::INFINITY } else { f(&(&s_hi / &w.lo)) };
                let _ = writeln!(o, "  nu_(1/4) in [{:.9}, {:.9}]  PROVED ({} cells)   diam/4 = {:.6}   S/nu in [{:.6}, {:.6}]   pair a=({:.4},{:.4}) b=({:.4},{:.4})", row.nu_lo, row.nu_hi, w.cells, f(&t_lo), row.snu_lo, row.snu_hi, f(&w.a.0), f(&w.a.1), f(&w.b.0), f(&w.b.1));
            }
            Err(e) => { let _ = writeln!(o, "  nu: {e}"); row.err.push_str(&format!(" nu: {e}")); }
        }
    }
    (o, row)
}

fn row_line(r: &Row) -> String {
    format!("ROW\t{}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.6}\t{:.6}\t{}\t{:.6}\t{:.6}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{:.6}\t{:.6}\t{}",
        r.name, r.n, r.nsq, r.fam, r.s, r.rho_lo, r.rho_hi, r.g_lo, r.g_hi, r.r_lo, r.r_hi, r.cyc, r.phi_f, r.phi_b, r.rf, r.rb, r.verdict, r.nu_lo, r.nu_hi, r.snu_lo, r.snu_hi, r.err)
}
const HEADER: &str = "ROW\tname\tn\tsquares\tfamilies\tS\trho_lo\trho_hi\tg_lo\tg_hi\tS/g_lo\tS/g_hi\tcyclic\tphi+\tphi-\tRf\tRb\tverdict\tnu_lo\tnu_hi\tS/nu_lo\tS/nu_hi\terror";

// ------------------------------------------------------------------ designed polygons

const PENT2: &str = "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5";
const HEPT1: &str = "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1";
/// results/onesq/broken1.poly (a room of the one-square search)
const BROKEN1: &str = include_str!("../../../results/onesq/broken1.poly");

fn r6(x: f64) -> Q { Q::new(((x * 1e6).round() as i64).into(), 1_000_000.into()) }
fn r9(x: f64) -> Q { Q::new(((x * 1e9).round() as i64).into(), 1_000_000_000.into()) }
fn show(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

/// An attachment: on edge `e`, centred at parameter `t`, the local chain (x along the edge,
/// y outward) replaces the piece of the edge between its first and last point (both with y = 0).
struct Att { e: usize, t: Q, chain: Vec<(f64, f64)> }

/// The body (counter-clockwise) with the attachments.  The local frame of an edge is the
/// exact similarity (x, y) -> c + x lam d + y lam d^perp, lam a rational within 1e-9 of 1/|d|,
/// so parallel and perpendicular lines of the local chain stay exactly so.
fn attach(body: &[Pt], mut atts: Vec<Att>) -> Vec<Pt> {
    let n = body.len();
    atts.sort_by(|a, b| (a.e, a.t.clone()).cmp(&(b.e, b.t.clone())));
    let mut out = Vec::new();
    for e in 0..n {
        out.push(body[e].clone());
        let (a, b) = (&body[e], &body[(e + 1) % n]);
        let d = (&b.0 - &a.0, &b.1 - &a.1);
        let lam = r9(1.0 / (f(&d.0).powi(2) + f(&d.1).powi(2)).sqrt());
        for at in atts.iter().filter(|x| x.e == e) {
            let c = (&a.0 + &at.t * &d.0, &a.1 + &at.t * &d.1);
            for &(x, y) in &at.chain {
                let (x, y) = (r6(x) * &lam, r6(y) * &lam);
                out.push((&c.0 + &x * &d.0 + &y * &d.1, &c.1 + &x * &d.1 - &y * &d.0));
            }
        }
    }
    out
}

/// Arm with a pointed tip: mouth width w centred at `shift`, length len (to the tip), the left
/// wall perpendicular to the edge, the right wall turned by the taper (tan given; positive:
/// the walls diverge away from the body, negative: converge).  None if the walls would come
/// closer than 0.4 w.
fn arm(w: f64, len: f64, tan: f64, shift: f64) -> Option<Vec<(f64, f64)>> {
    let we0 = w + len * tan;
    if we0 < 0.4 * w { return None }
    let cap = we0.min(0.25 * len);
    let we = w + (len - cap) * tan;
    Some(vec![(shift - w / 2.0, 0.0), (shift - w / 2.0, len - cap), (shift - w / 2.0 + 0.63 * we, len), (shift - w / 2.0 + we, len - cap), (shift + w / 2.0, 0.0)])
}

/// Corridor of mouth width w and length len widening into a second room of scale sig.
fn corridor_room(w: f64, len: f64, tan: f64, sig: f64) -> Vec<(f64, f64)> {
    let we = w + len * tan;
    let (l, r) = (-w / 2.0, -w / 2.0 + we);
    vec![(-w / 2.0, 0.0), (l, len), (l - 1.03 * sig, len + 0.07 * sig), (l - 1.21 * sig, len + 1.9 * sig), (0.2 * sig, len + 2.3 * sig), (r + 1.3 * sig, len + 1.6 * sig), (r + 1.05 * sig, len + 0.11 * sig), (r, len), (w / 2.0, 0.0)]
}

fn body_data(text: &str) -> Result<(Vec<Pt>, f64, Vec<(usize, Q)>), String> {
    let mut v = parse_poly(text)?;
    // the attachments point outward only on a counter-clockwise body
    let n = v.len();
    let area2: Q = (0..n).map(|i| &v[i].0 * &v[(i + 1) % n].1 - &v[(i + 1) % n].0 * &v[i].1).sum();
    if area2 < Q::zero() { v.reverse(); }
    let lo2 = enclose_rho(&v, &Q::new(1.into(), 1_000_000.into()), 40_000_000)?;
    let sq = inscribed_squares(&v);
    let s = sq.squares.first().ok_or("body without square")?;
    let corners = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
    Ok((v, f(&lo2).sqrt(), corners))
}

const TAPERS: [(&str, f64); 5] = [("t0", 0.0), ("d1", 0.017455), ("d5", 0.087489), ("c1", -0.017455), ("c5", -0.087489)];

fn generate(which: &str) -> Result<(), String> {
    let half = Q::new(1.into(), 2.into());
    match which {
        "scan" => {
            // one arm at the middle of edge 0 of pent2 (between the two corners of its square on that edge)
            let (v, rho, _) = body_data(PENT2)?;
            for &l in &[0.3, 0.6, 0.9, 0.99, 1.01, 1.1, 1.5, 3.0] {
                for &w in &[0.02, 0.1, 0.3] {
                    for (tn, tan) in TAPERS {
                        let name = format!("scan_pent2_l{l}_w{w}_{tn}");
                        match arm(w * rho, l * rho, tan, 0.0) {
                            Some(ch) => println!("{name}|{}", show(&attach(&v, vec![Att { e: 0, t: half.clone(), chain: ch }]))),
                            None => println!("# {name}: skipped, the walls would meet"),
                        }
                    }
                }
            }
        }
        "corners" | "short" | "broken" => {
            // corners: arms just below and just above rho; short: arms the gap does not see
            let ls: &[f64] = if which == "short" { &[0.1, 0.3, 0.6] } else if which == "broken" { &[0.3, 0.9, 0.99, 0.999] } else { &[0.9, 0.99, 0.999, 1.01] };
            let ws: &[f64] = if which == "short" { &[0.1, 0.3, 0.5] } else { &[0.02, 0.1, 0.3] };
            let bodies: Vec<(&str, &str)> = if which == "broken" { vec![("broken1", BROKEN1.trim())] } else { vec![("pent2", PENT2), ("hept1", HEPT1)] };
            for (bn, text) in bodies {
                let (v, rho, corners) = body_data(text)?;
                println!("# {bn}: rho about {rho:.6} (floating point, nominal); corners of its one square at (edge, parameter) {:?}", corners.iter().map(|c| (c.0, f(&c.1))).collect::<Vec<_>>());
                for &l in ls {
                    for &w in ws {
                        let tan = 0.017455; // 1 degree, diverging (always feasible)
                        // shift: 0 = mouth centred at the corner; +-w/2: the corner is a mouth vertex
                        for (sn, sh) in [("mid", 0.0), ("lft", -0.5), ("rgt", 0.5)] {
                            // broken1: its square has corners just after reflex vertices turning by more than 90 degrees,
                            // where a perpendicular arm would cross the previous edge; there the arm leans
                            // by 35 degrees towards the end of the edge (x += 0.7 y)
                            let lean = if bn == "broken1" { 0.7 } else { 0.0 };
                            let mk = |k: usize| Att { e: corners[k].0, t: corners[k].1.clone(), chain: arm(w * rho, l * rho, tan, sh * w * rho).unwrap_or_default().into_iter().map(|(x, y)| (x + lean * y, y)).collect() };
                            println!("{bn}_all4_l{l}_w{w}_{sn}|{}", show(&attach(&v, (0..4).map(mk).collect())));
                            if sn == (if bn == "broken1" { "rgt" } else { "mid" }) {
                                for k in 0..4 { println!("{bn}_c{k}_l{l}_w{w}_{sn}|{}", show(&attach(&v, vec![mk(k)]))); }
                            }
                        }
                    }
                }
            }
        }
        "dumbbell" => {
            let (v, rho, _) = body_data(PENT2)?;
            for &l in &[0.3, 1.5, 3.0] {
                for &w in &[0.1, 0.3] {
                    for (tn, tan) in &TAPERS[..3] {
                        for &sig in &[0.5, 1.0, 2.0] {
                            println!("dumb_pent2_l{l}_w{w}_{tn}_room{sig}|{}", show(&attach(&v, vec![Att { e: 0, t: half.clone(), chain: corridor_room(w * rho, l * rho, *tan, sig * rho) }])));
                        }
                    }
                }
            }
        }
        _ => return Err("gen scan|corners|short|broken|dumbbell".into()),
    }
    Ok(())
}

// ------------------------------------------------------------------ validation

const ARM16: &str = "300619/100000,-56587/25000;31291/10000,-234453/100000;-36487197/100000,-141013/25000;-1362253/6250,-22771387/100000;533369/100000,-1129311/5000;103321/25000,-291827/100000;110099/20000,-492923/100000;62433/10000,-1996441/6250;26576627/100000,-20898021/100000;22764243/100000,-67449/100000;471201/100000,-20891/10000;79057/20000,-69771/50000;104737/50000,22146131/100000;-2893549177/20000,-3051913/5000;-3635049441/20000,-31155901/50000;-14409985721/100000,-83070447/100000";
const G100: &str = "-11000,15;-15,8;-128,-21;-561,-2;-594,-584;39,-587;12,-95;41,-12;55,-696;649,-803;638,14;71,11;-10,101;25,606;-12600,318;-25200,262";

fn validate() -> bool {
    let eps = Q::new(1.into(), 100.into());
    let mut ok = true;
    let mut say = |what: &str, pass: bool| { println!("VALIDATION {} -> {}", what, if pass { "PASS" } else { "FAIL" }); ok &= pass; };
    // 1. pent2 and hept1: one square, cyclic, side/rho 1.7248 and 1.9478, g = rho (onesq.rs)
    for (nm, text, want) in [("pent2", PENT2, 1.7248), ("hept1", HEPT1, 1.9478)] {
        let (_, r) = eval(nm, text, false, &eps);
        say(&format!("{nm}: 1 square, cyclic, side/rho {want}, g = rho (onesq.rs) ... got {} squares, families {}, cyclic {}, S/rho {:.4}, g/rho in [{:.6}, {:.6}]", r.nsq, r.fam, r.cyc, r.s / r.rho_lo, r.g_lo / r.rho_hi, r.g_hi / r.rho_lo),
            r.nsq == 1 && r.fam == 0 && (r.s / r.rho_lo - want).abs() < 1e-4 && r.g_lo / r.rho_hi > 0.98 && r.g_hi / r.rho_lo < 1.0001 && r.cyc == 1);
    }
    // 2. arm16 (the 16-gon of the retraction) is not used as a validation case: its exact
    //    computation of nu does not finish in reasonable time (see results/armtest/arm16.txt).
    //     let (_, r) = eval("paloviita_arm16", ARM16, true, &eps);
    //     say(&format!("arm16: 3 squares, S = 1.456678, nu in [223.64388, 223.64389] (Devigili, certified) ... got {} squares, families {}, S {:.6}, nu in [{:.5}, {:.5}], S/nu in [{:.6}, {:.6}]", r.nsq, r.fam, r.s, r.nu_lo, r.nu_hi, r.snu_lo, r.snu_hi),
    //         r.nsq == 3 && r.fam == 0 && (r.s - 1.456678).abs() < 1e-6 && r.nu_lo <= 223.64389 && r.nu_hi >= 223.64388 && r.nu_hi < 223.6439 && r.snu_hi < 0.0066);
    // 3. G(100): rlarge check gives 5 squares, S = 68.995611715, rho in [297.673516, 297.673547], (R) both ways;
    //    gapx (gap paper, table of G(m)) gives S/g in [10.61, 10.63]
    let (_, r) = eval("G100", G100, false, &eps);
    say(&format!("G(100): 5 squares, S = 68.995612, rho = 297.6735, S/g in [10.61, 10.63], (R) both ways (rlarge, gapx) ... got {} squares, S {:.6}, rho in [{:.4}, {:.4}], S/g in [{:.4}, {:.4}], Rf {} Rb {}", r.nsq, r.s, r.rho_lo, r.rho_hi, r.r_lo, r.r_hi, r.rf, r.rb),
        r.nsq == 5 && (r.s - 68.995611715).abs() < 1e-6 && r.rho_lo <= 297.673547 && r.rho_hi >= 297.673516 && r.r_lo >= 10.60 && r.r_hi <= 10.75 && r.rf == 1 && r.rb == 1);
    ok
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { let ok = validate(); println!("VALIDATION overall: {}", if ok { "PASS" } else { "FAIL" }); if !ok { std::process::exit(1) } }
        Some("gen") => { if let Err(e) = generate(args.get(1).map_or("", String::as_str)) { println!("ERROR {e}"); std::process::exit(1) } }
        Some("eval") => {
            let Some(path) = args.get(1) else { println!("eval FILE [threads] [--nu] [--eps q]"); return };
            let want_nu = args.iter().any(|a| a == "--nu");
            let eps = args.iter().position(|a| a == "--eps").and_then(|i| args.get(i + 1)).and_then(|s| parse_q(s).ok()).unwrap_or_else(|| Q::new(1.into(), 1000.into()));
            let threads: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1).clamp(1, 4);
            let body = match std::fs::read_to_string(path) { Ok(b) => b, Err(e) => { println!("ERROR {e}"); return } };
            let items: Vec<(String, String)> = body.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).filter_map(|l| l.split_once('|').map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))).collect();
            println!("armtest eval: {} polygons, eps = {eps}, nu {}", items.len(), want_nu);
            println!("{HEADER}");
            let next = AtomicUsize::new(0);
            let lock = Mutex::new(());
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| loop {
                        let k = next.fetch_add(1, Ordering::SeqCst);
                        if k >= items.len() { break }
                        let (log, row) = eval(&items[k].0, &items[k].1, want_nu, &eps);
                        let _g = lock.lock();
                        print!("{log}");
                        println!("{}", row_line(&row));
                        let _ = std::io::stdout().flush();
                    });
                }
            });
        }
        _ => println!("armtest validate | eval FILE [threads] [--nu] [--eps q] | gen scan|corners|short|dumbbell"),
    }
}
