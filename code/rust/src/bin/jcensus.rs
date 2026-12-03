//! jcensus: the joint theorem in scale form (Corollary J1 of drafts/open-case-joint.md, refereed)
//! run on a LIST of polygons, in parallel, on a short ladder of scales tau.
//!
//! The decision procedure is the one of gapj.rs (copied, unchanged in substance; see its header):
//!   GOOD       every cell of pairs closed (exact rational arithmetic) -> S >= tau PROVED;
//!   BAD        an exact pair with |p - q| < tau neither of whose arcs is confined (PROVED);
//!   UNDECIDED  cell budget / depth / time limit reached, no bad pair found.
//! Differences from gapj: (1) rho is enclosed once per polygon; (2) the grid of BAD proposals
//! skips pairs whose floating-point distance is clearly >= tau (floats only PROPOSE; every
//! proposed pair is then tested exactly by pair_bad, so a skip can only cost a proposal, never
//! soundness); (3) a wall-clock deadline per polygon (reaching it = UNDECIDED); (4) a BAD pair
//! is described (door width, arc widths, midpoint radius F, endpoint radius E, in units of tau;
//! these descriptive numbers are floating-point conversions of exact rationals, and the
//! midpoint inside/outside flag is exact).
//!
//! Ladder (per polygon, from list columns G_lo, G_hi; decimals printed to 9 places, so we
//! widen by 1e-9 before use):  t0 = (G_hi + 1e-9)(1 + 1e-6)  (>= G),  then G_lo - 2e-9 (just below G;
//! needed when G is attained by a door of width exactly G), then c (G_lo - 1e-9) for c = 0.999, 0.99, 0.9, 0.5.  A rung with 5 tau^2 >= 4 rho_lo^2 is replaced by tau^2 = (4/5)
//! rho_lo^2 (1 - 1e-9) for t0 (then reported as "capped", and it counts as >= G only if it is
//! still >= G_hi + 1e-9 exactly), and skipped for the other rungs.  The first GOOD rung stops.
//!
//!   jcensus --list FILE [--verbose: describe the result of every non-GOOD rung] [--threads 6] [--budget 20] [--depth 40] [--max-cells 3000000]
//! FILE: lines  name<TAB>source<TAB>G_lo<TAB>G_hi<TAB>S[<TAB>rho_lo<TAB>rho_hi] (certified decimals,
//! widened by 1e-9; if absent rho is enclosed here with eps 1e-5)   (source = a path whose first line is
//! the polygon, or an inline polygon "x,y;x,y;..."; S may be "-").
//! Output: validation block first (exit 1 on failure), then one ROW line per polygon.
use doorways::exact::{enclose_rho, f, inside, parse_poly, parse_q, seg_d2, segments_cross, sqrt_down, sqrt_up, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{One, Signed, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn arcs(n: usize, i: usize, j: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut fw, mut bw) = (vec![], vec![]);
    let mut k = (i + 1) % n;
    loop { fw.push(k); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw.push(k); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
fn width2(pts: &[Pt]) -> Q {
    let mut p: Vec<Pt> = pts.to_vec();
    p.sort();
    p.dedup();
    if p.len() < 3 { return Q::zero(); }
    let mut h: Vec<Pt> = vec![];
    for pass in 0..2 {
        let start = h.len();
        let it: Vec<&Pt> = if pass == 0 { p.iter().collect() } else { p.iter().rev().collect() };
        for x in it {
            while h.len() >= start + 2 && !cross(&sub(&h[h.len() - 1], &h[h.len() - 2]), &sub(x, &h[h.len() - 2])).is_positive() { h.pop(); }
            h.push(x.clone());
        }
        h.pop();
    }
    if h.len() < 3 { return Q::zero(); }
    let mut best: Option<Q> = None;
    for k in 0..h.len() {
        let (a, b) = (&h[k], &h[(k + 1) % h.len()]);
        let e = sub(b, a);
        let l2 = dot(&e, &e);
        let mut mx = Q::zero();
        for x in &h { let c = cross(&e, &sub(x, a)); let c2 = &c * &c; if c2 > mx { mx = c2; } }
        let w = mx / &l2;
        if best.as_ref().map_or(true, |bb| &w < bb) { best = Some(w); }
    }
    best.unwrap()
}
fn segseg_d2(a0: &Pt, a1: &Pt, b0: &Pt, b1: &Pt) -> Q {
    if segments_cross(a0, a1, b0, b1) { return Q::zero(); }
    seg_d2(a0, b0, b1).min(seg_d2(a1, b0, b1)).min(seg_d2(b0, a0, a1)).min(seg_d2(b1, a0, a1))
}

struct Par { tau2: Q, sig2: Q, r2_lo: Q, r2_hi: Q }

fn arc_confined_cell(v: &[Pt], cs: &[usize], a: &[Pt; 2], b: &[Pt; 2], p: &Par) -> bool {
    let ms = [mid(&a[0], &b[0]), mid(&a[0], &b[1]), mid(&a[1], &b[0]), mid(&a[1], &b[1])];
    let mut mx = Q::zero();
    for x in a { for y in b { mx = mx.max(d2(x, y) / q(4)); } }
    let mut ok = mx < p.sig2;
    if ok { 'o: for &k in cs { for m in &ms { if d2(&v[k], m) >= p.sig2 { ok = false; break 'o; } } } }
    if ok { return true; }
    for (from, to) in [(a, b), (b, a)] {
        let mut ok = true;
        'e: for x in from {
            for y in to { if d2(x, y) >= p.r2_lo { ok = false; break 'e; } }
            for &k in cs { if d2(&v[k], x) >= p.r2_lo { ok = false; break 'e; } }
        }
        if ok { return true; }
    }
    let mut pts: Vec<Pt> = cs.iter().map(|&k| v[k].clone()).collect();
    pts.extend([a[0].clone(), a[1].clone(), b[0].clone(), b[1].clone()]);
    width2(&pts) < p.tau2
}

fn pair_bad(v: &[Pt], i: usize, a: &Pt, j: usize, b: &Pt, p: &Par) -> bool {
    if d2(a, b) >= p.tau2 || a == b { return false; }
    let (fw, bw) = arcs(v.len(), i, j);
    let m = mid(a, b);
    for cs in [fw, bw] {
        let dd = d2(a, b);
        let mut f2 = &dd / q(4);
        let (mut ea, mut eb) = (dd.clone(), dd.clone());
        let mut pts = vec![a.clone(), b.clone()];
        for &k in &cs { f2 = f2.max(d2(&v[k], &m)); ea = ea.max(d2(&v[k], a)); eb = eb.max(d2(&v[k], b)); pts.push(v[k].clone()); }
        if f2 < p.sig2 || ea < p.r2_hi || eb < p.r2_hi || width2(&pts) < p.tau2 { return false; }
    }
    true
}

/// Description of a BAD pair (descriptive floats of exact quantities, in units of tau).
fn describe(v: &[Pt], i: usize, a: &Pt, j: usize, b: &Pt, tau2: &Q) -> String {
    let t = f(tau2).sqrt();
    let dd = d2(a, b);
    let m = mid(a, b);
    let mins = inside(v, &m);
    let (fw, bw) = arcs(v.len(), i, j);
    let mut out = format!("door d/tau = {:.4} (d = {:.6}); pair edge {i} p = ({:.6}, {:.6}), edge {j} q = ({:.6}, {:.6}); midpoint {} [exact]",
        f(&dd).sqrt() / t, f(&dd).sqrt(), f(&a.0), f(&a.1), f(&b.0), f(&b.1), if mins { "INSIDE (chord across the interior: door/neck)" } else { "OUTSIDE (chord through the exterior: notch/slit)" });
    let mut arcsd: Vec<(usize, f64, f64, f64)> = vec![];
    for cs in [&fw, &bw] {
        let mut f2 = &dd / q(4);
        let (mut ea, mut eb) = (dd.clone(), dd.clone());
        let mut pts = vec![a.clone(), b.clone()];
        for &k in cs.iter() { f2 = f2.max(d2(&v[k], &m)); ea = ea.max(d2(&v[k], a)); eb = eb.max(d2(&v[k], b)); pts.push(v[k].clone()); }
        let w = width2(&pts);
        arcsd.push((cs.len(), f(&w).sqrt() / t, f(&f2).sqrt() / t, f(&ea.min(eb)).sqrt() / t));
    }
    arcsd.sort_by(|x, y| x.0.cmp(&y.0));
    for (k, (nc, w, ff, e)) in arcsd.iter().enumerate() {
        out += &format!("; arc{} ({}): {} corners, width/tau {:.3}, F/tau {:.3}, E/tau {:.3}", k + 1, if k == 0 { "shorter" } else { "longer" }, nc, w, ff, e);
    }
    out += " [ratios: floating-point conversions of exact values]";
    out
}

type Pair = (usize, Pt, usize, Pt);
enum Res { Good(usize), Bad(String, Pair), Undecided(String) }

fn decide(v: &[Pt], tau2: &Q, rho_lo2: &Q, rho_hi2: &Q, depth: usize, max_cells: usize, deadline: Instant) -> Res {
    let n = v.len();
    let tau2 = tau2.clone();
    let p = Par { sig2: &tau2 * q(5) / q(4), r2_lo: (&tau2 * q(2)).min(rho_lo2.clone()), r2_hi: (&tau2 * q(2)).min(rho_hi2.clone()), tau2 };
    let vf: Vec<(f64, f64)> = v.iter().map(|x| (f(&x.0), f(&x.1))).collect();
    let t2f = f(&p.tau2);
    let g = 32i64;
    for i in 0..n { for j in (i + 1)..n {
        if Instant::now() > deadline { return Res::Undecided("time limit in the proposal grid".into()); }
        let (pi, pi1, pj, pj1) = (vf[i], vf[(i + 1) % n], vf[j], vf[(j + 1) % n]);
        for x in 0..=g { for y in 0..=g {
            let (s, t) = (x as f64 / g as f64, y as f64 / g as f64);
            let (ax, ay) = (pi.0 + s * (pi1.0 - pi.0), pi.1 + s * (pi1.1 - pi.1));
            let (bx, by) = (pj.0 + t * (pj1.0 - pj.0), pj.1 + t * (pj1.1 - pj.1));
            if (ax - bx).powi(2) + (ay - by).powi(2) > t2f * 1.0001 + 1e-300 { continue; } // proposal filter only
            let (sx, ty) = (Q::new(x.into(), g.into()), Q::new(y.into(), g.into()));
            let (pa, pb) = (point(v, i, &sx), point(v, j, &ty));
            if pair_bad(v, i, &pa, j, &pb, &p) { return Res::Bad(describe(v, i, &pa, j, &pb, &p.tau2), (i, pa, j, pb)); }
        }}
    }}
    let mut cells = 0usize;
    for i in 0..n { for j in (i + 1)..n {
        let (fw, bw) = arcs(n, i, j);
        let mut stack: Vec<(Q, Q, Q, Q, usize)> = vec![(Q::zero(), Q::one(), Q::zero(), Q::one(), 0)];
        while let Some((s0, s1, t0, t1, dp)) = stack.pop() {
            cells += 1;
            if cells > max_cells { return Res::Undecided(format!("cell budget {max_cells} exhausted at edges ({i},{j})")); }
            if cells % 256 == 0 && Instant::now() > deadline { return Res::Undecided(format!("time limit at edges ({i},{j}), {cells} cells")); }
            let a = [point(v, i, &s0), point(v, i, &s1)];
            let b = [point(v, j, &t0), point(v, j, &t1)];
            if segseg_d2(&a[0], &a[1], &b[0], &b[1]) >= p.tau2 { continue; }
            if arc_confined_cell(v, &fw, &a, &b, &p) || arc_confined_cell(v, &bw, &a, &b, &p) { continue; }
            let (sm, tm) = ((&s0 + &s1) / q(2), (&t0 + &t1) / q(2));
            let (pa, pb) = (point(v, i, &sm), point(v, j, &tm));
            if pair_bad(v, i, &pa, j, &pb, &p) { return Res::Bad(describe(v, i, &pa, j, &pb, &p.tau2), (i, pa, j, pb)); }
            if dp >= depth {
                for (ss, tt) in [(&s0, &t0), (&s0, &t1), (&s1, &t0), (&s1, &t1)] {
                    let (qa, qb) = (point(v, i, ss), point(v, j, tt));
                    if pair_bad(v, i, &qa, j, &qb, &p) { return Res::Bad(describe(v, i, &qa, j, &qb, &p.tau2), (i, qa, j, qb)); }
                }
                return Res::Undecided(format!("cell open at depth {dp}: edges ({i},{j})"));
            }
            let la = d2(&a[0], &a[1]); let lb = d2(&b[0], &b[1]);
            if la >= lb { stack.push((s0.clone(), sm.clone(), t0.clone(), t1.clone(), dp + 1)); stack.push((sm, s1, t0, t1, dp + 1)); }
            else { stack.push((s0.clone(), s1.clone(), t0.clone(), tm.clone(), dp + 1)); stack.push((s0, s1, tm, t1, dp + 1)); }
        }
    }}
    Res::Good(cells)
}

fn status(v: &[Pt], tau2: &Q, lo2: &Q, hi2: &Q, depth: usize, maxc: usize, deadline: Instant) -> (String, String) {
    let (a, b, _) = status_p(v, tau2, lo2, hi2, depth, maxc, deadline);
    (a, b)
}
fn status_p(v: &[Pt], tau2: &Q, lo2: &Q, hi2: &Q, depth: usize, maxc: usize, deadline: Instant) -> (String, String, Option<Pair>) {
    if !(q(5) * tau2 < q(4) * lo2) { return ("OUT".into(), "tau not < (2/sqrt5) rho_lo".into(), None); }
    match decide(v, tau2, lo2, hi2, depth, maxc, deadline) {
        Res::Good(c) => ("GOOD".into(), format!("{c} cells closed"), None),
        Res::Bad(w, pr) => ("BAD".into(), w, Some(pr)),
        Res::Undecided(w) => ("UNDECIDED".into(), w, None),
    }
}

/// reachm^2(a, b) = min over the two arcs of max |x - m|^2 (exact; corners of the arc, and a, b).
fn reachm2(v: &[Pt], i: usize, a: &Pt, j: usize, b: &Pt) -> Q {
    let m = mid(a, b);
    let (fw, bw) = arcs(v.len(), i, j);
    let base = d2(a, b) / q(4);
    let mut best: Option<Q> = None;
    for cs in [fw, bw] {
        let mut f2 = base.clone();
        for &k in &cs { f2 = f2.max(d2(&v[k], &m)); }
        if best.as_ref().map_or(true, |x| &f2 < x) { best = Some(f2); }
    }
    best.unwrap()
}
/// Projection parameter of x onto edge e, clamped to [0, 1] (exact).
fn proj(v: &[Pt], e: usize, x: &Pt) -> Q {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let d = sub(r, p);
    let t = dot(&sub(x, p), &d) / dot(&d, &d);
    if t.is_negative() { Q::zero() } else if t > Q::one() { Q::one() } else { t }
}
/// G-witness descent: from a bad pair on edges (i, j), candidate pairs at local minima of the
/// distance between the two edges (corner-corner, corner-foot); return the one with the smallest
/// exact d^2 < cur2 among those with reachm^2 >= rho_hi^2 (then G <= d PROVED, G = g_mid).
fn g_witness(v: &[Pt], pr: &Pair, cur2: &Q, rho_hi2: &Q) -> Option<Q> {
    let (i, a, j, b) = pr;
    let (i, j) = (*i, *j);
    let mut cands: Vec<(Pt, Pt)> = vec![(a.clone(), b.clone())];
    let ends = |e: usize| [point(v, e, &Q::zero()), point(v, e, &Q::one())];
    for x in ends(i) { let t = proj(v, j, &x); cands.push((x.clone(), point(v, j, &t))); for y in ends(j) { cands.push((x.clone(), y)); } }
    for y in ends(j) { let s = proj(v, i, &y); cands.push((point(v, i, &s), y)); }
    let mut best: Option<Q> = None;
    for (x, y) in cands {
        if x == y { continue; }
        let dd = d2(&x, &y);
        if &dd < cur2 && best.as_ref().map_or(true, |bb| &dd < bb) && &reachm2(v, i, &x, j, &y) >= rho_hi2 { best = Some(dd); }
    }
    best
}

fn rho_enc(v: &[Pt]) -> Result<(Q, Q), String> {
    let eps = rat(1, 100000);
    let lo2 = enclose_rho(v, &eps, 40_000_000)?;
    let one = Q::one() + &eps;
    let hi2 = &lo2 * &one * &one;
    Ok((lo2, hi2))
}

fn dec(x: f64) -> Q { parse_q(&format!("{x:.12}")).unwrap() }

fn run_poly(name: &str, v: &[Pt], glo: &Q, ghi: &Q, s: &str, rho: Option<(Q, Q)>, budget: f64, depth: usize, maxc: usize, verbose: bool) -> String {
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(budget);
    let (lo2, hi2) = match rho { Some(x) => x, None => match rho_enc(v) { Ok(x) => x, Err(e) => return format!("ROW\t{name}\t{}\tUNDECIDED\trho enclosure failed: {e}", v.len()) } };
    let e9 = rat(1, 1_000_000_000);
    let ghi_s = ghi + &e9; // >= true G_hi (decimal printed to 9 places)
    let glo_s = glo - &e9; // <= true G_lo
    let cap2 = &lo2 * q(4) / q(5) * (Q::one() - &e9);
    let mut rungs: Vec<(String, Q, bool)> = vec![]; // label, tau2, counts as >= G
    let top = &ghi_s * (Q::one() + rat(1, 1_000_000));
    let top2 = &top * &top;
    if q(5) * &top2 < q(4) * &lo2 { rungs.push(("G_hi(1+1e-6)".into(), top2, true)); }
    else { let ge = cap2 >= &ghi_s * &ghi_s; rungs.push(("capped (2/sqrt5)rho_lo(1-1e-9)".into(), cap2.clone(), ge)); }
    { // just below G: tau = G_lo - 2e-9 (c = 1 - 2e-9/G_lo, printed)
        let t = glo - rat(2, 1_000_000_000);
        let t2 = &t * &t;
        if t.is_positive() && q(5) * &t2 < q(4) * &lo2 { rungs.push((format!("{} G_lo", 1.0 - 2e-9 / f(glo)), t2, false)); }
    }
    for (c, lab) in [(rat(999, 1000), "0.999"), (rat(99, 100), "0.99"), (rat(9, 10), "0.9"), (rat(1, 2), "0.5")] {
        let t = &c * &glo_s;
        let t2 = &t * &t;
        if q(5) * &t2 < q(4) * &lo2 { rungs.push((format!("{lab} G_lo"), t2, false)); }
    }
    let mut trail = vec![];
    // Exact G-witness descent at the top: tau^2 = d^2 of an exact pair with reachm >= rho_hi
    // (so tau >= G = g_mid PROVED), lowered while the rung is BAD at such a pair.
    let mut first: Option<(String, String)> = None;
    {
        let mut cur2 = rungs[0].1.clone();
        for step in 0..12 {
            let (st, msg, pr) = status_p(v, &cur2, &lo2, &hi2, depth, maxc, deadline);
            if step == 0 { first = Some((st.clone(), msg.clone())); }
            if step > 0 {
                trail.push(format!("witness tau = {:.12}:{st}", f(&cur2).sqrt()));
                if verbose && st != "GOOD" { trail.push(format!("[{msg}]")); }
                if st == "GOOD" {
                    return format!("ROW\t{name}\t{}\tPROVED_AT_G\t1\trho [{:.9}, {:.9}]\tG [{:.9}, {:.9}]\tS {s}\t{} (tau^2 = {cur2} exact, an exact pair with reachm >= rho_hi at distance tau, so tau >= G)\t-\t({:.1} s)",
                        v.len(), f(&sqrt_down(&lo2)), f(&sqrt_up(&hi2)), f(glo), f(ghi), trail.join(" "), t0.elapsed().as_secs_f64());
                }
            }
            match pr { Some(pr) => match g_witness(v, &pr, &cur2, &hi2) { Some(d) => cur2 = d, None => break }, None => break }
        }
    }
    let mut verdict = String::from("UNDECIDED");
    let mut badtop = String::from("-");
    let mut cfac = String::from("-");
    for (k, (lab, t2, geg)) in rungs.iter().enumerate() {
        let (st, msg) = if k == 0 { first.clone().unwrap() } else { status(v, t2, &lo2, &hi2, depth, maxc, deadline) };
        trail.push(format!("{lab}:{st}"));
        if verbose && st != "GOOD" { trail.push(format!("[{msg}]")); }
        if k == 0 && st == "BAD" { badtop = msg.clone(); }
        if k == 0 && st == "UNDECIDED" { badtop = format!("UNDECIDED: {msg}"); }
        if st == "GOOD" {
            if *geg { verdict = "PROVED_AT_G".into(); cfac = "1".into(); }
            else { verdict = "PROVED_AT_cG".into(); cfac = lab.split(' ').next().unwrap().to_string(); }
            break;
        }
        if Instant::now() > deadline { trail.push("time limit".into()); break; }
    }
    if verdict == "UNDECIDED" && badtop != "-" && !badtop.starts_with("UNDECIDED") { verdict = "BAD_AT_G".into(); }
    // verdict BAD_AT_G: the top rung (>= G) is BAD (proved) and no lower rung was GOOD.
    format!("ROW\t{name}\t{}\t{verdict}\t{cfac}\trho [{:.9}, {:.9}]\tG [{:.9}, {:.9}]\tS {s}\t{}\t{}\t({:.1} s)",
        v.len(), f(&sqrt_down(&lo2)), f(&sqrt_up(&hi2)), f(glo), f(ghi), trail.join(" "), badtop, t0.elapsed().as_secs_f64())
}

fn load(src: &str) -> Result<Vec<Pt>, String> {
    if src.contains(';') { return parse_poly(src); }
    let text = std::fs::read_to_string(src).map_err(|e| format!("{src}: {e}"))?;
    parse_poly(text.lines().next().unwrap_or(""))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let depth: usize = get("--depth").map(|x| x.parse().unwrap()).unwrap_or(40);
    let maxc: usize = get("--max-cells").map(|x| x.parse().unwrap()).unwrap_or(3_000_000);
    let threads: usize = get("--threads").map(|x| x.parse().unwrap()).unwrap_or(6);
    let budget: f64 = get("--budget").map(|x| x.parse().unwrap()).unwrap_or(20.0);
    let verbose = args.iter().any(|a| a == "--verbose");
    let far = Instant::now() + Duration::from_secs(3600);
    let mut ch = Checks::new("jcensus");
    // gapj's own validation cases (hand-derived answers, NEGATIVE ones included)
    let sq = poly("0,0;4,0;4,4;0,4");
    let fd = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let ea = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;1001/100,20;1001/100,401/20;53/5,401/20;10,106/5;47/5,401/20;999/100,401/20;999/100,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let tri = poly("0,0;4,0;4,3");
    let mut cases: Vec<(String, Vec<Pt>, Q, &str)> = vec![
        ("4x4 square, tau = 1".into(), sq, q(1), "GOOD"),
        ("dumbbell with finger (note 4.1), tau = 1".into(), fd.clone(), q(1), "GOOD"),
        ("NEGATIVE dumbbell with finger, tau = 101/100".into(), fd, rat(101, 100), "BAD"),
        ("Example A, tau = 1".into(), ea.clone(), q(1), "GOOD"),
        ("NEGATIVE Example A, tau = 11/10".into(), ea, rat(11, 10), "BAD"),
        ("3-4-5 triangle, tau = 1/2".into(), tri.clone(), rat(1, 2), "GOOD"),
        ("NEGATIVE 3-4-5 triangle, tau = 1 > (2/sqrt5) rho".into(), tri, q(1), "OUT"),
    ];
    // gapj's recorded results (results/barriers/*.gapj.txt)
    let rd = |p: &str| load(p).expect("validation polygon");
    let p100 = rd("results/barriers/P100.poly");
    let h100 = rd("results/barriers/H100.poly");
    let c21 = rd("results/barriers/common21b.poly");
    cases.push(("P(100) tau = 5/4 (gapj: GOOD)".into(), p100, rat(5, 4), "GOOD"));
    for (nm, t, w) in [("tau^2 = 22174681/117013 (tau = 13.766122613, gapj: GOOD)", "22174681/117013", "GOOD"), ("NEGATIVE tau^2 = 1896129/10000 (tau = 13.77, gapj: BAD)", "1896129/10000", "BAD")] {
        let t2 = parse_q(t).unwrap();
        cases.push((format!("H(100) {nm} [given as tau^2]"), h100.clone(), sqrt_tau(&t2), w));
    }
    for t in ["41/100", "1", "2", "5", "8", "89/10"] {
        cases.push((format!("NEGATIVE common21b tau = {t} (gapj: every tau in (0.40005, 0.894 rho) BAD)"), c21.clone(), parse_q(t).unwrap(), "BAD"));
    }
    for (nm, v, tau, want) in &cases {
        let tau2 = if nm.contains("[given as tau^2]") { tau.clone() } else { tau * tau };
        let (lo2, hi2) = rho_enc(v).unwrap();
        let got = status(v, &tau2, &lo2, &hi2, depth, maxc, far).0;
        ch.case(&format!("jcensus {nm}"), want, &got, &got == want);
    }
    ch.library();
    ch.finish();
    if args.iter().any(|a| a == "--validate") { return; }
    let list = get("--list").expect("--list FILE");
    let items: Vec<Vec<String>> = std::fs::read_to_string(&list).expect("read list").lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| l.split('\t').map(|s| s.to_string()).collect()).collect();
    println!("# jcensus: {} polygons, threads {threads}, budget {budget} s per polygon, depth {depth}, max cells {maxc} per rung", items.len());
    println!("# ROW name n verdict c rho G S ladder-trail top-rung-BAD-pair-description (time)");
    println!("# verdicts: PROVED_AT_G = GOOD at a tau >= G_hi (S >= tau >= G PROVED, Corollary J1); PROVED_AT_cG = GOOD only at tau = c G_lo; BAD_AT_G = an exact pair, neither arc confined, at the top rung tau >= G (PROVED) and no rung GOOD; UNDECIDED = otherwise");
    let items = Arc::new(items);
    let next = Arc::new(AtomicUsize::new(0));
    let out = Arc::new(Mutex::new(()));
    let mut hs = vec![];
    for _ in 0..threads {
        let (items, next, out) = (items.clone(), next.clone(), out.clone());
        hs.push(std::thread::spawn(move || loop {
            let k = next.fetch_add(1, Ordering::SeqCst);
            if k >= items.len() { break; }
            let it = &items[k];
            let line = match load(&it[1]) {
                Err(e) => format!("ROW\t{}\t-\tUNDECIDED\t-\tparse error {e}", it[0]),
                Ok(v) => {
                    let glo = dec(it[2].parse::<f64>().unwrap());
                    let ghi = dec(it[3].parse::<f64>().unwrap());
                    let glo = parse_q(&it[2]).unwrap_or(glo);
                    let ghi = parse_q(&it[3]).unwrap_or(ghi);
                    // rho from the list: certified enclosure printed to 9 decimals, widened by 1e-9
                    let e9 = rat(1, 1_000_000_000);
                    let rho = match (it.get(5).and_then(|x| parse_q(x).ok()), it.get(6).and_then(|x| parse_q(x).ok())) {
                        (Some(a), Some(b)) if a > e9 => { let (a, b) = (&a - &e9, &b + &e9); Some((&a * &a, &b * &b)) }
                        _ => None,
                    };
                    run_poly(&it[0], &v, &glo, &ghi, it.get(4).map(|s| s.as_str()).unwrap_or("-"), rho, budget, depth, maxc, verbose)
                }
            };
            let _g = out.lock().unwrap();
            println!("{line}");
        }));
    }
    for h in hs { h.join().unwrap(); }
}

fn sqrt_tau(t2: &Q) -> Q { t2.clone() }
