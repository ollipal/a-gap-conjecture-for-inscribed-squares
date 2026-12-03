//! Attack on the refined statement  S >= min(sqrt2 rho, g_mid)  with coiled corridors.
//!
//!   F = S / min(sqrt2 rho, g_mid);  a counterexample has F < 1.
//!
//! Families (rational = integer vertices, built in floating point and ROUNDED to integers; the
//! rounded polygon is the object that is certified, never the ideal curve):
//!   log      strip of width w along r = r0 e^(kappa theta), T turns, inner room R1, outer room R2
//!            (radius 0 = blunt flat cap)
//!   arch     the same along r = r0 + b theta
//!   isqrt    the same along r = C theta^(-1/2) (turns shrink inwards)
//!   double   two interleaved log corridors joined through the centre (S / yin-yang domain)
//!   room     round room of radius R entered through a coiled corridor (door w < room): log
//!            family with a large inner room; "chain" = rooms at both ends at different scales
//!   star     controls with straight teeth: straight corridor with rooms, k-armed star, comb
//!
//! Certified parts (reused, not reimplemented):
//!   S        exact::inscribed_squares (exact list; with sliding families S is a lower bound only)
//!   rho      exact::enclose_rho (proved enclosure)
//!   simple   exact::is_simple
//!   g_mid    branch and bound of midattack.rs (= gapmid.rs), COPIED VERBATIM below (functions
//!            arc_maxima, reach2, lower, propose, enclose; mode M only is used).  midattack.rs is
//!            a binary, its functions cannot be imported; the copy is validated below on the
//!            same known answers as midattack (3-4-5 triangle, 2x2 square, dumbbell, P(100)).
//!   F        F_lo = S_lo / min(sqrt2_up rho_hi, gm_hi),  F_hi = S_hi / min(sqrt2_dn rho_lo, gm_lo)
//!            (rationals rounded outward; F_hi = inf when sliding families exist).
//!
//!   coilattack validate
//!   coilattack gen FAMILY                    name|polygon|tags lines (tags: label per vertex)
//!   coilattack scan FILE [threads]           FLOATING POINT, UNCONFIRMED F per polygon
//!   coilattack eval FILE [threads]           PROVED enclosures, one block + ROW per polygon
//!   coilattack descend FILE threads secs     descent on F (float objective, exact constraints)
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, seg_d2, sqrt_down, sqrt_up, Pt, Q, Squares};
use num_traits::{One, Zero};
use std::f64::consts::{PI, TAU};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }

// ======================================================= COPIED VERBATIM from midattack.rs
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }

#[derive(Clone, Copy, PartialEq)]
enum Mode { A, M }

fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

fn reach2(v: &[Pt], mode: Mode, i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let ab = d2(&a, &b);
    let (c, h) = match mode { Mode::A => (a.clone(), ab.clone()), Mode::M => (mid(&a, &b), &ab / q(4)) };
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &c);
    fw.max(h.clone()).min(bw.max(h))
}

enum Outcome { Proved(u64), Better(usize, Q, usize, Q), Stuck(String) }

fn lower(v: &[Pt], mode: Mode, g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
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
        let ab2 = d2(&ac, &bc);
        let (fw, bw, end_up, mv) = match mode {
            Mode::A => { let (fw, bw) = arc_maxima(v, i, j, &ac); (fw, bw, sqrt_up(&ab2) + &db, da.clone()) }
            Mode::M => { let dm = (&da + &db) / &two; let (fw, bw) = arc_maxima(v, i, j, &mid(&ac, &bc)); (fw, bw, sqrt_up(&ab2) / &two + &dm, dm) }
        };
        if sqrt_up(&fw).max(end_up.clone()) + &mv < *rho_lo { continue }
        if sqrt_up(&bw).max(end_up) + &mv < *rho_lo { continue }
        if depth >= 70 {
            let h = if mode == Mode::A { ab2.clone() } else { &ab2 / q(4) };
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell ({i},{j}) undecided at depth {depth}: |a-b| ~ {:.9}, reach ~ {:.9}", f(&ab2).sqrt(), f(&r2).sqrt()));
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    Outcome::Proved(cells)
}

/// FLOATING POINT proposal: grid + local refinement; returns exact dyadic parameters.
fn propose(v: &[Pt], mode: Mode, r: f64, per_edge: usize) -> Option<(f64, usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let reach = |i: usize, s: f64, j: usize, t: f64| -> (f64, f64) {
        let (a, b) = (pt(i, s), pt(j, t));
        let d = dd(a, b);
        let (c, h) = match mode { Mode::A => (a, d), Mode::M => (((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0), d / 2.0) };
        let (mut fw, mut bw) = (h, h);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], c)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        (d, fw.min(bw))
    };
    let mut best: Option<(f64, usize, f64, usize, f64)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (s, t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
            let (d, re) = reach(i, s, j, t);
            if d == 0.0 || best.map_or(false, |x| d >= x.0) { continue }
            if re >= r { best = Some((d, i, s, j, t)); }
        }}
    }}
    let (mut bd, i, mut s, j, mut t) = best?;
    let mut h = 2.0 / per_edge as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 {
            let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0);
            if !(0.0..=1.0).contains(&s2) || !(0.0..=1.0).contains(&t2) { continue }
            let (d, re) = reach(i, s2, j, t2);
            if re >= r && d > 0.0 && d < bd { bd = d; s = s2; t = t2; moved = true; }
        }}
        if !moved { h /= 4.0; }
    }
    let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
    Some((bd, i, ex(s), j, ex(t)))
}

struct Width { lo: Q, hi: Q, pair: (usize, Q, usize, Q) }

fn enclose(v: &[Pt], mode: Mode, rho_lo: &Q, rho_hi: &Q, eps: &Q) -> Result<Width, String> {
    let rho_hi2 = rho_hi * rho_hi;
    let mut got = None;
    for k in 0..6 {
        let r = f(rho_hi) * (1.0 + 1e-9 * 10f64.powi(k));
        if let Some((_, i, s, j, t)) = propose(v, mode, r, 64) {
            if reach2(v, mode, i, &s, j, &t) >= rho_hi2 && point(v, i, &s) != point(v, j, &t) { got = Some((i, s, j, t)); break }
        }
    }
    let (mut ei, mut s, mut ej, mut t) = got.ok_or("no certified upper-bound pair")?;
    let cap = match mode { Mode::A => rho_lo.clone(), Mode::M => q(2) * rho_lo };
    for _round in 0..400 {
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * &cap);
        match lower(v, mode, &g_lo, rho_lo, &rho_hi2, &g_hi2, 300_000_000) {
            Outcome::Proved(_) => return Ok(Width { lo: g_lo, hi: sqrt_up(&g_hi2), pair: (ei, s, ej, t) }),
            Outcome::Better(i2, s2, j2, t2) => { ei = i2; s = s2; ej = j2; t = t2; }
            Outcome::Stuck(w) => return Err(format!("lower bound NOT proved: {w}")),
        }
    }
    Err("kept finding better pairs".into())
}
// ======================================================= end of the verbatim copy

// ------------------------------------------------------- certified evaluation
struct Row { n: usize, nsq: usize, fam: usize, s2: Q, rho: (Q, Q), gm: Width, flo: Q, fhi: Option<Q>, sq: Squares }

fn eval(v: &[Pt], eps: &Q, rho_eps: &Q) -> Result<Row, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).unwrap_or_else(Q::zero);
    let lo2 = enclose_rho(v, rho_eps, 80_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let gm = enclose(v, Mode::M, &rho_lo, &rho_hi, eps)?;
    let (s2dn, s2up) = (sqrt_down(&q(2)), sqrt_up(&q(2)));
    let (sl, sh) = (sqrt_down(&s2), sqrt_up(&s2));
    let den_hi = (&s2up * &rho_hi).min(gm.hi.clone());
    let den_lo = (&s2dn * &rho_lo).min(gm.lo.clone());
    let flo = &sl / &den_hi;
    let fhi = if sq.families.is_empty() && !den_lo.is_zero() { Some(&sh / &den_lo) } else { None };
    Ok(Row { n: v.len(), nsq: sq.squares.len(), fam: sq.families.len(), s2, rho: (rho_lo, rho_hi), gm, flo, fhi, sq })
}

/// Text describing where the largest square and the g_mid pair sit, from the vertex tags.
fn locate(r: &Row, v: &[Pt], tags: &[String]) -> (String, String) {
    let sqs = match r.sq.squares.first() { Some(s) => format!("corners on edges {:?} = [{}]", s.edges, s.edges.iter().map(|&e| tags.get(e).cloned().unwrap_or("?".into())).collect::<Vec<_>>().join(", ")), None => "no square".into() };
    let (i, s, j, t) = &r.gm.pair;
    let (a, b) = (point(v, *i, s), point(v, *j, t));
    let (ti, tj) = (tags.get(*i).cloned().unwrap_or("?".into()), tags.get(*j).cloned().unwrap_or("?".into()));
    let across = across(&ti, &tj);
    (sqs, format!("pair a=({:.1},{:.1}) [{ti}]  b=({:.1},{:.1}) [{tj}]  -> {across}", f(&a.0), f(&a.1), f(&b.0), f(&b.1)))
}

/// Tag format: "L@1.25" (left wall at turn 1.25 of corridor A), "R@..", "La@..", "room1", "cap0".
fn across(a: &str, b: &str) -> String {
    let parse = |s: &str| -> Option<(char, String, f64)> { let (w, t) = s.split_once('@')?; Some((w.chars().next()?, w[1..].to_string(), t.parse().ok()?)) };
    match (parse(a), parse(b)) {
        (Some((wa, ca, ta)), Some((wb, cb, tb))) if wa != wb && ca == cb && (ta - tb).abs() < 0.15 => "ACROSS the corridor".into(),
        (Some((wa, ca, ta)), Some((wb, cb, tb))) if ca == cb && (ta - tb).abs() > 0.5 => format!("between DIFFERENT TURNS ({:.2} vs {:.2})", ta, tb),
        (Some(_), Some(_)) => "corridor walls, not straight across".into(),
        _ => "involves a room or cap".into(),
    }
}

fn fmt_row(name: &str, r: &Row, v: &[Pt], tags: &[String]) -> String {
    let (wsq, wgm) = locate(r, v, tags);
    let fhi = r.fhi.as_ref().map(|x| format!("{:.6}", f(x))).unwrap_or("inf (sliding families: S lower bound only)".into());
    let binding = if &sqrt_up(&q(2)) * &r.rho.1 <= r.gm.lo { "sqrt2 rho binds (PROVED)" } else if r.gm.hi < &sqrt_down(&q(2)) * &r.rho.0 { "g_mid binds (PROVED)" } else { "binding term undecided" };
    let mut o = format!("{name}: n {}  squares {}  families {}  S {:.6}\n", r.n, r.nsq, r.fam, f(&r.s2).sqrt());
    o += &format!("  rho in [{:.6}, {:.6}] PROVED   g_mid in [{:.6}, {:.6}] PROVED   {binding}\n", f(&r.rho.0), f(&r.rho.1), f(&r.gm.lo), f(&r.gm.hi));
    o += &format!("  F in [{:.6}, {fhi}] PROVED (outward rounded)\n", f(&r.flo));
    o += &format!("  largest square: {wsq}\n  g_mid {wgm}\n");
    o += &format!("ROW\t{name}\t{}\t{}\t{}\t{:.6}\t{:.6}\t{:.6}\t{:.6}\t{:.6}\t{:.6}\t{fhi}\n", r.n, r.nsq, r.fam, f(&r.s2).sqrt(), f(&r.rho.0), f(&r.gm.lo), f(&r.gm.hi), f(&r.flo), r.fhi.as_ref().map(f).unwrap_or(f64::INFINITY));
    o
}

// ------------------------------------------------------- validation
fn validate() {
    use doorways::selfcheck::{poly, rat, Checks, DUMBBELL, TRI345};
    let mut c = Checks::new("coilattack");
    c.library();
    let (eps, re) = (rat(1, 1000), rat(1, 100000));
    let inside = |w: &Width, x: &Q| w.lo <= *x && *x <= w.hi && f(&(&w.hi - &w.lo)) < 0.004;
    let cases: Vec<(&str, &str, Q, Q)> = vec![
        ("triangle 3-4-5 (rho 1, g_mid = 2 tan(A/2) = 2/3)", TRI345, rat(1, 1), rat(2, 3)),
        ("dumbbell (rho 2, g_mid 1, the corridor)", DUMBBELL, rat(2, 1), rat(1, 1)),
        ("square 2x2 (rho 1, g_mid 2 = 2 rho)", "0,0;2,0;2,2;0,2", rat(1, 1), rat(2, 1)),
    ];
    for (nm, txt, rho, gm) in cases {
        match eval(&poly(txt), &eps, &re) {
            Ok(r) => { let ok = r.rho.0 <= rho && rho <= r.rho.1 && inside(&r.gm, &gm);
                c.case(nm, "rho and g_mid inside the enclosures (width < 0.004)", &format!("rho [{:.6},{:.6}] g_mid [{:.6},{:.6}]", f(&r.rho.0), f(&r.rho.1), f(&r.gm.lo), f(&r.gm.hi)), ok); }
            Err(e) => c.case(nm, "enclosures", &format!("error {e}"), false),
        }
    }
    // 2x2 square: S = 2 but the list has sliding families -> F_hi must be reported as unknown
    match eval(&poly("0,0;2,0;2,2;0,2"), &eps, &re) {
        Ok(r) => c.case("NEGATIVE 2x2 square: S = 2 found, sliding families => F upper end must be undecided", "S^2 = 4, families > 0, F_hi none, F_lo <= sqrt2 <= ...", &format!("S^2 {}, families {}, F_hi {:?}", r.s2, r.fam, r.fhi.as_ref().map(f)), r.s2 == q(4) && r.fam > 0 && r.fhi.is_none() && f(&r.flo) <= 2f64.sqrt()),
        Err(e) => c.case("2x2 square", "F", &format!("error {e}"), false),
    }
    // 3-4-5: S = 12/7 (square on the hypotenuse? no: the largest inscribed square of a right
    // triangle with legs a,b is ab/(a+b) = 12/7 on the legs); g_mid 2/3 < sqrt2 => F = (12/7)/(2/3) = 18/7
    match eval(&poly(TRI345), &eps, &re) {
        Ok(r) => { let fx = 18.0 / 7.0; let ok = r.s2 == rat(144, 49) && f(&r.flo) <= fx && r.fhi.as_ref().map_or(false, |h| f(h) >= fx && f(h) - f(&r.flo) < 0.01);
            let ok = ok || (r.s2 == rat(144, 49) && r.fam > 0 && r.fhi.is_none() && f(&r.flo) <= fx && fx - f(&r.flo) < 0.01);
            c.case("triangle 3-4-5: S = 12/7 (legs ab/(a+b)), F = (12/7)/(2/3) = 18/7 (the library reports a family at the right angle, so only F_lo is claimed)", "S^2 = 144/49; 18/7 in F enclosure, or F_lo within 0.01 below 18/7 when families are reported", &format!("S^2 {} families {} F [{:.6},{:?}]", r.s2, r.fam, f(&r.flo), r.fhi.as_ref().map(f)), ok); }
        Err(e) => c.case("3-4-5 F", "F", &format!("error {e}"), false),
    }
    // hub polygon P(100) from the library: stored S 31.469394, g_mid [1.2423,1.2435] (midattack, gapmid)
    let p100 = poly("-800,3;-3,-3;-597,-1;-602,-599;4,-602;3,-16;7,-701;608,-798;605,1;9,0;0,9;4,601;-708,601");
    match eval(&p100, &eps, &re) {
        Ok(r) => { let ok = r.nsq == 1 && r.fam == 0 && (f(&r.s2).sqrt() - 31.469394).abs() < 1e-6 && f(&r.gm.lo) >= 1.2423 - 1e-4 && f(&r.gm.hi) <= 1.2435 + 1e-4 && (f(&r.rho.0) - 300.88).abs() < 0.01;
            c.case("hub P(100) (stored: S 31.469394, rho ~300.88, g_mid [1.2423,1.2435])", "within 1e-4", &format!("{} sq S {:.6} rho {:.4} g_mid [{:.6},{:.6}]", r.nsq, f(&r.s2).sqrt(), f(&r.rho.0), f(&r.gm.lo), f(&r.gm.hi)), ok); }
        Err(e) => c.case("P(100)", "values", &format!("error {e}"), false),
    }
    // barriers/dart4 (stored in results/barriers/dart4.gapmid.txt: S 4.151164613, rho [1.787058181,1.787076052], g_mid [0.528001745,0.528530275])
    match eval(&poly("20,0;1/10,3;6,1/7;0,-29/10"), &eps, &re) {
        Ok(r) => { let ok = r.nsq == 3 && (f(&r.s2).sqrt() - 4.151164613).abs() < 1e-8 && (f(&r.rho.0) - 1.787058).abs() < 1e-4 && f(&r.gm.lo) >= 0.528001745 - 1e-4 && f(&r.gm.hi) <= 0.528530275 + 1e-4;
            c.case("barriers/dart4 (stored: 3 squares, S 4.151164613, rho 1.787058, g_mid [0.528002,0.528530])", "within 1e-4", &format!("{} sq S {:.9} rho {:.6} g_mid [{:.6},{:.6}]", r.nsq, f(&r.s2).sqrt(), f(&r.rho.0), f(&r.gm.lo), f(&r.gm.hi)), ok); }
        Err(e) => c.case("dart4", "values", &format!("error {e}"), false),
    }
    // NEGATIVE: a self-crossing generated coil must be refused
    match eval(&poly(doorways::selfcheck::BOWTIE), &eps, &re) {
        Err(e) => c.case("NEGATIVE bow-tie must be refused", "NOT SIMPLE", &e, e == "NOT SIMPLE"),
        Ok(_) => c.case("NEGATIVE bow-tie", "NOT SIMPLE", "accepted", false),
    }
    // generator sanity: the straight control corridor (trapezoid-free rectangle 1000 x 200 with
    // blunt ends) has rho = 100 and g_mid = 200 exactly in the enclosures
    let (rv, _) = to_poly(&strip(&(0..=2).map(|k| (k as f64 * 300.0, 0.0)).collect::<Vec<_>>(), &|_| 100.0, End::Cap, End::Cap, ""));
    match eval(&rv, &eps, &re) {
        Ok(r) => c.case("generator: straight strip 600 x 200 (one collinear vertex per wall) (rho 100, g_mid 200, S 200 with families)", "rho 100 and g_mid 200 inside (g_mid width < 0.4 = 2 eps g_mid)", &format!("rho [{:.4},{:.4}] g_mid [{:.4},{:.4}] S {:.4} fam {}", f(&r.rho.0), f(&r.rho.1), f(&r.gm.lo), f(&r.gm.hi), f(&r.s2).sqrt(), r.fam), r.rho.0 <= q(100) && q(100) <= r.rho.1 && r.gm.lo <= q(200) && q(200) <= r.gm.hi && f(&(&r.gm.hi - &r.gm.lo)) < 0.4 && r.s2 == q(40000)),
        Err(e) => c.case("strip", "values", &format!("error {e}"), false),
    }
    print!("{}", c.finish());
}

// ------------------------------------------------------- polygon builders (floating, then rounded)
#[derive(Clone, Copy)]
enum End { Cap, Room(f64, usize) }

/// Strip around a polyline: returns points with tags (left wall forward, end, right wall back, start).
fn strip(c: &[(f64, f64)], half: &dyn Fn(usize) -> f64, start: End, end: End, label: &str) -> Vec<((f64, f64), String)> {
    strip_t(c, half, start, end, label, &|k| k as f64)
}
fn strip_t(c: &[(f64, f64)], half: &dyn Fn(usize) -> f64, start: End, end: End, label: &str, turn: &dyn Fn(usize) -> f64) -> Vec<((f64, f64), String)> {
    let k = c.len();
    let nrm = |i: usize| { let (a, b) = (c[i.saturating_sub(1)], c[(i + 1).min(k - 1)]); let (dx, dy) = (b.0 - a.0, b.1 - a.1); let l = (dx * dx + dy * dy).sqrt(); (-dy / l, dx / l) };
    let tan = |i: usize| { let n = nrm(i); (n.1, -n.0) };
    let mut out = Vec::new();
    let room = |out: &mut Vec<((f64, f64), String)>, i: usize, dir: f64, r: f64, m: usize, from_left: bool, tag: String| {
        // room centred beyond the end i along dir*tangent; the arc runs from the wall on one side to the other
        let (t, n, h) = (tan(i), nrm(i), half(i));
        let r = r.max(h * 1.05);
        let back = (r * r - h * h).sqrt();
        let cen = (c[i].0 + dir * t.0 * back, c[i].1 + dir * t.1 * back);
        let p_from = if from_left { (c[i].0 + h * n.0, c[i].1 + h * n.1) } else { (c[i].0 - h * n.0, c[i].1 - h * n.1) };
        let p_to = if from_left { (c[i].0 - h * n.0, c[i].1 - h * n.1) } else { (c[i].0 + h * n.0, c[i].1 + h * n.1) };
        let a0 = (p_from.1 - cen.1).atan2(p_from.0 - cen.0);
        let mut a1 = (p_to.1 - cen.1).atan2(p_to.0 - cen.0);
        // go the long way round, counter-clockwise for the polygon orientation used (left first)
        let ccw = (dir > 0.0) == from_left; // choose side so the arc goes away from the corridor
        let _ = ccw;
        // determine the direction that passes through the far point cen + dir*t*r
        let far = (dir * t.1).atan2(dir * t.0);
        let norm = |x: f64| { let mut y = x % TAU; if y < 0.0 { y += TAU } y };
        let up = norm(a1 - a0); // ccw sweep from a0 to a1
        let far_ccw = norm(far - a0) < up;
        let sweep = if far_ccw { up } else { up - TAU };
        if !far_ccw { a1 = a0 + sweep; } else { a1 = a0 + sweep; }
        for s in 1..m { let a = a0 + (a1 - a0) * s as f64 / m as f64; out.push(((cen.0 + r * a.cos(), cen.1 + r * a.sin()), tag.clone())); }
    };
    for i in 0..k { let (n, h) = (nrm(i), half(i)); out.push(((c[i].0 + h * n.0, c[i].1 + h * n.1), format!("L{label}@{:.2}", turn(i)))); }
    match end { End::Cap => {}, End::Room(r, m) => room(&mut out, k - 1, 1.0, r, m, true, format!("room{label}_end")) }
    for i in (0..k).rev() { let (n, h) = (nrm(i), half(i)); out.push(((c[i].0 - h * n.0, c[i].1 - h * n.1), format!("R{label}@{:.2}", turn(i)))); }
    match start { End::Cap => {}, End::Room(r, m) => room(&mut out, 0, -1.0, r, m, false, format!("room{label}_start")) }
    out
}

fn to_poly(pts: &[((f64, f64), String)]) -> (Vec<Pt>, Vec<String>) {
    let mut v: Vec<Pt> = Vec::new(); let mut tags = Vec::new();
    for (p, t) in pts { let r = (q(p.0.round() as i64), q(p.1.round() as i64)); if v.last() != Some(&r) { v.push(r); tags.push(t.clone()); } }
    if v.len() > 1 && v.first() == v.last() { v.pop(); tags.pop(); }
    (v, tags)
}

fn spiral_line(kind: &str, a: f64, p: f64, th0: f64, turns: f64, per_turn: usize) -> (Vec<(f64, f64)>, Vec<f64>) {
    let m = (turns * per_turn as f64).round() as usize;
    let mut c = Vec::new(); let mut tt = Vec::new();
    for i in 0..=m { let th = th0 + TAU * turns * i as f64 / m as f64;
        let r = match kind { "log" => a * (p * (th - th0)).exp(), "arch" => a + p * (th - th0), _ => a * (th / th0).powf(-0.5) };
        c.push((r * th.cos(), r * th.sin())); tt.push((th - th0) / TAU); }
    (c, tt)
}

/// Radial lead from a room centred at the origin (radius r, corridor half width h) to the inner
/// end c[0] of the coil: the room is then centred at the origin, behind a door of width 2h.
fn lead_in(c: Vec<(f64, f64)>, tt: Vec<f64>, r: f64, h: f64) -> (Vec<(f64, f64)>, Vec<f64>) {
    let (x1, y1) = c[0]; let d = (x1 * x1 + y1 * y1).sqrt(); let (ux, uy) = (x1 / d, y1 / d);
    let x0 = (r * r - h * h).max(0.0).sqrt();
    let m = 3; let mut out = Vec::new(); let mut t = Vec::new();
    for k in 0..m { let s = x0 + (d - h - x0) * k as f64 / m as f64; out.push((s * ux, s * uy)); t.push(0.0); }
    out.extend(c); t.extend(tt); (out, t)
}

fn show(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

/// One generated polygon: name|poly|tags
/// Rounded to integers, then every vertex moved by a deterministic jitter (k/97, l/89), |k| <= 48, |l| <= 44, so that
/// no two edges are exactly parallel by construction (parallel opposite walls carry sliding
/// families of squares, which would leave S only a lower bound).
fn emit(name: &str, pts: &[((f64, f64), String)]) {
    let (mut v, t) = to_poly(pts);
    let mut h = 0x9e3779b97f4a7c15u64 ^ name.len() as u64;
    for p in v.iter_mut() { h ^= h << 13; h ^= h >> 7; h ^= h << 17; p.0 += Q::new((((h % 97) as i64) - 48).into(), 97.into()); p.1 += Q::new(((((h >> 20) % 89) as i64) - 44).into(), 89.into()); }
    if v.len() < 3 || !is_simple(&v) { eprintln!("skip {name}: not simple (exact check)"); return }
    println!("{name}|{}|{}", show(&v), t.join(";"));
}

fn generate(which: &str, per_turn: usize) {
    // unit: w = 200 integer units (corridor width), so rounding is <= 0.5/200 of the width
    let w = 200.0;
    let fam_spiral = |kind: &str, nm: &str| {
        for turns in [1.0, 1.5, 2.0, 2.5] { for &pitch_rel in &[1.3f64, 1.8, 3.0] { for room in [0.0f64, 1.5, 3.0] {
            // inner radius chosen so the spacing between turns at the inner end is pitch_rel * w
            let (a, p, th0) = match kind {
                "log" => { let kappa = 0.08; let a = pitch_rel * w / ((TAU * kappa).exp() - 1.0); (a.max(room * w + w), kappa, 0.0) }
                "arch" => { let b = pitch_rel * w / TAU; (room * w + 1.2 * w + b, b, 0.0) }
                _ => { // r = C (th/th0)^-1/2 traversed outward->inward; spacing at inner end ~ pitch_rel*w
                    let th0 = 4.0 * PI; let thi = th0 + TAU * turns; let ci = (thi / th0).powf(-0.5); let co = ((thi - TAU) / th0).powf(-0.5);
                    (pitch_rel * w / (co - ci), 0.0, th0) }
            };
            let (c, tt) = spiral_line(kind, a, p, th0, turns, per_turn);
            let (c, tt) = if kind == "isqrt" { (c.into_iter().rev().collect::<Vec<_>>(), tt.into_iter().rev().map(|x| turns - x).collect::<Vec<_>>()) } else { (c, tt) };
            let st = if room > 0.0 { End::Room(room * w, 16) } else { End::Cap };
            let (c, tt) = if room > 0.0 { lead_in(c, tt, room * w, w / 2.0) } else { (c, tt) };
            let pts = strip_t(&c, &|_| w / 2.0, st, End::Cap, "", &|i| tt[i]);
            emit(&format!("{nm}_T{turns}_p{pitch_rel}_R{room}"), &pts);
        }}}
    };
    match which {
        "log" => fam_spiral("log", "log"),
        "arch" => fam_spiral("arch", "arch"),
        "isqrt" => fam_spiral("isqrt", "isqrt"),
        "double" => for turns in [0.75, 1.0, 1.5, 2.0] { for &pitch_rel in &[2.6f64, 3.5, 5.0] {
            // two log arms rotated by pi, joined through the centre by a straight segment
            let kappa = 0.08; let a = pitch_rel * w / ((TAU * kappa).exp() - 1.0);
            let (c1, t1) = spiral_line("log", a, kappa, 0.0, turns, per_turn);
            let mut c: Vec<(f64, f64)> = c1.iter().rev().cloned().collect();
            let mut tt: Vec<f64> = t1.iter().rev().map(|x| -x).collect();
            let k = 4; for j in 1..k { let s = j as f64 / k as f64; c.push((a * (1.0 - 2.0 * s), 0.0)); tt.push(0.0); }
            for (p, t) in c1.iter().zip(&t1) { c.push((-p.0, -p.1)); tt.push(*t); }
            let pts = strip_t(&c, &|_| w / 2.0, End::Cap, End::Cap, "", &|i| tt[i]);
            emit(&format!("double_T{turns}_p{pitch_rel}"), &pts);
        }},
        "room" => for turns in [0.5, 1.0, 1.5, 2.0] { for room in [2.0f64, 3.0, 4.5] { for chain in [0.0f64, 1.5, 2.5] {
            // inner room radius room*w; corridor coils around it; chain: outer room radius chain*room*w? no: chain*w
            let kappa = 0.06; let a = room * w + 1.2 * w; let (c, tt) = spiral_line("log", a, kappa, 0.0, turns, per_turn);
            let (c, tt) = lead_in(c, tt, room * w, w / 2.0);
            let end = if chain > 0.0 { End::Room(chain * w, 14) } else { End::Cap };
            let pts = strip_t(&c, &|_| w / 2.0, End::Room(room * w, 20), end, "", &|i| tt[i]);
            emit(&format!("room_T{turns}_R{room}_chain{chain}"), &pts);
        }}},
        "star" => {
            // straight corridor with rooms (controls for "room"), length matched to a 1-turn coil
            for len in [3.0f64, 6.0, 12.0] { for room in [0.0f64, 2.0, 3.0] { for chain in [0.0f64, 1.5] {
                let m = (len * 2.0) as usize; let c: Vec<(f64, f64)> = (0..=m).map(|i| (i as f64 * len * w / m as f64, 0.0)).collect();
                let st = if room > 0.0 { End::Room(room * w, 20) } else { End::Cap };
                let en = if chain > 0.0 { End::Room(chain * w, 14) } else { End::Cap };
                emit(&format!("straight_L{len}_R{room}_chain{chain}"), &strip(&c, &|_| w / 2.0, st, en, ""));
            }}}
            // star: k arms of width w and length len*w around a regular k-gon hub
            for k in [3usize, 4, 5, 6] { for len in [1.5f64, 3.0, 5.0] {
                let hub = w / 2.0 / (PI / k as f64).tan(); let mut pts = Vec::new();
                for i in 0..k { let a = TAU * i as f64 / k as f64; let (u, nn) = ((a.cos(), a.sin()), (-a.sin(), a.cos()));
                    let r1 = hub; let r2 = hub + len * w;
                    pts.push(((r1 * u.0 - w / 2.0 * nn.0, r1 * u.1 - w / 2.0 * nn.1), format!("hub{i}")));
                    pts.push(((r2 * u.0 - w / 2.0 * nn.0, r2 * u.1 - w / 2.0 * nn.1), format!("R{i}@0")));
                    pts.push(((r2 * u.0 + w / 2.0 * nn.0, r2 * u.1 + w / 2.0 * nn.1), format!("L{i}@0")));
                    pts.push(((r1 * u.0 + w / 2.0 * nn.0, r1 * u.1 + w / 2.0 * nn.1), format!("hub{i}"))); }
                // slight asymmetry (1 unit) so that the square list has no sliding families
                pts[1].0 .0 += 3.0; emit(&format!("star_k{k}_L{len}"), &pts);
            }}
            // comb: spine of width w, k teeth of width w and length len*w, gaps w
            for k in [2usize, 3, 5] { for len in [1.5f64, 3.0] {
                let mut pts = Vec::new(); let tl = len * w;
                pts.push(((0.0, 0.0), "spine".to_string())); pts.push((((2 * k) as f64 * w - w, 0.0), "spine".into()));
                for i in (0..k).rev() { let x0 = (2 * i) as f64 * w; pts.push(((x0 + w, w), format!("R{i}@0"))); pts.push(((x0 + w, w + tl), format!("R{i}@0"))); pts.push(((x0, w + tl + 3.0), format!("L{i}@0"))); pts.push(((x0, w), format!("L{i}@0"))); }
                pts.retain(|p| true);
                // remove duplicate last point at (0,w) chain into start fine
                emit(&format!("comb_k{k}_L{len}"), &pts);
            }}
        }
        _ => eprintln!("unknown family {which}"),
    }
}

// ------------------------------------------------------- io, parallel
fn read_lines(path: &str) -> Vec<(String, Vec<Pt>, Vec<String>)> {
    let body = std::fs::read_to_string(path).unwrap_or_else(|e| { println!("ERROR {e}"); std::process::exit(1) });
    body.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).filter_map(|l| {
        let mut it = l.split('|'); let n = it.next()?; let p = parse_poly(it.next()?).ok()?;
        let t: Vec<String> = it.next().map(|s| s.split(';').map(String::from).collect()).unwrap_or_else(|| vec!["?".into(); p.len()]);
        Some((n.to_string(), p, t)) }).collect()
}

fn par<F: Fn(&str, &[Pt], &[String]) -> String + Sync>(items: &[(String, Vec<Pt>, Vec<String>)], threads: usize, job: F) {
    let next = AtomicUsize::new(0);
    let outs: Mutex<Vec<Option<String>>> = Mutex::new(vec![None; items.len()]);
    std::thread::scope(|sc| { for _ in 0..threads { sc.spawn(|| loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= items.len() { break }
        let s = job(&items[k].0, &items[k].1, &items[k].2);
        eprint!("{s}");
        outs.lock().unwrap()[k] = Some(s);
    }); } });
    for s in outs.into_inner().unwrap().into_iter().flatten() { print!("{s}"); }
}

/// FLOATING POINT objective: S exact (from the complete list), rho from a coarse proved
/// enclosure, g_mid from the floating proposal only.  Constraints exact: simple, no families.
fn objective(v: &[Pt]) -> Option<(f64, f64, f64, f64, usize)> {
    if !is_simple(v) { return None }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() { return None }
    let s = f(&sq.squares.first()?.side2).sqrt();
    let rho = f(&enclose_rho(v, &Q::new(1.into(), 2000.into()), 5_000_000).ok()?).sqrt();
    let gm = propose(v, Mode::M, rho * 1.0005, 16)?.0;
    Some((s / (2f64.sqrt() * rho).min(gm), s, rho, gm, sq.squares.len()))
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn int(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 } }

fn descend(path: &str, threads: usize, secs: u64) {
    println!("# descend: FLOATING POINT objective F (g_mid proposal), UNCONFIRMED; constraints exact (simple, no sliding families)");
    let items = read_lines(path);
    let start = std::time::Instant::now();
    let res: Mutex<Vec<String>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| { for th in 0..threads { let (items, res) = (&items, &res); sc.spawn(move || {
        let (name, v0, tags0) = &items[th % items.len()];
        let mut r = Rng(th as u64 * 2654435761 + 99);
        let Some(mut cur) = objective(v0) else { res.lock().unwrap().push(format!("{name}\tstart fails constraints")); return };
        let first = cur.0;
        let (mut v, mut tags) = (v0.clone(), tags0.clone());
        let mut tries = 0u64;
        while start.elapsed().as_secs() < secs {
            tries += 1;
            let mut w = v.clone();
            let k = r.int(0, w.len() as i64 - 1) as usize;
            let step = [3i64, 10, 30, 80][r.int(0, 3) as usize];
            match r.int(0, 5) {
                0 => { let len = r.int(2, 8) as usize; let (dx, dy) = (r.int(-step, step), r.int(-step, step)); for j in 0..len { let i = (k + j) % w.len(); w[i].0 += q(dx); w[i].1 += q(dy); } }
                _ => { w[k].0 += q(r.int(-step, step)); w[k].1 += q(r.int(-step, step)); }
            }
            if let Some(o) = objective(&w) { if o.0 <= cur.0 { cur = o; v = w; } }
        }
        let _ = &mut tags;
        let line = format!("{:.5}\t{name}_d{th}\tstart F~ {first:.4}\tS {:.3} rho {:.3} gmid~ {:.3} squares {} tries {tries}  (floating point, unconfirmed)|{}|{}", cur.0, cur.1, cur.2, cur.3, cur.4, show(&v), tags.join(";"));
        println!("{line}"); { use std::io::Write; std::io::stdout().flush().ok(); }
        res.lock().unwrap().push(line);
    }); } });
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let threads = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(4).min(4);
    match a.first().map(|s| s.as_str()) {
        Some("validate") => validate(),
        Some("gen") => generate(&a[1], a.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("fam") => { let v = parse_poly(&a[1]).unwrap(); let s = inscribed_squares(&v); println!("squares {} families {:?}", s.squares.len(), s.families); }
        Some("time") => { // timing of the exact square enumeration against the vertex count
            for n in [40usize, 60, 80, 100, 120] { let v: Vec<Pt> = (0..n).map(|i| { let t = TAU * i as f64 / n as f64; let r = 1000.0 + 37.0 * ((7 * i) % 11) as f64; (q((r * t.cos()).round() as i64), q((r * t.sin()).round() as i64)) }).collect();
                let t0 = std::time::Instant::now(); let s = inscribed_squares(&v); println!("n {n}: {} squares in {:.2}s", s.squares.len(), t0.elapsed().as_secs_f64()); }
        }
        Some("scan") => {
            println!("# FLOATING POINT, UNCONFIRMED: F~ = S / min(sqrt2 rho, g_mid~); S exact list, rho coarse proved enclosure, g_mid~ floating proposal");
            let items = read_lines(&a[1]);
            par(&items, threads, |nm, v, _| match objective(v) {
                Some(o) => format!("SCAN\t{nm}\tn {}\tF~ {:.4}\tS {:.2}\trho {:.2}\tgmid~ {:.2}\tsquares {}\n", v.len(), o.0, o.1, o.2, o.3, o.4),
                None => format!("SCAN\t{nm}\tn {}\trejected (not simple, sliding families, or no proposal)\n", v.len()) });
        }
        Some("eval") => {
            validate();
            let items = read_lines(&a[1]);
            let (eps, re) = (Q::new(1.into(), 1000.into()), Q::new(1.into(), 100000.into()));
            println!("eval: rho-eps {re}, g_mid eps {eps}");
            par(&items, threads, |nm, v, t| match eval(v, &eps, &re) { Ok(r) => fmt_row(nm, &r, v, t), Err(e) => format!("{nm}: UNDECIDED / ERROR {e}\nROW\t{nm}\tERROR {e}\n") });
        }
        Some("descend") => descend(&a[1], threads, a.get(3).and_then(|x| x.parse().ok()).unwrap_or(600)),
        _ => println!("usage: coilattack validate | gen FAMILY [per_turn] | scan FILE [threads] | eval FILE [threads] | descend FILE threads secs"),
    }
}
