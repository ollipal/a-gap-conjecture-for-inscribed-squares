//! PROVED enclosure of the MIDPOINT gap g_mid of a simple polygon with rational corners.
//!
//!   reachm(a, b) = min over the two boundary arcs A from a to b of max_{x in A} |x - m|,
//!                  m = (a + b) / 2  (the centre of the chord; symmetric in a and b)
//!   g_mid        = inf { |a - b| : a != b on the boundary, reachm(a, b) >= rho }.
//!
//! Same method as gapx (which measures from a instead of from m):
//!  g_mid <= g_hi  an explicit rational pair, reachm checked exactly (the largest distance from m
//!                 over a polygonal arc is attained at a corner of the arc or at a or b, where it
//!                 is |a - b| / 2).  Proposed by a floating-point scan.
//!  g_mid >= g_lo  branch and bound over pairs of sub-segments; a cell is closed if
//!                 FAR    distance of the sub-segments >= g_lo, or
//!                 SHORT  for one arc, max( max_v |v - m_c| , (|a_c - b_c| + da + db) / 2 ) + (da + db) / 2 < rho_lo
//!                        (m moves by at most (da + db) / 2 inside the cell).
//!                 Pairs on one edge: reachm = |a - b| / 2, so they are closed by g_lo < 2 rho_lo.
//!
//!   gapmid --file PATH [--eps 1/1000] [--rho-eps 1/100000] [--name NAME]
//! Validation first; exit code 1 if it fails.  Last line: ROW, tab separated.
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }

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

/// reachm(a, b)^2, exactly.
fn reachm2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let h = d2(&a, &b) / q(4);
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &mid(&a, &b));
    fw.max(h.clone()).min(bw.max(h))
}

enum Outcome { Proved { cells: u64, deepest: u32 }, Better(usize, Q, usize, Q), Stuck(String) }

fn lower(v: &[Pt], g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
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
        let mc = mid(&ac, &bc);
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let dm = (sqrt_up(&da2) + sqrt_up(&db2)) / &two; // |m - m_c| <= dm
        let (fw, bw) = arc_maxima(v, i, j, &mc);
        let ab2 = d2(&ac, &bc);
        let half_up = sqrt_up(&ab2) / &two + &dm; // >= |a - b| / 2 in the cell
        if sqrt_up(&fw).max(half_up.clone()) + &dm < *rho_lo { continue }
        if sqrt_up(&bw).max(half_up) + &dm < *rho_lo { continue }
        if depth >= 70 {
            let h = &ab2 / q(4);
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell on edges ({i}, {j}) undecided at depth {depth}: |a-b| about {:.9}, reachm about {:.9}", f(&ab2).sqrt(), f(&r2).sqrt()));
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

/// Floating-point proposal (not part of any proof): grid of parameters k / per_edge on every
/// edge pair, the closest pair whose float reachm is >= r.  Returns exact parameters.
fn propose(v: &[Pt], r: f64, per_edge: usize) -> Option<(usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let mut best: Option<(f64, usize, usize, usize, usize)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (a, b) = (pt(i, ks as f64 / per_edge as f64), pt(j, kt as f64 / per_edge as f64));
            let d = dd(a, b);
            if d == 0.0 || best.map_or(false, |x| d >= x.0) { continue }
            let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
            let (mut fw, mut bw) = (d / 2.0, d / 2.0);
            let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], m)); if k == j { break } k = (k + 1) % n; }
            let mut k = i; loop { bw = bw.max(dd(vf[k], m)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
            if fw.min(bw) >= r { best = Some((d, i, ks, j, kt)); }
        }}
    }}
    let (mut bd, i, ks, j, kt) = best?;
    // local refinement in floating point (still only a proposal)
    let qual = |s: f64, t: f64| -> Option<f64> {
        if !(0.0..=1.0).contains(&s) || !(0.0..=1.0).contains(&t) { return None }
        let (a, b) = (pt(i, s), pt(j, t)); let d = dd(a, b);
        let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
        let (mut fw, mut bw) = (d / 2.0, d / 2.0);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], m)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], m)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        if fw.min(bw) >= r { Some(d) } else { None }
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

struct Proved { s2: Q, rho_lo: Q, rho_hi: Q, g_lo: Q, g_hi: Q }

fn compute(v: &[Pt], name: &str, eps: &Q, rho_eps: &Q, verbose: bool) -> Result<Proved, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).unwrap_or_else(Q::zero);
    let lo2 = enclose_rho(v, rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    let (mut ei, mut s, mut ej, mut t) = propose(v, f(&rho_hi) * (1.0 + 1e-7), 64).ok_or("no proposal")?;
    if reachm2(v, ei, &s, ej, &t) < rho_hi2 { return Err("proposal did not qualify exactly".into()); }
    let mut rounds = 0;
    let (g_lo, g_hi, cells) = loop {
        rounds += 1;
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * q(2) * &rho_lo);
        match lower(v, &g_lo, &rho_lo, &rho_hi2, &g_hi2, 200_000_000) {
            Outcome::Proved { cells, .. } => break (g_lo, sqrt_up(&g_hi2), cells),
            Outcome::Better(i2, s2n, j2, t2n) if rounds < 5000 => { ei = i2; s = s2n; ej = j2; t = t2n; }
            Outcome::Better(..) => return Err("kept finding better pairs".into()),
            Outcome::Stuck(w) => return Err(format!("lower bound NOT proved: {w}")),
        }
    };
    if verbose {
        let sl = sqrt_down(&s2);
        println!("{name}: n {}  squares {} (families {})  S {:.9}", v.len(), sq.squares.len(), sq.families.len(), f(&s2).sqrt());
        println!("rho in [{:.9}, {:.9}] PROVED", f(&rho_lo), f(&rho_hi));
        println!("g_mid in [{:.9}, {:.9}] PROVED ({cells} cells, {rounds} rounds)   g_mid/rho in [{:.6}, {:.6}]", f(&g_lo), f(&g_hi), f(&(&g_lo / &rho_hi)), f(&(&g_hi / &rho_lo)));
        println!("S/g_mid >= {:.6} PROVED{}", f(&(&sl / &g_hi)), if sq.families.is_empty() { "" } else { " (S lower bound only: families)" });
        println!("ROW\t{name}\t{}\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.6}\t{:.6}", v.len(), sq.squares.len(), f(&s2).sqrt(), f(&rho_lo), f(&rho_hi), f(&g_lo), f(&g_hi), f(&(&sl / &g_hi)), f(&(&sqrt_up(&s2) / &g_lo)));
    }
    Ok(Proved { s2, rho_lo, rho_hi, g_lo, g_hi })
}

fn validation() {
    use doorways::selfcheck::{poly, rat, Checks, BOWTIE, DUMBBELL, TRI345};
    let mut c = Checks::new("gapmid");
    c.library();
    let (eps, re) = (rat(1, 1000), rat(1, 100000));
    let mut known = |c: &mut Checks, nm: &str, txt: &str, rho: Q, g: Q| match compute(&poly(txt), "validation", &eps, &re, false) {
        Ok(p) => { let ok = p.rho_lo <= rho && rho <= p.rho_hi && p.g_lo <= g && g <= p.g_hi && f(&(&p.g_hi - &p.g_lo)) < 0.004;
            c.case(nm, &format!("rho {rho}, g_mid {g} inside, width < 0.004"), &format!("rho [{:.6},{:.6}] g_mid [{:.6},{:.6}]", f(&p.rho_lo), f(&p.rho_hi), f(&p.g_lo), f(&p.g_hi)), ok) }
        Err(e) => c.case(nm, "enclosure", &format!("error {e}"), false),
    };
    // 3-4-5: pair at the corner of angle A, |a-A| = p, |b-A| = q: the short arc has max(|A - m|, |a-b|/2);
    // |a-b|/2 >= 1 costs |a-b| >= 2; |A - m| >= 1 with least |a-b| at p = q gives |a-b| = 2 tan(A/2).
    // tan(A/2) = 1/3, 1/2, 1 for the three corners, so g_mid = 2/3 (gapx: g = 3/5).
    known(&mut c, "right triangle 3-4-5 (rho 1, g_mid = 2 tan(A/2) = 2/3)", TRI345, rat(1, 1), rat(2, 3));
    // square side 2: rho = 1; corner pairs need |A - m| = |a - b|/2 >= 1, opposite sides |a - b| = 2: g_mid = 2.
    known(&mut c, "square 2 x 2 (rho 1, g_mid = 2 = 2 rho)", "0,0;2,0;2,2;0,2", rat(1, 1), rat(2, 1));
    // dumbbell: the corridor walls, |a - b| = 1, m in the corridor, both arcs run round a room.
    known(&mut c, "dumbbell (rho 2, g_mid = 1, the corridor)", DUMBBELL, rat(2, 1), rat(1, 1));
    let sqp = poly("0,0;2,0;2,2;0,2");
    c.eq("reachm^2 of a = (1,0), b = (1,2) on the 2 x 2 square (m = (1,1), corners at distance sqrt 2)", rat(2, 1), reachm2(&sqp, 0, &rat(1, 2), 2, &rat(1, 2)));
    match compute(&poly(BOWTIE), "validation", &eps, &re, false) {
        Err(e) => c.case("NEGATIVE bow-tie (not simple: must be refused)", "error NOT SIMPLE", &format!("error {e}"), e == "NOT SIMPLE"),
        Ok(_) => c.case("NEGATIVE bow-tie (not simple: must be refused)", "error NOT SIMPLE", "an enclosure", false),
    }
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut eps, mut rho_eps, mut text, mut name) = (Q::new(1.into(), 1000.into()), Q::new(1.into(), 100000.into()), None, String::from("polygon"));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--eps" => { eps = parse_q(&args[i + 1])?; i += 1 }
            "--rho-eps" => { rho_eps = parse_q(&args[i + 1])?; i += 1 }
            "--name" => { name = args[i + 1].clone(); i += 1 }
            "--file" => { let b = std::fs::read_to_string(&args[i + 1]).map_err(|e| e.to_string())?;
                text = Some(b.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty")?.to_string()); i += 1 }
            o => text = Some(o.to_string()),
        }
        i += 1;
    }
    validation();
    let v = parse_poly(&text.ok_or("usage: gapmid --file PATH")?)?;
    compute(&v, &name, &eps, &rho_eps, true).map(|_| ())
}

fn main() { if let Err(e) = run() { println!("ERROR {e}"); std::process::exit(1); } }
