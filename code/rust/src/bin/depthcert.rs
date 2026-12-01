//! depthcert: exact certificates for the statement (DC_g) of `depthg`:
//! "some cyclic inscribed square contains, in its closed region, a point at distance
//! >= kappa * g from the polygon".  Nothing here is decided in floating point; floats only
//! propose the pair that bounds g from above (checked exactly) and order nothing else.
//!
//! For a polygon with rational corners the program proves, in rational arithmetic:
//!
//!  squares    the list of `exact::inscribed_squares`, each one RE-VERIFIED here (four corners
//!             forming a square, each on its closed edge).  The list is complete only if the
//!             enumerator reports no family; with families every upper bound is UNDECIDED.
//!  cyclic     the position of a corner on the boundary is (edge, parameter), a corner at the
//!             end of an edge being moved to the start of the next; the square is cyclic iff the
//!             four positions, read round the square, are monotone round the boundary.  Exact
//!             comparisons of rationals.
//!  delta      delta(Q) = max over the closed square of the distance to the polygon.  Branch and
//!             bound on dyadic cells of the square: the cell centre c is a rational point of the
//!             closed square, dist(c)^2 is rational, and dist is 1-Lipschitz, so on the cell
//!             dist <= sqrt_up(dist(c)^2) + sqrt_up(half diagonal^2).  The largest such bound
//!             over the open cells is a PROVED upper bound, the largest sqrt_down(dist(c)^2) a
//!             PROVED lower bound.
//!  g, rho     as in `gapx` (the routines are copied from it): rho by witness and covering,
//!             g <= |a - b| for an exact pair with reach >= rho_hi (or g <= rho, Lemma basic (2)
//!             of the gap draft, if no pair is certified), g >= g_lo by branch and bound.
//!
//!   depthcert validate
//!   depthcert full  <file of name|poly lines> [tol, default 1/100000] [eps of g, default 1/1000]
//!   depthcert alive <file of name|poly lines> [tol, default 1/10000]
//!   depthcert cyc   <file of name|poly lines>
//!
//! `full`: enclosure of delta over the cyclic squares and upper bound over ALL squares, enclosure
//! of g, and the two decisions "delta/g < 1/sqrt2" and "delta/g >= 1/sqrt2".  `alive`: only what
//! the lower bound of delta/g needs (one cyclic square, a point in it, an upper bound of g).
//! `cyc`: squares and the exact cyclic count.  Every mode prints the validation first.
//! Decimals printed for bounds are rounded in the safe direction (lower bounds down, upper up).
use doorways::exact::{bd2, enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Square, Q};
use doorways::fp;
use glam::DVec2;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::BinaryHeap;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }

/// Decimal with `d` places, rounded down (`up` false) or up (`up` true), exactly.
fn dec(x: &Q, d: usize, up: bool) -> String {
    let s = num_traits::pow(BigInt::from(10), d);
    let y = x * Q::from_integer(s.clone());
    let n = if up { y.ceil().to_integer() } else { y.floor().to_integer() };
    let neg = n.is_negative();
    let a = n.abs();
    let (ip, fp_) = (&a / &s, &a % &s);
    format!("{}{}.{:0>width$}", if neg { "-" } else { "" }, ip, fp_.to_string(), width = d)
}

// ------------------------------------------------------------------ squares, exactly

/// Parameter of `c` on the closed edge `e`, if it lies on it (exact).
fn on_edge(v: &[Pt], e: usize, c: &Pt) -> Option<Q> {
    let n = v.len();
    let (a, b) = (&v[e], &v[(e + 1) % n]);
    let (d, w) = (sub(b, a), sub(c, a));
    if !(&d.0 * &w.1 - &d.1 * &w.0).is_zero() { return None }
    let t = (&d.0 * &w.0 + &d.1 * &w.1) / (&d.0 * &d.0 + &d.1 * &d.1);
    if t.is_negative() || t > Q::one() { None } else { Some(t) }
}
/// Exact: the four corners form a square with the stated side, counter-clockwise, each on its edge.
fn verify_square(v: &[Pt], s: &Square) -> bool {
    let c = &s.corners;
    let w = sub(&c[1], &c[0]);
    let r = (-w.1.clone(), w.0.clone());
    let ok_shape = !(w.0.is_zero() && w.1.is_zero())
        && sub(&c[2], &c[1]) == r
        && sub(&c[3], &c[0]) == r
        && d2(&c[1], &c[0]) == s.side2;
    ok_shape && (0..4).all(|j| on_edge(v, s.edges[j], &c[j]).is_some())
}
/// Boundary position of corner j: (edge, parameter in [0, 1)).
fn position(v: &[Pt], s: &Square, j: usize) -> Option<(usize, Q)> {
    let t = on_edge(v, s.edges[j], &s.corners[j])?;
    Some(if t == Q::one() { ((s.edges[j] + 1) % v.len(), Q::zero()) } else { (s.edges[j], t) })
}
/// Four boundary positions read round the square: monotone round the boundary?  None if two agree.
fn order_cyclic(p: &[(usize, Q)]) -> Option<bool> {
    for i in 0..4 { for j in i + 1..4 { if p[i] == p[j] { return None } } }
    let asc = (0..4).filter(|&j| p[j] < p[(j + 1) % 4]).count();
    Some(asc == 3 || asc == 1)
}
fn cyclic(v: &[Pt], s: &Square) -> Option<bool> {
    let p: Option<Vec<(usize, Q)>> = (0..4).map(|j| position(v, s, j)).collect();
    order_cyclic(&p?)
}

// ------------------------------------------------------------------ depth over a closed square

struct Enc { lo2: Q, lo_pt: Pt, hi: Q, cells: usize, closed: bool }

/// Enclosure of max over the closed square of dist(., polygon): lo2 = dist(lo_pt)^2 with lo_pt a
/// rational point of the closed square; hi a proved upper bound.  `closed` = the tolerance was met
/// (hi <= sqrt_down(max(lo2, bar2)) + tol); hi is a valid upper bound either way.
fn depth_enclosure(v: &[Pt], s: &Square, tol: &Q, bar2: &Q, max_cells: usize) -> Enc {
    let o = &s.corners[0];
    let (e1, e2) = (sub(&s.corners[1], o), sub(&s.corners[3], o));
    let eval = |iu: u64, iw: u64, lev: u32| -> (Q, Pt, Q) {
        let den = Q::from_integer(BigInt::one() << (lev + 1));
        let (a, b) = (Q::from_integer((2 * iu + 1).into()) / &den, Q::from_integer((2 * iw + 1).into()) / &den);
        let c = (&o.0 + &a * &e1.0 + &b * &e2.0, &o.1 + &a * &e1.1 + &b * &e2.1);
        let dd = bd2(v, &c);
        // half diagonal of a cell of side (side / 2^lev): squared = side^2 / (2 * 4^lev)
        let h2 = &s.side2 / Q::from_integer(BigInt::from(2) << (2 * lev));
        let ub = sqrt_up(&dd) + sqrt_up(&h2);
        (dd, c, ub)
    };
    let mut heap: BinaryHeap<(Q, u64, u64, u32)> = BinaryHeap::new();
    let (dd, c, ub) = eval(0, 0, 0);
    let mut e = Enc { lo2: dd, lo_pt: c, hi: ub.clone(), cells: 1, closed: false };
    heap.push((ub, 0, 0, 0));
    while let Some((ub, iu, iw, lev)) = heap.pop() {
        // ub is the largest bound of all open cells, the popped one included
        e.hi = ub.clone();
        let bar = if e.lo2 > *bar2 { &e.lo2 } else { bar2 };
        if ub <= sqrt_down(bar) + tol { e.closed = true; break }
        if e.cells >= max_cells || lev >= 60 { break }
        for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            let (dd, c, ub) = eval(2 * iu + a, 2 * iw + b, lev + 1);
            e.cells += 1;
            if dd > e.lo2 { e.lo2 = dd; e.lo_pt = c }
            heap.push((ub, 2 * iu + a, 2 * iw + b, lev + 1));
        }
    }
    e
}

// ------------------------------------------------------------------ the gap (copied from gapx.rs)

fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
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
enum Outcome { Proved, Better(usize, Q, usize, Q), Stuck(String) }
fn lower(v: &[Pt], g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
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
        let (fw, bw) = arc_maxima(v, i, j, &ac);
        let ab2 = d2(&ac, &bc);
        let ab_up = sqrt_up(&ab2) + &db;
        if sqrt_up(&fw).max(ab_up.clone()) + &da < *rho_lo { continue }
        if sqrt_up(&bw).max(ab_up) + &da < *rho_lo { continue }
        if depth >= 70 {
            let r2 = fw.max(ab2.clone()).min(bw.max(ab2.clone()));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell on edges ({i}, {j}) undecided at depth {depth}"));
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    Outcome::Proved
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

struct Gap { rho_lo: Q, rho_hi: Q, g_hi2: Q, g_hi: Q, how: &'static str, g_lo: Option<Q>, lo_note: String }

/// rho in [rho_lo, rho_hi], g <= g_hi, and (if `want_lower`) g >= g_lo.  All proved, or an error.
fn gap(v: &[Pt], eps: &Q, rho_eps: &Q, want_lower: bool, rho_cells: usize) -> Result<Gap, String> {
    let lo2 = enclose_rho(v, rho_eps, rho_cells)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect();
    let mut pair: Option<(usize, Q, usize, Q)> = None;
    for k in 0..7 {
        let slack = 1e-9 * 10f64.powi(k);
        let (_, x, y) = fp::neck_width_r(&vf, f(&rho_hi) * (1.0 + slack), 400);
        if !(x.is_finite() && y.is_finite()) { continue }
        let (ei, s) = locate(v, &vf, x);
        let (ej, t) = locate(v, &vf, y);
        if (ei != ej || s != t) && reach2(v, ei, &s, ej, &t) >= rho_hi2 { pair = Some((ei, s, ej, t)); break }
    }
    // g <= rho always (gap draft, Lemma basic (2)); a certified pair can only improve on it
    let mut g_hi2 = rho_hi2.clone();
    let mut how = "g <= rho (lemma)";
    if let Some((ei, s, ej, t)) = &pair {
        let p2 = d2(&point(v, *ei, s), &point(v, *ej, t));
        if p2 < g_hi2 { g_hi2 = p2; how = "pair" }
    }
    let mut out = Gap { rho_lo: rho_lo.clone(), rho_hi, g_hi2: g_hi2.clone(), g_hi: sqrt_up(&g_hi2), how, g_lo: None, lo_note: String::from("not asked") };
    if !want_lower { return Ok(out) }
    for _ in 0..40 {
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * &rho_lo);
        match lower(v, &g_lo, &rho_lo, &rho_hi2, &g_hi2, 20_000_000) {
            Outcome::Proved => { out.g_lo = Some(g_lo); out.lo_note = String::from("proved"); break }
            Outcome::Better(i, s, j, t) => { g_hi2 = d2(&point(v, i, &s), &point(v, j, &t)); out.g_hi2 = g_hi2.clone(); out.g_hi = sqrt_up(&g_hi2); out.how = "pair"; }
            Outcome::Stuck(why) => { out.lo_note = format!("UNDECIDED: {why}"); break }
        }
    }
    Ok(out)
}

// ------------------------------------------------------------------ one polygon

#[derive(PartialEq, Clone, Copy)]
enum Mode { Full, Alive, Cyc }

struct Cert {
    n: usize, nsq: usize, fam: usize, ncyc: usize, cyc_undecided: usize, bad_squares: usize,
    /// squares with a corner at a corner of the polygon (not in general position), all and cyclic
    at_vertex: usize, at_vertex_cyc: usize,
    /// exact lower bound of delta over the cyclic squares: (dist^2, point, index of the square)
    l_cyc: Option<(Q, Pt, usize)>,
    u_cyc: Option<Q>, u_all: Option<Q>, all_closed: bool, cells: usize,
    gap: Option<Result<Gap, String>>,
    side2_max: Q,
}

fn certify(v: &[Pt], mode: Mode, tol_rel: &Q, eps: &Q) -> Result<Cert, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    let res = inscribed_squares(v);
    let bad = res.squares.iter().filter(|s| !verify_square(v, s)).count();
    let cyc: Vec<Option<bool>> = res.squares.iter().map(|s| cyclic(v, s)).collect();
    let side2_max = res.squares.first().map_or_else(Q::zero, |s| s.side2.clone());
    let mut c = Cert { n: v.len(), nsq: res.squares.len(), fam: res.families.len(),
        ncyc: cyc.iter().filter(|x| **x == Some(true)).count(), cyc_undecided: cyc.iter().filter(|x| x.is_none()).count(),
        at_vertex: 0, at_vertex_cyc: 0, bad_squares: bad, l_cyc: None, u_cyc: None, u_all: None, all_closed: true, cells: 0, gap: None, side2_max: side2_max.clone() };
    for (k, s) in res.squares.iter().enumerate() {
        let touches = (0..4).any(|j| on_edge(v, s.edges[j], &s.corners[j]).is_some_and(|t| t.is_zero() || t == Q::one()));
        if touches { c.at_vertex += 1; if cyc[k] == Some(true) { c.at_vertex_cyc += 1 } }
    }
    if mode == Mode::Cyc || bad > 0 { return Ok(c) }
    let tol = tol_rel * sqrt_up(&side2_max);
    // squares are listed largest first
    for (k, s) in res.squares.iter().enumerate() {
        let is_cyc = cyc[k] == Some(true);
        let bar2 = c.l_cyc.as_ref().map_or_else(Q::zero, |l| l.0.clone());
        if mode == Mode::Alive {
            // only a lower bound is wanted: a square of side s has no point deeper than s / sqrt2
            if !is_cyc || &s.side2 / q(2) <= bar2 { continue }
            let e = depth_enclosure(v, s, &tol, &bar2, 20_000);
            c.cells += e.cells;
            if c.l_cyc.as_ref().map_or(true, |l| e.lo2 > l.0) { c.l_cyc = Some((e.lo2, e.lo_pt, k)) }
            continue;
        }
        // full: the upper bound of every square is wanted.  An undecided square is counted with
        // the cyclic ones for the upper bound and never for the lower bound.
        let e = depth_enclosure(v, s, &tol, &Q::zero(), 400_000);
        c.cells += e.cells;
        c.all_closed &= e.closed;
        if c.u_all.as_ref().map_or(true, |u| e.hi > *u) { c.u_all = Some(e.hi.clone()) }
        if cyc[k] != Some(false) && c.u_cyc.as_ref().map_or(true, |u| e.hi > *u) { c.u_cyc = Some(e.hi.clone()) }
        if is_cyc && c.l_cyc.as_ref().map_or(true, |l| e.lo2 > l.0) { c.l_cyc = Some((e.lo2, e.lo_pt, k)) }
    }
    // the lower bound of delta/g needs only an upper bound of g: a coarser rho is enough there
    c.gap = Some(gap(v, eps, &Q::new(1.into(), if mode == Mode::Full { 100_000 } else { 1000 }.into()), mode == Mode::Full, if mode == Mode::Full { 4_000_000 } else { 300_000 }));
    Ok(c)
}

/// "x / y < 1/sqrt2" for positive rationals, exactly: 2 x^2 < y^2.
fn below_inv_sqrt2(x: &Q, y: &Q) -> bool { q(2) * x * x < y * y }

fn row(name: &str, c: &Cert, mode: Mode) -> String {
    let mut s = format!("{name}\t{}\t{}\t{}\t{}\t{}", c.n, c.nsq, c.fam, c.ncyc, c.cyc_undecided);
    if c.bad_squares > 0 { return format!("{s}\tUNDECIDED: {} listed squares failed the exact re-verification", c.bad_squares) }
    if mode == Mode::Cyc { return format!("{s}\t{}\t{}", c.at_vertex, c.at_vertex_cyc) }
    let g = match &c.gap { Some(Ok(g)) => g, Some(Err(e)) => return format!("{s}\tUNDECIDED: gap: {e}"), None => return s };
    let l = c.l_cyc.as_ref().map(|l| sqrt_down(&l.0));
    let ratio_lo = l.as_ref().map(|l| l / &g.g_hi);
    s += &format!("\t{}\t{}\t{}\t{}\t{}", dec(&g.rho_lo, 6, false), dec(&g.rho_hi, 6, true),
        g.g_lo.as_ref().map_or_else(|| String::from("-"), |x| dec(x, 6, false)), dec(&g.g_hi, 6, true), g.how);
    s += &format!("\t{}", ratio_lo.as_ref().map_or_else(|| String::from("-"), |r| dec(r, 5, false)));
    if mode == Mode::Alive {
        return s + if ratio_lo.is_some() { "\tLOWER BOUND CERTIFIED" } else { "\tUNDECIDED: no cyclic square" };
    }
    let complete = c.fam == 0;
    let hi = |u: &Option<Q>| match (u, &g.g_lo) { (Some(u), Some(gl)) => dec(&(u / gl), 5, true), _ => String::from("-") };
    s += &format!("\t{}\t{}", hi(&c.u_cyc), hi(&c.u_all));
    // decisions
    let below = match (&c.u_all, &g.g_lo) {
        (Some(u), Some(gl)) if complete => if below_inv_sqrt2(u, gl) { "PROVED (all squares)" } else { "not proved" },
        (_, None) => "UNDECIDED (no lower bound of g)",
        _ => "UNDECIDED (sliding families: the list of squares is not complete)",
    };
    // exact in the squares: 2 dist(point)^2 >= (upper bound of g)^2, both rational
    let at_least = match &c.l_cyc { Some(l) if q(2) * &l.0 >= g.g_hi2 => "PROVED", Some(_) => "not proved", None => "UNDECIDED (no cyclic square)" };
    s += &format!("\tdelta/g < 1/sqrt2: {below}\tdelta/g >= 1/sqrt2: {at_least}\ttolerance met: {}\tcells {}\tg_lo: {}", c.all_closed, c.cells, g.lo_note);
    if let Some((_, p, k)) = &c.l_cyc { s += &format!("\tdeep point ({}, {}) in square #{k}", dec(&p.0, 9, false), dec(&p.1, 9, false)) }
    s
}

fn header(mode: Mode) -> &'static str {
    match mode {
        Mode::Cyc => "name\tn\tsquares\tfamilies\tcyclic (exact)\tcyclic undecided\tsquares with a corner at a polygon corner\tcyclic ones among them",
        Mode::Alive => "name\tn\tsquares\tfamilies\tcyclic (exact)\tcyclic undecided\trho_lo\trho_hi\tg_lo\tg_hi\tg_hi from\tdelta/g >= (cyclic squares)\tverdict",
        Mode::Full => "name\tn\tsquares\tfamilies\tcyclic (exact)\tcyclic undecided\trho_lo\trho_hi\tg_lo\tg_hi\tg_hi from\tdelta/g >= (cyclic squares)\tdelta/g <= (cyclic squares)\tdelta/g <= (all squares)\tbelow\tat least\ttolerance\tcells\tg_lo\tpoint",
    }
}

// ------------------------------------------------------------------ validation

const GON41: &str = "8520,-1441;17459,-4193;30139,1602;21612,13029;10958,16301;4355,11492;4206,14777;8674,16950;4012,33252;-5419,27858;-14962,26447;-12853,15853;-10853,11937;-9463,9051;-8578,7327;-12850,7854;-24104,11256;-28006,12388;-29796,12453;-30989,12790;-34348,9764;-43770,1122;-43787,-34682;-30718,-46792;-29249,-47797;-24963,-32803;-22278,-35428;-23704,-33123;-22752,-29458;-20621,-26211;-13215,-19965;-4413,-5606;-3134,-11741;7122,-28338;11304,-17428;10864,-17782;10409,-18194;14003,-13943;11583,-9233;13766,-11204;13156,-10186";
const H135: &str = "-1084,15;15,15;-128,-21;-771,-2;-804,-794;39,-797;12,-95;41,-12;55,-941;859,-1083;848,14;71,11;-10,101;25,816;-948,800;-1075,402";

/// Checks against known exact answers.  Returns false if any check fails.
fn validate() -> bool {
    let mut ok = true;
    let mut say = |what: &str, pass: bool| { println!("VALIDATION {}: {what}", if pass { "ok  " } else { "FAIL" }); ok &= pass };
    let tol = Q::new(1.into(), 100_000.into());
    // 0. the order test and the rounding of decimals
    let p = |a: [usize; 4]| -> Vec<(usize, Q)> { a.iter().map(|&e| (e, Q::zero())).collect() };
    say("order test: 0123, 1230, 3210, 2103, 0321 cyclic; 0132, 0213, 0231, 0312 crossed; a repeated position undecided",
        order_cyclic(&p([0, 1, 2, 3])) == Some(true) && order_cyclic(&p([1, 2, 3, 0])) == Some(true) && order_cyclic(&p([3, 2, 1, 0])) == Some(true)
        && order_cyclic(&p([2, 1, 0, 3])) == Some(true) && order_cyclic(&p([0, 2, 1, 3])) == Some(false) && order_cyclic(&p([0, 1, 3, 2])) == Some(false)
        && order_cyclic(&p([0, 3, 2, 1])) == Some(true) && order_cyclic(&p([0, 2, 3, 1])) == Some(false) && order_cyclic(&p([0, 3, 1, 2])) == Some(false) && order_cyclic(&p([0, 0, 1, 2])).is_none());
    say("decimals: 2/3 down 0.66666, up 0.66667; -2/3 down -0.66667", dec(&Q::new(2.into(), 3.into()), 5, false) == "0.66666" && dec(&Q::new(2.into(), 3.into()), 5, true) == "0.66667" && dec(&Q::new((-2).into(), 3.into()), 5, false) == "-0.66667");
    // 1. unit square: sliding family reported; the square itself is listed and cyclic; delta = rho = g = 1/2
    match parse_poly("0,0;1,0;1,1;0,1").and_then(|v| certify(&v, Mode::Full, &tol, &Q::new(1.into(), 1000.into())).map(|c| (v, c))) {
        Ok((_, c)) => {
            let half = Q::new(1.into(), 2.into());
            say(&format!("unit square: a sliding family is reported ({} quadruples), so upper bounds must come out UNDECIDED", c.fam), c.fam > 0 && row("", &c, Mode::Full).contains("delta/g < 1/sqrt2: UNDECIDED"));
            let l = c.l_cyc.as_ref().map(|l| l.0.clone());
            say("unit square: exact lower bound of delta is 1/2 = rho (dist^2 = 1/4 at a point of a cyclic square)", l == Some(&half * &half));
            say("unit square: upper bound of delta over the listed squares in [1/2, 1/2 + 1e-4]", c.u_all.as_ref().is_some_and(|u| *u >= half && *u <= &half + Q::new(1.into(), 10_000.into())));
            match &c.gap {
                Some(Ok(g)) => say(&format!("unit square: rho in [{}, {}] contains 1/2; g in [{}, {}] contains 1/2 (g = rho)", dec(&g.rho_lo, 6, false), dec(&g.rho_hi, 6, true), g.g_lo.as_ref().map_or_else(|| String::from("?"), |x| dec(x, 6, false)), dec(&g.g_hi, 6, true)),
                    g.rho_lo <= half && half <= g.rho_hi && g.g_hi >= half && g.g_lo.as_ref().is_some_and(|x| *x <= half)),
                _ => say("unit square: gap enclosure", false),
            }
        }
        Err(e) => say(&format!("unit square: {e}"), false),
    }
    // 2. right triangle (0,0),(4,0),(0,4): the corner square [0,2]^2 is cyclic and contains the incentre, so delta = rho = 4 - 2 sqrt2
    match parse_poly("0,0;4,0;0,4").and_then(|v| certify(&v, Mode::Full, &tol, &Q::new(1.into(), 1000.into()))) {
        Ok(c) => {
            // l <= 4 - 2 sqrt2 <= u  iff  (4 - l)^2 >= 8 >= (4 - u)^2
            let l = c.l_cyc.as_ref().map(|l| sqrt_down(&l.0));
            let inside = match (&l, &c.u_cyc) { (Some(l), Some(u)) => { let (a, b) = (q(4) - l, q(4) - u); &a * &a >= q(8) && &b * &b <= q(8) && b.is_positive() } _ => false };
            say(&format!("right triangle 4,4: squares {} (cyclic {}), families {}; delta in [{}, {}] contains 4 - 2 sqrt2 = 1.171572... (exact comparison)", c.nsq, c.ncyc, c.fam,
                l.as_ref().map_or_else(|| String::from("?"), |x| dec(x, 6, false)), c.u_cyc.as_ref().map_or_else(|| String::from("?"), |x| dec(x, 6, true))), inside);
        }
        Err(e) => say(&format!("right triangle: {e}"), false),
    }
    // 3. H(135): 7 squares, all cyclic (gap draft, Section counter)
    match parse_poly(H135).and_then(|v| certify(&v, Mode::Cyc, &tol, &tol)) {
        Ok(c) => say(&format!("H(135): squares {} cyclic {} families {} (filed: 7, all cyclic, none)", c.nsq, c.ncyc, c.fam), c.nsq == 7 && c.ncyc == 7 && c.fam == 0 && c.bad_squares == 0),
        Err(e) => say(&format!("H(135): {e}"), false),
    }
    // 4. integer 41-gon: the largest square is cyclic and empty, so delta = S / sqrt2 exactly; g in [13586.979863, 13587.115736] filed
    match parse_poly(GON41).and_then(|v| certify(&v, Mode::Full, &tol, &Q::new(1.into(), 100_000.into())).map(|c| (v, c))) {
        Ok((v, c)) => {
            let res = inscribed_squares(&v);
            let big = &res.squares[0];
            let two = q(2);
            let centre = ((&big.corners[0].0 + &big.corners[2].0) / &two, (&big.corners[0].1 + &big.corners[2].1) / &two);
            let half = &big.side2 / &two;
            say(&format!("integer 41-gon: squares {} families {} cyclic {} (filed 7, 0, 3); largest square cyclic, side^2 = {} (filed 184609714)", c.nsq, c.fam, c.ncyc, big.side2),
                c.nsq == 7 && c.fam == 0 && c.ncyc == 3 && cyclic(&v, big) == Some(true) && big.side2 == q(184_609_714));
            say("integer 41-gon: dist(centre of the largest square)^2 == side^2 / 2 exactly (the square is empty: delta = S / sqrt2)", bd2(&v, &centre) == half);
            let l2 = c.l_cyc.as_ref().map(|l| l.0.clone());
            say("integer 41-gon: branch and bound gives lower bound^2 == side^2/2 and S/sqrt2 <= upper bound <= S/sqrt2 + 1e-4 S", l2 == Some(half.clone())
                && c.u_cyc.as_ref().is_some_and(|u| u * u >= half && *u <= sqrt_up(&half) + sqrt_up(&big.side2) / q(10_000)));
            match &c.gap {
                Some(Ok(g)) => {
                    let (flo, fhi) = (parse_q("13586.979863").unwrap_or_else(|_| Q::zero()), parse_q("13587.115736").unwrap_or_else(|_| Q::zero()));
                    let gl = g.g_lo.clone().unwrap_or_else(Q::zero);
                    say(&format!("integer 41-gon: g in [{}, {}] (filed [13586.979863, 13587.115736])", dec(&gl, 6, false), dec(&g.g_hi, 6, true)), gl >= flo && g.g_hi <= fhi && gl.is_positive());
                    // 1/sqrt2 in [l / g_hi, u / g_lo]
                    let l = sqrt_down(&half);
                    let lo_ok = q(2) * &l * &l <= &g.g_hi * &g.g_hi;
                    let hi_ok = c.u_cyc.as_ref().is_some_and(|u| q(2) * u * u >= &gl * &gl);
                    let text = row("", &c, Mode::Full);
                    say("integer 41-gon: 1/sqrt2 lies in the enclosure of delta/g; '>= 1/sqrt2' is PROVED (2 delta^2 = S^2 >= g_hi^2, exact), '< 1/sqrt2' is not, upper bound 0.70712", lo_ok && hi_ok && text.contains("delta/g < 1/sqrt2: not proved") && text.contains("delta/g >= 1/sqrt2: PROVED") && text.contains("\t0.70710\t0.70712\t0.70712\t"));
                    println!("           row: {}", text.trim_start());
                }
                _ => say("integer 41-gon: gap enclosure", false),
            }
        }
        Err(e) => say(&format!("integer 41-gon: {e}"), false),
    }
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED: the rows below are not to be used" });
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let mode = match a.first().map(String::as_str) {
        Some("validate") => { let ok = validate(); std::process::exit(i32::from(!ok)) }
        Some("perturb") => { perturb(&a); return }
        Some("full") => Mode::Full,
        Some("alive") => Mode::Alive,
        Some("cyc") => Mode::Cyc,
        _ => { eprintln!("usage: depthcert validate | full <file> [tol] [eps] | alive <file> [tol] | cyc <file>"); std::process::exit(2) }
    };
    let Some(file) = a.get(1) else { eprintln!("file missing"); std::process::exit(2) };
    let rat = |k: usize, d: &str| a.get(k).map_or(d, String::as_str).to_string();
    let (Ok(tol), Ok(eps)) = (parse_q(&rat(2, if mode == Mode::Alive { "1/10000" } else { "1/100000" })), parse_q(&rat(3, "1/1000"))) else { eprintln!("bad tolerance"); std::process::exit(2) };
    if !validate() { std::process::exit(1) }
    let Ok(text) = std::fs::read_to_string(file) else { eprintln!("cannot read {file}"); std::process::exit(2) };
    let lines: Vec<(String, String)> = text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| match l.split_once('|') {
        Some((n, p)) => (n.to_string(), p.to_string()),
        None => (file.clone(), l.to_string()),
    }).collect();
    println!("{}", header(mode));
    // polygons are independent; a row is printed as soon as it is done (so the order varies)
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get()).min(lines.len().max(1));
    let mut rows: Vec<(usize, String)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(|| {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= lines.len() { break }
                let (name, poly) = &lines[i];
                let t0 = std::time::Instant::now();
                let line = match parse_poly(poly).and_then(|v| certify(&v, mode, &tol, &eps)) {
                    Ok(c) => row(name, &c, mode),
                    Err(e) => format!("{name}\tUNDECIDED: {e}"),
                };
                println!("{line}");
                eprintln!("{name}\t{:.1}s", t0.elapsed().as_secs_f64());
                out.push((i, line));
            }
            out
        })).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap_or_default()).collect()
    });
    rows.sort();
    println!("ROWS {} of {}", rows.len(), lines.len());
    if rows.len() != lines.len() { println!("UNDECIDED: {} polygons produced no row (a worker stopped)", lines.len() - rows.len()) }
}

/// `depthcert perturb <file> <seed>`: prints each polygon with every coordinate moved by k/1000,
/// k an integer in [-99, 99] from a fixed generator (exact decimals).  Used to put a polygon
/// that has a square through one of its corners into general position before counting.
fn perturb(a: &[String]) {
    let (Some(file), Some(seed)) = (a.get(1), a.get(2).and_then(|s| s.parse::<u64>().ok())) else { eprintln!("usage: depthcert perturb <file> <seed>"); return };
    let Ok(text) = std::fs::read_to_string(file) else { eprintln!("cannot read {file}"); return };
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut next = || { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x % 199) as i64 - 99 };
    for l in text.lines().filter(|l| !l.trim().is_empty()) {
        let (name, poly) = l.split_once('|').unwrap_or(("polygon", l));
        let Ok(v) = parse_poly(poly) else { println!("{name} perturbed|PARSE ERROR"); continue };
        let w: Vec<String> = v.iter().map(|p| {
            let (dx, dy) = (Q::new(next().into(), 1000.into()), Q::new(next().into(), 1000.into()));
            let (px, py) = (&p.0 + dx, &p.1 + dy);
            // exact when the input has at most 9 decimals
            format!("{},{}", dec(&px, 9, false), dec(&py, 9, false))
        }).collect();
        println!("{name} perturbed seed {seed}|{}", w.join(";"));
    }
}
