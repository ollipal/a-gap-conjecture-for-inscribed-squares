//! PROVED enclosure of the gap g of a simple polygon with rational corners.
//!
//!   reach(a, b) = min over the two boundary arcs A from a to b of max_{x in A} |x - a|
//!   g           = inf { |a - b| : a != b on the boundary, reach(a, b) >= rho },  rho = inradius.
//!
//! What is proved, all in rational arithmetic:
//!
//!  rho   in [rho_lo, rho_hi]   by `exact::enclose_rho` (a witness point and a covering).
//!  g <= g_hi   an explicit pair (a, b) of rational boundary points with reach(a, b) >= rho_hi
//!              (so the pair qualifies whatever rho is) and g_hi >= |a - b|.  reach is exact:
//!              the largest distance from a over a polygonal arc is attained at a vertex of the
//!              arc or at b.  The pair is PROPOSED by floating point and CHECKED exactly.
//!  g >= g_lo   every pair with |a - b| < g_lo has reach(a, b) < rho_lo, so it does not qualify.
//!              * a, b on one edge: the straight piece between them is one of the two arcs, so
//!                reach(a, b) <= |a - b| < g_lo < rho_lo.  (g_lo is capped at (1 - eps) rho_lo.)
//!              * a on edge i, b on edge j != i: branch and bound over cells (a sub-segment of
//!                edge i, a sub-segment of edge j).  With centres a_c, b_c and half-lengths
//!                da, db, a cell is closed if
//!                  FAR    the exact distance between the two sub-segments is >= g_lo, or
//!                  SHORT  for one of the two arcs, with V its set of polygon corners,
//!                         max( max_{v in V} |v - a_c| , |b_c - a_c| + db ) + da < rho_lo;
//!                         the left side bounds max_{x in arc} |x - a| for all a, b of the cell.
//!                Otherwise the cell is cut in two.
//!
//!   gapx "x,y;x,y;..." [--eps 1/1000] [--rho-eps 1/100000] [--name NAME]
//!   gapx --file PATH   (first line, same format)
//!   gapx ... --pair I S J T   exact check of ONE given pair (a on edge I at parameter S, b on
//!                             edge J at parameter T, rationals): reach(a, b) against rho_hi and
//!                             |a - b|^2 against S^2; no floating-point proposal is used.
//! Every run begins with a validation block (polygons with rho, S, g known by hand); the
//! program stops with exit code 1 if a case fails.
//! The last line printed starts with ROW and is tab separated, for the table.
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}

/// Largest squared distance from `a` to the corners v[i+1], ..., v[j] (forward arc, i != j)
/// and to the corners v[i], v[i-1], ..., v[j+1] (backward arc).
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

/// reach(a, b)^2, exactly, for a on edge i at parameter s and b on edge j at parameter t.
fn reach2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let ab = d2(&a, &b);
    if i == j {
        return ab; // the straight piece between them; the other arc also contains b
    }
    let (fw, bw) = arc_maxima(v, i, j, &a);
    fw.max(ab.clone()).min(bw.max(ab))
}

enum Outcome { Proved { cells: u64, deepest: u32 }, Better(usize, Q, usize, Q), Stuck(String) }

/// Tries to prove that every pair on different edges with |a - b| < g_lo has reach < rho_lo.
fn lower(v: &[Pt], g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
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
        // FAR: the sub-segments do not cross (the polygon is simple), so their distance is the
        // smallest of the four endpoint-to-segment distances (0 if they share an endpoint)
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
        // SHORT
        if sqrt_up(&fw).max(ab_up.clone()) + &da < *rho_lo { continue }
        if sqrt_up(&bw).max(ab_up) + &da < *rho_lo { continue }
        if depth >= 70 {
            // is the centre a qualifying pair closer than the best one known?
            let r2 = fw.max(ab2.clone()).min(bw.max(ab2.clone()));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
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

/// The edge and exact (dyadic) parameter of the boundary point nearest to a floating-point point.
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

/// What `compute` proved: number of squares, largest side squared, and the enclosures.
struct Proved { squares: usize, s2: Q, rho_lo: Q, rho_hi: Q, g_lo: Q, g_hi: Q }

macro_rules! say {
    ($v:expr, $($arg:tt)*) => { if $v { println!($($arg)*) } };
}

/// The whole computation for one polygon.  With `verbose` the report is printed (the output of
/// the program); without it only the proved numbers are returned (used by the validation).
fn compute(v: &[Pt], name: &str, eps: &Q, rho_eps: &Q, verbose: bool) -> Result<Proved, String> {
    let n = v.len();
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    say!(verbose, "{name}: vertices {n}  simple true");

    // squares
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).ok_or("no inscribed square found")?;
    let (s_lo, s_hi) = (sqrt_down(&s2), sqrt_up(&s2));
    say!(verbose, "inscribed squares {}   edge quadruples leaving a family of squares {}   largest side {:.9}   (side^2 = {})", sq.squares.len(), sq.families.len(), f(&s2).sqrt(), s2);

    // inradius
    let lo2 = enclose_rho(v, rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    say!(verbose, "inradius rho in [{:.9}, {:.9}]   (PROVED: witness and covering, eps = {rho_eps})", f(&rho_lo), f(&rho_hi));

    // upper bound: a pair proposed in floating point, checked exactly
    let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect();
    let mut pair: Option<(usize, Q, usize, Q)> = None;
    for k in 0..7 {
        let slack = 1e-9 * 10f64.powi(k);
        let (_, x, y) = fp::neck_width_r(&vf, f(&rho_hi) * (1.0 + slack), 400);
        let (ei, s) = locate(v, &vf, x);
        let (ej, t) = locate(v, &vf, y);
        if (ei != ej || s != t) && reach2(v, ei, &s, ej, &t) >= rho_hi2 { pair = Some((ei, s, ej, t)); break }
    }
    let (mut ei, mut s, mut ej, mut t) = pair.ok_or("no qualifying pair could be certified from the floating-point proposal")?;

    // lower bound, restarting if the branch and bound runs into a better pair
    let mut rounds = 0;
    let (g_lo, g_hi, cells, deepest) = loop {
        rounds += 1;
        let (a, b) = (point(v, ei, &s), point(v, ej, &t));
        let g_hi2 = d2(&a, &b);
        let g_hi = sqrt_up(&g_hi2);
        // capped a little below rho_lo, so that pairs closer than g_lo that are joined by a short
        // arc of reach about |a - b| are closed with a margin
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * &rho_lo);
        match lower(v, &g_lo, &rho_lo, &rho_hi2, &g_hi2, 60_000_000) {
            Outcome::Proved { cells, deepest } => break (g_lo, g_hi, cells, deepest),
            Outcome::Better(i2, s2n, j2, t2n) if rounds < 40 => { ei = i2; s = s2n; ej = j2; t = t2n; }
            Outcome::Better(..) => return Err("lower bound: kept finding better pairs".into()),
            Outcome::Stuck(why) => return Err(format!("lower bound NOT proved: {why}")),
        }
    };
    let (a, b) = (point(v, ei, &s), point(v, ej, &t));
    say!(verbose, "g <= {:.9}   PROVED: a = ({:.6}, {:.6}) on edge {ei}, b = ({:.6}, {:.6}) on edge {ej}, reach(a, b) = {:.9} >= rho_hi (exact comparison)", f(&g_hi), f(&a.0), f(&a.1), f(&b.0), f(&b.1), f(&reach2(v, ei, &s, ej, &t)).sqrt());
    say!(verbose, "g >= {:.9}   PROVED: every pair closer than this has reach < rho_lo ({cells} cells, deepest {deepest}, {rounds} round(s), eps = {eps})", f(&g_lo));
    say!(verbose, "g in [{:.9}, {:.9}]   g / rho in [{:.6}, {:.6}]", f(&g_lo), f(&g_hi), f(&(&g_lo / &rho_hi)), f(&(&g_hi / &rho_lo)));
    let (r_lo, r_hi) = (&s_lo / &g_hi, &s_hi / &g_lo);
    say!(verbose, "S / g in [{:.6}, {:.6}]   S / (sqrt2 g) in [{:.6}, {:.6}]{}", f(&r_lo), f(&r_hi), f(&r_lo) / 2f64.sqrt(), f(&r_hi) / 2f64.sqrt(), if sq.families.is_empty() { "" } else { "   (S is only a lower bound: sliding families)" });
    // is S < sqrt2 g proved?  S_hi^2 < 2 g_lo^2
    let below = &s_hi * &s_hi < q(2) * &g_lo * &g_lo && sq.families.is_empty();
    say!(verbose, "S < sqrt2 * g PROVED: {}", if below { "yes" } else { "no" });

    // floating-point cross-check (not part of the proof): same code as `search gap`
    let rho_mid = (f(&rho_lo) + f(&rho_hi)) / 2.0;
    let (gf, _, _) = fp::neck_width_r(&vf, rho_mid, 2000);
    let inside = gf >= f(&g_lo) * (1.0 - 1e-9) && gf <= f(&g_hi) * (1.0 + 1e-6);
    say!(verbose, "floating-point g (search gap, 2000 samples per edge) {:.9}: {}", gf, if inside { "inside the enclosure" } else { "OUTSIDE the enclosure" });
    say!(verbose, "ROW\t{name}\t{n}\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.6}\t{:.6}\t{}\t{:.9}\t{}", sq.families.len(), f(&s2).sqrt(), f(&rho_lo), f(&rho_hi), f(&g_lo), f(&g_hi), f(&r_lo), f(&r_hi), if below { "yes" } else { "no" }, gf, if inside { "in" } else { "OUT" });
    Ok(Proved { squares: sq.squares.len(), s2, rho_lo, rho_hi, g_lo, g_hi })
}

/// Validation, printed before every report: polygons whose rho, S and g are known by hand.
fn validation() {
    use doorways::selfcheck::{poly, rat, Checks, BOWTIE, DUMBBELL, TRI345};
    let mut c = Checks::new("gapx");
    c.library();
    let (eps, rho_eps) = (rat(1, 1000), rat(1, 100000));
    let width = |p: &Proved| f(&(&p.g_hi - &p.g_lo));
    // Right triangle 3-4-5, rho = 1.  A pair (a, b) near the corner of angle A (sin A = 3/5):
    // the short arc runs through the corner, so reach(a, b) = max(|a - corner|, |a - b|); it is
    // >= 1 with |a - b| < 1 only if |a - corner| >= 1, and then |a - b| >= dist(a, other side)
    // = |a - corner| sin A >= 3/5, with equality for |a - corner| = 1 and b the foot of the
    // perpendicular.  The other two corners give sin = 4/5 and 1.  So g = 3/5.
    match compute(&poly(TRI345), "validation", &eps, &rho_eps, false) {
        Ok(p) => {
            let ok = p.squares == 2 && p.s2 == rat(144, 49) && p.rho_lo <= rat(1, 1) && rat(1, 1) <= p.rho_hi && p.g_lo <= rat(3, 5) && rat(3, 5) <= p.g_hi && width(&p) < 0.002;
            c.case("right triangle 3-4-5 (rho = 1; S = 12/7; g = rho sin(smallest angle) = 3/5)", "2 squares, S^2 = 144/49, 1 in [rho_lo, rho_hi], 3/5 in [g_lo, g_hi], g_hi - g_lo < 0.002",
                &format!("{} squares, S^2 = {}, rho in [{:.6}, {:.6}], g in [{:.6}, {:.6}]", p.squares, p.s2, f(&p.rho_lo), f(&p.rho_hi), f(&p.g_lo), f(&p.g_hi)), ok);
        }
        Err(e) => c.case("right triangle 3-4-5", "enclosures of rho = 1 and g = 3/5", &format!("error {e}"), false),
    }
    // Two 4 x 4 rooms joined by a corridor of width 1: rho = 2 (a room), and the two walls of
    // the corridor are at distance 1 with both arcs running round a room, so g = 1.
    match compute(&poly(DUMBBELL), "validation", &eps, &rat(1, 1000), false) {
        Ok(p) => {
            let ok = p.rho_lo <= rat(2, 1) && rat(2, 1) <= p.rho_hi && p.g_lo <= rat(1, 1) && rat(1, 1) <= p.g_hi && width(&p) < 0.002;
            c.case("two 4 x 4 rooms joined by a corridor of width 1 (rho = 2; g = 1, the width of the corridor)", "2 in [rho_lo, rho_hi], 1 in [g_lo, g_hi], g_hi - g_lo < 0.002",
                &format!("rho in [{:.6}, {:.6}], g in [{:.6}, {:.6}]", f(&p.rho_lo), f(&p.rho_hi), f(&p.g_lo), f(&p.g_hi)), ok);
        }
        Err(e) => c.case("two rooms joined by a corridor", "enclosures of rho = 2 and g = 1", &format!("error {e}"), false),
    }
    // reach, exactly: on the 3-4-5 triangle a = (3, 0), b = (4, 0) (the corner): one arc is the
    // piece of side between them, reach = 1; a = (2, 0), b = (0, 3/2): the arc through the
    // right angle has largest distance max(2, 5/2) = 5/2, the other passes (4, 0) at distance 2
    // and ends at b, so reach = 5/2, reach^2 = 25/4.
    let t = poly(TRI345);
    c.eq("reach^2 of a = (3, 0), b = (4, 0) on the triangle 3-4-5 (joined by a straight piece of length 1)", rat(1, 1), reach2(&t, 0, &rat(3, 4), 0, &rat(1, 1)));
    c.eq("reach^2 of a = (2, 0), b = (0, 3/2) on the triangle 3-4-5 (both arcs have largest distance |a - b| = 5/2)", rat(25, 4), reach2(&t, 0, &rat(1, 2), 2, &rat(1, 2)));
    // NEGATIVE: a self-crossing path has no gap; the program must refuse it.
    match compute(&poly(BOWTIE), "validation", &eps, &rho_eps, false) {
        Err(e) => c.case("NEGATIVE bow-tie 0,0;1,1;1,0;0,1 (not a simple polygon: must be refused)", "error NOT SIMPLE", &format!("error {e}"), e == "NOT SIMPLE"),
        Ok(_) => c.case("NEGATIVE bow-tie 0,0;1,1;1,0;0,1 (not a simple polygon: must be refused)", "error NOT SIMPLE", "an enclosure", false),
    }
    c.finish();
}

/// `--pair I S J T`: exact check of one given pair, a on edge I at parameter S, b on edge J at
/// parameter T (rational numbers in [0, 1]); nothing is proposed in floating point.  Proves
/// g <= |a - b| if reach(a, b) >= rho_hi, and compares |a - b|^2 with the largest S^2.
fn pair_mode(v: &[Pt], name: &str, rho_eps: &Q, i: usize, s: &Q, j: usize, t: &Q) -> Result<(), String> {
    let n = v.len();
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    if i >= n || j >= n || s.is_negative() || *s > Q::one() || t.is_negative() || *t > Q::one() { return Err("--pair: edge or parameter out of range".into()); }
    println!("{name}: vertices {n}  simple true");
    println!("pair check: every comparison below is exact (rational arithmetic); decimals are formatting only");
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).ok_or("no inscribed square found")?;
    println!("inscribed squares {}   edge quadruples leaving a family of squares {}   largest side {:.9}   (side^2 = {})", sq.squares.len(), sq.families.len(), f(&s2).sqrt(), s2);
    let lo2 = enclose_rho(v, rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    println!("inradius rho in [{:.9}, {:.9}]   (PROVED: witness and covering, eps = {rho_eps})", f(&rho_lo), f(&rho_hi));
    let (a, b) = (point(v, i, s), point(v, j, t));
    if a == b { return Err("--pair: a = b".into()); }
    let ab2 = d2(&a, &b);
    println!("a = v{i} + s (v{} - v{i}), s = {s}:  a = ({}, {})  ~ ({:.4}, {:.4})", (i + 1) % n, a.0, a.1, f(&a.0), f(&a.1));
    println!("b = v{j} + t (v{} - v{j}), t = {t}:  b = ({}, {})  ~ ({:.4}, {:.4})", (j + 1) % n, b.0, b.1, f(&b.0), f(&b.1));
    println!("|a - b|^2 = {ab2}   |a - b| in [{:.6}, {:.6}]", f(&sqrt_down(&ab2)), f(&sqrt_up(&ab2)));
    let r2 = reach2(v, i, s, j, t);
    if i != j {
        let (fw, bw) = arc_maxima(v, i, j, &a);
        println!("arc from a forward to b: largest squared distance from a to a corner v{}..v{j} = {fw}  (distance about {:.6})", (i + 1) % n, f(&fw).sqrt());
        println!("arc from a backward to b: largest squared distance from a to a corner v{i}..v{} = {bw}  (distance about {:.6})", (j + 1) % n, f(&bw).sqrt());
    }
    println!("reach(a, b)^2 = {r2}   reach(a, b) about {:.9}", f(&r2).sqrt());
    let qualifies = r2 >= rho_hi2;
    println!("reach(a, b)^2 >= rho_hi^2 (exact comparison): {}", if qualifies { "yes" } else { "no" });
    let closer = ab2 < s2;
    println!("|a - b|^2 < S^2 (exact comparison): {}", if closer { "yes" } else { "no" });
    if qualifies {
        println!("PROVED: reach(a, b) >= rho, so the pair is counted and g <= |a - b| <= {:.9}", f(&sqrt_up(&ab2)));
        if closer {
            // S / g >= S / |a - b|: a lower bound k / 10^9 with k^2 |a - b|^2 <= 10^18 S^2, exact
            let ratio = sqrt_down(&(&s2 / &ab2));
            println!("PROVED: g < S, and S / g >= S / |a - b| >= {:.9}", f(&ratio));
        } else {
            println!("the pair is not closer than the side of the largest square");
        }
    } else if r2 < &rho_lo * &rho_lo {
        println!("NOT COUNTED: reach(a, b) < rho_lo, the pair does not qualify");
    } else {
        println!("UNDECIDED: reach(a, b) lies between rho_lo and rho_hi; use a smaller --rho-eps");
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut eps, mut rho_eps) = (Q::new(1.into(), 1000.into()), Q::new(1.into(), 100000.into()));
    let (mut text, mut name) = (None, String::from("polygon"));
    let mut pair: Option<(usize, Q, usize, Q)> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--eps" => { eps = parse_q(args.get(i + 1).ok_or("--eps needs a value")?)?; i += 1 }
            "--rho-eps" => { rho_eps = parse_q(args.get(i + 1).ok_or("--rho-eps needs a value")?)?; i += 1 }
            "--name" => { name = args.get(i + 1).ok_or("--name needs a value")?.clone(); i += 1 }
            "--file" => {
                let body = std::fs::read_to_string(args.get(i + 1).ok_or("--file needs a path")?).map_err(|e| e.to_string())?;
                text = Some(body.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty file")?.to_string());
                i += 1
            }
            "--pair" => {
                let g = |k: usize| args.get(i + k).ok_or("--pair needs I S J T");
                let e1: usize = g(1)?.parse().map_err(|_| "--pair: edge I")?;
                let e2: usize = g(3)?.parse().map_err(|_| "--pair: edge J")?;
                pair = Some((e1, parse_q(g(2)?)?, e2, parse_q(g(4)?)?));
                i += 4
            }
            other => text = Some(other.to_string()),
        }
        i += 1;
    }
    let text = text.ok_or("usage: gapx \"x,y;x,y;...\" [--eps 1/1000] [--rho-eps 1/100000] [--name NAME] [--pair I S J T] | --file PATH")?;
    validation();
    let v = parse_poly(&text)?;
    if let Some((e1, s, e2, t)) = pair {
        return pair_mode(&v, &name, &rho_eps, e1, &s, e2, &t);
    }
    compute(&v, &name, &eps, &rho_eps, true).map(|_| ())
}

fn main() {
    if let Err(e) = run() {
        println!("ERROR {e}");
        std::process::exit(1);
    }
}
