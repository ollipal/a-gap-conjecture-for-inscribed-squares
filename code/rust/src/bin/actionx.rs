//! EXACT actions of the inscribed squares of a rational polygon, against largeness by reach.
//! (Exact companion of the floating-point experiment `action.rs`; nothing here is a float except
//! the decimal rendering of exact rationals and of square roots for printing.)
//!
//! DEFINITION (Greene-Lobb, "Floer homology and square pegs", arXiv:2404.05179v2, Section 3,
//! read in the source):  A(tau_Q) = theta Rad(Q)^2 - (symplectic area of the preferred capping),
//! the capping being disjoint from the diagonal of C^2; for an elegantly inscribed rectangle it is
//! the area of the "double ice-cream cone".  Unwound for a square with corners c0..c3
//! counter-clockwise and centre m (derivation in drafts/action.md, OWN):
//!
//!   A_i = S(m; path of z from c_i to c_{i+1}) + S(m; path of w from c_{i+2} to c_{i+3}),
//!   S(m; path) = 1/2 * integral of (X - m) x dX along a path ON THE POLYGON,
//!
//! the pair of paths (z, w) avoiding z = w and chosen in the unique homotopy class for which the
//! chord z - w turns by exactly +pi/2 (not pi/2 + 2 pi k).  The program builds one admissible
//! pair of paths, counts the turning of the chord exactly (quadrant counting with exact signs),
//! and subtracts 2 k Area.  Then A_0 = A_2, A_1 = A_3 and A_0 + A_1 = Area (checked for every
//! square).  The "short-arc" value At_i uses the arcs between consecutive corners that contain
//! no other corner (cyclic squares only); A_i = At_i - 2 k_i Area.
//!
//! Candidates of the task, with the same paths: a_j = area between the path c_j -> c_{j+1} and
//! its chord.  (B) a_0 - a_1 + a_2 - a_3 = A_0 - A_1;  (C) a_0+a_1+a_2+a_3 = Area - side^2;
//! (A) X_0 = (a_0 + a_1) - (a_2 + a_3), X_1 = (a_1 + a_2) - (a_3 + a_0)  (diagonal arcs).
//!
//! Largeness (as in rlarge.rs): cyclic square y0<y1<y2<y3 in boundary order, T_i the arc from
//! y_i forward to y_{i+3};  mu_f = min_i max_{T_i} |x - y_i|,  mu_b = min_i max_{T_i} |x - y_{i+3}|.
//! rho is enclosed by exact::enclose_rho; a threshold inside the enclosure is UNDECIDED.
//!
//!   actionx validate
//!   actionx one NAME "x,y;x,y;..."        prints a table and ROW lines
//!   actionx gen                           three random polygons (integer coordinates), name|poly
//!   actionx summary ROWS.tsv              the questions of the note, from the ROW lines
//!   actionx wvalidate                     validation of the winding W(Q) of Lemma A
//!   actionx w NAME "x,y;..." [EPS]           W(Q), dist/(pi rho^2) for every square: WROW and WPOLY lines
//!   actionx wsum FILE                     distribution of W and the per-polygon table
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
fn rot(a: &Pt) -> Pt { (-a.1.clone(), a.0.clone()) }
type Pos = (usize, Q);

fn qpos(v: &[Pt], c: &Pt, e: usize) -> Pos {
    let n = v.len();
    let d = sub(&v[(e + 1) % n], &v[e]);
    let t = dot(&sub(c, &v[e]), &d) / dot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &Pos, p: &Pos, n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b.
fn qarc(v: &[Pt], a: &Pos, b: &Pos, from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(d2(&v[w], from)) }
    }
    m
}
/// Points of the forward boundary arc from a to b, inclusive.
fn fwd_arc(v: &[Pt], a: &Pos, ca: &Pt, b: &Pos, cb: &Pt) -> Vec<Pt> {
    let n = v.len();
    let mut out = vec![ca.clone()];
    if a.0 == b.0 && b.1 >= a.1 { out.push(cb.clone()); return out }
    let mut e = a.0;
    loop {
        e = (e + 1) % n;
        out.push(v[e].clone());
        if e == b.0 { break }
    }
    out.push(cb.clone());
    out
}
/// Is position p strictly inside the forward arc a -> b?
fn within(a: &Pos, b: &Pos, p: &Pos, n: usize) -> bool { qkey(a, p, n) > qkey(a, a, n) && qkey(a, p, n) < qkey(a, b, n) }
/// A path on the boundary from a to b that avoids `avoid`: forward arc if possible, else backward.
/// Returns the points and +1 (forward) or -1 (backward).
fn path(v: &[Pt], a: &Pos, ca: &Pt, b: &Pos, cb: &Pt, avoid: &Pos) -> (Vec<Pt>, i32) {
    if within(a, b, avoid, v.len()) {
        let mut p = fwd_arc(v, b, cb, a, ca);
        p.reverse();
        (p, -1)
    } else { (fwd_arc(v, a, ca, b, cb), 1) }
}
fn sector(m: &Pt, pts: &[Pt]) -> Q {
    pts.windows(2).fold(Q::zero(), |s, w| s + cross(&sub(&w[0], m), &sub(&w[1], m))) / qi(2)
}
/// Quadrant of u in the frame (e1, e2), half-open: [0, 90) -> 0, [90, 180) -> 1, ...
fn quadrant(u: &Pt, e1: &Pt, e2: &Pt) -> i64 {
    let (x, y) = (dot(u, e1), dot(u, e2));
    if x.is_positive() && !y.is_negative() { 0 } else if !x.is_positive() && y.is_positive() { 1 } else if x.is_negative() && !y.is_positive() { 2 } else { 3 }
}
/// Signed number of quadrant boundaries crossed by the chain of vectors (each step a straight
/// motion that does not pass through 0, so each step turns by less than pi).
fn quarter_turns(us: &[Pt], e1: &Pt, e2: &Pt) -> Result<i64, String> {
    let mut tot = 0i64;
    for w in us.windows(2) {
        let (qa, qb) = (quadrant(&w[0], e1, e2), quadrant(&w[1], e1, e2));
        let c = cross(&w[0], &w[1]);
        if c.is_positive() {
            let d = (qb - qa).rem_euclid(4);
            if d == 3 { return Err("turn of three quadrants in one step".into()) }
            tot += d;
        } else if c.is_negative() {
            let d = (qa - qb).rem_euclid(4);
            if d == 3 { return Err("turn of three quadrants in one step".into()) }
            tot -= d;
        } else if dot(&w[0], &w[1]).is_negative() || (qa != qb) { return Err("chord passes through 0".into()) }
    }
    Ok(tot)
}

/// The action of the trajectory (c_i, c_{i+2}) -> (c_{i+1}, c_{i+3}) and its ingredients.
struct Act {
    /// the action (capping disjoint from the diagonal)
    a: Q,
    /// k: the constructed paths made the chord turn by pi/2 + 2 pi k
    k: i64,
    /// directions of the constructed paths (+1 forward along the counter-clockwise boundary)
    dirs: (i32, i32),
    /// side-arc areas with the canonical lifts: a_{i}, a_{i+2}
    az: Q,
    aw: Q,
    /// value with the constructed paths (before the correction)
    base: Q,
}
fn action(v: &[Pt], area: &Q, c: &[Pt; 4], p: &[Pos], i: usize) -> Result<Act, String> {
    let (i0, i1, i2, i3) = (i % 4, (i + 1) % 4, (i + 2) % 4, (i + 3) % 4);
    let m = ((&c[0].0 + &c[2].0) / qi(2), (&c[0].1 + &c[2].1) / qi(2));
    let (zp, dz) = path(v, &p[i0], &c[i0], &p[i1], &c[i1], &p[i2]);
    let (wp, dw) = path(v, &p[i2], &c[i2], &p[i3], &c[i3], &p[i1]);
    let e1 = sub(&c[i0], &c[i2]);
    let e2 = rot(&e1);
    if sub(&c[i1], &c[i3]) != e2 { return Err("corners are not counter-clockwise".into()) }
    let mut us: Vec<Pt> = zp.iter().map(|z| sub(z, &c[i2])).collect();
    us.extend(wp.iter().map(|w| sub(&c[i1], w)));
    let qt = quarter_turns(&us, &e1, &e2)?;
    if (qt - 1).rem_euclid(4) != 0 { return Err(format!("quarter turns {qt} not 1 mod 4")) }
    let k = (qt - 1) / 4;
    let (sz, sw) = (sector(&m, &zp), sector(&m, &wp));
    let base = &sz + &sw;
    let tri = d2(&c[0], &c[1]) / qi(4);
    let kk = qi(k) * area;
    Ok(Act { a: &base - qi(2) * &kk, k, dirs: (dz, dw), az: &sz - &kk - &tri, aw: &sw - &kk - &tri, base })
}

fn pi_lo() -> Q { exact::parse_q("3.1415926535").unwrap() }
fn pi_hi() -> Q { exact::parse_q("3.1415926536").unwrap() }
/// Distance of x to the nearest integer multiple of area.
fn dist_z(x: &Q, area: &Q) -> Q {
    let t = x / area;
    let fl = t.floor();
    let fr = &t - &fl;
    let one = Q::one();
    let d = if fr > &one - &fr { &one - &fr } else { fr };
    d * area
}
fn ccw(mut v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.reverse() } v }

struct Row {
    side2: Q,
    kind: char, // F cyclic, square order = boundary order; R cyclic reversed; X crossed
    mu: Option<(Q, Q)>,
    reach: Q,
    a: [Q; 4],
    k: [i64; 4],
    xa: (Q, Q),
    short: Option<Q>,
    /// winding data (cyclic squares)
    win: Option<Wi>,
}
struct Rep { area: Q, lo2: Q, hi2: Q, rows: Vec<Row>, families: usize, n: usize }

fn analyse(v0: &[Pt], eps: &str) -> Result<Rep, String> {
    let v = ccw(v0.to_vec());
    let n = v.len();
    if !exact::is_simple(&v) { return Err("not simple".into()) }
    let area = exact::area2(&v) / qi(2);
    let res = exact::inscribed_squares(&v);
    let eps = exact::parse_q(eps)?;
    let lo2 = exact::enclose_rho(&v, &eps, 40_000_000)?;
    let hi2 = &lo2 * (Q::one() + &eps) * (Q::one() + &eps);
    let mut rows = Vec::new();
    for s in &res.squares {
        let c = &s.corners;
        let p: Vec<Pos> = (0..4).map(|j| qpos(&v, &c[j], s.edges[j])).collect();
        let mut reach = Q::zero();
        for j in 0..4 {
            let (a, b) = (j, (j + 1) % 4);
            let rab = qarc(&v, &p[a], &p[b], &c[a]).max(s.side2.clone()).min(qarc(&v, &p[b], &p[a], &c[a]).max(s.side2.clone()));
            let rba = qarc(&v, &p[a], &p[b], &c[b]).max(s.side2.clone()).min(qarc(&v, &p[b], &p[a], &c[b]).max(s.side2.clone()));
            reach = reach.max(rab).max(rba);
        }
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let (kind, y): (char, Option<[usize; 4]>) = if order == [1, 2, 3] { ('F', Some([0, 1, 2, 3])) } else if order == [3, 2, 1] { ('R', Some([0, 3, 2, 1])) } else { ('X', None) };
        let mu = y.map(|y| {
            let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
            for i in 0..4 {
                let (a, b) = (y[i], y[(i + 3) % 4]);
                let rf = qarc(&v, &p[a], &p[b], &c[a]).max(s.side2.clone());
                let rb = qarc(&v, &p[a], &p[b], &c[b]).max(s.side2.clone());
                tf = Some(match tf { Some(x) => x.min(rf), None => rf });
                tb = Some(match tb { Some(x) => x.min(rb), None => rb });
            }
            (tf.unwrap_or_default(), tb.unwrap_or_default())
        });
        let acts: Vec<Act> = (0..4).map(|i| action(&v, &area, c, &p, i)).collect::<Result<_, _>>()?;
        // built-in exact checks of the relabelling rules
        if acts[0].a != acts[2].a || acts[1].a != acts[3].a { return Err("A_i != A_{i+2}".into()) }
        if &acts[0].a + &acts[1].a != area { return Err("A_0 + A_1 != Area".into()) }
        let (a0, a1, a2, a3) = (&acts[0].az, &acts[1].az, &acts[0].aw, &acts[1].aw);
        if a0 + a1 + a2 + a3 != &area - &s.side2 { return Err("sum of side-arc areas != Area - side^2".into()) }
        if a0 - a1 + a2 - a3 != &acts[0].a - &acts[1].a { return Err("alternating sum != A_0 - A_1".into()) }
        let xa = ((a0 + a1) - (a2 + a3), (a1 + a2) - (a3 + a0));
        // short-arc value: for cyclic squares the constructed paths are the short arcs
        let short = if kind == 'X' { None } else {
            let want = if kind == 'F' { (1, 1) } else { (-1, -1) };
            if acts[0].dirs != want || acts[1].dirs != want { return Err("cyclic square: constructed paths are not the short arcs".into()) }
            let sum = &acts[0].base + &acts[1].base;
            if (kind == 'F' && sum != area) || (kind == 'R' && sum != -area.clone()) { return Err("short arcs do not sum to +-Area".into()) }
            Some(acts[0].base.abs().min(acts[1].base.abs()))
        };
        let win = match y {
            Some(y) => Some(wind_square(&v, &area, &[c[y[0]].clone(), c[y[1]].clone(), c[y[2]].clone(), c[y[3]].clone()], &[p[y[0]].clone(), p[y[1]].clone(), p[y[2]].clone(), p[y[3]].clone()])?),
            None => None,
        };
        rows.push(Row { side2: s.side2.clone(), kind, mu, reach, a: [acts[0].a.clone(), acts[1].a.clone(), acts[2].a.clone(), acts[3].a.clone()], k: [acts[0].k, acts[1].k, acts[2].k, acts[3].k], xa, short, win });
    }
    Ok(Rep { area, lo2, hi2, rows, families: res.families.len(), n })
}

fn rt(x: &Q) -> f64 { exact::f(x).sqrt() }
fn report(name: &str, text: &str) -> Result<(), String> {
    let v = exact::parse_poly(text)?;
    let r = analyse(&v, "1/1000000")?;
    let area = &r.area;
    let rho = rt(&r.lo2);
    println!("POLYGON {name}  vertices {}  squares {}  sliding families {}{}", r.n, r.rows.len(), r.families, if r.families > 0 { "  (LIST INCOMPLETE)" } else { "" });
    println!("  Area = {:.6} (exact rational)   rho in [{:.9}, {:.9}] (proved)   Area/(pi rho^2) = {:.4}", exact::f(area), rho, rt(&r.hi2), exact::f(area) / (std::f64::consts::PI * rho * rho));
    println!("  checked exactly for every square: A_0 = A_2, A_1 = A_3, A_0 + A_1 = Area, sum a_j = Area - side^2, alternating sum = A_0 - A_1");
    println!("  # kind side/rho  mu_f/rho  mu_b/rho  large(f,b)  reach/rho  A_0/Area    A_1/Area    k0 k1  dist/Area   dist/(pi rho^2)  delta/(pi mu^2)  X_0/Area   X_1/Area");
    let st = |t2: &Q| if t2 >= &r.hi2 { 'L' } else if t2 < &r.lo2 { 's' } else { 'U' };
    let mut inwin = 0;
    for (j, w) in r.rows.iter().enumerate() {
        let dist = dist_z(&w.a[0], area);
        let (muf, mub, lf, lb, lam, lamflag) = match (&w.mu, &w.short) {
            (Some((tf, tb)), Some(delta)) => {
                let m2 = tf.clone().min(tb.clone());
                // lemma: delta <= W pi mu^2; delta > pi mu^2 proves winding W >= 2
                let flag = if delta > &(pi_hi() * &m2) { ">1 PROVED" } else if delta < &(pi_lo() * &m2) { "<1 proved" } else { "UNDECIDED" };
                (format!("{:9.5}", rt(tf) / rho), format!("{:9.5}", rt(tb) / rho), st(tf), st(tb), format!("{:9.5}", exact::f(delta) / (std::f64::consts::PI * exact::f(&m2))), flag)
            }
            _ => ("        -".into(), "        -".into(), '-', '-', "        -".into(), "-"),
        };
        let inside = w.a[0].is_positive() && &w.a[0] < area;
        if inside { inwin += 1 }
        println!("  {j:2} {}  {:9.5} {muf} {mub}   {lf},{lb}      {:9.5}  {:+.7}  {:+.7}  {:2} {:2}  {:.7}  {:10.5}      {lam} {lamflag}  {:+.6}  {:+.6}",
            w.kind, rt(&w.side2) / rho, rt(&w.reach) / rho, exact::f(&(&w.a[0] / area)), exact::f(&(&w.a[1] / area)), w.k[0], w.k[1],
            exact::f(&(&dist / area)), exact::f(&dist) / (std::f64::consts::PI * rho * rho), exact::f(&(&w.xa.0 / area)), exact::f(&(&w.xa.1 / area)));
        // dist against pi rho^2, decided exactly with the enclosures
        let dflag = if dist > pi_hi() * &r.hi2 { 'L' } else if dist < pi_lo() * &r.lo2 { 's' } else { 'U' };
        println!("ROW\t{name}\t{j}\t{}\t{:.6}\t{}\t{}\t{lf}\t{lb}\t{:.6}\t{}\t{:.8}\t{:.8}\t{:.8}\t{:.6}\t{dflag}\t{}\t{}\t{}\t{}\t{}",
            w.kind, rt(&w.side2) / rho, muf.trim(), mub.trim(), rt(&w.reach) / rho, st(&w.reach), exact::f(&(&w.a[0] / area)), exact::f(&(&w.a[1] / area)),
            exact::f(&(&dist / area)), exact::f(&dist) / (std::f64::consts::PI * rho * rho), lam.trim(), lamflag.replace(' ', "_"), w.k[0], w.k[1], if inside { "in" } else { "out" });
    }
    println!("  squares with A_0 in the open interval (0, Area) (then one of A_0, A_1 is in [Area/2, Area)): {inwin} of {}   PREDICTION {}", r.rows.len(),
        if inwin > 0 { "HOLDS (exact)" } else if r.families > 0 { "not decided (sliding families)" } else { "FAILS (exact, complete list)" });
    println!("POLY\t{name}\t{}\t{}\t{}\t{inwin}", r.n, r.rows.len(), r.families);
    Ok(())
}

// ------------------------------------------------------------------ validation

fn validate() -> Result<bool, String> {
    let mut good = true;
    let mut say = |s: String, ok: bool| { println!("VALIDATION {}  {s}", if ok { "ok   " } else { "WRONG" }); good &= ok };
    // (a) the square: every inscribed square slides
    let sq = exact::parse_poly("0,0;4,0;4,4;0,4")?;
    let r = exact::inscribed_squares(&sq);
    say(format!("(a) square polygon: {} isolated squares, {} sliding families reported (expected: at least one family; families are REPORTED, not evaluated)", r.squares.len(), r.families.len()), !r.families.is_empty());
    // (a') the family evaluated by hand at one member: corners (1,0),(4,1),(3,4),(0,3); A_0 = Area/2 = 8 by the quarter-turn symmetry
    {
        let v = sq.clone();
        let c: [Pt; 4] = [(qi(1), qi(0)), (qi(4), qi(1)), (qi(3), qi(4)), (qi(0), qi(3))];
        let p: Vec<Pos> = (0..4).map(|j| qpos(&v, &c[j], j)).collect();
        let area = exact::area2(&v) / qi(2);
        let a0 = action(&v, &area, &c, &p, 0)?;
        let a1 = action(&v, &area, &c, &p, 1)?;
        say(format!("(a') square polygon, member (1,0),(4,1),(3,4),(0,3) of the sliding family: A_0 = {}, A_1 = {}, k = {},{} (expected 8, 8 by symmetry: Area/2; exact)", a0.a, a1.a, a0.k, a1.k), a0.a == qi(8) && a1.a == qi(8) && a0.k == 0);
    }
    // (c) triangle (0,0),(4,0),(1,3): the square on the base has side 12/7; by hand A = 18/7 and 24/7, Area = 6
    let tri = "0,0;4,0;1,3";
    let r = analyse(&exact::parse_poly(tri)?, "1/1000000")?;
    let want = (exact::parse_q("18/7")?, exact::parse_q("24/7")?);
    let hit = r.rows.iter().find(|w| w.side2 == exact::parse_q("144/49").unwrap());
    let ok = hit.is_some_and(|w| w.a[0] == want.0 && w.a[1] == want.1 || w.a[0] == want.1 && w.a[1] == want.0);
    say(format!("(c) triangle (0,0),(4,0),(1,3): {} squares; the square of side 12/7 on the base has actions {:?} (by hand: 18/7 and 24/7, Area 6; exact equality)", r.rows.len(), hit.map(|w| (w.a[0].to_string(), w.a[1].to_string()))), ok);
    let ok2 = r.rows.iter().all(|w| w.kind == 'F' && w.k == [0, 0, 0, 0] && w.a[0].is_positive() && w.a[0] < r.area);
    say(format!("(c) triangle: all {} squares cyclic, k = 0, 0 < A < Area (a convex curve: every inscription elegant): {:?}", r.rows.len(), r.rows.iter().map(|w| exact::f(&(&w.a[0] / &r.area))).collect::<Vec<_>>()), ok2);
    // (b) regular 12-gon and 16-gon, vertices rounded to 9 decimals and turned by 0.1 rad (generic): the big square
    for k in [12usize, 16, 64] {
        let poly: Vec<String> = (0..k).map(|i| { let t = 0.1 + std::f64::consts::TAU * i as f64 / k as f64; format!("{:.9},{:.9}", t.cos(), t.sin()) }).collect();
        let v = exact::parse_poly(&poly.join(";"))?;
        let r = analyse(&v, "1/1000000")?;
        let area = exact::f(&r.area);
        let big = r.rows.iter().max_by(|a, b| a.side2.cmp(&b.side2));
        let (dev, side, a0) = big.map_or((1.0, 0.0, 0.0), |w| ((exact::f(&w.a[0]) / area - 0.5).abs(), rt(&w.side2), exact::f(&w.a[0])));
        let polyerr = std::f64::consts::PI - area;
        say(format!("(b) regular {k}-gon (rational, 9 decimals; an approximation of the unit circle, NOT the circle): {} squares, {} families; largest side {side:.6} (circle: 1.414214); its A_0 = {a0:.6}, circle closed form pi/2 = 1.570796, difference {:.6} <= polygonal error pi - Area = {polyerr:.6}; A_0/Area = 1/2 up to {dev:.2e}; all squares have 0 < A < Area: {}",
            r.rows.len(), r.families, (a0 - std::f64::consts::FRAC_PI_2).abs(), r.rows.iter().all(|w| w.a[0].is_positive() && w.a[0] < r.area)),
            big.is_some() && dev < 1e-6 && (a0 - std::f64::consts::FRAC_PI_2).abs() <= polyerr && (side - std::f64::consts::SQRT_2).abs() < 0.05);
    }
    // (d) invariance: starting vertex, mirror image, reversal of the vertex order
    let base = "0,0;7,1;9,5;6,4;5,9;3,5;-2,6;1,3";
    let v = exact::parse_poly(base)?;
    let key = |r: &Rep| { let mut k: Vec<(Q, Q, Q)> = r.rows.iter().map(|w| { let (x, y) = (w.a[0].clone(), w.a[1].clone()); (w.side2.clone(), x.clone().min(y.clone()), x.max(y)) }).collect(); k.sort(); k };
    let r0 = analyse(&v, "1/1000000")?;
    let k0 = key(&r0);
    let mut same = true;
    for sft in 1..v.len() { let mut u = v.clone(); u.rotate_left(sft); same &= key(&analyse(&u, "1/1000000")?) == k0 }
    say(format!("(d) octagon {base}: {} squares (kinds {:?}); the multiset of (side^2, {{A_0, A_1}}) is the same from each of the {} starting vertices (exact)", r0.rows.len(), r0.rows.iter().map(|w| w.kind).collect::<String>(), v.len()), same);
    let mut u = v.clone(); u.reverse();
    say("(d) reversed vertex order: same multiset (exact)".to_string(), key(&analyse(&u, "1/1000000")?) == k0);
    let mir: Vec<Pt> = v.iter().map(|p| (-p.0.clone(), p.1.clone())).collect();
    say("(d) mirror image x -> -x: same multiset (exact): the pair {A_0, A_1} does not depend on the sense of rotation".to_string(), key(&analyse(&mir, "1/1000000")?) == k0);
    say("(d) relabelling the corners c_j -> c_{j+1}: A_0 -> A_1 = Area - A_0, A_1 -> A_0 (checked exactly inside every run: A_0 = A_2, A_1 = A_3, A_0 + A_1 = Area); candidate (B) = A_0 - A_1 changes sign; candidate (C) = Area - side^2 is invariant and carries no information; candidate (A) X_0 -> X_1 -> -X_0 -> -X_1".to_string(), true);
    // (e) a non-elegant case decided by hand: reversed cyclic order forces k != 0 (short arcs sum to -Area)
    let n_r = r0.rows.iter().filter(|w| w.kind == 'R').count();
    say(format!("(e) octagon: {} reversed-cyclic squares; for each the program verified short arcs sum to -Area and A_0 + A_1 = +Area (so k_0 + k_1 = -1)", n_r), r0.rows.iter().filter(|w| w.kind == 'R').all(|w| w.k[0] + w.k[1] == -1));
    Ok(good)
}

// ------------------------------------------------------------------ random polygons

fn gen_random() {
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let mut made = 0;
    while made < 3 {
        let n = 7 + (next() % 5) as usize;
        // star-shaped about 0: increasing angles, integer coordinates
        let mut pts = Vec::new();
        for i in 0..n {
            let t = std::f64::consts::TAU * (i as f64 + 0.15 + 0.7 * (next() % 1000) as f64 / 1000.0) / n as f64;
            let rad = 150.0 + (next() % 850) as f64;
            pts.push(format!("{},{}", (rad * t.cos()).round() as i64, (rad * t.sin()).round() as i64));
        }
        let text = pts.join(";");
        let Ok(v) = exact::parse_poly(&text) else { continue };
        if !exact::is_simple(&v) || !exact::inscribed_squares(&v).families.is_empty() { continue }
        made += 1;
        println!("random{made} (star-shaped, n = {n})|{text}");
    }
}

// ------------------------------------------------------------------ summary over ROW lines

fn summary(file: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    struct R { poly: String, kind: String, lf: String, lb: String, a0: f64, dist: f64, dpr: f64, dflag: String, lamflag: String, lam: String, inside: bool, mu: f64, k0: i64 }
    let mut rows = Vec::new();
    for l in text.lines().filter(|l| l.starts_with("ROW\t")) {
        let c: Vec<&str> = l.split('\t').collect();
        if c.len() < 20 { return Err(format!("bad row: {l}")) }
        let pf = |s: &str| s.parse::<f64>().unwrap_or(f64::NAN);
        rows.push(R { poly: c[1].into(), kind: c[3].into(), lf: c[7].into(), lb: c[8].into(), a0: pf(c[11]), dist: pf(c[13]), dpr: pf(c[14]), dflag: c[15].into(), lam: c[16].into(), lamflag: c[17].into(), inside: c[20] == "in", mu: pf(c[5]).min(pf(c[6])), k0: c[18].parse().unwrap_or(0) });
    }
    let large = |r: &R| r.lf == "L" && r.lb == "L";
    let small = |r: &R| r.lf == "s" || r.lb == "s";
    println!("SUMMARY over {} squares (decimal figures are renderings of exact rationals; statuses are exact)", rows.len());
    let cyc: Vec<&R> = rows.iter().filter(|r| r.kind != "X").collect();
    println!("  cyclic {} (forward {}, reversed {}), crossed {}", cyc.len(), cyc.iter().filter(|r| r.kind == "F").count(), cyc.iter().filter(|r| r.kind == "R").count(), rows.len() - cyc.len());
    println!("  squares with 0 < A_0 < Area: {};  outside: {} (of which cyclic forward {}, reversed {}, crossed {})", rows.iter().filter(|r| r.inside).count(), rows.iter().filter(|r| !r.inside).count(),
        rows.iter().filter(|r| !r.inside && r.kind == "F").count(), rows.iter().filter(|r| !r.inside && r.kind == "R").count(), rows.iter().filter(|r| !r.inside && r.kind == "X").count());
    println!("  cyclic: rho-large both ways {}, not rho-large in some direction {}, undecided {}", cyc.iter().filter(|r| large(r)).count(), cyc.iter().filter(|r| small(r)).count(), cyc.iter().filter(|r| !large(r) && !small(r)).count());
    // threshold in units of Area and of pi rho^2
    let max_small_a = cyc.iter().filter(|r| !large(r)).map(|r| r.dist).fold(0.0, f64::max);
    let min_large_a = cyc.iter().filter(|r| large(r)).map(|r| r.dist).fold(1.0, f64::min);
    let max_small_p = cyc.iter().filter(|r| !large(r)).map(|r| r.dpr).fold(0.0, f64::max);
    let min_large_p = cyc.iter().filter(|r| large(r)).map(|r| r.dpr).fold(f64::INFINITY, f64::min);
    println!("  dist(A, Area Z)/Area:        largest among cyclic squares NOT proved rho-large both ways {max_small_a:.6};  smallest among rho-large {min_large_a:.6}");
    println!("  dist(A, Area Z)/(pi rho^2):  largest among cyclic squares NOT proved rho-large both ways {max_small_p:.6};  smallest among rho-large {min_large_p:.6}");
    let exc: Vec<&&R> = cyc.iter().filter(|r| r.dflag == "L" && !large(r)).collect();
    println!("  cyclic squares with dist > pi rho^2 (proved) that are NOT proved rho-large both ways: {}  {}", exc.len(), exc.iter().map(|r| format!("[{} {} dist/(pi rho^2) {:.3} mu/rho {:.3} lam {}]", r.poly, r.kind, r.dpr, r.mu, r.lam)).collect::<Vec<_>>().join(" "));
    println!("  cyclic squares with delta > pi mu^2 PROVED (winding forced, W >= 2): {};  undecided {}", cyc.iter().filter(|r| r.lamflag == ">1_PROVED").count(), cyc.iter().filter(|r| r.lamflag == "UNDECIDED").count());
    println!("  cyclic squares with k_0 != 0: forward {}, reversed {}", cyc.iter().filter(|r| r.kind == "F" && r.k0 != 0).count(), cyc.iter().filter(|r| r.kind == "R" && r.k0 != 0).count());
    // per polygon
    let mut names: Vec<String> = Vec::new();
    for r in &rows { if !names.contains(&r.poly) { names.push(r.poly.clone()) } }
    println!("  per polygon: squares | in (0,Area) | cyclic | rho-large both | square of largest dist: kind, dist/Area, dist/(pi rho^2), rho-large? | largest dist among cyclic: rho-large?");
    for nm in &names {
        let rs: Vec<&R> = rows.iter().filter(|r| &r.poly == nm).collect();
        let top = rs.iter().max_by(|a, b| a.dist.total_cmp(&b.dist));
        let topc = rs.iter().filter(|r| r.kind != "X").max_by(|a, b| a.dist.total_cmp(&b.dist));
        let w = |r: &R| if r.kind == "X" { "crossed".to_string() } else if large(r) { "LARGE".into() } else if small(r) { "small".into() } else { "UNDECIDED".into() };
        println!("    {nm}: {} | {} | {} | {} | {} | {}", rs.len(), rs.iter().filter(|r| r.inside).count(), rs.iter().filter(|r| r.kind != "X").count(), rs.iter().filter(|r| r.kind != "X" && large(r)).count(),
            top.map_or("-".into(), |r| format!("{} {:.5} {:.4} {}", r.kind, r.dist, r.dpr, w(r))), topc.map_or("-".into(), |r| format!("{:.5} {}", r.dist, w(r))));
    }
    println!("SCATTER (cyclic squares): polygon kind mu_min/rho dist/Area dist/(pi rho^2) A_0/Area status");
    for r in &cyc { println!("  S\t{}\t{}\t{:.5}\t{:.6}\t{:.5}\t{:+.6}\t{}", r.poly, r.kind, r.mu, r.dist, r.dpr, r.a0, if large(r) { "LARGE" } else if small(r) { "small" } else { "UNDECIDED" }) }
    Ok(())
}


// ------------------------------------------------------------------ winding W(Q) of Lemma A (action-route.md 1.1)
//
// Cyclic square, corners y_0..y_3 in boundary order (counter-clockwise boundary), centre m,
// sigma_j the forward arc y_j -> y_{j+1}.  kappa_a = [m, y_a] + sigma_a + [y_{a+1}, m], w_a its
// winding number.  min = S(m; sigma_j) + S(m; sigma_{j+2}) = integral of (w_j + w_{j+2}).
// W_j = sup over the plane (off the curves) of |w_j + w_{j+2}|,  W = max(W_0, W_1).
// The function w_j + w_{j+2} is constant on each face of the arrangement of the segments of the
// two closed chains.  Every face has a piece of a segment on its boundary, so it is enough to
// evaluate the winding number immediately to the left and to the right of the midpoint of every
// piece (a piece = part of a segment between consecutive points where another segment meets it).
// All tests are exact rational sign tests.

type Seg = (Pt, Pt);
fn lerp(a: &Pt, d: &Pt, t: &Q) -> Pt { (&a.0 + &d.0 * t, &a.1 + &d.1 * t) }
/// Winding number of the cycle `segs` at the point immediately to the left of q, where q is an
/// interior point of a piece with direction d; and the signed number of segments through q.
fn wind_left(segs: &[Seg], q: &Pt, d: &Pt) -> Result<(i64, i64), String> {
    let n = rot(d);
    let (mut w, mut mult) = (0i64, 0i64);
    for (c, e) in segs {
        let (uc, ue) = (sub(c, q), sub(e, q));
        if cross(&uc, &ue).is_zero() && !dot(&uc, &ue).is_positive() {
            // the segment passes through q: it must be parallel to the piece
            let f = sub(e, c);
            if !cross(&f, d).is_zero() { return Err("a segment crosses the midpoint of a piece".into()) }
            mult += if dot(&f, d).is_positive() { 1 } else { -1 };
            continue;
        }
        let (sc, se) = (cross(&n, &uc), cross(&n, &ue));
        let (ac, ae) = (sc.is_positive(), se.is_positive());
        if ac == ae { continue }
        // crossing point of the segment with the line of the ray: is it ahead of q?
        let lam = &sc / (&sc - &se);
        let x = lerp(c, &sub(e, c), &lam);
        let ahead = dot(&sub(&x, q), &n);
        if ahead.is_zero() { return Err("a segment meets the midpoint of a piece".into()) }
        if ahead.is_positive() { w += if ae { 1 } else { -1 } }
    }
    Ok((w, mult))
}
/// (sup, inf) of the winding number of the cycle over the faces of its arrangement.
fn wind_range(segs: &[Seg]) -> Result<(i64, i64), String> { wind_range_w(segs).map(|x| (x.0, x.1)) }
/// The same, with a place where the largest absolute value is taken: (point q on a piece, normal n, side +1 left or -1 right).
fn wind_range_w(segs: &[Seg]) -> Result<(i64, i64, Option<(Pt, Pt, i64)>), String> {
    let (mut hi, mut lo) = (0i64, 0i64);
    let mut wit: Option<(Pt, Pt, i64)> = None;
    let mut top = 0i64;
    for (si, (a, b)) in segs.iter().enumerate() {
        let d = sub(b, a);
        let dd = dot(&d, &d);
        if dd.is_zero() { return Err("zero segment".into()) }
        let mut ts = vec![Q::zero(), Q::one()];
        for (ti, (c, e)) in segs.iter().enumerate() {
            if ti == si { continue }
            let f = sub(e, c);
            let den = cross(&d, &f);
            let ca = sub(c, a);
            if den.is_zero() {
                if cross(&ca, &d).is_zero() {
                    for p in [c, e] { let t = dot(&sub(p, a), &d) / &dd; if t.is_positive() && t < Q::one() { ts.push(t) } }
                }
            } else {
                let u = cross(&ca, &f) / &den;
                let s = cross(&ca, &d) / &den;
                if !u.is_negative() && u <= Q::one() && !s.is_negative() && s <= Q::one() { ts.push(u) }
            }
        }
        ts.sort();
        ts.dedup();
        for t in ts.windows(2) {
            let q = lerp(a, &d, &((&t[0] + &t[1]) / qi(2)));
            let (wl, mult) = wind_left(segs, &q, &d)?;
            if mult == 0 { return Err("piece not counted in its own multiplicity".into()) }
            let wr = wl - mult;
            hi = hi.max(wl).max(wr);
            lo = lo.min(wl).min(wr);
            if wl.abs() > top { top = wl.abs(); wit = Some((q.clone(), rot(&d), 1)) }
            if wr.abs() > top { top = wr.abs(); wit = Some((q.clone(), rot(&d), -1)) }
        }
    }
    Ok((hi, lo, wit))
}
fn chain(m: &Pt, arc: &[Pt]) -> Vec<Seg> {
    let mut pts = vec![m.clone()];
    for p in arc { if pts.last() != Some(p) { pts.push(p.clone()) } }
    let mut out: Vec<Seg> = pts.windows(2).map(|w| (w[0].clone(), w[1].clone())).collect();
    if pts.last() != Some(m) { out.push((pts[pts.len() - 1].clone(), m.clone())) }
    out
}
/// Winding data of a cyclic square.
#[derive(Clone)]
struct Wi {
    /// U_0, U_1 (forward short arcs; U_0 + U_1 = Area, checked)
    u: (Q, Q),
    /// W_0, W_1
    w: (i64, i64),
    /// the two double cones as cycles (kept for the independent check of the validation)
    cyc: [Vec<Seg>; 2],
}
/// `c`, `p`: corners and their positions IN BOUNDARY ORDER (y_0 < y_1 < y_2 < y_3).
fn wind_square(v: &[Pt], area: &Q, c: &[Pt; 4], p: &[Pos; 4]) -> Result<Wi, String> {
    let m = ((&c[0].0 + &c[2].0) / qi(2), (&c[0].1 + &c[2].1) / qi(2));
    let arcs: Vec<Vec<Pt>> = (0..4).map(|j| fwd_arc(v, &p[j], &c[j], &p[(j + 1) % 4], &c[(j + 1) % 4])).collect();
    let s: Vec<Q> = arcs.iter().map(|a| sector(&m, a)).collect();
    let u = (&s[0] + &s[2], &s[1] + &s[3]);
    if &u.0 + &u.1 != *area { return Err("U_0 + U_1 != Area".into()) }
    let mut w = [0i64; 2];
    let mut cyc: [Vec<Seg>; 2] = [Vec::new(), Vec::new()];
    for j in 0..2 {
        let mut segs = chain(&m, &arcs[j]);
        segs.extend(chain(&m, &arcs[j + 2]));
        let (hi, lo, wit) = wind_range_w(&segs)?;
        w[j] = hi.max(-lo);
        // independent confirmation of the sup as a lower bound: a rational point next to the piece where the
        // quadrant count (no ray) gives the same absolute winding
        let mut conf = false;
        if let Some((q, n, side)) = wit {
            let mut t = Q::new(side.into(), 16.into());
            for _ in 0..80 {
                if wind_at(&segs, &lerp(&q, &n, &t)).is_some_and(|x| x.abs() == w[j]) { conf = true; break }
                t = t / qi(2);
            }
        }
        if !conf { return Err("the sup of the winding is not confirmed by the independent count at a point".into()) }
        cyc[j] = segs;
    }
    Ok(Wi { u, w: (w[0], w[1]), cyc })
}
/// INDEPENDENT winding number of a cycle at a point (quadrant counting of the vectors to the
/// vertices; no ray).  None if the point is on the cycle.
fn wind_at(segs: &[Seg], p: &Pt) -> Option<i64> {
    let (e1, e2) = ((qi(1), qi(0)), (qi(0), qi(1)));
    let mut tot = 0i64;
    for (a, b) in segs {
        let (ua, ub) = (sub(a, p), sub(b, p));
        if (ua.0.is_zero() && ua.1.is_zero()) || (ub.0.is_zero() && ub.1.is_zero()) { return None }
        tot += quarter_turns(&[ua, ub], &e1, &e2).ok()?;
    }
    if tot % 4 != 0 { return None }
    Some(tot / 4)
}
/// Largest |winding| over a k x k grid of rational points in the box (a lower bound for the sup).
fn grid_sup(segs: &[Seg], lo: &Pt, hi: &Pt, k: i64) -> i64 {
    let mut best = 0i64;
    for i in 0..k { for j in 0..k {
        let p = (&lo.0 + (&hi.0 - &lo.0) * Q::new((2 * i + 1).into(), (2 * k).into()), &lo.1 + (&hi.1 - &lo.1) * Q::new((2 * j + 1).into(), (2 * k).into()));
        if let Some(w) = wind_at(segs, &p) { best = best.max(w.abs()) }
    } }
    best
}
fn bbox(segs: &[Seg]) -> (Pt, Pt) {
    let mut lo = segs[0].0.clone();
    let mut hi = lo.clone();
    for (a, _) in segs { lo = (lo.0.min(a.0.clone()), lo.1.min(a.1.clone())); hi = (hi.0.max(a.0.clone()), hi.1.max(a.1.clone())) }
    (lo, hi)
}
/// The octagon of action-route.md 1.5 with a polygonal double spiral of n quarter-steps at y_1 = (0,-1).
fn twisted(n: i64) -> (Vec<Pt>, [Pt; 4], [Pos; 4]) {
    let del = Q::new(1.into(), 40.into());
    let dir = |i: i64| -> Pt { match i.rem_euclid(4) { 0 => (qi(0), qi(1)), 1 => (qi(-1), qi(0)), 2 => (qi(0), qi(-1)), _ => (qi(1), qi(0)) } };
    let at = |r: i64, i: i64| -> Pt { let d = dir(i); (d.0 * qi(r) * &del, qi(-1) + d.1 * qi(r) * &del) };
    let mut v: Vec<Pt> = vec![(qi(-10), qi(0)), (qi(0), qi(0))];
    for i in 0..n { v.push(at(n - i, i)) }
    let i1 = v.len();
    v.push((qi(0), qi(-1)));
    let mut i = n - 3;
    while i >= -1 { v.push(at(n - 2 - i, i)); i -= 1 }
    let i2 = v.len();
    v.extend([(qi(1), qi(-1)), (qi(1), qi(0)), (qi(10), qi(0)), (qi(10), qi(10)), (qi(-10), qi(10))]);
    let c = [v[1].clone(), v[i1].clone(), v[i2].clone(), v[i2 + 1].clone()];
    let p = [(1, Q::zero()), (i1, Q::zero()), (i2, Q::zero()), (i2 + 1, Q::zero())];
    (v, c, p)
}

fn wvalidate() -> Result<bool, String> {
    let mut good = true;
    let mut say = |s: String, ok: bool| { println!("VALIDATION {}  {s}", if ok { "ok   " } else { "WRONG" }); good &= ok };
    // (w1) a closed polygon winding twice round the origin, by hand
    let pts = exact::parse_poly("2,0;0,2;-2,0;0,-2;1,0;0,1;-1,0;0,-1")?;
    let segs: Vec<Seg> = (0..pts.len()).map(|i| (pts[i].clone(), pts[(i + 1) % pts.len()].clone())).collect();
    let (hi, lo) = wind_range(&segs)?;
    let w0 = wind_at(&segs, &(qi(0), qi(0)));
    let (bl, bh) = bbox(&segs);
    let g = grid_sup(&segs, &bl, &bh, 41);
    say(format!("(w1) closed octagonal curve 2,0;0,2;-2,0;0,-2;1,0;0,1;-1,0;0,-1 (two turns round 0, by hand: winding 2 at 0, values 0..2): range of the winding over the faces [{lo}, {hi}]; independent quadrant count at 0: {w0:?}; largest over a 41 x 41 grid (independent method): {g}"), hi == 2 && lo == 0 && w0 == Some(2) && g == 2);
    let rev: Vec<Seg> = segs.iter().rev().map(|(a, b)| (b.clone(), a.clone())).collect();
    let (hi, lo) = wind_range(&rev)?;
    say(format!("(w1) the same curve reversed: range [{lo}, {hi}] (expected [-2, 0])"), hi == 0 && lo == -2);
    // a square traversed twice (overlapping segments): winding 2 inside
    let sq = exact::parse_poly("0,0;1,0;1,1;0,1")?;
    let mut s2: Vec<Seg> = (0..4).map(|i| (sq[i].clone(), sq[(i + 1) % 4].clone())).collect();
    s2.extend(s2.clone());
    let (hi, lo) = wind_range(&s2)?;
    say(format!("(w1) unit square traversed twice (coincident segments): range [{lo}, {hi}] (expected [0, 2])"), hi == 2 && lo == 0);
    // (w2) convex polygons: W = 1 for every square (the two cones are disjoint star-shaped regions about m)
    for (nm, text) in [("triangle (0,0),(4,0),(1,3)", "0,0;4,0;1,3".to_string()), ("convex pentagon pent2", "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5".to_string()),
        ("convex heptagon 0,0;5,-1;9,2;10,6;6,9;1,8;-2,4", "0,0;5,-1;9,2;10,6;6,9;1,8;-2,4".to_string()),
        ("regular 12-gon (rational, turned)", (0..12).map(|i| { let t = 0.1 + std::f64::consts::TAU * f64::from(i) / 12.0; format!("{:.9},{:.9}", t.cos(), t.sin()) }).collect::<Vec<_>>().join(";"))] {
        let r = analyse(&exact::parse_poly(&text)?, "1/1000000")?;
        let ws: Vec<(i64, i64)> = r.rows.iter().filter_map(|w| w.win.as_ref().map(|x| x.w)).collect();
        let mut gok = true;
        for w in &r.rows { if let Some(x) = &w.win { for j in 0..2 { let (bl, bh) = bbox(&x.cyc[j]); gok &= grid_sup(&x.cyc[j], &bl, &bh, 31) == [x.w.0, x.w.1][j] } } }
        say(format!("(w2) {nm}: {} squares, {} cyclic, (W_0, W_1) = {ws:?} (expected all (1, 1)); a 31 x 31 grid with the independent method finds the same sup: {gok}", r.rows.len(), ws.len()),
            !ws.is_empty() && ws.len() == r.rows.len() && ws.iter().all(|w| *w == (1, 1)) && gok);
    }
    // (w3) the octagon of action-route.md 1.5 with a polygonal double spiral of n quarter-steps round the corner y_1.
    // By hand: seen from a point next to y_1 the arc sigma_0 turns by 45 + 90 (n - 1) degrees before entering y_1,
    // so W_0 = max(1, ceil((2n - 1)/8)); sigma_1 turns back by 90 (n - 2) - 45 degrees, w_1 <= 0 there and
    // W_1 = max(1, ceil((2n - 5)/8)) (the 1 from the big cone of sigma_3).
    for n in [3i64, 4, 5, 8, 9, 13] {
        let (v, c, p) = twisted(n);
        let simple = exact::is_simple(&v);
        let area = exact::area2(&v) / qi(2);
        let x = wind_square(&v, &area, &c, &p)?;
        let want = (1.max((2 * n - 1 + 7) / 8), 1.max((2 * n - 5 + 7) / 8));
        // independent: grid in the box of the spiral
        let (bl, bh) = ((Q::new((-2).into(), 5.into()), Q::new((-7).into(), 5.into())), (Q::new(2.into(), 5.into()), Q::new((-3).into(), 5.into())));
        let g = (grid_sup(&x.cyc[0], &bl, &bh, 97), grid_sup(&x.cyc[1], &bl, &bh, 97));
        let mu2 = qi(2); // h_0 = h'_0 = sqrt 2 as in the note (the spiral stays within 0.4 of y_1)
        let lem = x.u.0.abs().min(x.u.1.abs()) <= qi(x.w.0.max(x.w.1)) * pi_hi() * &mu2;
        say(format!("(w3) twisted octagon, n = {n} quarter-steps ({} vertices, simple {simple}, Area {}; the polygonal spiral is not area preserving, so not 201): U_0 = {} = {:.6}, U_1 = {:.6}; (W_0, W_1) = {:?}, by hand {want:?}; independent 97 x 97 grid near y_1: sup |w| = {g:?} (spiral part only; must equal max winding there); Lemma A min|U| <= W pi 2: {lem}",
            v.len(), exact::f(&area), x.u.0, exact::f(&x.u.0), exact::f(&x.u.1), x.w),
            simple && x.w == want && lem && g.0 == x.w.0 && (g.1 == x.w.1 || (x.w.1 == 1 && g.1 <= 1)));
    }
    Ok(good)
}

/// Table of windings: one WROW per square, one WPOLY per polygon.
fn wreport(name: &str, text: &str, eps: &str) -> Result<(), String> {
    let v = exact::parse_poly(text)?;
    let r = analyse(&v, eps)?;
    let area = &r.area;
    let rho = rt(&r.lo2);
    let pr2 = std::f64::consts::PI * rho * rho;
    println!("POLYGON {name}  vertices {}  squares {}  sliding families {}{}   Area/(pi rho^2) = {:.4}   rho in [{:.9}, {:.9}] (proved, eps {eps}; decimals in units of rho use the lower end)", r.n, r.rows.len(), r.families, if r.families > 0 { "  (LIST INCOMPLETE)" } else { "" }, exact::f(area) / pr2, rho, rt(&r.hi2));
    println!("  checked exactly for every cyclic square: U_0 + U_1 = Area, dist(U_0, Area Z) = dist(A_0, Area Z), min|U_j| = short-arc value, min|U_j| <= W pi min(mu_f, mu_b)^2 (Lemma A); each W_j is attained at a rational point where an independent quadrant count gives the same value");
    println!("  #  kind side/rho  mu/rho    dist/Area  dist/(pi rho^2) vs1/2  W_0 W_1  W   U_0/Area    min|U|/(W pi mu^2)");
    let two = qi(2);
    let half = |d: &Q| if &(d * &two) > &(pi_hi() * &r.hi2) { 'A' } else if &(d * &two) < &(pi_lo() * &r.lo2) { 'b' } else { 'U' };
    let mut top: Option<(usize, Q)> = None;
    for (j, w) in r.rows.iter().enumerate() {
        let dist = dist_z(&w.a[0], area);
        match (&w.win, &w.mu, &w.short) {
            (Some(x), Some((tf, tb)), Some(short)) => {
                let m2 = tf.clone().min(tb.clone());
                if dist_z(&x.u.0, area) != dist { return Err("dist(U_0) != dist(A_0)".into()) }
                let mn = x.u.0.abs().min(x.u.1.abs());
                if &mn != short { return Err("min|U_j| != short-arc value".into()) }
                let wm = x.w.0.max(x.w.1);
                if mn > qi(wm) * pi_hi() * &m2 { return Err(format!("LEMMA A VIOLATED at square {j}: the winding is wrong")) }
                if top.as_ref().is_none_or(|t| dist > t.1) { top = Some((j, dist.clone())) }
                let lam = exact::f(&mn) / (wm as f64 * std::f64::consts::PI * exact::f(&m2));
                println!("  {j:2} {}   {:9.5} {:9.5} {:.7}  {:10.5}      {}    {:2}  {:2}  {:2}  {:+.7}  {:.5}", w.kind, rt(&w.side2) / rho, rt(&m2) / rho, exact::f(&(&dist / area)), exact::f(&dist) / pr2, half(&dist), x.w.0, x.w.1, wm, exact::f(&(&x.u.0 / area)), lam);
                println!("WROW\t{name}\t{j}\t{}\t{:.6}\t{:.6}\t{:.8}\t{:.6}\t{}\t{}\t{}\t{wm}\t{:.8}\t{lam:.6}", w.kind, rt(&w.side2) / rho, rt(&m2) / rho, exact::f(&(&dist / area)), exact::f(&dist) / pr2, half(&dist), x.w.0, x.w.1, exact::f(&(&x.u.0 / area)));
            }
            _ => {
                println!("  {j:2} {}   {:9.5}         - {:.7}  {:10.5}      {}     -   -   -", w.kind, rt(&w.side2) / rho, exact::f(&(&dist / area)), exact::f(&dist) / pr2, half(&dist));
                println!("WROW\t{name}\t{j}\t{}\t{:.6}\t-\t{:.8}\t{:.6}\t{}\t-\t-\t-\t-\t-", w.kind, rt(&w.side2) / rho, exact::f(&(&dist / area)), exact::f(&dist) / pr2, half(&dist));
            }
        }
    }
    let ncyc = r.rows.iter().filter(|w| w.win.is_some()).count();
    // is some crossed square above the top cyclic one? (exact)
    let xtop = r.rows.iter().filter(|w| w.win.is_none()).map(|w| dist_z(&w.a[0], area)).max();
    match &top {
        Some((j, d)) => {
            let w = &r.rows[*j];
            let (x, m2) = match (&w.win, &w.mu) { (Some(x), Some((tf, tb))) => (x, tf.clone().min(tb.clone())), _ => return Err("top square without winding".into()) };
            let over = xtop.as_ref().is_some_and(|x| x > d);
            println!("  largest dist among the {ncyc} cyclic squares (exact comparison): square {j}, dist/(pi rho^2) = {:.5} ({}), W = {}, mu/rho = {:.5}{}", exact::f(d) / pr2,
                match half(d) { 'A' => "> 1/2 PROVED", 'b' => "< 1/2 PROVED", _ => "against 1/2 UNDECIDED" }, x.w.0.max(x.w.1), rt(&m2) / rho, if over { "   (a crossed square has larger dist)" } else { "" });
            println!("WPOLY\t{name}\t{}\t{}\t{ncyc}\t{}\t{j}\t{:.6}\t{}\t{}\t{:.6}\t{:.6}\t{}", r.n, r.rows.len(), r.families, exact::f(d) / pr2, half(d), x.w.0.max(x.w.1), rt(&m2) / rho, exact::f(&(d / area)), if over { "crossed_larger" } else { "top_is_cyclic" });
        }
        None => println!("WPOLY\t{name}\t{}\t{}\t0\t{}\t-\t-\t-\t-\t-\t-\t-", r.n, r.rows.len(), r.families),
    }
    Ok(())
}

fn wsummary(file: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    let rows: Vec<Vec<&str>> = text.lines().filter(|l| l.starts_with("WROW\t")).map(|l| l.split('\t').collect()).collect();
    let polys: Vec<Vec<&str>> = text.lines().filter(|l| l.starts_with("WPOLY\t")).map(|l| l.split('\t').collect()).collect();
    let cyc: Vec<&Vec<&str>> = rows.iter().filter(|c| c[3] != "X").collect();
    println!("WSUMMARY over {} polygons, {} squares, {} cyclic (W is an exact integer; decimals are renderings of exact rationals; the flags against 1/2 are exact)", polys.len(), rows.len(), cyc.len());
    let mut hist = std::collections::BTreeMap::new();
    for c in &cyc { *hist.entry(c[11].parse::<i64>().map_err(|e| e.to_string())?).or_insert(0usize) += 1 }
    println!("  distribution of W over the cyclic squares: {}", hist.iter().map(|(w, k)| format!("W = {w}: {k}")).collect::<Vec<_>>().join(", "));
    for c in cyc.iter().filter(|c| c[11] != "1") { println!("    W != 1: {} square {} kind {} W_0 {} W_1 {} mu/rho {} dist/(pi rho^2) {} min|U|/(W pi mu^2) {}", c[1], c[2], c[3], c[9], c[10], c[5], c[7], c[13]) }
    let lam = cyc.iter().filter_map(|c| c[13].parse::<f64>().ok()).fold(0.0, f64::max);
    println!("  largest min|U|/(W pi mu^2) over the cyclic squares: {lam:.5} (Lemma A: <= 1; checked exactly in every run)");
    println!("  per polygon: n | squares | cyclic | families | top cyclic square # | its dist/(pi rho^2) | vs 1/2 (A above proved, b below proved, U undecided) | its W | its mu/rho | dist/Area | note");
    let mut best: Option<(f64, String, String)> = None;
    for c in &polys {
        println!("    {}: {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {}", c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12]);
        if let Ok(x) = c[7].parse::<f64>() { if best.as_ref().is_none_or(|b| x < b.0) { best = Some((x, c[1].to_string(), c[8].to_string())) } }
    }
    if let Some((x, nm, fl)) = best { println!("  smallest 'largest dist/(pi rho^2)' over the polygons: {x:.6} at {nm} (flag against 1/2: {fl})") }
    println!("  polygons whose top cyclic square is below 1/2 (proved): {};  undecided: {};  top squares with W != 1: {}",
        polys.iter().filter(|c| c[8] == "b").count(), polys.iter().filter(|c| c[8] == "U").count(), polys.iter().filter(|c| c[9] != "1" && c[9] != "-").count());
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let res = match a.get(1).map(String::as_str) {
        Some("validate") => validate().map(|g| println!("VALIDATION SUMMARY: {}", if g { "all ok" } else { "FAILED" })),
        Some("one") if a.len() >= 4 => { println!("(run `actionx validate` first: its output is filed next to these tables)"); report(&a[2], &a[3]) }
        Some("gen") => { gen_random(); Ok(()) }
        Some("summary") if a.len() >= 3 => summary(&a[2]),
        Some("wvalidate") => wvalidate().map(|g| println!("VALIDATION SUMMARY (winding): {}", if g { "all ok" } else { "FAILED" })),
        Some("w") if a.len() >= 4 => wreport(&a[2], &a[3], a.get(4).map_or("1/1000000", String::as_str)),
        Some("wsum") if a.len() >= 3 => wsummary(&a[2]),
        _ => Err("usage: actionx validate | one NAME POLY | gen | summary ROWS".into()),
    };
    if let Err(e) = res { println!("ERROR {e}"); std::process::exit(1) }
}
