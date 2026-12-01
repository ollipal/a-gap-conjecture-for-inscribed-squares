//! audit1: exact or enclo"handover" if a.len() >= 3 => handover(&a[2], a.get(3).and_then(|s| s.parse().ok()).unwrap_or(6), &a.get(4).map_or_else(|| pq("1/1000000"), |s| pq(s))),ed replacements for figures that the notes and the paper carry as
//! "floating point, unconfirmed".
//!
//!   audit1 validate                       all validation blocks (also printed by every mode)
//!   audit1 handover EVENTS.tsv [threads [EPS]]  room squares of the handover families: side / rho and
//!                                         |centre - incentre| / rho as PROVED intervals
//!   audit1 first                          the three small first-piece squares (side / rho)
//!   audit1 depth NAME POLY G_HI           exact lower bound of delta / g with a proved g_hi
//!   audit1 pm                             the m where the P(m) pair (corner 6 seen from the
//!                                         corner on side 1) first fails the height bound
//!   audit1 bg                             H(135): smallest bridge base over the proved g
//!   audit1 rho POLY EPS [UNIT]            proved enclosure of the inradius (divided by UNIT)
//!   audit1 squares POLY                   exact list of inscribed squares
//!
//! Everything decided here is decided in rational arithmetic.  Decimals are printed rounded
//! OUTWARD (lower ends down, upper ends up).  What cannot be decided is printed as UNDECIDED.

use doorways::exact::{self, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn qi(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn pq(s: &str) -> Q { exact::parse_q(s).expect("rational") }
/// Decimal string of x rounded DOWN (up = false) or UP (up = true) to `d` digits, exactly.
fn dec(x: &Q, d: usize, up: bool) -> String {
    let s = num_traits::pow(BigInt::from(10), d);
    let y = x * Q::from_integer(s.clone());
    let i = if up { y.ceil().to_integer() } else { y.floor().to_integer() };
    let neg = i < BigInt::zero();
    let a = if neg { -i } else { i };
    format!("{}{}.{:0>w$}", if neg { "-" } else { "" }, &a / &s, (&a % &s).to_string(), w = d)
}
fn iv(lo: &Q, hi: &Q, d: usize) -> String { format!("[{}, {}]", dec(lo, d, false), dec(hi, d, true)) }
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b.
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) }
    }
    m
}
/// Boundary order of the corners: `Some(y)` with the corners y[0..4] met in this order along
/// the polygon if the square is cyclic, `None` if it is crossed or two corners coincide.
/// (Same test as `rlarge check` and `handover`.)
fn cyclic(v: &[Pt], s: &exact::Square) -> Option<([usize; 4], Vec<(usize, Q)>)> {
    let n = v.len();
    let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
    for a in 0..4 { for b in (a + 1)..4 { if p[a] == p[b] { return None } } }
    let mut order = vec![1usize, 2, 3];
    order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
    if order == [1, 2, 3] { Some(([0, 1, 2, 3], p)) } else if order == [3, 2, 1] { Some(([0, 3, 2, 1], p)) } else { None }
}
/// Squared thresholds (forward, backward) of a cyclic square, exact.
fn thresholds(v: &[Pt], s: &exact::Square, y: &[usize; 4], p: &[(usize, Q)]) -> (Q, Q) {
    let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
    for i in 0..4 {
        let (a, b) = (y[i], y[(i + 3) % 4]);
        let rf = qarc(v, &p[a], &p[b], &s.corners[a]).max(s.side2.clone());
        let rb = qarc(v, &p[a], &p[b], &s.corners[b]).max(s.side2.clone());
        tf = Some(match tf { Some(x) => x.min(rf), None => rf });
        tb = Some(match tb { Some(x) => x.min(rb), None => rb });
    }
    (tf.unwrap_or_else(Q::zero), tb.unwrap_or_else(Q::zero))
}

// ------------------------------------------------------------------ inradius and incentres
/// PROVED rational bounds rho_lo <= rho <= rho_hi (`exact::enclose_rho`: exact witness, exact covering).
fn rho_bounds(v: &[Pt], eps: &Q, cells: usize) -> Result<(Q, Q), String> {
    let lo2 = exact::enclose_rho(v, eps, cells)?;
    let one = Q::one() + eps;
    let hi2 = &lo2 * &one * &one;
    Ok((exact::sqrt_down(&lo2), exact::sqrt_up(&hi2)))
}
/// A box that PROVABLY contains every incentre (every inside point x with dist(x, P) = rho).
/// Subdivision of the bounding square.  A cell with centre c and half diagonal d is discarded
/// when dist(c, P) + d < rho_lo: the distance to the curve is 1-Lipschitz, so no point of the
/// cell is at distance >= rho_lo from the curve; or when c is outside the polygon and
/// dist(c, P) > d, so that the whole cell is outside.  Cells that are not discarded are split down to
/// half width `tol` and then kept; the box is the hull of the kept cells.  `None` (UNDECIDED)
/// if more than `max_cells` cells were needed.
fn incentre_box(v: &[Pt], rho_lo: &Q, tol: &Q, max_cells: usize) -> Option<(Q, Q, Q, Q, usize)> {
    let (mut x0, mut x1, mut y0, mut y1) = (v[0].0.clone(), v[0].0.clone(), v[0].1.clone(), v[0].1.clone());
    for p in v { x0 = x0.min(p.0.clone()); x1 = x1.max(p.0.clone()); y0 = y0.min(p.1.clone()); y1 = y1.max(p.1.clone()); }
    let two = qi(2);
    let h0 = (&x1 - &x0).max(&y1 - &y0) / &two;
    let s2 = Q::new(BigInt::from(14_142_136), BigInt::from(10_000_000)); // > sqrt 2
    let mut stack = vec![((&x0 + &x1) / &two, (&y0 + &y1) / &two, h0)];
    let mut hull: Option<(Q, Q, Q, Q)> = None;
    let (mut count, mut kept) = (0usize, 0usize);
    while let Some((cx, cy, h)) = stack.pop() {
        count += 1;
        if count > max_cells { return None }
        let diag = &h * &s2;
        let c = (cx.clone(), cy.clone());
        let d2 = exact::bd2(v, &c);
        // a cell whose centre is outside and farther from the curve than its half diagonal has no inside point
        if d2 > &diag * &diag && !exact::inside(v, &c) { continue }
        let d_up = exact::sqrt_up(&d2);
        if &d_up + &diag < *rho_lo { continue }
        if h <= *tol {
            kept += 1;
            let (a, b, c, d) = (&cx - &h, &cx + &h, &cy - &h, &cy + &h);
            hull = Some(match hull { None => (a, b, c, d), Some((p, q, r, s)) => (p.min(a), q.max(b), r.min(c), s.max(d)) });
            continue;
        }
        let half = &h / &two;
        for sx in [-1, 1] { for sy in [-1, 1] { stack.push((&cx + qi(sx) * &half, &cy + qi(sy) * &half, half.clone())) } }
    }
    hull.map(|(a, b, c, d)| (a, b, c, d, kept))
}
/// Exact squared smallest and largest distance from the point c to the box.
fn box_dist2(c: &Pt, b: &(Q, Q, Q, Q)) -> (Q, Q) {
    let z = Q::zero();
    let dx_min = (&b.0 - &c.0).max(&c.0 - &b.1).max(z.clone());
    let dy_min = (&b.2 - &c.1).max(&c.1 - &b.3).max(z);
    let dx_max = (&c.0 - &b.0).abs().max((&c.0 - &b.1).abs());
    let dy_max = (&c.1 - &b.2).abs().max((&c.1 - &b.3).abs());
    (&dx_min * &dx_min + &dy_min * &dy_min, &dx_max * &dx_max + &dy_max * &dy_max)
}

// ------------------------------------------------------------------ handover families
const HUB: u8 = 9;
/// rows (x, y, dx, dy, room): the tables of `handover.rs`, copied.
fn data(fam: &str) -> Vec<[i64; 5]> {
    match fam {
        "P" => vec![[-8, 0, 0, 3, 2], [0, 0, -3, -3, 9], [-6, 0, 3, -1, 0], [-6, -6, -2, 1, 0], [0, -6, 4, -2, 0], [0, 0, 3, -16, 9],
            [0, -7, 7, -1, 1], [6, -8, 8, 2, 1], [6, 0, 5, 1, 1], [0, 0, 9, 0, 9], [0, 0, 0, 9, 9], [0, 6, 4, 1, 2], [-7, 6, -8, 1, 2]],
        "H" => vec![[-8, 0, -4, 15, 2], [0, 0, 15, 15, 9], [0, 0, -128, -21, 9], [-6, 0, 39, -2, 0], [-6, -6, 6, 16, 0], [0, -6, 39, 13, 0],
            [0, 0, 12, -95, 9], [0, 0, 41, -12, 9], [0, -7, 55, 4, 1], [6, -8, 49, -3, 1], [6, 0, 38, 14, 1], [0, 0, 71, 11, 9],
            [0, 0, -10, 101, 9], [0, 6, 25, 6, 2], [-7, 6, -3, -10, 2], [-8, 3, 5, -3, 2]],
        _ => vec![[0, 0, 0, 8, 9], [-4, 7, 1, 2, 0], [-9, 3, -2, 1, 0], [-6, -1, 3, -2, 0],
            [0, 0, -7, -4, 9], [-4, -5, 2, -1, 1], [1, -10, 1, 3, 1], [5, -6, -1, 2, 1],
            [0, 0, 7, -4, 9], [8, -1, 2, 1, 2], [10, 5, -1, -2, 2], [3, 8, 1, 1, 2]],
    }
}
fn build(fam: &str, m: &Q, big: usize, k: &Q) -> (Vec<Pt>, Vec<u8>) {
    let d = data(fam);
    let n = d.len();
    let v: Vec<Pt> = d.iter().map(|r| {
        let s = if r[4] == 9 { Q::zero() } else if r[4] as usize == big { m * k } else { m.clone() };
        (&s * qi(r[0]) + qi(r[2]), &s * qi(r[1]) + qi(r[3]))
    }).collect();
    let room: Vec<u8> = (0..n).map(|i| { let (a, b) = (d[i][4] as u8, d[(i + 1) % n][4] as u8); if a != HUB { a } else { b } }).collect();
    (v, room)
}
struct RoomSq { side: (Q, Q), dist: (Q, Q), tf: (Q, Q), tb: (Q, Q), edges: [usize; 4], large: bool }
/// The room squares (cyclic, at least three corners on walls of the grown room) of one family
/// polygon, with PROVED intervals of side / rho, |centre - incentre| / rho, theta / rho.
fn room_squares(fam: &str, m: &Q, big: usize, k: &Q, eps: &Q) -> Result<(Vec<RoomSq>, String), String> {
    let (v, room) = build(fam, m, big, k);
    if !exact::is_simple(&v) { return Err("not simple".into()) }
    let res = exact::inscribed_squares(&v);
    let (rl, rh) = rho_bounds(&v, eps, 40_000_000)?;
    let tol = &rl * eps;
    let bx = incentre_box(&v, &rl, &tol, 2_000_000).ok_or("UNDECIDED: incentre box not enclosed within the cell limit")?;
    let b4 = (bx.0.clone(), bx.1.clone(), bx.2.clone(), bx.3.clone());
    let info = format!("rho in {}  incentres in [{}, {}] x [{}, {}] ({} cells kept)  squares {} families {}",
        iv(&rl, &rh, 6), dec(&bx.0, 4, false), dec(&bx.1, 4, true), dec(&bx.2, 4, false), dec(&bx.3, 4, true), bx.4, res.squares.len(), res.families.len());
    let mut out = Vec::new();
    for s in &res.squares {
        let Some((y, p)) = cyclic(&v, s) else { continue };
        if (0..4).filter(|&j| room[s.edges[j]] as usize == big).count() < 3 { continue }
        let (tf2, tb2) = thresholds(&v, s, &y, &p);
        let two = qi(2);
        let c: Pt = ((&s.corners[0].0 + &s.corners[2].0) / &two, (&s.corners[0].1 + &s.corners[2].1) / &two);
        let (dmin2, dmax2) = box_dist2(&c, &b4);
        let r = |x2: &Q| (exact::sqrt_down(x2) / &rh, exact::sqrt_up(x2) / &rl);
        let large = exact::sqrt_down(&tf2) >= rh && exact::sqrt_down(&tb2) >= rh;
        out.push(RoomSq { side: r(&s.side2), dist: (exact::sqrt_down(&dmin2) / &rh, exact::sqrt_up(&dmax2) / &rl), tf: r(&tf2), tb: r(&tb2), edges: s.edges, large });
    }
    Ok((out, info))
}
fn handover(events: &str, threads: usize, eps: &Q) {
    let text = std::fs::read_to_string(events).expect("events.tsv");
    let mut jobs: Vec<(String, String, Q, usize, String, Q)> = Vec::new();
    for l in text.lines() {
        if l.starts_with('#') || l.starts_with("family") { continue }
        let c: Vec<&str> = l.split('\t').collect();
        if c.len() < 14 { continue }
        let (fam, m) = (c[0][..1].to_string(), pq(&c[0][1..]));
        let big: usize = c[1].parse().expect("room");
        let first = |s: &str| pq(s.split_whitespace().next().unwrap_or("1"));
        for (what, col) in [("k_born", 5usize), ("min_phi_f", 11), ("k_die_f", 7), ("k_die_b", 8)] {
            jobs.push((c[0].to_string(), fam.clone(), m.clone(), big, what.to_string(), first(c[col])));
        }
    }
    let out: Mutex<Vec<(usize, Vec<String>, Option<RoomSq>)>> = Mutex::new(Vec::new());
    let next = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= jobs.len() { break }
                let (name, fam, m, big, what, k) = &jobs[i];
                let head = format!("{name} room {big} {what} k = {}", dec(k, 2, false));
                let (lines, best) = match room_squares(fam, m, *big, k, eps) {
                    Err(e) => (vec![format!("{head}: {e}")], None),
                    Ok((rows, info)) => {
                        let mut ls = vec![format!("{head}: {info}; room squares {}", rows.len())];
                        for r in &rows {
                            ls.push(format!("    sides {:?}  side/rho {}  |centre - c0|/rho {}  theta_f/rho {}  theta_b/rho {}  rho-large both ways (proved): {}",
                                r.edges, iv(&r.side.0, &r.side.1, 5), iv(&r.dist.0, &r.dist.1, 5), iv(&r.tf.0, &r.tf.1, 4), iv(&r.tb.0, &r.tb.1, 4), r.large));
                        }
                        // the carrier: the room square with the largest proved lower end of min(theta_f, theta_b)
                        let best = rows.into_iter().max_by(|a, b| a.tf.0.clone().min(a.tb.0.clone()).cmp(&b.tf.0.clone().min(b.tb.0.clone())));
                        (ls, best)
                    }
                };
                eprintln!("{}", lines[0]);
                out.lock().expect("lock").push((i, lines, best));
            });
        }
    });
    let mut o = out.into_inner().expect("lock");
    o.sort_by_key(|x| x.0);
    println!("handover families: the room squares of the grown room at the grid polygons k_born, argmin phi_f, k_die_f, k_die_b of results/handover/events.tsv.");
    println!("EXACT: squares, corners, centres, thresholds.  PROVED: rho (relative width {eps}) and the box of all incentres.  Intervals rounded outward.");
    let mut agg: std::collections::BTreeMap<String, (Q, Q, Q, Q, usize)> = std::collections::BTreeMap::new();
    let (mut undecided, mut none) = (0, 0);
    for (i, lines, best) in &o {
        for l in lines { println!("{l}") }
        match best {
            None => { if lines[0].contains("UNDECIDED") || lines[0].contains("could not") { undecided += 1 } else { none += 1 } }
            Some(b) => {
                println!("    CARRIER sides {:?}  side/rho {}  |centre - c0|/rho {}", b.edges, iv(&b.side.0, &b.side.1, 5), iv(&b.dist.0, &b.dist.1, 5));
                for key in [jobs[*i].4.clone(), "all".to_string()] {
                    let e = agg.entry(key).or_insert((b.side.0.clone(), b.side.1.clone(), b.dist.0.clone(), b.dist.1.clone(), 0));
                    *e = (e.0.clone().min(b.side.0.clone()), e.1.clone().max(b.side.1.clone()), e.2.clone().min(b.dist.0.clone()), e.3.clone().max(b.dist.1.clone()), e.4 + 1);
                }
            }
        }
    }
    println!("SUMMARY over the carriers (room square with the largest min(theta_f, theta_b)); polygons with no room square: {none}; undecided: {undecided}");
    for (k, e) in &agg {
        println!("  {k}: {} polygons, side/rho within [{}, {}], |centre - c0|/rho within [{}, {}]", e.4, dec(&e.0, 4, false), dec(&e.1, 4, true), dec(&e.2, 4, false), dec(&e.3, 4, true));
    }
}
fn first_pieces() {
    println!("first pieces of the handover proofs (k = 1): the square on the sides named in prove_*.txt, side / rho with rho PROVED (relative width 1e-5)");
    for (fam, m, edges, old) in [("P", 40, [1usize, 5, 8, 10], "0.2735"), ("P", 171, [1, 5, 8, 10], "0.0604"), ("H", 135, [1, 7, 11, 11], "0.0970")] {
        let (v, _) = build(fam, &qi(m), 0, &qi(1));
        let res = exact::inscribed_squares(&v);
        let mut want = edges; want.sort_unstable();
        let found: Vec<&exact::Square> = res.squares.iter().filter(|s| { let mut e = s.edges; e.sort_unstable(); e == want }).collect();
        match (found.as_slice(), rho_bounds(&v, &pq("1/100000"), 40_000_000)) {
            ([s], Ok((rl, rh))) => {
                let cyc = cyclic(&v, s).is_some();
                println!("  {fam}({m}): squares {} families {}; square on sides {:?}: cyclic (exact) {cyc}, side^2 = {} (exact), rho in {}, side/rho in {}  (floating value on file {old})",
                    res.squares.len(), res.families.len(), s.edges, dec(&s.side2, 6, false), iv(&rl, &rh, 6), iv(&(exact::sqrt_down(&s.side2) / &rh), &(exact::sqrt_up(&s.side2) / &rl), 6));
            }
            (f, r) => println!("  {fam}({m}): UNDECIDED ({} squares on sides {:?}; rho {:?})", f.len(), edges, r.map(|_| "ok")),
        }
    }
}

// ------------------------------------------------------------------ depth
/// Exact lower bound of delta^2 over the cyclic squares: the largest exact squared distance to the
/// polygon found at rational points of the closed squares that are inside the polygon (a lattice
/// in the frame of the square, refined five times round the best point).  Any point gives a valid
/// lower bound; nothing is claimed about the upper side.
fn depth_lower(v: &[Pt]) -> (usize, usize, usize, Option<(Q, Pt, usize)>) {
    let res = exact::inscribed_squares(v);
    let mut best: Option<(Q, Pt, usize)> = None;
    let mut cyc = 0;
    for (k, s) in res.squares.iter().enumerate() {
        if cyclic(v, s).is_none() { continue }
        cyc += 1;
        let (o, e1, e2) = (&s.corners[0], qsub(&s.corners[1], &s.corners[0]), qsub(&s.corners[3], &s.corners[0]));
        let at = |a: &Q, b: &Q| -> Pt { (&o.0 + a * &e1.0 + b * &e2.0, &o.1 + a * &e1.1 + b * &e2.1) };
        let n = 32i64;
        let (mut ca, mut cb, mut w) = (Q::new(1.into(), 2.into()), Q::new(1.into(), 2.into()), Q::new(1.into(), 2.into()));
        let mut loc: Option<(Q, Q, Q)> = None;
        for _round in 0..6 {
            for i in 0..=n { for j in 0..=n {
                let a = (&ca - &w + qi(2 * i) * &w / qi(n)).max(Q::zero()).min(Q::one());
                let b = (&cb - &w + qi(2 * j) * &w / qi(n)).max(Q::zero()).min(Q::one());
                let p = at(&a, &b);
                if !exact::inside(v, &p) { continue }
                let d2 = exact::bd2(v, &p);
                if loc.as_ref().map_or(true, |l| d2 > l.0) { loc = Some((d2, a, b)) }
            } }
            if let Some((_, a, b)) = &loc { ca = a.clone(); cb = b.clone(); }
            w = &w / qi(8);
        }
        if let Some((d2, a, b)) = loc { if best.as_ref().map_or(true, |x| d2 > x.0) { best = Some((d2, at(&a, &b), k)) } }
    }
    (res.squares.len(), res.families.len(), cyc, best)
}
fn depth(name: &str, poly: &str, g_hi: &str) {
    let v = exact::parse_poly(poly).expect("polygon");
    // the filed g_hi is a 9-decimal rounding of an exact length: 2e-9 is added before it is used
    let gh = pq(g_hi) + pq("2/1000000000");
    if !exact::is_simple(&v) { println!("{name}: NOT SIMPLE"); return }
    let (nsq, fam, cyc, best) = depth_lower(&v);
    match best {
        None => println!("{name}: UNDECIDED (no cyclic square with an inside lattice point)"),
        Some((d2, p, k)) => {
            let dl = exact::sqrt_down(&d2);
            println!("{name}: vertices {}  squares {nsq}  families {fam}  cyclic (exact) {cyc};  delta >= {} (exact squared distance at the rational point ({}, {}) of the closed cyclic square #{k});  g <= {} (filed gapx bound {g_hi} + 2e-9);  delta/g >= {}  CERTIFIED LOWER BOUND",
                v.len(), dec(&dl, 6, false), dec(&p.0, 6, false), dec(&p.1, 6, false), dec(&gh, 9, true), dec(&(&dl / &gh), 5, false));
        }
    }
}

// ------------------------------------------------------------------ polynomials in m
type Po = Vec<Q>;
fn trim(mut p: Po) -> Po { while p.last().is_some_and(Zero::is_zero) { p.pop(); } p }
fn padd(a: &Po, b: &Po) -> Po { trim((0..a.len().max(b.len())).map(|i| a.get(i).cloned().unwrap_or_else(Q::zero) + b.get(i).cloned().unwrap_or_else(Q::zero)).collect()) }
fn pneg(a: &Po) -> Po { a.iter().map(|c| -c).collect() }
fn psub(a: &Po, b: &Po) -> Po { padd(a, &pneg(b)) }
fn pmul(a: &Po, b: &Po) -> Po {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y } }
    trim(r)
}
fn peval(a: &Po, x: &Q) -> Q { a.iter().rev().fold(Q::zero(), |acc, c| acc * x + c) }
fn pdiff(a: &Po) -> Po { trim(a.iter().enumerate().skip(1).map(|(i, c)| c * qi(i as i64)).collect()) }
fn prem(a: &Po, b: &Po) -> Po {
    let mut r = a.clone();
    while !r.is_empty() && r.len() >= b.len() {
        let (Some(lr), Some(lb)) = (r.last(), b.last()) else { break };
        let f = lr / lb;
        let s = r.len() - b.len();
        for (i, c) in b.iter().enumerate() { let t = c * &f; r[s + i] -= t }
        r.pop();
        r = trim(r);
    }
    r
}
fn sgn(x: &Q) -> i32 { if x.is_zero() { 0 } else if x.is_positive() { 1 } else { -1 } }
fn variations(s: &[i32]) -> i64 {
    let v: Vec<i32> = s.iter().copied().filter(|x| *x != 0).collect();
    v.windows(2).filter(|w| w[0] != w[1]).count() as i64
}
fn sturm(f: &Po) -> Vec<Po> {
    let mut chain = vec![f.clone(), pdiff(f)];
    while chain.last().is_some_and(|p| !p.is_empty()) {
        let k = chain.len();
        chain.push(pneg(&prem(&chain[k - 2], &chain[k - 1])));
    }
    chain.pop();
    chain
}
/// Number of distinct real roots of f in (a, b] (Sturm; needs f(a) != 0), b = None: (a, infinity).
fn roots_in(chain: &[Po], a: &Q, b: Option<&Q>) -> i64 {
    let va: Vec<i32> = chain.iter().map(|p| sgn(&peval(p, a))).collect();
    let vb: Vec<i32> = chain.iter().map(|p| match b { Some(b) => sgn(&peval(p, b)), None => p.last().map_or(0, sgn) }).collect();
    variations(&va) - variations(&vb)
}
/// Isolates the single root of f in (a, b] to width <= w by bisection with Sturm counts.
fn isolate(chain: &[Po], mut a: Q, mut b: Q, w: &Q) -> (Q, Q) {
    while &b - &a > *w {
        let mid = (&a + &b) / qi(2);
        if roots_in(chain, &a, Some(&mid)) == 1 { b = mid } else { a = mid }
    }
    (a, b)
}
type V2 = (Po, Po);
fn det(m: &[Vec<Po>]) -> Po {
    let n = m.len();
    if n == 1 { return m[0][0].clone() }
    let mut acc: Po = vec![];
    for j in 0..n {
        if m[0][j].is_empty() { continue }
        let minor: Vec<Vec<Po>> = (1..n).map(|i| (0..n).filter(|c| *c != j).map(|c| m[i][c].clone()).collect()).collect();
        let t = pmul(&m[0][j], &det(&minor));
        acc = if j % 2 == 0 { padd(&acc, &t) } else { psub(&acc, &t) };
    }
    acc
}
/// The square with corner k = z + R^k w on the line of side edges[k] (R the quarter turn by
/// sigma): corners as (numerator x, numerator y) over the common denominator `D`, by Cramer.
fn square_poly(vs: &[V2], edges: &[usize; 4], sigma: i64) -> (Vec<V2>, Po) {
    let n = vs.len();
    let c = |x: i64| -> Po { trim(vec![qi(x)]) };
    // R^k as integer matrices
    let rk = |k: usize| -> [[i64; 2]; 2] { match k { 0 => [[1, 0], [0, 1]], 1 => [[0, -sigma], [sigma, 0]], 2 => [[-1, 0], [0, -1]], _ => [[0, sigma], [-sigma, 0]] } };
    let (mut a, mut rhs): (Vec<Vec<Po>>, Vec<Po>) = (vec![], vec![]);
    for k in 0..4 {
        let (p, r) = (&vs[edges[k]], &vs[(edges[k] + 1) % n]);
        let (dx, dy) = (psub(&r.0, &p.0), psub(&r.1, &p.1));
        let m = rk(k);
        // cross(corner - p, d) = 0, corner = z + M w:  (cx - px) dy - (cy - py) dx = 0
        let row = vec![dy.clone(), pneg(&dx),
            psub(&pmul(&c(m[0][0]), &dy), &pmul(&c(m[1][0]), &dx)),
            psub(&pmul(&c(m[0][1]), &dy), &pmul(&c(m[1][1]), &dx))];
        a.push(row);
        rhs.push(psub(&pmul(&p.0, &dy), &pmul(&p.1, &dx)));
    }
    let d = det(&a);
    let sol: Vec<Po> = (0..4).map(|j| { let mut b = a.clone(); for i in 0..4 { b[i][j] = rhs[i].clone() } det(&b) }).collect();
    let corners = (0..4).map(|k| { let m = rk(k);
        (padd(&sol[0], &padd(&pmul(&c(m[0][0]), &sol[2]), &pmul(&c(m[0][1]), &sol[3]))),
         padd(&sol[1], &padd(&pmul(&c(m[1][0]), &sol[2]), &pmul(&c(m[1][1]), &sol[3])))) }).collect();
    (corners, d)
}
fn pstr(p: &Po) -> String {
    if p.is_empty() { return "0".into() }
    p.iter().enumerate().filter(|(_, c)| !c.is_zero()).map(|(i, c)| if i == 0 { format!("{c}") } else { format!("({c}) m^{i}") }).collect::<Vec<_>>().join(" + ")
}
fn validate_sturm() -> bool {
    let f: Po = vec![qi(-2), qi(0), qi(1)];
    let ch = sturm(&f);
    let (a, b) = isolate(&ch, qi(1), qi(2), &pq("1/1000000"));
    let ok1 = roots_in(&ch, &qi(1), Some(&qi(2))) == 1 && roots_in(&ch, &qi(-5), None) == 2 && &a * &a < qi(2) && &b * &b >= qi(2) && &b - &a <= pq("1/1000000");
    println!("VALIDATION {}: Sturm: m^2 - 2 has 1 root in (1, 2], 2 in (-5, inf); isolated root in {} contains sqrt 2 (exact test a^2 < 2 <= b^2)", if ok1 { "ok" } else { "FAILED" }, iv(&a, &b, 7));
    let g = pmul(&pmul(&vec![qi(-1), qi(1)], &vec![qi(-2), qi(1)]), &vec![qi(-3), qi(1)]);
    let cg = sturm(&g);
    let ok2 = roots_in(&cg, &qi(0), Some(&qi(10))) == 3 && roots_in(&cg, &pq("3/2"), Some(&pq("5/2"))) == 1 && roots_in(&cg, &qi(3), None) == 0 && roots_in(&cg, &qi(4), None) == 0;
    println!("VALIDATION {}: Sturm: (m-1)(m-2)(m-3) has 3 roots in (0, 10], 1 in (3/2, 5/2], 0 in (4, inf)", if ok2 { "ok" } else { "FAILED" });
    ok1 && ok2
}
fn pm() {
    if !validate_sturm() { println!("UNDECIDED (validation failed)"); return }
    let d = data("P");
    let vs: Vec<V2> = d.iter().map(|r| (trim(vec![qi(r[2]), qi(r[0])]), trim(vec![qi(r[3]), qi(r[1])]))).collect();
    let edges = [1usize, 5, 8, 10];
    // the orientation of the quarter turn is fixed by comparison with the exact enumerator at m = 40
    let (v40, _) = build("P", &qi(40), 0, &qi(1));
    let res = exact::inscribed_squares(&v40);
    let known: Vec<&exact::Square> = res.squares.iter().filter(|s| { let mut e = s.edges; e.sort_unstable(); e == edges }).collect();
    let mut chosen = None;
    for sigma in [1i64, -1] {
        let (cs, den) = square_poly(&vs, &edges, sigma);
        let d0 = peval(&den, &qi(40));
        if d0.is_zero() { continue }
        let at: Vec<Pt> = cs.iter().map(|c| (peval(&c.0, &qi(40)) / &d0, peval(&c.1, &qi(40)) / &d0)).collect();
        let same = known.len() == 1 && (0..4).all(|k| { let j = known[0].edges.iter().position(|e| *e == edges[k]); j.is_some_and(|j| known[0].corners[j] == at[k]) });
        println!("VALIDATION {}: P(40), quarter turn {sigma:+}: corners of the polynomial square at m = 40 {} the exact enumerator's square on sides {:?} (exact equality of rationals)", if same { "ok" } else { "--" }, if same { "EQUAL" } else { "differ from" }, edges);
        if same { chosen = Some((cs, den)) }
    }
    let Some((cs, den)) = chosen else { println!("UNDECIDED: the polynomial square does not match the enumerator"); return };
    let (ymax, ymin) = (&vs[11].1, &vs[7].1);
    let h = psub(ymax, ymin);
    println!("P(m): corner i = m (x, y) + (dx, dy), table of handover.rs / hubproof.  Height h(m) = y(corner 11) - y(corner 7) = {} (the Lean file uses 14 m - 1).", pstr(&h));
    let hi_ok = (0..vs.len()).all(|i| roots_in(&sturm(&psub(ymax, &vs[i].1)), &qi(6), None) == 0 && peval(&psub(ymax, &vs[i].1), &qi(7)) >= Q::zero() || psub(ymax, &vs[i].1).is_empty());
    let lo_ok = (0..vs.len()).all(|i| roots_in(&sturm(&psub(&vs[i].1, ymin)), &qi(6), None) == 0 && peval(&psub(&vs[i].1, ymin), &qi(7)) >= Q::zero() || psub(&vs[i].1, ymin).is_empty());
    println!("VALIDATION {}: corner 11 is a highest and corner 7 a lowest corner for every m > 6 (Sturm, sign at m = 7)", if hi_ok && lo_ok { "ok" } else { "FAILED" });
    if !(hi_ok && lo_ok) { println!("UNDECIDED"); return }
    // F(m) = 4 |D v6 - N_0|^2 - h^2 D^2 ;  |v6 - b0| > h/2  <=>  F > 0  (D != 0)
    let (b0, v6) = (&cs[0], &vs[6]);
    let (ex, ey) = (psub(&pmul(&den, &v6.0), &b0.0), psub(&pmul(&den, &v6.1), &b0.1));
    let four = trim(vec![qi(4)]);
    let f = psub(&pmul(&four, &padd(&pmul(&ex, &ex), &pmul(&ey, &ey))), &pmul(&pmul(&h, &h), &pmul(&den, &den)));
    println!("D(m) = {}", pstr(&den));
    println!("b0 = corner of the square on side 1 = (X/D, Y/D), X = {};  Y = {}", pstr(&b0.0), pstr(&b0.1));
    println!("F(m) = 4 |D v6 - (X, Y)|^2 - h^2 D^2 = {}", pstr(&f));
    let dch = sturm(&den);
    println!("D has {} roots in (6, inf), D(6) = {}", roots_in(&dch, &qi(6), None), peval(&den, &qi(6)));
    let ch = sturm(&f);
    let s6 = sgn(&peval(&f, &qi(6)));
    let nroots = roots_in(&ch, &qi(6), None);
    println!("sign F(6) = {s6:+}; leading coefficient sign {:+}; distinct real roots of F in (6, inf): {nroots}", f.last().map_or(0, sgn));
    if s6 != 1 || nroots != 1 || roots_in(&dch, &qi(6), None) != 0 || peval(&den, &qi(6)).is_zero() { println!("UNDECIDED: not the expected single sign change"); return }
    // bracket the root
    let mut b = qi(7);
    while roots_in(&ch, &qi(6), Some(&b)) == 0 { b = &b * qi(2) }
    let (lo, hi) = isolate(&ch, qi(6), b, &pq("1/1000000"));
    println!("RESULT: for real m >= 6 the pair passes the height bound |v6 - b0| > h/2 exactly for m < m*, and fails for m > m*, where m* is the only root of F in (6, inf):");
    println!("        m* in ({}, {}]  = ({}, {}]  (width <= 1e-6; exact rational ends, Sturm bisection)", lo, hi, dec(&lo, 7, false), dec(&hi, 7, true));
    println!("        F({}) sign {:+}, F({}) sign {:+};  largest integer m that passes: {}, smallest integer m that fails: {}", dec(&lo, 7, false), sgn(&peval(&f, &lo)), dec(&hi, 7, true), sgn(&peval(&f, &hi)), lo.floor().to_integer(), hi.ceil().to_integer());
}

// ------------------------------------------------------------------ H(135): bridge base over g
fn bg() {
    // filed values, each a rounding of an exact quantity: half a unit of the last digit (or 2e-9) is allowed for
    let (bl, bh) = (pq("0.0566685"), pq("0.0566695")); // mixlaw: min b / rho_float printed 0.056669
    let (rl, rh) = (pq("401.9016951555") / pq("0.999"), pq("401.9016951565") / pq("0.999")); // mixlaw: 0.999 rho_float = 401.901695156
    let (gl, gh) = (pq("13.814526148") - pq("0.000000002"), pq("13.828354502") + pq("0.000000002")); // gapx, PROVED
    let (pl, ph) = (pq("402.638503469") - pq("0.000000002"), pq("402.678767319") + pq("0.000000002")); // gapx, PROVED
    let (b0, b1) = (&bl * &rl, &bh * &rh);
    println!("H(135): smallest bridge base b at r = 0.999 rho_float (results/mixlaw/H_135_.txt: b / rho_float = 0.056669 to 6 decimals, rho_float = {})", iv(&rl, &rh, 6));
    println!("  b in {} (from the printed 6 decimals; mixlaw computes b to 1e-40 by root refinement, its claim, not re-proved here)", iv(&b0, &b1, 4));
    println!("  g in {} and rho in {} PROVED (results/gap/H_135_.txt, gapx)", iv(&gl, &gh, 9), iv(&pl, &ph, 9));
    println!("  b / g in {}", iv(&(&b0 / &gh), &(&b1 / &gl), 4));
    println!("  b / rho in {}  (rho proved; the note's 0.0566 was relative to the floating rho, which is {} the proved enclosure)", iv(&(&b0 / &ph), &(&b1 / &pl), 6), if rh < pl { "BELOW" } else { "not below" });
}

// ------------------------------------------------------------------ validation
fn validate() -> bool {
    let mut ok = true;
    let mut say = |good: bool, s: String| { if !good { ok = false } println!("VALIDATION {}: {s}", if good { "ok" } else { "FAILED" }) };
    let (eps, eps3) = (pq("1/1000000"), pq("1/1000"));
    for (name, poly, cx0, cx1, cy, e) in [("square of side 2", "0,0;2,0;2,2;0,2", 1, 1, 1, &eps), ("triangle 3-4-5", "0,0;4,0;0,3", 1, 1, 1, &eps), ("rectangle 6 x 2 (incentres: the segment from (1,1) to (5,1); rho to 1e-3 only, the ridge is a segment)", "0,0;6,0;6,2;0,2", 1, 5, 1, &eps3)] {
        let v = exact::parse_poly(poly).expect("polygon");
        match rho_bounds(&v, e, 4_000_000) {
            Err(e) => say(false, format!("{name}: rho {e}")),
            Ok((rl, rh)) => {
                let good_rho = rl <= Q::one() && rh >= Q::one() && &rh - &rl < pq("3/1000");
                let tol = pq("1/2000");
                match incentre_box(&v, &rl, &tol, 4_000_000) {
                    None => say(false, format!("{name}: incentre box UNDECIDED")),
                    Some(b) => {
                        let contains = b.0 <= qi(cx0) && b.1 >= qi(cx1) && b.2 <= qi(cy) && b.3 >= qi(cy);
                        let tight = &b.0 >= &(qi(cx0) - pq("1/100")) && &b.1 <= &(qi(cx1) + pq("1/100")) && (&b.3 - &b.2) <= pq("1/50");
                        say(good_rho && contains && tight, format!("{name}: rho in {} contains 1; incentre box [{}, {}] x [{}, {}] contains the true incentre set and exceeds it by < 0.01", iv(&rl, &rh, 7), dec(&b.0, 4, false), dec(&b.1, 4, true), dec(&b.2, 4, false), dec(&b.3, 4, true)));
                    }
                }
            }
        }
    }
    // distance to a box
    let (dn, dx) = box_dist2(&(qi(0), qi(0)), &(qi(3), qi(4), qi(-1), qi(4)));
    say(dn == qi(9) && dx == qi(32), format!("distance from (0,0) to the box [3,4] x [-1,4]: min^2 = {dn} (9), max^2 = {dx} (32)"));
    // cyclic test and thresholds against rlarge check at H(135), k = 88/25 (filed: 13 cyclic, 8 large forward, 8 backward)
    let (v, _) = build("H", &qi(135), 0, &pq("88/25"));
    let res = exact::inscribed_squares(&v);
    match rho_bounds(&v, &pq("1/10000000"), 40_000_000) {
        Err(e) => say(false, format!("H(135) room 0 k = 88/25: {e}")),
        Ok((rl, rh)) => {
            let (mut cyc, mut nf, mut nb, mut und) = (0, 0, 0, 0);
            for s in &res.squares {
                if let Some((y, p)) = cyclic(&v, s) {
                    cyc += 1;
                    let (tf, tb) = thresholds(&v, s, &y, &p);
                    for (t, c) in [(tf, &mut nf), (tb, &mut nb)] { if t >= &rh * &rh { *c += 1 } else if t >= &rl * &rl { und += 1 } }
                }
            }
            say(cyc == 13 && nf == 8 && nb == 8 && und == 0, format!("H(135) room 0, k = 88/25: cyclic {cyc}, rho-large forward {nf}, backward {nb}, undecided {und} (filed by rlarge check: 13, 8, 8)"));
        }
    }
    // depth: integer 41-gon, the largest square is empty: delta^2 = side^2 / 2 exactly, side^2 = 184609714
    match std::fs::read_to_string("results/hubproof/gon41.poly").ok().and_then(|t| exact::parse_poly(&t).ok()) {
        None => say(false, "integer 41-gon: results/hubproof/gon41.poly not readable (run from the directory code/)".into()),
        Some(v) => {
            let (nsq, fam, cyc, best) = depth_lower(&v);
            let good = nsq == 7 && fam == 0 && cyc == 3 && best.as_ref().is_some_and(|b| &b.0 * qi(2) == qi(184_609_714));
            say(good, format!("integer 41-gon: squares {nsq}, families {fam}, cyclic {cyc} (filed 7, 0, 3); lattice lower bound of delta^2 = {} ; 2 delta^2 == 184609714 = S^2 (filed: delta = S / sqrt2 exactly)", best.map_or("none".into(), |b| b.0.to_string())));
        }
    }
    ok &= validate_sturm();
    println!("{}", if ok { "VALIDATION PASSED" } else { "VALIDATION FAILED" });
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map_or("", String::as_str);
    if mode == "pm" { pm(); return }
    if mode == "bg" { bg(); return }
    if !validate() { println!("UNDECIDED: validation failed, nothing is reported"); return }
    match mode {
        "validate" => {}
        "handover" if a.len() >= 3 => handover(&a[2], a.get(3).and_then(|s| s.parse().ok()).unwrap_or(6), &a.get(4).map_or_else(|| pq("1/1000000"), |s| pq(s))),
        "first" => first_pieces(),
        "depth" if a.len() >= 5 => depth(&a[2], &a[3], &a[4]),
        "rho" if a.len() >= 4 => {
            let v = exact::parse_poly(&a[2]).expect("polygon");
            let unit = a.get(4).map_or_else(Q::one, |s| pq(s));
            match rho_bounds(&v, &pq(&a[3]), 40_000_000) {
                Ok((rl, rh)) => println!("vertices {}  simple {}  rho in {} PROVED;  rho / {} in {}", v.len(), exact::is_simple(&v), iv(&rl, &rh, 6), unit, iv(&(&rl / &unit), &(&rh / &unit), 6)),
                Err(e) => println!("UNDECIDED: {e}"),
            }
        }
        "squares" if a.len() >= 3 => {
            let v = exact::parse_poly(&a[2]).expect("polygon");
            let res = exact::inscribed_squares(&v);
            println!("vertices {}  simple {}  inscribed squares {}  sliding families {} {:?}{}", v.len(), exact::is_simple(&v), res.squares.len(), res.families.len(), res.families,
                if res.families.is_empty() { "" } else { "  (the list is NOT complete: members of the families are not listed, so the largest side below is a LOWER bound)" });
            for (k, s) in res.squares.iter().enumerate() {
                println!("  #{k} side^2 = {} (exact)  side in {}  sides {:?}  {}", s.side2, iv(&exact::sqrt_down(&s.side2), &exact::sqrt_up(&s.side2), 6), s.edges, if cyclic(&v, s).is_some() { "cyclic" } else { "crossed or corners coincide" });
            }
        }
        _ => eprintln!("usage: audit1 validate | handover EVENTS.tsv [threads] | first | depth NAME POLY G_HI | pm | bg | rho POLY EPS [UNIT] | squares POLY"),
    }
}
