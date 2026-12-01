//! Wild-point experiment: can a wild point of a Jordan curve swallow an inscribed square?
//!
//! A generic polygon has an odd number of inscribed squares.  Take a tame base polygon, graft at
//! one boundary point p a self-similar germ cut off at level n (features at scales lambda^k,
//! k = 1..n, accumulating at p and never touching, so the limit n -> infinity is a Jordan
//! curve), and list ALL inscribed squares exactly.  We look for a germ where the largest square
//! keeps shrinking with n, or where the number of macroscopic squares is even.
//!
//!   wild <germ> <levels> <lambda> [seed]
//!
//! germs: none, corner, hub (levels = m, control), nest (nested three-room arms; lambda = growth
//!        factor of the rooms), spiral, zigzag (equal ratio), zigzag2 (amplitude lambda^(k/2)),
//!        horn (cusp with a pocket at every scale), aispiral (the spiral of Asano-Ike, radius
//!        theta^(-alpha), lambda = alpha, levels = turns), coils (analogue of their Prop. 6.6)
//!   wild track <germ> <lambda> <n0> <n1> [seed] [m]   the same for levels n0..n1, with persistence
//!
//! Shapes are built in floating point and then ROUNDED to integer coordinates with a small
//! pseudo-random jitter (so that no two edges are parallel).  Everything reported is exact for
//! the integer polygon printed on the POLY line: simplicity, the complete list of squares, and
//! whether any edge quadruple leaves a sliding family (if so the seed is advanced).
use doorways::exact::{diameter2, f, inscribed_squares, is_simple, Pt, Q};
use num_bigint::BigInt;
use std::f64::consts::PI;

type P = (f64, f64);

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    /// integer in [-j, j]
    fn jit(&mut self, j: i64) -> i64 {
        if j == 0 { 0 } else { (self.next() % (2 * j as u64 + 1)) as i64 - j }
    }
}

fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn mul(a: P, s: f64) -> P { (a.0 * s, a.1 * s) }
fn len(a: P) -> f64 { a.0.hypot(a.1) }
fn rot(a: P, t: f64) -> P { (a.0 * t.cos() - a.1 * t.sin(), a.0 * t.sin() + a.1 * t.cos()) }

/// The tame base: an irregular convex hexagon, counterclockwise, whose first edge (bottom) runs
/// from A = (-1, -0.80) to B = (1.05, -0.74).  The germ is grafted into that edge.
fn base_rest() -> Vec<P> {
    vec![(1.05, -0.74), (1.42, 0.31), (0.48, 1.07), (-0.71, 0.93), (-1.33, 0.12), (-1.0, -0.80)]
}

/// Insert a germ given in local coordinates (x along the bottom edge from left to right with
/// p at x = 0, y pointing INTO the polygon) between A and B.  The germ runs left to right.
fn graft(germ: &[P]) -> Vec<P> {
    let a = (-1.0, -0.80);
    let b = (1.05, -0.74);
    let p = (0.07, -0.80 + (0.07 + 1.0) / 2.05 * 0.06); // a point of the edge
    let ex = mul(sub(b, a), 1.0 / len(sub(b, a)));
    let ey = (-ex.1, ex.0); // inward for a counterclockwise polygon
    let mut out = vec![];
    for g in germ {
        out.push(add(p, add(mul(ex, g.0), mul(ey, g.1))));
    }
    out.extend(base_rest());
    out
}

// ---------------------------------------------------------------- germs (local coordinates)

/// A single dent with a sharp corner.
fn corner() -> Vec<P> { vec![(-0.2, 0.0), (0.013, 0.31), (0.17, 0.0)] }

/// Teeth accumulating at p from the right: tooth k at x = g * lambda^k, base width
/// c * lambda^k, height h * lambda^(k * expo).
fn zigzag(n: usize, lam: f64, expo: f64) -> Vec<P> {
    let (g, c, h) = (0.6, 0.45 * (1.0 - lam), 0.5);
    let mut out = vec![(-0.3, 0.0), (0.0, 0.0)];
    for k in (1..=n).rev() {
        let x = g * lam.powi(k as i32);
        let w = c * lam.powi(k as i32);
        let amp = h * lam.powf(k as f64 * expo);
        out.push((x - w / 2.0, 0.0));
        out.push((x + 0.07 * w, amp));
        out.push((x + w / 2.0, 0.0));
    }
    out
}

/// A thin channel that winds n times around the point c = (0, r0 * 1.25) and ends there.
fn spiral(n: usize, lam: f64) -> Vec<P> {
    let m = 9; // points per turn
    let r0 = 0.42;
    let mu = lam.sqrt(); // the inner wall sits between two turns of the outer wall
    let c = (0.0, r0 * 1.25);
    let at = |rad: f64, th: f64| add(c, mul(((-PI / 2.0 - th).cos(), (-PI / 2.0 - th).sin()), rad));
    let steps = n * m;
    let mut outer = vec![];
    let mut inner = vec![];
    for i in 1..=steps {
        let th = 2.0 * PI * i as f64 / m as f64;
        let r = r0 * lam.powf(th / (2.0 * PI));
        outer.push(at(r, th + 0.013));
        inner.push(at(r * mu, th));
    }
    let mut out = vec![(-0.2, 0.0)];
    out.extend(outer.iter().cloned());
    out.extend(inner.iter().rev().cloned());
    out.push(at(r0 * mu, 0.0));
    out.push((0.11, 0.0));
    out
}

/// Germ (g1): the spiral of Asano and Ike (Liouville regular Jordan curves, Theorem 6.3),
/// radius proportional to theta^(-alpha).  It is NOT Liouville regular for alpha <= 1/2.
/// The curve goes in along the spiral for n turns and comes back along the same spiral turned
/// by half a turn, so near the centre it consists of two such spiral arcs meeting there.
fn ai_spiral(n: usize, alpha: f64) -> Vec<P> {
    let m = 9; // points per turn; both walls are sampled on the same rays, so they cannot cross
    let r0 = 0.42;
    let c = (0.0, r0 * 1.25);
    let rho = |th: f64| r0 * (1.0 + th / (2.0 * PI)).powf(-alpha);
    let at = |rad: f64, th: f64| add(c, mul(((-PI / 2.0 - th).cos(), (-PI / 2.0 - th).sin()), rad));
    let steps = n * m;
    let mut outer = vec![];
    let mut inner = vec![];
    for i in 1..=steps {
        let th = 2.0 * PI * i as f64 / m as f64;
        outer.push(at(rho(th), th));
        inner.push(at(rho(th + PI), th));
    }
    let mut out = vec![(-0.2, 0.0)];
    out.extend(outer.iter().cloned());
    out.extend(inner.iter().rev().cloned());
    out.push(at(rho(PI), 0.0));
    out.push((0.11, 0.0));
    out
}

/// Germ (g2): an ANALOGUE of Proposition 6.6 of the same paper: coils accumulating at p, coil k
/// at x = g lambda^k in a disc of radius proportional to lambda^k, winding in k turns and out
/// again (radius falling linearly from R/2 to R/4 as in their Lemma 6.5).  In the proposition
/// coil n has n 2^(6n) turns in a disc of radius 2^(-3n); that is far out of reach, so this
/// keeps the shape (finite coils accumulating at a point) but not the divergence.
fn coils(n: usize, lam: f64) -> Vec<P> {
    let m = 8;
    let g = 0.62;
    let mut out = vec![(-0.3, 0.0), (0.0, 0.0)];
    for k in (1..=n).rev() {
        let x = g * lam.powi(k as i32);
        let rr = 0.42 * (1.0 - lam) * lam.powi(k as i32); // disc radius
        let c = (x, rr * 0.62);
        let turns = k;
        let rad = |th: f64| rr * (0.5 - th / (8.0 * PI * turns as f64));
        let at = |r: f64, th: f64| add(c, mul(((-PI / 2.0 - th).cos(), (-PI / 2.0 - th).sin()), r));
        let steps = turns * m;
        let mut outer = vec![];
        let mut inner = vec![];
        for i in 1..=steps {
            let th = 2.0 * PI * i as f64 / m as f64;
            outer.push(at(rad(th), th));
            inner.push(at(rad(th + PI), th));
        }
        out.push((x - 0.2 * rr, 0.0));
        out.extend(outer.iter().cloned());
        out.extend(inner.iter().rev().cloned());
        out.push(at(rad(PI), 0.0));
        out.push((x + 0.12 * rr, 0.0));
    }
    out
}

/// A horn (two walls tangent at the tip (0, H)) with a small pocket on its left wall at every
/// scale: level k sits at height H (1 - lambda^k), where the horn has half width w0 lambda^(2k).
fn horn(n: usize, lam: f64) -> Vec<P> {
    let (hh, w0) = (0.7, 0.16);
    let s = |k: usize| hh * (1.0 - lam.powi(k as i32));
    let w = |k: usize| w0 * lam.powi(2 * k as i32);
    let mut left = vec![(-w0, 0.0)];
    for k in 1..=n {
        // a pocket between levels k-1 and k on the left wall: mouth, then a box to the left
        let (s0, s1) = (s(k - 1), s(k));
        let q = 0.5 * (s1 - s0);
        let mid = (s0 + s1) / 2.0;
        let wm = (w(k - 1) + w(k)) / 2.0;
        left.push((-wm, mid - 0.12 * q));
        left.push((-wm - 0.9 * q, mid - 0.55 * q));
        left.push((-wm - 1.05 * q, mid + 0.5 * q));
        left.push((-wm + 0.03 * q, mid + 0.14 * q));
        left.push((-w(k), s1));
    }
    let mut out = left;
    out.push((0.0, hh));
    for k in (0..=n).rev() {
        out.push((w(k) * 1.07, s(k) * 0.985));
    }
    out
}

// ---------------------------------------------------------------- the hub family and nested arms

fn hub_spec() -> Vec<[i64; 4]> {
    // corner i = m (x, y) + (dx, dy): the family H(m) of the public repository (data/hub16.txt)
    vec![
        [-8, 0, -4, 15], [0, 0, 15, 15], [0, 0, -128, -21], [-6, 0, 39, -2], [-6, -6, 6, 16], [0, -6, 39, 13],
        [0, 0, 12, -95], [0, 0, 41, -12], [0, -7, 55, 4], [6, -8, 49, -3], [6, 0, 38, 14], [0, 0, 71, 11],
        [0, 0, -10, 101], [0, 6, 25, 6], [-7, 6, -3, -10], [-8, 3, 5, -3],
    ]
}
fn hub(m: i64) -> Vec<P> {
    hub_spec().iter().map(|r| ((m * r[0] + r[2]) as f64, (m * r[1] + r[3]) as f64)).collect()
}

/// H(m) with `levels` further rooms chained onto the far corner of each of its three rooms.
/// Each new room is `grow` times the previous one and is entered through a doorway between two
/// wedge tips, as at the hub.  The limit of the rescaled polygons has a triple point at the hub
/// (three chains of rooms accumulate there), so it is NOT a Jordan curve; see SUMMARY.md.
fn nest(m: i64, levels: usize, grow: f64) -> (Vec<P>, Vec<bool>) {
    let h = hub(m);
    // (corners before the far corner, far corner, corners after it), by index into H(m)
    let arms: [(Vec<usize>, usize, Vec<usize>); 3] = [(vec![3], 4, vec![5]), (vec![8], 9, vec![10]), (vec![13], 14, vec![15, 0])];
    let mut out: Vec<P> = vec![];
    let mut fixed: Vec<bool> = vec![]; // true: an original corner of H(m), kept exactly
    let hubs_between = [vec![1usize, 2], vec![6, 7], vec![11, 12]];
    for (ai, (pre, far, post)) in arms.iter().enumerate() {
        for &i in &hubs_between[ai] { out.push(h[i]); fixed.push(true); }
        for &i in pre { out.push(h[i]); fixed.push(true); }
        // chain
        let mut a_prev = h[*pre.last().unwrap()];
        let mut b_prev = h[post[0]];
        let mut fpt = h[*far];
        let mut a_side: Vec<P> = vec![];
        let mut b_side: Vec<P> = vec![];
        for k in 0..levels {
            let da = sub(fpt, a_prev);
            let db = sub(fpt, b_prev);
            let d = 0.025 * len(da).min(len(db)); // tips this far short of the far corner
            let ta = sub(fpt, mul(da, d / len(da)));
            let tb = sub(fpt, mul(db, d / len(db)));
            let tw = if k % 2 == 0 { 0.035 } else { -0.03 };
            let va = rot(mul(db, grow), tw); // the a-side wall of the new room continues the b-side direction
            let vb = rot(mul(da, grow), -0.6 * tw);
            let a_new = add(ta, va);
            let b_new = add(tb, vb);
            let f_new = add(fpt, add(mul(va, 1.04), mul(vb, 0.97)));
            a_side.push(ta);
            a_side.push(a_new);
            b_side.push(tb);
            b_side.push(b_new);
            a_prev = a_new;
            b_prev = b_new;
            fpt = f_new;
        }
        for q in &a_side { out.push(*q); fixed.push(false); }
        out.push(fpt);
        fixed.push(levels == 0);
        for q in b_side.iter().rev() { out.push(*q); fixed.push(false); }
        for &i in post { out.push(h[i]); fixed.push(true); }
    }
    // rotate so that the list starts at corner 0 of H(m) is not needed; any cyclic order will do
    (out, fixed)
}

// ---------------------------------------------------------------- exact part

fn to_exact(v: &[P], scale: f64, jitter: i64, fixed: Option<&[bool]>, seed: u64) -> Vec<Pt> {
    v.iter()
        .enumerate()
        .map(|(i, p)| {
            let j = if fixed.map_or(false, |fx| fx[i]) { 0 } else { jitter };
            let (x0, y0) = ((p.0 * scale).round() as i64, (p.1 * scale).round() as i64);
            // the jitter is a function of the point (and the seed) only: a corner that is the
            // same at two levels is moved in the same way at both
            let mut r = Rng((x0 as u64).wrapping_mul(0x9E3779B97F4A7C15) ^ (y0 as u64).wrapping_mul(0xC2B2AE3D27D4EB4F) ^ seed.wrapping_mul(0xD1B54A32D192ED03));
            r.next();
            r.next();
            let x = x0 + r.jit(j);
            let y = y0 + r.jit(j);
            (Q::from_integer(BigInt::from(x)), Q::from_integer(BigInt::from(y)))
        })
        .collect()
}

type Build = (Vec<P>, f64, i64, Option<Vec<bool>>, Box<dyn Fn(usize) -> f64>);

/// (float polygon, scale to integers, jitter, fixed corners, the size of a level-k feature)
fn build(germ: &str, n: usize, lam: f64, m: i64) -> Build {
    match germ {
        "none" => (graft(&[(-0.3, 0.0)]), 1e7, 30, None, Box::new(|_| 1.0)),
        "corner" => (graft(&corner()), 1e7, 30, None, Box::new(|_| 0.3)),
        "zigzag" => (graft(&zigzag(n, lam, 1.0)), 1e7, 12, None, Box::new(move |k| 0.3 * lam.powi(k as i32))),
        "zigzag2" => (graft(&zigzag(n, lam, 0.5)), 1e7, 12, None, Box::new(move |k| 0.3 * lam.powi(k as i32))),
        "spiral" => (graft(&spiral(n, lam)), 1e7, 12, None, Box::new(move |k| 0.4 * lam.powi(k as i32))),
        "horn" => (graft(&horn(n, lam)), 1e8, 12, None, Box::new(move |k| 0.3 * lam.powi(k as i32))),
        "aispiral" => (graft(&ai_spiral(n, lam)), 1e8, 12, None, Box::new(move |k| 0.42 * (1.0 + k as f64).powf(-lam))),
        "coils" => (graft(&coils(n, lam)), 1e8, 12, None, Box::new(move |k| 0.3 * lam.powi(k as i32))),
        "hub" => (hub(n as i64), 1.0, 0, None, Box::new(|_| 40.0)),
        "nest" => {
            let (p, fx) = nest(m, n, lam);
            (p, 1.0, 2, Some(fx), Box::new(move |k| 6.0 * m as f64 * lam.powi(k as i32)))
        }
        _ => panic!("unknown germ"),
    }
}

/// Is the square "crossed"?  Its corners, in the order they follow each other round the square,
/// are met in a different cyclic order when going round the curve.  None if two corners sit at
/// the same place of the curve.
fn crossed(v: &[Pt], s: &doorways::exact::Square) -> Option<bool> {
    // position of a corner on the curve: (edge index, squared distance from the start of the edge)
    let pos: Vec<(usize, Q)> = (0..4)
        .map(|j| {
            let e = s.edges[j];
            let a = &v[e];
            let dx = &s.corners[j].0 - &a.0;
            let dy = &s.corners[j].1 - &a.1;
            (e, &dx * &dx + &dy * &dy)
        })
        .collect();
    let mut order: Vec<usize> = (0..4).collect();
    order.sort_by(|&i, &j| pos[i].0.cmp(&pos[j].0).then(pos[i].1.cmp(&pos[j].1)));
    for w in order.windows(2) {
        if pos[w[0]] == pos[w[1]] { return None }
    }
    let d: Vec<usize> = (0..4).map(|k| (order[(k + 1) % 4] + 4 - order[k]) % 4).collect();
    Some(!(d.iter().all(|&x| x == 1) || d.iter().all(|&x| x == 3)))
}

/// One exact run: the integer polygon and its squares as (side, centre x, centre y), largest
/// first; None if the polygon is not simple.  Advances the seed while sliding families remain.
fn run(b: &Build, seed0: u64) -> (Vec<Pt>, Option<(Vec<(f64, f64, f64)>, usize, u64, usize, usize)>) {
    let mut seed = seed0;
    loop {
        let v = to_exact(&b.0, b.1, b.2, b.3.as_deref(), seed);
        if !is_simple(&v) {
            return (v, None);
        }
        let sq = inscribed_squares(&v);
        if !sq.families.is_empty() && seed < seed0 + 6 && b.2 > 0 {
            seed += 1;
            continue;
        }
        let list = sq
            .squares
            .iter()
            .map(|s| {
                let cx = s.corners.iter().map(|c| f(&c.0)).sum::<f64>() / 4.0;
                let cy = s.corners.iter().map(|c| f(&c.1)).sum::<f64>() / 4.0;
                (f(&s.side2).sqrt(), cx, cy)
            })
            .collect();
        let ncross = sq.squares.iter().filter(|s| crossed(&v, s) == Some(true)).count();
        let ntie = sq.squares.iter().filter(|s| crossed(&v, s).is_none()).count();
        return (v, Some((list, sq.families.len(), seed, ncross, ntie)));
    }
}

/// track <germ> <lambda> <n0> <n1> [seed] [m]: levels n0..=n1; for each level, how many of its
/// squares are still there at the next level (same side and centre to 0.2 %) and how many are not.
fn track(args: &[String]) {
    let germ = args[2].as_str();
    let lam: f64 = args[3].parse().unwrap();
    let (n0, n1): (usize, usize) = (args[4].parse().unwrap(), args[5].parse().unwrap());
    let seed: u64 = args.get(6).map_or(1, |s| s.parse().unwrap());
    let m: i64 = args.get(7).map_or(200, |s| s.parse().unwrap());
    let mut prev: Option<(usize, Vec<(f64, f64, f64)>, f64)> = None;
    let mut rows: Vec<String> = vec![];
    for n in n0..=n1 {
        let b = build(germ, n, lam, m);
        let (v, res) = run(&b, seed);
        let Some((list, fam, used, ncross, ntie)) = res else {
            println!("TRACK germ {germ} lambda {lam} level {n}: NOT SIMPLE ({} vertices)", v.len());
            break;
        };
        let diam = f(&diameter2(&v)).sqrt();
        if let Some((pn, pl, pd)) = &prev {
            let kept = pl.iter().filter(|a| list.iter().any(|c| (a.0 - c.0).abs() <= 2e-3 * a.0 && (a.1 - c.1).hypot(a.2 - c.2) <= 2e-3 * a.0)).count();
            rows.push(format!("  level {pn}: squares {} of which {} persist at the next level ({}) and {} do not ({}); largest side/diam {:.6}", pl.len(), kept, if kept % 2 == 1 { "odd" } else { "EVEN" }, pl.len() - kept, if (pl.len() - kept) % 2 == 1 { "odd" } else { "even" }, pl.first().map_or(0.0, |s| s.0 / pd)));
        }
        println!(
            "TRACK germ {germ} lambda {lam} level {n} seed {used} m {m}: vertices {} squares {} ({}) crossed {ncross} ties {ntie} uncrossed {} ({}) families {fam} largest side/diam {:.6} smallest {:.2e}",
            v.len(),
            list.len(),
            if list.len() % 2 == 1 { "odd" } else { "EVEN" },
            list.len() - ncross - ntie,
            if (list.len() - ncross - ntie) % 2 == 1 { "odd" } else { "EVEN" },
            list.first().map_or(0.0, |s| s.0 / diam),
            list.last().map_or(0.0, |s| s.0 / diam)
        );
        println!("POLY {}", v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";"));
        prev = Some((n, list, diam));
    }
    println!("PERSISTENCE germ {germ} lambda {lam}:");
    for r in rows { println!("{r}"); }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 6 && args[1] == "track" {
        track(&args);
        return;
    }
    if args.len() < 4 {
        eprintln!("usage: wild <none|corner|hub|nest|spiral|zigzag|zigzag2|horn> <levels> <lambda> [seed] [m]");
        return;
    }
    let germ = args[1].as_str();
    let n: usize = args[2].parse().unwrap();
    let lam: f64 = args[3].parse().unwrap();
    let seed0: u64 = args.get(4).map_or(1, |s| s.parse().unwrap());
    let m: i64 = args.get(5).map_or(200, |s| s.parse().unwrap());
    let b = build(germ, n, lam, m);
    let (v, res) = run(&b, seed0);
    let Some((list, fam, seed, ncross, ntie)) = res else {
        println!("RESULT germ {germ} levels {n} lambda {lam}: NOT SIMPLE ({} vertices)", v.len());
        println!("POLY {}", v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";"));
        return;
    };
    let diam = f(&diameter2(&v)).sqrt();
    let sides: Vec<f64> = list.iter().map(|s| s.0).collect();
    let half = (b.4)((n + 1) / 2) * b.1;
    let mid = sides.iter().filter(|s| **s >= 0.5 * half).count();
    println!(
        "RESULT germ {germ} levels {n} lambda {lam} seed {seed} m {m}: vertices {} squares {} ({}) crossed {ncross} ties {ntie} uncrossed {} ({}) families {fam} | largest side/diam {:.6} | side >= 0.05 diam: {} | side >= half the middle-level feature: {} | deep (below that): {}",
        v.len(),
        sides.len(),
        if sides.len() % 2 == 1 { "odd" } else { "EVEN" },
        sides.len() - ncross - ntie,
        if (sides.len() - ncross - ntie) % 2 == 1 { "odd" } else { "EVEN" },
        sides.first().map_or(0.0, |s| s / diam),
        sides.iter().filter(|s| **s >= 0.05 * diam).count(),
        mid,
        sides.len() - mid
    );
    println!("SIDES/diam {}", sides.iter().map(|s| format!("{:.5}", s / diam)).collect::<Vec<_>>().join(" "));
    println!("POLY {}", v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";"));
}
