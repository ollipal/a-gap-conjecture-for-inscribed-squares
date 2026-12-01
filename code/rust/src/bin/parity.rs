//! Parity of the "r-large" uncrossed inscribed squares of a polygon, as a function of r.
//!
//!   parity "<x,y;x,y;...>" <name> [g] [rho]
//!
//! All inscribed squares are listed exactly (doorways::exact).  For each square:
//!
//! * boundary position of a corner = (edge index, parameter along the edge), exact; a corner at a
//!   vertex is a TIE and is reported;
//! * UNCROSSED = the four corners occur along the boundary in the cyclic order of the square
//!   (either direction); otherwise CROSSED;
//! * for an uncrossed square with corners y0 < y1 < y2 < y3 in boundary order and i = 0..3, T_i is
//!   the boundary arc from y_i forward through y_{i+1}, y_{i+2} to y_{i+3} (indices mod 4).  Since
//!   y_i and y_{i+3} are neighbours in the square, |y_{i+3} - y_i| is the side s.  Put
//!       Vf_i = max over the polygon vertices strictly inside T_i of |v - y_i|      (0 if none)
//!       Vb_i = max over the same vertices of |v - y_{i+3}|
//!   The distance from a point is convex along a segment, so the largest distance from y_i over
//!   T_i is max(Vf_i, s).
//!
//! Conventions (all thresholds are square roots of rationals; their squares are printed exactly):
//!   FORWARD: the first-exit arc of p at radius r is the arc from p forward up to AND INCLUDING
//!     the first point at distance >= r.  The square is r-small if for some i the corners
//!     y_{i+1}, y_{i+2}, y_{i+3} all lie in the first-exit arc of y_i, i.e. iff Vf_i < r and s <= r.
//!     So with theta_f = min_i max(Vf_i, s), the square is r-LARGE for r < theta_f and r-small for
//!     r > theta_f (at r = theta_f itself it is small if the minimum is attained with Vf_i < s,
//!     i.e. theta_f = s, and large otherwise).
//!   BACKWARD: the same with distances measured from the last corner y_{i+3} going backward:
//!     theta_b = min_i max(Vb_i, s).
//!   STRICT ("some arc through all four corners stays within distance < r of its first corner"):
//!     r-small iff r > theta_f.  It differs from FORWARD only at the single value r = theta_f.
//!   EITHER: theta_e = min(theta_f, theta_b).
//!
//! The number of r-large uncrossed squares is therefore the step function
//!     N(r) = #{ uncrossed squares with theta > r },
//! which drops by one at every threshold.  Printed: the thresholds in increasing order, the
//! parity of N on each interval between consecutive thresholds, r* = the first threshold at
//! which the parity becomes even (= the smallest threshold when the number of uncrossed squares
//! is odd and thresholds are distinct), theta_max = the largest threshold (N(r) >= 1 exactly for
//! r < theta_max), and, if g and rho are given, the parity of N at fixed multiples of g and rho.
use doorways::exact::{diameter2, f, inscribed_squares, is_simple, parse_poly, Pt, Q};
use num_traits::{One, Zero};

fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }

/// (edge, parameter in [0,1)) of a boundary point known to lie on edge `e` (closed).
fn position(v: &[Pt], c: &Pt, e: usize) -> ((usize, Q), bool) {
    let n = v.len();
    let d = sub(&v[(e + 1) % n], &v[e]);
    let t = dot(&sub(c, &v[e]), &d) / dot(&d, &d);
    if t.is_one() { (((e + 1) % n, Q::zero()), true) } else { let tie = t.is_zero(); ((e, t), tie) }
}

/// Key of position p for the forward order starting at a (a itself gets the smallest key).
fn key(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}

struct Row { side2: Q, tf2: Q, tb2: Q, f_at_s: bool, b_at_s: bool }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 { eprintln!("usage: parity \"x,y;...\" name [g] [rho]"); std::process::exit(2); }
    let v = parse_poly(&args[1]).expect("polygon");
    let name = &args[2];
    let g: Option<f64> = args.get(3).and_then(|s| s.parse().ok());
    let rho: Option<f64> = args.get(4).and_then(|s| s.parse().ok());
    let n = v.len();
    println!("polygon {name}  vertices {n}");
    if !is_simple(&v) { println!("NOT SIMPLE"); println!("SUMMARY|{name}|{n}|NOT SIMPLE"); return; }
    let sq = inscribed_squares(&v);
    let diam = f(&diameter2(&v)).sqrt();
    println!("inscribed squares {}   sliding families {}   diameter {:.6}", sq.squares.len(), sq.families.len(), diam);
    if !sq.families.is_empty() { println!("SKIPPED: sliding families, the list of squares is not complete"); println!("SUMMARY|{name}|{n}|FAMILIES {}", sq.families.len()); return; }
    let (mut crossed, mut ties) = (0usize, 0usize);
    let mut rows: Vec<Row> = Vec::new();
    for s in &sq.squares {
        let mut pos = Vec::new();
        let mut tie = false;
        for j in 0..4 { let (p, t) = position(&v, &s.corners[j], s.edges[j]); tie |= t; pos.push(p); }
        if tie { ties += 1 }
        // boundary order of the corners starting from corner 0
        let mut order: Vec<usize> = vec![1, 2, 3];
        order.sort_by(|&a, &b| key(&pos[0], &pos[a], n).cmp(&key(&pos[0], &pos[b], n)));
        let unc = order == [1, 2, 3] || order == [3, 2, 1];
        let label = if unc { "uncrossed" } else { "CROSSED" };
        if !unc {
            crossed += 1;
            println!("  side {:.9}  {label}{}  boundary order 0,{},{},{}", f(&s.side2).sqrt(), if tie { "  TIE (corner at a vertex)" } else { "" }, order[0], order[1], order[2]);
            continue;
        }
        let y: Vec<usize> = std::iter::once(0).chain(order.iter().copied()).collect();
        let (mut tf2, mut tb2): (Option<Q>, Option<Q>) = (None, None);
        let (mut f_at_s, mut b_at_s) = (false, false);
        let mut detail = String::new();
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let (ka, kb) = (key(&pos[a], &pos[a], n), key(&pos[a], &pos[b], n));
            let (mut vf, mut vb) = (Q::zero(), Q::zero());
            for w in 0..n {
                let kw = key(&pos[a], &(w, Q::zero()), n);
                if kw > ka && kw < kb {
                    vf = vf.max(d2(&v[w], &s.corners[a]));
                    vb = vb.max(d2(&v[w], &s.corners[b]));
                }
            }
            let rf = vf.clone().max(s.side2.clone());
            let rb = vb.clone().max(s.side2.clone());
            detail += &format!(" [i={i}: Vf {:.6} Vb {:.6}]", f(&vf).sqrt(), f(&vb).sqrt());
            if tf2.as_ref().map_or(true, |t| rf < *t) { f_at_s = vf < s.side2; tf2 = Some(rf.clone()); } else if tf2.as_ref() == Some(&rf) && vf < s.side2 { f_at_s = true }
            if tb2.as_ref().map_or(true, |t| rb < *t) { b_at_s = vb < s.side2; tb2 = Some(rb.clone()); } else if tb2.as_ref() == Some(&rb) && vb < s.side2 { b_at_s = true }
        }
        let (tf2, tb2) = (tf2.unwrap(), tb2.unwrap());
        println!("  side {:.9}  {label}{}  theta_f {:.9} (theta_f^2 = {})  theta_b {:.9} (theta_b^2 = {}){}", f(&s.side2).sqrt(), if tie { "  TIE (corner at a vertex)" } else { "" }, f(&tf2).sqrt(), tf2, f(&tb2).sqrt(), tb2, detail);
        rows.push(Row { side2: s.side2.clone(), tf2, tb2, f_at_s, b_at_s });
    }
    let unc = rows.len();
    println!("uncrossed {unc}   crossed {crossed}   squares with a corner at a vertex {ties}");
    println!("classical parity (uncrossed count odd): {}", if unc % 2 == 1 { "ODD ok" } else { "EVEN" });
    let big_s = sq.squares.first().map_or(0.0, |s| f(&s.side2).sqrt());
    let mut out = format!("SUMMARY|{name}|{n}|{unc}|{crossed}|{ties}|{big_s:.6}");
    for (conv, pick) in [("forward", 0usize), ("backward", 1), ("either", 2)] {
        let mut th: Vec<(Q, f64)> = rows.iter().map(|r| {
            let t = match pick { 0 => r.tf2.clone(), 1 => r.tb2.clone(), _ => r.tf2.clone().min(r.tb2.clone()) };
            (t, f(&r.side2).sqrt())
        }).collect();
        th.sort_by(|a, b| a.0.cmp(&b.0));
        println!("convention {conv}: thresholds (increasing) and the parity of N(r) just above each");
        let mut rstar: Option<f64> = None;
        let mut count = unc;
        if count % 2 == 0 { rstar = Some(0.0) }
        let mut k = 0;
        while k < th.len() {
            let mut m = k;
            while m + 1 < th.len() && th[m + 1].0 == th[k].0 { m += 1 }
            count -= m - k + 1;
            let t = f(&th[k].0).sqrt();
            println!("    r = {:.9}  (theta^2 = {}; side(s) {})  N above = {count}  parity {}", t, th[k].0, th[k..=m].iter().map(|x| format!("{:.6}", x.1)).collect::<Vec<_>>().join(","), if count % 2 == 1 { "odd" } else { "even" });
            if rstar.is_none() && count % 2 == 0 { rstar = Some(t) }
            k = m + 1;
        }
        let tmax = th.last().map_or(0.0, |x| f(&x.0).sqrt());
        let rstar = rstar.unwrap_or(f64::INFINITY);
        println!("    r* (parity odd for all r < r*) = {rstar:.9}   theta_max (N(r) >= 1 iff r < theta_max) = {tmax:.9}");
        out += &format!("|{rstar:.6}|{tmax:.6}");
        // parity at fixed multiples of g and rho
        let nlarge = |r: f64| th.iter().filter(|x| f(&x.0).sqrt() > r).count();
        let mut par = String::new();
        if let (Some(g), Some(rho)) = (g, rho) {
            for (lab, r) in [("g/4", g / 4.0), ("g/2", g / 2.0), ("g", g), ("sqrt2 g", g * 2f64.sqrt()), ("2g", 2.0 * g), ("rho/2", rho / 2.0), ("rho", rho), ("2rho", 2.0 * rho)] {
                let c = nlarge(r);
                par += &format!(" {lab}:{c}{}", if c % 2 == 1 { "o" } else { "e" });
            }
            println!("    N at fixed radii (count, o = odd, e = even):{par}");
        }
        out += &format!("|{}", par.trim());
    }
    let any_at_s = rows.iter().filter(|r| r.f_at_s || r.b_at_s).count();
    println!("squares whose threshold equals their side in at least one convention: {any_at_s} of {unc}");
    if let (Some(g), Some(rho)) = (g, rho) { out += &format!("|{g:.6}|{rho:.6}"); }
    println!("{out}");
}
