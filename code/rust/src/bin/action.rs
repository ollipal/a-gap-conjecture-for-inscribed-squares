//! Actions (swept areas) of the inscribed squares of a polygon.  EXPERIMENT, floating point for
//! the areas (squares and the inradius bound come from the exact library).
//!
//! For an inscribed square with corners c0, c1, c2, c3 (counterclockwise) and centre m, turn the
//! diagonal c0 c2 into the diagonal c1 c3 with its ends sliding along the boundary: c0 -> c1 and
//! c2 -> c3, each along the FORWARD boundary arc.  The area swept is
//!
//!     A = sector(m; c0 -> c1) + sector(m; c2 -> c3),
//!     sector(m; p -> q) = 1/2 * integral over the arc of (X - m) x dX .
//!
//! Another choice of arcs changes A by a multiple of the signed area of the polygon, and the
//! other pair of arcs (c1 -> c2, c3 -> c0) gives Area - A.  So the invariant quantity is
//!
//!     d = dist(A, Area * Z)  in [0, Area/2].
//!
//! This is the "action" of the square in the sense of the note weakform.tex (critical values of
//! the Asano-Ike module are +-A mod Area for inscribed theta-rectangles, here theta = pi/2).
//! The hypothetical monotonicity (M) would give  (pi/2) rho^2 <= a(pi/2, C) <= Area - (pi/2) rho^2,
//! so SOME inscribed square would have d >= (pi/2) rho^2 ("in the window").
//!
//! Also printed for each square: whether its corners are in cyclic order along the boundary
//! (uncrossed), and whether it is non-local (two neighbouring corners a, b with
//! reach(a, b) >= rho, reach = min over the two arcs of the largest distance from a).
//!
//!   action "x,y;x,y;..." [NAME [RHO]]
//!   action search N SEED ITERS      hill climb for a polygon with NO square in the window
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q};

type P = (f64, f64);

fn cross(a: P, b: P) -> f64 { a.0 * b.1 - a.1 * b.0 }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn dist(a: P, b: P) -> f64 { (a.0 - b.0).hypot(a.1 - b.1) }

/// Points of the forward boundary arc from (edge ep, point p) to (edge eq, point q), inclusive.
fn arc(v: &[P], ep: usize, tp: f64, p: P, eq: usize, tq: f64, q: P) -> Vec<P> {
    let n = v.len();
    let mut out = vec![p];
    if ep == eq && tq >= tp {
        out.push(q);
        return out;
    }
    let mut e = ep;
    loop {
        e = (e + 1) % n;
        out.push(v[e]); // the end vertex of the previous edge = start of edge e
        if e == eq {
            break;
        }
    }
    out.push(q);
    out
}
fn sector(m: P, pts: &[P]) -> f64 {
    pts.windows(2).map(|w| 0.5 * cross(sub(w[0], m), sub(w[1], m))).sum()
}
fn maxdist(a: P, pts: &[P]) -> f64 {
    pts.iter().map(|x| dist(a, *x)).fold(0.0, f64::max)
}

/// Largest dist/window over the squares (None: not simple, or the inradius was not enclosed).
fn analyse(text: &str, name: &str, rho_given: Option<f64>, verbose: bool) -> Option<(f64, usize, usize)> {
    let vq = parse_poly(text).ok()?;
    if !is_simple(&vq) {
        if verbose {
            println!("{name}\tNOT SIMPLE");
        }
        return None;
    }
    let v: Vec<P> = vq.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let n = v.len();
    let signed: f64 = (0..n).map(|i| 0.5 * cross(v[i], v[(i + 1) % n])).sum();
    let area = signed.abs();
    // inradius: a proved lower bound, or the value given as third argument (e.g. from an exact report)
    let rho = match rho_given {
        Some(r) => r,
        None => f(&enclose_rho(&vq, &parse_q("1/1000").unwrap(), 2_000_000).ok()?).sqrt(),
    };
    let win = std::f64::consts::FRAC_PI_2 * rho * rho;
    let sq = inscribed_squares(&vq);
    if verbose { println!(
        "POLYGON {name}  n {n}  area {area:.6}  rho>= {rho:.6}  window (pi/2)rho^2/area {:.6}  squares {}  families {}",
        win / area,
        sq.squares.len(),
        sq.families.len()
    ); }
    let (mut any_in, mut nonlocal_in, mut nonlocal_out, mut local_in, mut best) = (false, 0, 0, 0, 0.0f64);
    for s in &sq.squares {
        let c: Vec<P> = s.corners.iter().map(|p| (f(&p.0), f(&p.1))).collect();
        let m = ((c[0].0 + c[2].0) / 2.0, (c[0].1 + c[2].1) / 2.0);
        // boundary parameters
        let t: Vec<f64> = (0..4)
            .map(|k| {
                let (a, b) = (v[s.edges[k]], v[(s.edges[k] + 1) % n]);
                let d = sub(b, a);
                let w = sub(c[k], a);
                ((w.0 * d.0 + w.1 * d.1) / (d.0 * d.0 + d.1 * d.1)).clamp(0.0, 1.0)
            })
            .collect();
        let pos: Vec<f64> = (0..4).map(|k| s.edges[k] as f64 + t[k]).collect();
        let fwd = |i: usize, j: usize| arc(&v, s.edges[i], t[i], c[i], s.edges[j], t[j], c[j]);
        let a_swept = sector(m, &fwd(0, 1)) + sector(m, &fwd(2, 3));
        let r = (a_swept / area).rem_euclid(1.0);
        let d = r.min(1.0 - r); // in units of the area
        // cyclic order along the boundary (either direction)
        let rel: Vec<f64> = (1..4).map(|k| (pos[k] - pos[0]).rem_euclid(n as f64)).collect();
        let uncrossed = (rel[0] < rel[1] && rel[1] < rel[2]) || (rel[0] > rel[1] && rel[1] > rel[2]);
        // non-local: neighbouring corners a, b with both arcs leaving the open disc B(a, rho)
        let mut nonlocal = false;
        let mut maxreach = 0.0f64;
        for i in 0..4 {
            for j in [(i + 1) % 4, (i + 3) % 4] {
                let r1 = maxdist(c[i], &fwd(i, j));
                let r2 = maxdist(c[i], &fwd(j, i));
                let reach = r1.min(r2);
                maxreach = maxreach.max(reach);
                if reach >= rho {
                    nonlocal = true;
                }
            }
        }
        let inwin = d * area >= win;
        any_in |= inwin;
        best = best.max(d * area / win);
        match (nonlocal, inwin) {
            (true, true) => nonlocal_in += 1,
            (true, false) => nonlocal_out += 1,
            (false, true) => local_in += 1,
            _ => {}
        }
        if verbose { println!(
            "  side {:.6}  {}  {}  maxreach/rho {:.4}  action/area {:.6}  dist/area {:.6}  dist/window {:.4}  {}",
            f(&s.side2).sqrt(),
            if uncrossed { "uncrossed" } else { "crossed" },
            if nonlocal { "non-local" } else { "local" },
            maxreach / rho,
            r,
            d,
            d * area / win,
            if inwin { "IN" } else { "out" }
        ); }
    }
    if verbose { println!(
        "ROW\t{name}\t{n}\t{}\t{}\t{:.6}\t{}\t{:.4}\t{nonlocal_in}\t{nonlocal_out}\t{local_in}",
        sq.squares.len(),
        sq.families.len(),
        win / area,
        if any_in { "yes" } else { "NO" },
        best
    ); }
    Some((best, sq.squares.len(), sq.families.len()))
}

/// Hill climb: look for a polygon in which NO square is in the window (largest dist/window < 1).
///   action search N SEED ITERS
fn search(n: usize, seed: u64, iters: usize) {
    let mut x = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
    let mut rnd = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 11) as f64 / (1u64 << 53) as f64
    };
    let text = |p: &[(i64, i64)]| p.iter().map(|q| format!("{},{}", q.0, q.1)).collect::<Vec<_>>().join(";");
    let mut p: Vec<(i64, i64)> = (0..n)
        .map(|i| {
            let a = std::f64::consts::TAU * i as f64 / n as f64;
            let r = 1000.0 * (0.6 + 0.8 * rnd());
            ((r * a.cos()) as i64, (r * a.sin()) as i64)
        })
        .collect();
    let mut cur = loop {
        if let Some((b, k, 0)) = analyse(&text(&p), "", None, false) {
            if k > 0 {
                break b;
            }
        }
        let i = (rnd() * n as f64) as usize % n;
        p[i].0 += (200.0 * (rnd() - 0.5)) as i64;
        p[i].1 += (200.0 * (rnd() - 0.5)) as i64;
    };
    for it in 0..iters {
        let mut q = p.clone();
        let i = (rnd() * n as f64) as usize % n;
        let step = if rnd() < 0.5 { 300.0 } else { 40.0 };
        q[i].0 += (step * (rnd() - 0.5)) as i64;
        q[i].1 += (step * (rnd() - 0.5)) as i64;
        if let Some((b, k, 0)) = analyse(&text(&q), "", None, false) {
            if k > 0 && b <= cur {
                if b < cur {
                    println!("it {it}  best dist/window {b:.5}  squares {k}  {}", text(&q));
                }
                cur = b;
                p = q;
            }
        }
    }
    println!("FINAL n {n} seed {seed}  best dist/window {cur:.5}  {}", text(&p));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "search" {
        return search(args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
    }
    let name = args.get(2).cloned().unwrap_or_else(|| "polygon".into());
    analyse(&args[1], &name, args.get(3).map(|r| r.parse().expect("rho")), true);
}
