//! Squares inscribed in the level curves of a conformal map, against their distance to the
//! limit curve.  Numerical check of the lemma in NOTES.md section 3.
//!
//!   green_levels <a> <b> <n> <r> [<r> ...]
//!
//! f(z) = (1 - z)^(a + ib) maps the unit disc onto a domain with a logarithmic double spiral
//! at f(1) = 0 (univalent when 2a >= a^2 + b^2).  The level curve f(|z| = r) is sampled as a
//! polygon with n vertices crowded near z = r.  For each inscribed square of that polygon:
//! its side s, the largest distance d from a corner to the limit curve f(|z| = 1), and s / d.
//! Floating point; the counts depend on the sampling, the smallest s / d should not.
use doorways::fp;
use glam::DVec2;
use std::f64::consts::PI;

/// (1 - z)^alpha for z = rad * e^{i theta}, principal branch.
fn f(rad: f64, theta: f64, a: f64, b: f64) -> DVec2 {
    let (ux, uy) = (1.0 - rad * theta.cos(), -rad * theta.sin());
    let (lr, la) = ((ux * ux + uy * uy).sqrt().ln(), uy.atan2(ux));
    let (ex, ey) = (a * lr - b * la, b * lr + a * la);
    DVec2::new(ex.exp() * ey.cos(), ex.exp() * ey.sin())
}

fn thetas(n: usize, eps: f64) -> Vec<f64> {
    let h = n / 2;
    let q = (PI / eps).powf(1.0 / (h as f64 - 1.0));
    let mut t: Vec<f64> = (0..h).map(|k| eps * q.powi(k as i32)).collect();
    t[h - 1] = PI * 0.999;
    let mut out: Vec<f64> = t.iter().rev().map(|x| -x).collect();
    out.push(0.0);
    out.extend(t);
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 4 {
        eprintln!("usage: green_levels <a> <b> <n> <r> [<r> ...]");
        std::process::exit(2);
    }
    let (a, b): (f64, f64) = (args[0].parse().expect("a"), args[1].parse().expect("b"));
    let n: usize = args[2].parse().expect("n");
    let lim: Vec<DVec2> = thetas(6000, 1e-10).into_iter().filter(|t| *t != 0.0).map(|t| f(1.0, t, a, b)).collect();
    let dist = |p: DVec2| lim.iter().map(|q| q.distance(p)).fold(f64::INFINITY, f64::min);
    for r in args[3..].iter().map(|s| s.parse::<f64>().expect("r")) {
        let poly: Vec<DVec2> = thetas(n, (1.0 - r) / 4.0).into_iter().map(|t| f(r, t, a, b)).collect();
        let mut rows: Vec<(f64, f64)> = fp::squares(&poly).iter().map(|s| (s.side, s.c.iter().map(|c| dist(*c)).fold(0.0, f64::max))).collect();
        rows.sort_by(|x, y| x.0.partial_cmp(&y.0).expect("order"));
        let low = rows.iter().map(|x| x.0 / x.1).fold(f64::INFINITY, f64::min);
        println!(
            "r = {r}, {} vertices: {} squares; smallest s/d = {low:.3}; closest approach of the level curve to the spiral point = {:.3e}",
            poly.len(),
            rows.len(),
            f(r, 0.0, a, b).length()
        );
        for (s, d) in rows {
            println!("   side {s:.5e}   distance to limit curve {d:.5e}   s/d {:.3}", s / d);
        }
    }
}
