//! Polygonal truncations of the double spiral r = (theta/theta0)^(-alpha), joined to a round body.
//! FLOATING POINT PROPOSAL ONLY: prints vertices with 6 decimals, to be re-read as exact rationals
//! by the exact programs (`slope`, `actionx`).  Nothing here is a result.
//!
//!   spiralgen ALPHA N M [SEED]     N turns, M vertices per turn on each arm
//!
//! Arm 1: p(theta) = r(theta) (cos theta, sin theta), theta in [2 pi, 2 pi (N+1)], r(2 pi) = 1.
//! Arm 2: -p(theta).  The tips p(end), -p(end) are joined by a segment through the centre.
//! Body: the major arc of the circle through +-p(2 pi) with centre (0, 2) (radius sqrt 5).
use std::f64::consts::{PI, TAU};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 3 { println!("usage: spiralgen ALPHA N M [SEED]"); return }
    let alpha: f64 = a[0].parse().unwrap_or(0.5);
    let n: usize = a[1].parse().unwrap_or(2);
    let m: usize = a[2].parse().unwrap_or(8);
    let mut s: u64 = a.get(3).and_then(|x| x.parse().ok()).unwrap_or(1u64).wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let mut u = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((s >> 33) as f64) / (1u64 << 31) as f64 };
    // both arms have their vertices on the same rays (so the two polylines are nested and the polygon is simple);
    // independent radial jitters of at most 7.5% of the spacing between the arms break the central symmetry
    let mut jit = |th: f64| 1.0 + 0.15 * alpha * PI / th * (u() - 0.5);
    let p = |th: f64, s: f64| { let r = (th / TAU).powf(-alpha) * s; (r * th.cos(), r * th.sin()) };
    let ths: Vec<f64> = (0..=n * m).map(|j| TAU + j as f64 * TAU / m as f64).collect();
    let arm1: Vec<(f64, f64)> = ths.iter().enumerate().map(|(j, &th)| p(th, if j == 0 { 1.0 } else { jit(th) })).collect();
    let arm2: Vec<(f64, f64)> = ths.iter().enumerate().map(|(j, &th)| { let q = p(th, if j == 0 { 1.0 } else { jit(th) }); (-q.0, -q.1) }).collect();
    let mut pts: Vec<(f64, f64)> = arm1.clone();                      // arm 1 inward
    pts.extend(arm2.iter().rev());                                    // arm 2 outward, ends at (-1, 0)
    // body: from (-1,0) the major arc (through (0, 2 + sqrt 5)) to (1, 0); centre (0,2)
    let rb = 5f64.sqrt();
    let (a0, a1) = ((-2.0f64).atan2(-1.0), (-2.0f64).atan2(1.0)); // angles of (-1,0) and (1,0) seen from the centre
    let k = 11;
    for j in 1..k { let t = a0 - (a0 - a1 + TAU).rem_euclid(TAU) * (j as f64 + 0.3 * (u() - 0.5)) / k as f64; pts.push((rb * t.cos(), 2.0 + rb * t.sin())); }
    let _ = PI;
    println!("{}", pts.iter().map(|(x, y)| format!("{x:.6},{y:.6}")).collect::<Vec<_>>().join(";"));
}
