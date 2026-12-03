// beads_float: FLOATING POINT exploration for drafts/beads-candidate-decision.md (the author's working notes, not part of this repository).
// EVERYTHING THIS PROGRAM PRINTS IS FLOATING POINT, UNCONFIRMED. It only proposes squares; the
// certified statements are made by beads_cert.rs.
//
// Standalone: rustc -O -o /tmp/beads_float rust/src/bin/beads_float.rs && /tmp/beads_float C K RJ [PMAX] [N]
// Not validated against a certified answer (it re-finds, to 4 decimals, a square that beads_cert.rs certifies for c = k = 1/2).
//
// Model bead (R = 1, centre 0). Arm A: polar graph r^2 = 1 + x(p) at angle p,
//   x(p) = exp(-2 K sinh(C p)) for p >= pJ,   pJ defined by r(pJ) = RJ,
//   and for p < pJ the tangent line at p = pJ (again a polar graph r = d / cos(p - nu)).
// Arm B = -A. Deep turns are represented by the limit circle x = 0.
// Search: two corners a, b on the explicit arms (parameters on a grid), as a side (two orientations)
// or as a diagonal; the two other corners Q1, Q2 are tested against the targets: arm A, turn j; arm
// B, turn j; the circle. Cells where both residuals change sign are refined by Newton and the
// result is re-checked from its four points.
use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct Model { c: f64, k: f64, pj: f64, d: f64, nu: f64, pinf: f64 }
impl Model {
    fn new(c: f64, k: f64, rj: f64) -> Model {
        // pJ: 1 + exp(-2k sinh(c p)) = rj^2
        let pj = -((rj * rj - 1.0).ln() / (2.0 * k)).asinh() / c;
        let x = (-2.0 * k * (c * pj).sinh()).exp();
        let r = (1.0 + x).sqrt();
        let xp = -2.0 * k * c * (c * pj).cosh() * x;
        let rp = xp / (2.0 * r);
        // tangent T = (rp + i r) e^{i pj}; unit normal n with n.P = d > 0
        let (tx, ty) = (rp * pj.cos() - r * pj.sin(), rp * pj.sin() + r * pj.cos());
        let tn = (tx * tx + ty * ty).sqrt();
        let (mut nx, mut ny) = (ty / tn, -tx / tn);
        let (px, py) = (r * pj.cos(), r * pj.sin());
        let mut d = nx * px + ny * py;
        if d < 0.0 { d = -d; nx = -nx; ny = -ny; }
        let mut nu = ny.atan2(nx);
        while nu - pj > PI / 2.0 { nu -= 2.0 * PI; }
        while pj - nu > PI / 2.0 { nu += 2.0 * PI; }
        // outward direction -T has angle nu - pi/2 or nu + pi/2; the line part is p in (pinf, pj)
        let pinf = nu - PI / 2.0;
        Model { c, k, pj, d, nu, pinf }
    }
    // ln x of the arm at parameter p (p > pinf)
    fn lnx(&self, p: f64) -> f64 {
        if p >= self.pj { -2.0 * self.k * (self.c * p).sinh() } else {
            let cs = (p - self.nu).cos();
            if cs <= 0.0 { return f64::NAN; }
            (self.d * self.d / (cs * cs) - 1.0).ln()
        }
    }
    fn pt(&self, arm: usize, p: f64) -> (f64, f64) {
        let r = (1.0 + self.lnx(p).exp()).sqrt();
        let s = if arm == 0 { 1.0 } else { -1.0 };
        (s * r * p.cos(), s * r * p.sin())
    }
}
// targets: 0..NT-1. arm A turn j (j = -1, 0, 1), arm B turn j (-1, 0, 1), circle
const NT: usize = 7;
fn tname(t: usize) -> String {
    match t { 0..=2 => format!("A{:+}", t as i32 - 1), 3..=5 => format!("B{:+}", t as i32 - 4), _ => "circle".into() }
}
fn resid(m: &Model, t: usize, q: (f64, f64)) -> f64 {
    let x = q.0 * q.0 + q.1 * q.1 - 1.0;
    if t == 6 { return x; }
    if x <= 0.0 { return f64::NAN; }
    let th = q.1.atan2(q.0);
    let (arm, j) = if t < 3 { (0, t as f64 - 1.0) } else { (1, t as f64 - 4.0) };
    let p = th + if arm == 1 { PI } else { 0.0 } + 2.0 * PI * j;
    if p <= m.pinf + 1e-9 { return f64::NAN; }
    x.ln() - m.lnx(p)
}
// relation: 0 side, Q on the left of a->b; 1 side, right; 2 diagonal
fn others(a: (f64, f64), b: (f64, f64), rel: usize) -> ((f64, f64), (f64, f64)) {
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    match rel {
        0 => ((a.0 - dy, a.1 + dx), (b.0 - dy, b.1 + dx)),
        1 => ((a.0 + dy, a.1 - dx), (b.0 + dy, b.1 - dx)),
        _ => {
            let (mx, my) = (0.5 * (a.0 + b.0), 0.5 * (a.1 + b.1));
            ((mx - 0.5 * dy, my + 0.5 * dx), (mx + 0.5 * dy, my - 0.5 * dx))
        }
    }
}
fn main() {
    let args: Vec<f64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (c, k, rj) = (args[0], args[1], args[2]);
    let pmax = if args.len() > 3 { args[3] } else { 4.0 };
    let n: usize = if args.len() > 4 { args[4] as usize } else { 3000 };
    let rfar = 12.0;
    let m = Model::new(c, k, rj);
    println!("FLOATING POINT, UNCONFIRMED. c={} k={} rJ={} pJ={:.6} d={:.6} nu={:.6} pinf={:.6}", c, k, rj, m.pj, m.d, m.nu, m.pinf);
    // parameter range: from r = rfar on the line to pmax
    let pstart = m.nu - (m.d / rfar).acos();
    println!("grid {} x {}, p in [{:.5}, {}]", n, n, pstart, pmax);
    let ps: Vec<f64> = (0..n).map(|i| pstart + (pmax - pstart) * (i as f64 + 0.37) / n as f64).collect();
    let mut found: Vec<(usize, usize, usize, usize, usize, f64, f64, f64)> = Vec::new();
    for arma in 0..2 { for armb in 0..2 { for rel in 0..3 {
        if rel == 2 && arma > armb { continue; }
        // residual tables: rows of [2 corners][NT]
        let row = |i: usize| -> Vec<[[f64; NT]; 2]> {
            let a = m.pt(arma, ps[i]);
            (0..n).map(|jx| {
                let b = m.pt(armb, ps[jx]);
                let (q1, q2) = others(a, b, rel);
                let mut o = [[0.0; NT]; 2];
                for t in 0..NT { o[0][t] = resid(&m, t, q1); o[1][t] = resid(&m, t, q2); }
                o
            }).collect()
        };
        let mut prev = row(0);
        for i in 1..n {
            let cur = row(i);
            for jx in 1..n {
                if arma == armb && (i as i64 - jx as i64).abs() < 2 { continue; }
                for t1 in 0..NT { 
                    let v = [prev[jx - 1][0][t1], prev[jx][0][t1], cur[jx - 1][0][t1], cur[jx][0][t1]];
                    if v.iter().any(|z| z.is_nan()) { continue; }
                    if !(v.iter().any(|&z| z > 0.0) && v.iter().any(|&z| z < 0.0)) { continue; }
                    if v.iter().any(|z| z.abs() > 3.0) && t1 != 6 { continue; } // branch cut
                    for t2 in 0..NT {
                        let w = [prev[jx - 1][1][t2], prev[jx][1][t2], cur[jx - 1][1][t2], cur[jx][1][t2]];
                        if w.iter().any(|z| z.is_nan()) { continue; }
                        if !(w.iter().any(|&z| z > 0.0) && w.iter().any(|&z| z < 0.0)) { continue; }
                        if w.iter().any(|z| z.abs() > 3.0) && t2 != 6 { continue; }
                        // Newton
                        let (mut pa, mut pb) = (0.5 * (ps[i - 1] + ps[i]), 0.5 * (ps[jx - 1] + ps[jx]));
                        let f = |pa: f64, pb: f64| -> (f64, f64) {
                            let (q1, q2) = others(m.pt(arma, pa), m.pt(armb, pb), rel);
                            (resid(&m, t1, q1), resid(&m, t2, q2))
                        };
                        let mut ok = false;
                        for _ in 0..60 {
                            let (f1, f2) = f(pa, pb);
                            if f1.is_nan() || f2.is_nan() { break; }
                            if f1.abs() + f2.abs() < 1e-13 { ok = true; break; }
                            let h = 1e-7;
                            let (a1, a2) = f(pa + h, pb); let (b1, b2) = f(pa - h, pb);
                            let (c1, c2) = f(pa, pb + h); let (d1, d2) = f(pa, pb - h);
                            let (j11, j21, j12, j22) = ((a1 - b1) / (2.0 * h), (a2 - b2) / (2.0 * h), (c1 - d1) / (2.0 * h), (c2 - d2) / (2.0 * h));
                            let det = j11 * j22 - j12 * j21;
                            if !(det.abs() > 1e-300) { break; }
                            let (da, db) = ((f1 * j22 - f2 * j12) / det, (j11 * f2 - j21 * f1) / det);
                            let sc = (0.05 / (da.abs() + db.abs())).min(1.0);
                            pa -= sc * da; pb -= sc * db;
                            if !(pa > m.pinf + 1e-6 && pb > m.pinf + 1e-6 && pa < 40.0 && pb < 40.0) { break; }
                        }
                        if !ok { continue; }
                        if arma == armb && (pa - pb).abs() < 1e-6 { continue; }
                        if (pa - ps[i]).abs() > 0.3 || (pb - ps[jx]).abs() > 0.3 { continue; }
                        if found.iter().any(|g| g.0 == arma && g.1 == armb && g.2 == rel && g.3 == t1 && g.4 == t2 && (g.5 - pa).abs() < 1e-6 && (g.6 - pb).abs() < 1e-6) { continue; }
                        let a = m.pt(arma, pa); let b = m.pt(armb, pb);
                        let side = ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt() / if rel == 2 { 2f64.sqrt() } else { 1.0 };
                        found.push((arma, armb, rel, t1, t2, pa, pb, side));
                    }
                }
            }
            prev = cur;
        }
    }}}
    // canonical de-duplication by sorted corner list
    let mut seen: Vec<Vec<(i64, i64)>> = Vec::new();
    let mut cnt = 0;
    for g in &found {
        let a = m.pt(g.0, g.5); let b = m.pt(g.1, g.6);
        let (q1, q2) = others(a, b, g.2);
        let mut key: Vec<(i64, i64)> = [a, b, q1, q2].iter().map(|p| ((p.0 * 1e6).round() as i64, (p.1 * 1e6).round() as i64)).collect();
        key.sort();
        if seen.contains(&key) { continue; }
        seen.push(key);
        cnt += 1;
        let xs: Vec<f64> = [a, b, q1, q2].iter().map(|p| p.0 * p.0 + p.1 * p.1 - 1.0).collect();
        println!("SQUARE (float) arms {}{} rel {} targets {} {}: pa={:.9} pb={:.9} side={:.6} x=[{:.3e},{:.3e},{:.3e},{:.3e}] corners ({:.6},{:.6}) ({:.6},{:.6}) ({:.6},{:.6}) ({:.6},{:.6})",
            ["A", "B"][g.0], ["A", "B"][g.1], g.2, tname(g.3), tname(g.4), g.5, g.6, g.7, xs[0], xs[1], xs[2], xs[3], a.0, a.1, b.0, b.1, q1.0, q1.1, q2.0, q2.1);
    }
    println!("distinct squares proposed (float): {}", cnt);
}
