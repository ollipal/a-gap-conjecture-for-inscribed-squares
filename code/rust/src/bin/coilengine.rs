// coilengine: floating-point sanity checks for the note
// drafts/long-shot-nonregular-arcs-2.md (the author's working notes, not part of this repository)
//
// EVERYTHING THIS PROGRAM PRINTS IS FLOATING POINT (f64), UNCONFIRMED. It certifies nothing.
// The theorems of the note are proved by pencil; this program only checks that the formulas
// (signs, patterns, the integral identity, the junction rectangle) are not mis-stated.
//
// Polar curve Z(u) = sqrt(g(u)) e^{iu}, g positive and decreasing.
// Part V  validation against a known answer: the certified square C1 on r = t^(-1/2)
//         (results/spiral/summary.txt) must be a zero of (Psi_S, Psi_D), pattern j = 2, and the
//         four points must form a square when measured directly. The program aborts otherwise.
// Part E  the engine of Theorem C/E: eta(m) from (D), F(m) = Psi_S(m, eta(m)), the identity
//         int_M^M' F = B(M') - B(M) + R' with |R'| <= 1.6 b0 g(M - 2 pi j - pi), zeros of F.
// Part G  Theorem G (pattern a turns out, b turns in) at a junction of two logarithmic
//         spirals: the four side conditions and the square itself.
//
// Run: cargo run --release --bin coilengine

use std::f64::consts::PI;

type G<'a> = &'a dyn Fn(f64) -> f64;

fn pt(g: G, u: f64) -> (f64, f64) {
    let r = g(u).sqrt();
    (r * u.cos(), r * u.sin())
}
fn dist(a: (f64, f64), b: (f64, f64)) -> f64 {
    ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt()
}
/// corners in cyclic order; returns (mean side, max relative defect of sides and diagonals)
fn square_defect(c: [(f64, f64); 4]) -> (f64, f64) {
    let s: Vec<f64> = (0..4).map(|i| dist(c[i], c[(i + 1) % 4])).collect();
    let d = [dist(c[0], c[2]), dist(c[1], c[3])];
    let mean = s.iter().sum::<f64>() / 4.0;
    let mut def: f64 = 0.0;
    for x in &s {
        def = def.max((x - mean).abs() / mean);
    }
    for x in &d {
        def = def.max((x - mean * 2f64.sqrt()).abs() / mean);
    }
    (mean, def)
}

/// Lemma 3.1, pattern (j, -j): returns (u0, u2, psi1, psi3, Psi_S, Psi_D)
fn pattern(g: G, m: f64, eta: f64, j: f64) -> (f64, f64, f64, f64, f64, f64) {
    let q = (PI + eta) / 2.0;
    let (u0, u2) = (m + q, m - q);
    let (g0, g2) = (g(u0), g(u2));
    let (r0, r2) = (g0.sqrt(), g2.sqrt());
    let rho = (r2 - r0) / (r2 + r0);
    let (s, k) = ((eta / 2.0).sin(), (eta / 2.0).cos());
    let om1 = (rho * (k - s) / (k + s)).atan();
    let om3 = (rho * (k + s) / (k - s)).atan();
    let psi1 = m + PI + 2.0 * PI * j + om1;
    let psi3 = m - 2.0 * PI * j - om3;
    let (g1, g3) = (g(psi1), g(psi3));
    (u0, u2, psi1, psi3, g0 + g2 - g1 - g3, 2.0 * r0 * r2 * eta.sin() - g1 + g3)
}

/// the zero eta(m) of Psi_D in [-etastar, 0] by bisection (Psi_D(0) > 0 > Psi_D(-etastar))
fn eta_of(g: G, m: f64, j: f64, etastar: f64) -> Option<f64> {
    let (mut lo, mut hi) = (-etastar, 0.0);
    if !(pattern(g, m, lo, j).5 < 0.0 && pattern(g, m, hi, j).5 > 0.0) {
        return None;
    }
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if pattern(g, m, mid, j).5 < 0.0 {
            lo = mid
        } else {
            hi = mid
        }
    }
    Some(0.5 * (lo + hi))
}
fn f_of(g: G, m: f64, j: f64, etastar: f64) -> f64 {
    let e = eta_of(g, m, j, etastar).expect("Psi_D has no sign change: hypothesis H2 violated");
    pattern(g, m, e, j).4
}
fn simpson(f: &dyn Fn(f64) -> f64, a: f64, b: f64, n: usize) -> f64 {
    let n = n + n % 2;
    let h = (b - a) / n as f64;
    let mut s = f(a) + f(b);
    for i in 1..n {
        s += f(a + i as f64 * h) * if i % 2 == 1 { 4.0 } else { 2.0 };
    }
    s * h / 3.0
}
/// nominal B(M) = int_{M-2 pi j}^{M-pi/2} g - int_{M+pi/2}^{M+pi+2 pi j} g
fn b_nominal(g: G, mm: f64, j: f64, n: usize) -> f64 {
    simpson(&|x| g(x), mm - 2.0 * PI * j, mm - PI / 2.0, n)
        - simpson(&|x| g(x), mm + PI / 2.0, mm + PI + 2.0 * PI * j, n)
}

fn engine(name: &str, g: G, j: f64, b0: f64, m_lo: f64, m_hi: f64, steps: usize) {
    println!("\n[E] {name}: pattern j = {j}, b0 = {b0}, m in [{m_lo}, {m_hi}]   (floating point, unconfirmed)");
    let w = 4.0 * PI * j + 3.0 * PI;
    // hypothesis H2 on the range, sampled
    let mut worst: f64 = 0.0;
    for i in 0..=2000 {
        let th = m_lo - 2.0 * PI * j - PI + (m_hi - m_lo) * i as f64 / 2000.0;
        worst = worst.max(g(th) / g(th + w) - 1.0);
    }
    println!("    H2: sampled max of g(th)/g(th+W) - 1 = {worst:.6}  (needs <= b0 = {b0}) -> {}",
        if worst <= b0 { "ok" } else { "VIOLATED: the run below is outside the theorem" });
    let etastar = b0.asin();
    let f = |m: f64| f_of(g, m, j, etastar);
    let int_f = simpson(&f, m_lo, m_hi, steps);
    let (b_lo, b_hi) = (b_nominal(g, m_lo, j, 20000), b_nominal(g, m_hi, j, 20000));
    let ga = g(m_lo - 2.0 * PI * j - PI);
    let rprime = int_f - (b_hi - b_lo);
    println!("    int F = {int_f:.9e}   B(M') - B(M) = {:.9e}   R' = {rprime:.3e}", b_hi - b_lo);
    println!("    |R'| / g_a(M) = {:.3e}   bound of Proposition 3.3: 1.6 b0 = {:.3e} -> {}",
        rprime.abs() / ga, 1.6 * b0, if rprime.abs() / ga <= 1.6 * b0 { "ok" } else { "EXCEEDED" });
    println!("    B(M)/g_a(M) = {:.4}, B(M')/g_a(M') = {:.4}  (eps = 1.6 b0 = {:.4})",
        b_lo / ga, b_hi / g(m_hi - 2.0 * PI * j - PI), 1.6 * b0);
    // zeros of F
    let n = 4000;
    let mut prev = f(m_lo);
    let mut found = 0;
    for i in 1..=n {
        let m = m_lo + (m_hi - m_lo) * i as f64 / n as f64;
        let cur = f(m);
        if prev * cur < 0.0 && found < 3 {
            let (mut a, mut b) = (m - (m_hi - m_lo) / n as f64, m);
            let fa = f(a);
            for _ in 0..70 {
                let c = 0.5 * (a + b);
                if f(c) * fa > 0.0 { a = c } else { b = c }
            }
            let m0 = 0.5 * (a + b);
            let e0 = eta_of(g, m0, j, etastar).unwrap();
            let (u0, u2, p1, p3, ps, pd) = pattern(g, m0, e0, j);
            let (side, def) = square_defect([pt(g, u0), pt(g, p1), pt(g, u2), pt(g, p3)]);
            println!("    zero of F: m = {m0:.6}, eta = {e0:.8}; parameters psi3 < u2 < u0 < psi1 = {p3:.6}, {u2:.6}, {u0:.6}, {p1:.6}");
            println!("      Psi_S = {ps:.2e}, Psi_D = {pd:.2e}; measured directly: side = {side:.9e}, max relative defect of 4 sides and 2 diagonals = {def:.2e}");
            found += 1;
        }
        prev = cur;
    }
    if found == 0 {
        println!("    no sign change of F on the range");
    }
}

/// Theorem G pattern: returns (psi_out, psi_in, E_out, E_in)
fn tpattern(g: G, m: f64, phi: f64, a: f64, b: f64) -> (f64, f64, f64, f64) {
    let (r0, r2) = (g(m + phi).sqrt(), g(m - phi).sqrt());
    let (sig, del) = ((r0 + r2) / 2.0, (r2 - r0) / 2.0);
    let (c, s) = (phi.cos(), phi.sin());
    let x = (2.0 * phi).sin();
    let a_out = (del * (c - s)).atan2(sig * (c + s));
    let a_in = (del * (c + s)).atan2(sig * (c - s));
    let (po, pi_) = (m + a_out - 2.0 * PI * a, m - a_in + 2.0 * PI * b);
    let zout = sig * sig * (1.0 + x) + del * del * (1.0 - x);
    let zin = sig * sig * (1.0 - x) + del * del * (1.0 + x);
    (po, pi_, zout - g(po), zin - g(pi_))
}

fn junction(k1: f64, k2: f64, a: f64, b: f64, x1: f64, x2: f64) {
    println!("\n[G] junction of logarithmic spirals: g = exp(-2 k1 th) (th <= 0), exp(-2 k2 th) (th >= 0),");
    println!("    k1 = {k1}, k2 = {k2}, a = {a}, b = {b}, x1 = {x1}, x2 = {x2}   (floating point, unconfirmed)");
    let g = move |th: f64| if th <= 0.0 { (-2.0 * k1 * th).exp() } else { (-2.0 * k2 * th).exp() };
    let (phi1, phi2) = (0.5 * x1.asin(), 0.5 * x2.asin());
    let (mb, ma) = (PI / 4.0, 2.0 * PI * a);
    // the four hypotheses of Theorem G, as margins (must be positive)
    let mut g1 = f64::INFINITY;
    let mut g2 = f64::INFINITY;
    for i in 0..=4000 {
        let m = mb + (ma - mb) * i as f64 / 4000.0;
        g1 = g1.min((1.0 - x1) * g(m + phi1) - g(m + 2.0 * PI * b - PI / 2.0));
        let d = (g(m - phi2).sqrt() - g(m + phi2).sqrt()) / 2.0;
        g2 = g2.min((g(m + 2.0 * PI * b) - (1.0 - x2) * g(m - phi2) - 2.0 * d * d) / g(m));
    }
    let g3 = (1.0 + x1) * g(ma + phi2) - g(ma - 2.0 * PI * a);
    let g4 = g(mb - 2.0 * PI * a + PI / 4.0) - (1.0 + x2) * g(mb - phi2);
    println!("    margins (G1) {g1:.5} (G2, relative) {g2:.5} (G3) {g3:.5} (G4) {g4:.5} -> {}",
        if g1 > 0.0 && g2 > 0.0 && g3 > 0.0 && g4 > 0.0 { "all positive" } else { "NOT all positive" });
    // signs on the boundary of the rectangle, sampled
    let mut ok = true;
    for i in 0..=400 {
        let m = mb + (ma - mb) * i as f64 / 400.0;
        ok &= tpattern(&g, m, phi1, a, b).3 > 0.0 && tpattern(&g, m, phi2, a, b).3 < 0.0;
        let phi = phi1 + (phi2 - phi1) * i as f64 / 400.0;
        ok &= tpattern(&g, ma, phi, a, b).2 > 0.0 && tpattern(&g, mb, phi, a, b).2 < 0.0;
    }
    println!("    sampled boundary signs of (E_out, E_in) as required by Poincare-Miranda: {}", if ok { "ok" } else { "FAILED" });
    // the zero: phi_in(m) by bisection, then m by bisection on E_out
    let phi_in = |m: f64| {
        let (mut lo, mut hi) = (phi1, phi2);
        for _ in 0..80 {
            let c = 0.5 * (lo + hi);
            if tpattern(&g, m, c, a, b).3 > 0.0 { lo = c } else { hi = c }
        }
        0.5 * (lo + hi)
    };
    let h = |m: f64| tpattern(&g, m, phi_in(m), a, b).2;
    let (mut lo, mut hi) = (mb, ma);
    if h(lo) * h(hi) < 0.0 {
        let hl = h(lo);
        for _ in 0..80 {
            let c = 0.5 * (lo + hi);
            if h(c) * hl > 0.0 { lo = c } else { hi = c }
        }
        let m = 0.5 * (lo + hi);
        let phi = phi_in(m);
        let (po, pi_, eo, ei) = tpattern(&g, m, phi, a, b);
        let (side, def) = square_defect([pt(&g, m + phi), pt(&g, pi_), pt(&g, m - phi), pt(&g, po)]);
        println!("    square: m = {m:.6}, phi = {phi:.6}; parameters psi_out, u2, u0, psi_in = {po:.6}, {:.6}, {:.6}, {pi_:.6}", m - phi, m + phi);
        println!("      E_out = {eo:.2e}, E_in = {ei:.2e}; measured directly: side = {side:.6e}, max relative defect = {def:.2e}");
        println!("      turns spanned: {:.3}; corners on both sides of the junction th = 0: {}", (pi_ - po) / (2.0 * PI), po < 0.0 && pi_ > 0.0);
    } else {
        println!("    no sign change along phi_in(m) (the zero need not lie on this curve)");
    }
}

fn main() {
    println!("coilengine: ALL OUTPUT IS FLOATING POINT (f64), UNCONFIRMED. Sanity checks only.");
    // ---------- Part V: validation ----------
    println!("\n[V] validation against the certified square C1 on r = t^(-1/2) (summary.txt)");
    let g1 = |u: f64| 1.0 / u;
    let c1 = [125.75406190, 139.95438417, 122.72513276, 111.66778235]; // t0, t1, t2, t3
    let (side, def) = square_defect([pt(&g1, c1[0]), pt(&g1, c1[1]), pt(&g1, c1[2]), pt(&g1, c1[3])]);
    println!("    C1 measured directly: side = {side:.9}, max relative defect = {def:.2e} (certified side 0.1266834...)");
    assert!(def < 1e-7 && (side - 0.12668342).abs() < 1e-7, "validation failed: C1 is not a square here");
    let m = 0.5 * (c1[0] + c1[2]);
    let eta = c1[0] - c1[2] - PI;
    let (u0, u2, p1, p3, ps, pd) = pattern(&g1, m, eta, 2.0);
    println!("    pattern j = 2 at m = {m:.8}, eta = {eta:.8}: psi1 = {p1:.8} (C1: {}), psi3 = {p3:.8} (C1: {})", c1[1], c1[3]);
    println!("    Psi_S = {ps:.2e}, Psi_D = {pd:.2e} (both must vanish to the precision of the 8-digit input)");
    assert!((p1 - c1[1]).abs() < 1e-6 && (p3 - c1[3]).abs() < 1e-6 && ps.abs() < 1e-9 && pd.abs() < 1e-9,
        "validation failed: Lemma 3.1 pattern does not reproduce C1");
    let _ = (u0, u2);
    // negative control: move eta by 0.01, must not be a zero
    let (_, _, _, _, ps2, pd2) = pattern(&g1, m, eta + 0.01, 2.0);
    assert!(ps2.abs() > 1e-7 || pd2.abs() > 1e-7, "validation failed: negative control passed as a zero");
    println!("    negative control (eta + 0.01): Psi_S = {ps2:.2e}, Psi_D = {pd2:.2e}: rejected, as it must be");
    // eta(m) by bisection reproduces eta, and the zero of F reproduces m (eta* = 0.4 as in Theorem A)
    let e = eta_of(&g1, m, 2.0, 0.4).unwrap();
    println!("    eta(m) by bisection = {e:.8} (C1: {eta:.8})");
    assert!((e - eta).abs() < 1e-6, "validation failed: eta(m)");
    // Simpson on a known integral
    let s = simpson(&|x| 1.0 / x, 1.0, std::f64::consts::E, 2000);
    assert!((s - 1.0).abs() < 1e-10, "validation failed: quadrature");
    println!("    quadrature: int_1^e dx/x = {s:.12} (exact 1)");
    println!("    VALIDATION PASSED");

    // ---------- Part E ----------
    // g = 1/theta, j = 200: H2 with b0 = 0.01 needs theta >= W/b0 = 100 (4 pi j + 3 pi).
    let j = 200.0;
    let w = 4.0 * PI * j + 3.0 * PI;
    let start = 100.0 * w + 2.0 * PI * j + PI + 10.0;
    engine("g = 1/theta", &g1, j, 0.01, start, 1.5e6, 400_000);
    // a spiral whose pitch oscillates by a factor of about 13 within every 7 turns
    let g2 = |u: f64| 1.0 / (u + 6.0 * (u / 7.0).sin());
    engine("g = 1/(theta + 6 sin(theta/7))", &g2, j, 0.01, start + 50.0, 1.5e6, 400_000);
    // g = exp(-sqrt(theta)): Liouville regular (int g finite), pitch 1/(4 sqrt(theta)) -> 0.
    // g underflows in f64 on the range, so each F(m) is computed with g rescaled by 1/g(m)
    // (the equations (S), (D) are homogeneous in g; a square stays a square under scaling).
    {
        println!("\n[E'] g = exp(-sqrt(theta)), pattern j = 200, b0 = 0.01, rescaled locally   (floating point, unconfirmed)");
        let j = 200.0;
        let etastar = 0.01f64.asin();
        let fl = |m: f64| {
            let gm = move |u: f64| (-(u.sqrt() - m.sqrt())).exp();
            f_of(&gm, m, j, etastar)
        };
        // H2 holds from Theta_j: 2 kappa W = log(1.01) with kappa = 1/(4 sqrt(theta))
        let sq = w / (2.0 * 1.01f64.ln());
        let th = sq * sq;
        println!("    Theta_j about {th:.4e} (pitch there {:.3e}; c0 = b0^2/40 = 2.5e-6)", 1.0 / (4.0 * sq));
        let (lo, hi) = (th + 2.0 * PI * j + PI + 10.0, 8.0 * th);
        println!("    F(M0)/g(M0) = {:.3e} (Theorem E predicts negative values near M0), F/g at 8 Theta_j = {:.3e}", fl(lo), fl(hi));
        let (mut a, mut b) = (lo, hi);
        if fl(a) * fl(b) < 0.0 {
            let fa = fl(a);
            for _ in 0..70 {
                let c = 0.5 * (a + b);
                if fl(c) * fa > 0.0 { a = c } else { b = c }
            }
            let m0 = 0.5 * (a + b);
            let gm = move |u: f64| (-(u.sqrt() - m0.sqrt())).exp();
            let e0 = eta_of(&gm, m0, j, etastar).unwrap();
            let (u0, u2, p1, p3, ps, pd) = pattern(&gm, m0, e0, j);
            let (side, def) = square_defect([pt(&gm, u0), pt(&gm, p1), pt(&gm, u2), pt(&gm, p3)]);
            println!("    zero of F: m = {m0:.3}, eta = {e0:.8}; psi3 - m, u2 - m, u0 - m, psi1 - m = {:.6}, {:.6}, {:.6}, {:.6}", p3 - m0, u2 - m0, u0 - m0, p1 - m0);
            println!("      Psi_S = {ps:.2e}, Psi_D = {pd:.2e} (g rescaled to g(m) = 1); side/r(m) = {side:.6e}, max relative defect = {def:.2e}");
            println!("      (differences of parameters near 6e10 carry an absolute rounding error of about 1e-5)");
        } else {
            println!("    no sign change between M0 and 8 Theta_j");
        }
    }

    // ---------- Part G ----------
    junction(0.002, 0.001, 4.0, 6.0, 0.06, 0.09);
    junction(0.0002, 0.0001, 40.0, 60.0, 0.06, 0.09);
}
