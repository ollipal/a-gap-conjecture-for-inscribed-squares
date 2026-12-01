//! rankcheck: brute-force check of the transversality lemma ("Lemma T") of
//! drafts/density-parity.md, Section 1.1.
//!
//! Claim tested: for an n-gon (n >= 5), every combinatorial type of four corners
//! x_1..x_4 (each either in a side, with a free parameter, or at a vertex), and a
//! configuration X with distinct corners, no three on a line, the derivative of
//!   (free side parameters, vertex coordinates) -> F(X),
//!   F = (d12^2 - d23^2, d23^2 - d34^2, d13^2 - d24^2),
//! is onto R^3; and at a square the derivative of H = (F, d34^2 - d41^2) is onto R^4.
//!
//! Method: EXACT arithmetic in the prime field F_p, p = 2^61 - 1. The statement is
//! algebraic (ranks of matrices whose entries are polynomials in the data), so it is
//! evaluated at random F_p-points: exact zeros of F (isosceles trapezoids with three
//! equal sides, from a rational parametrisation; both the convex and the crossed kind
//! and both signs of delta occur, F_p having no order), arbitrary configurations, and
//! squares. For each type a polygon through the corners with that type is built with
//! random remaining data. Inequalities of the real problem (side parameters in (0,1),
//! simplicity of the polygon) are NOT imposed: the lemma's proof does not use them, so
//! this tests a superset. A full rank found at a random F_p-point shows that the rank
//! is full at the generic point of the family over Q; it does not prove the lemma at
//! every real point (the written proof does that). No floating point is used.
//!
//! Validation printed first: Lemma 0.2 (rank of dF and dH in the plane), the zero
//! property of the generated trapezoids, and the expected rank deficiency of the
//! weight matrix C in type (2,2) and nowhere else.
//!
//! Usage: rankcheck [samples_per_type]      (default 3)

const P: u64 = (1u64 << 61) - 1;

fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
fn sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P - b }
}
fn mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % P as u128) as u64
}
fn pw(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 { r = mul(r, a); }
        a = mul(a, a);
        e >>= 1;
    }
    r
}
fn inv(a: u64) -> u64 {
    assert!(a != 0, "division by zero in F_p");
    pw(a, P - 2)
}
fn neg(a: u64) -> u64 { sub(0, a) }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> u64 { self.next() % P }
    fn nz(&mut self) -> u64 {
        loop { let x = self.f(); if x != 0 { return x; } }
    }
}

type V = [u64; 2];
fn vadd(a: V, b: V) -> V { [add(a[0], b[0]), add(a[1], b[1])] }
fn vsub(a: V, b: V) -> V { [sub(a[0], b[0]), sub(a[1], b[1])] }
fn vsc(k: u64, a: V) -> V { [mul(k, a[0]), mul(k, a[1])] }
fn dot(a: V, b: V) -> u64 { add(mul(a[0], b[0]), mul(a[1], b[1])) }
fn cross(a: V, b: V) -> u64 { sub(mul(a[0], b[1]), mul(a[1], b[0])) }
fn d2(a: V, b: V) -> u64 { let d = vsub(a, b); dot(d, d) }

fn in_o(x: &[V; 4]) -> bool {
    for i in 0..4 { for j in i + 1..4 { if x[i] == x[j] { return false; } } }
    for i in 0..4 { for j in i + 1..4 { for k in j + 1..4 {
        if cross(vsub(x[j], x[i]), vsub(x[k], x[i])) == 0 { return false; }
    } } }
    true
}

/// A random similarity of the plane over F_p.
fn similarity(rng: &mut Rng) -> impl Fn(V) -> V {
    let (c, s) = loop {
        let u = rng.f();
        let den = add(1, mul(u, u));
        if den == 0 { continue; }
        let di = inv(den);
        break (mul(sub(1, mul(u, u)), di), mul(mul(2, u), di));
    };
    let rho = rng.nz();
    let t = [rng.f(), rng.f()];
    move |p: V| {
        let q = [sub(mul(c, p[0]), mul(s, p[1])), add(mul(s, p[0]), mul(c, p[1]))];
        vadd(vsc(rho, q), t)
    }
}

/// An exact zero of F: isosceles trapezoid with d12 = d23 = d34.
fn trapezoid(rng: &mut Rng) -> [V; 4] {
    loop {
        let k = rng.nz();
        let t = rng.f();
        let den = add(1, mul(t, t));
        if den == 0 { continue; }
        let di = inv(den);
        let two_k = mul(2, k);
        let q = mul(mul(two_k, sub(1, mul(t, t))), di);
        let h = mul(mul(two_k, mul(2, t)), di);
        let sim = similarity(rng);
        let x = [
            sim([neg(add(k, q)), h]),
            sim([neg(k), 0]),
            sim([k, 0]),
            sim([add(k, q), h]),
        ];
        if in_o(&x) { return x; }
    }
}
fn square(rng: &mut Rng) -> [V; 4] {
    let sim = similarity(rng);
    [sim([0, 0]), sim([1, 0]), sim([1, 1]), sim([0, 1])]
}
fn random_conf(rng: &mut Rng) -> [V; 4] {
    loop {
        let x = [[rng.f(), rng.f()], [rng.f(), rng.f()], [rng.f(), rng.f()], [rng.f(), rng.f()]];
        if in_o(&x) { return x; }
    }
}

/// Components as signed sums of squared distances: (+i,j) (-k,l), 0-based corners.
const COMP: [[(usize, usize); 2]; 4] = [
    [(0, 1), (1, 2)],
    [(1, 2), (2, 3)],
    [(0, 2), (1, 3)],
    [(2, 3), (3, 0)],
];
fn value(x: &[V; 4], c: usize) -> u64 {
    sub(d2(x[COMP[c][0].0], x[COMP[c][0].1]), d2(x[COMP[c][1].0], x[COMP[c][1].1]))
}
/// Gradient of component c with respect to corner i (a 2-vector).
fn grad(x: &[V; 4], c: usize, i: usize) -> V {
    let mut g = [0u64, 0u64];
    let (a, b) = COMP[c][0];
    let d = vsc(2, vsub(x[a], x[b]));
    if i == a { g = vadd(g, d); }
    if i == b { g = vsub(g, d); }
    let (a, b) = COMP[c][1];
    let d = vsc(2, vsub(x[a], x[b]));
    if i == a { g = vsub(g, d); }
    if i == b { g = vadd(g, d); }
    g
}

fn rank(mut m: Vec<Vec<u64>>) -> usize {
    let rows = m.len();
    if rows == 0 { return 0; }
    let cols = m[0].len();
    let mut r = 0;
    for c in 0..cols {
        if r == rows { break; }
        let mut piv = None;
        for i in r..rows { if m[i][c] != 0 { piv = Some(i); break; } }
        let Some(pi) = piv else { continue };
        m.swap(r, pi);
        let iv = inv(m[r][c]);
        for j in c..cols { m[r][j] = mul(m[r][j], iv); }
        for i in 0..rows {
            if i != r && m[i][c] != 0 {
                let f = m[i][c];
                for j in c..cols { m[i][j] = sub(m[i][j], mul(f, m[r][j])); }
            }
        }
        r += 1;
    }
    r
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Place { Side(usize), Vertex(usize) }

#[derive(Clone, Copy)]
struct Line { p: V, d: V }
fn meet(a: Line, b: Line) -> Option<V> {
    let den = cross(a.d, b.d);
    if den == 0 { return None; }
    let t = mul(cross(vsub(b.p, a.p), b.d), inv(den));
    Some(vadd(a.p, vsc(t, a.d)))
}

/// Structural feasibility of a type on configurations in O.
fn feasible(n: usize, ty: &[Place; 4]) -> bool {
    for m in 0..n {
        if ty.iter().filter(|&&p| p == Place::Vertex(m)).count() > 1 { return false; }
    }
    for k in 0..n {
        let on = ty.iter().filter(|&&p| {
            p == Place::Side(k) || p == Place::Vertex(k) || p == Place::Vertex((k + 1) % n)
        }).count();
        if on > 2 { return false; }
    }
    true
}

/// Is the type "(2,2)": two corners on each of two adjacent closed sides, none at the
/// shared vertex?
fn is_22(n: usize, ty: &[Place; 4]) -> bool {
    let on_closed = |k: usize| -> Vec<usize> {
        (0..4).filter(|&i| {
            ty[i] == Place::Side(k) || ty[i] == Place::Vertex(k) || ty[i] == Place::Vertex((k + 1) % n)
        }).collect()
    };
    for m in 0..n {
        let a = on_closed(m);
        let b = on_closed((m + 1) % n);
        let shared = (m + 1) % n;
        if a.len() == 2 && b.len() == 2
            && !ty.iter().any(|&p| p == Place::Vertex(shared))
            && a.iter().all(|i| !b.contains(i))
        {
            return true;
        }
    }
    false
}

/// Build an n-gon through the corners with the given type. Returns vertices and the
/// side parameters of the free corners (x = v_k + s (v_{k+1} - v_k)).
fn build(n: usize, ty: &[Place; 4], x: &[V; 4], rng: &mut Rng) -> Option<(Vec<V>, [Option<u64>; 4])> {
    let free_on = |k: usize| -> Vec<usize> { (0..4).filter(|&i| ty[i] == Place::Side(k)).collect() };
    let at = |m: usize| -> Option<usize> { (0..4).find(|&i| ty[i] == Place::Vertex(m)) };
    // fixed line of a side, if the corners on the closed side determine it
    let fixed_line = |k: usize| -> Option<Line> {
        let mut pts: Vec<V> = free_on(k).iter().map(|&i| x[i]).collect();
        if free_on(k).is_empty() { return None; }
        if let Some(i) = at(k) { pts.push(x[i]); }
        if let Some(i) = at((k + 1) % n) { pts.push(x[i]); }
        if pts.len() >= 2 { Some(Line { p: pts[0], d: vsub(pts[1], pts[0]) }) } else { None }
    };
    let j = (0..n).find(|&k| free_on(k).is_empty())?;
    let mut v: Vec<Option<V>> = vec![None; n];
    for step in 1..=n {
        let m = (j + step) % n;
        let prev = (m + n - 1) % n;
        if let Some(i) = at(m) { v[m] = Some(x[i]); continue; }
        let mut lines: Vec<Line> = Vec::new();
        // constraint from side prev = [v_prev, v_m]
        if step > 1 {
            if let Some(l) = fixed_line(prev) {
                lines.push(l);
            } else if free_on(prev).len() == 1 {
                let c = x[free_on(prev)[0]];
                let vp = v[prev]?;
                if vp == c { return None; }
                lines.push(Line { p: c, d: vsub(c, vp) });
            }
        }
        // constraint from side m = [v_m, v_{m+1}] (not for the last vertex, whose side j is free)
        if step < n {
            if let Some(l) = fixed_line(m) { lines.push(l); }
        }
        v[m] = Some(match lines.len() {
            0 => [rng.f(), rng.f()],
            1 => vadd(lines[0].p, vsc(rng.nz(), lines[0].d)),
            _ => meet(lines[0], lines[1])?,
        });
    }
    let v: Vec<V> = v.into_iter().map(|p| p.unwrap()).collect();
    let mut s = [None; 4];
    for i in 0..4 {
        match ty[i] {
            Place::Vertex(m) => { if v[m] != x[i] { return None; } }
            Place::Side(k) => {
                let a = v[k];
                let e = vsub(v[(k + 1) % n], a);
                if e == [0, 0] { return None; }
                let r = vsub(x[i], a);
                if cross(e, r) != 0 { return None; }
                let c = if e[0] != 0 { 0 } else { 1 };
                let si = mul(r[c], inv(e[c]));
                if si == 0 || si == 1 { return None; }
                s[i] = Some(si);
            }
        }
    }
    Some((v, s))
}

struct Ranks { total: usize, v_only: usize, c_rank: usize }

fn ranks(n: usize, ty: &[Place; 4], x: &[V; 4], v: &[V], s: &[Option<u64>; 4], ncomp: usize) -> Ranks {
    // weights c_{i,m}
    let mut w = vec![vec![0u64; n]; 4];
    for i in 0..4 {
        match ty[i] {
            Place::Vertex(m) => w[i][m] = 1,
            Place::Side(k) => { let si = s[i].unwrap(); w[i][k] = sub(1, si); w[i][(k + 1) % n] = si; }
        }
    }
    let mut full = Vec::new();
    let mut vonly = Vec::new();
    for c in 0..ncomp {
        let mut row = Vec::new();
        for i in 0..4 {
            if let Place::Side(k) = ty[i] {
                let e = vsub(v[(k + 1) % n], v[k]);
                row.push(dot(grad(x, c, i), e));
            }
        }
        let mut vr = Vec::new();
        for m in 0..n {
            let mut g = [0u64, 0u64];
            for i in 0..4 { g = vadd(g, vsc(w[i][m], grad(x, c, i))); }
            vr.push(g[0]);
            vr.push(g[1]);
        }
        row.extend(vr.iter().cloned());
        full.push(row);
        vonly.push(vr);
    }
    Ranks { total: rank(full), v_only: rank(vonly), c_rank: rank(w) }
}

fn main() {
    let samples: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(3);
    let mut rng = Rng(0x5EED_2026);
    println!("rankcheck: exact arithmetic in F_p, p = 2^61 - 1; {} samples per type and kind", samples);

    // ---- validation ----
    println!("\nVALIDATION");
    let mut ok = true;
    for _ in 0..200 {
        let x = trapezoid(&mut rng);
        for c in 0..3 { if value(&x, c) != 0 { ok = false; } }
        let q = square(&mut rng);
        for c in 0..4 { if value(&q, c) != 0 { ok = false; } }
    }
    println!("  generated trapezoids are zeros of F, squares are zeros of H: {}", if ok { "yes (200 each)" } else { "NO" });
    // Lemma 0.2: rank of dF (3 x 8) at configurations in O, of dH (4 x 8) at squares
    let plane_rank = |x: &[V; 4], nc: usize| -> usize {
        let mut m = Vec::new();
        for c in 0..nc {
            let mut row = Vec::new();
            for i in 0..4 { let g = grad(x, c, i); row.push(g[0]); row.push(g[1]); }
            m.push(row);
        }
        rank(m)
    };
    let (mut a3, mut b3, mut c4) = (0, 0, 0);
    for _ in 0..200 {
        if plane_rank(&trapezoid(&mut rng), 3) == 3 { a3 += 1; }
        if plane_rank(&random_conf(&mut rng), 3) == 3 { b3 += 1; }
        if plane_rank(&square(&mut rng), 4) == 4 { c4 += 1; }
    }
    println!("  Lemma 0.2: rank dF = 3 at trapezoids {}/200, at arbitrary configurations in O {}/200; rank dH = 4 at squares {}/200", a3, b3, c4);
    // gradient check by exact finite differences: F is quadratic, so
    // F(x + t e) - F(x - t e) = 2 t dF(e) exactly.
    let mut gok = true;
    for _ in 0..50 {
        let x = random_conf(&mut rng);
        for c in 0..4 { for i in 0..4 { for k in 0..2 {
            let t = rng.nz();
            let mut xp = x; let mut xm = x;
            xp[i][k] = add(xp[i][k], t);
            xm[i][k] = sub(xm[i][k], t);
            let lhs = sub(value(&xp, c), value(&xm, c));
            let rhs = mul(mul(2, t), grad(&x, c, i)[k]);
            if lhs != rhs { gok = false; }
        } } }
    }
    println!("  gradients agree with exact central differences: {}", if gok { "yes" } else { "NO" });

    // ---- main scan ----
    for &n in &[5usize, 6, 7] {
        let mut n_types = 0usize;
        let mut n_feasible = 0usize;
        let mut n_22 = 0usize;
        let mut built = [0usize; 3];
        let mut unbuilt = [0usize; 3];
        let mut deficient: Vec<String> = Vec::new();
        let mut hist = [[0usize; 5]; 3];
        let mut vonly_def_not22 = 0usize;
        let mut vonly_def_22 = 0usize;
        let mut crank_mismatch = 0usize;
        let mut c_low_22 = 0usize;
        let total = (2 * n).pow(4);
        for code in 0..total {
            let mut ty = [Place::Side(0); 4];
            let mut cc = code;
            for i in 0..4 {
                let d = cc % (2 * n);
                cc /= 2 * n;
                ty[i] = if d < n { Place::Side(d) } else { Place::Vertex(d - n) };
            }
            n_types += 1;
            if !feasible(n, &ty) { continue; }
            n_feasible += 1;
            let t22 = is_22(n, &ty);
            if t22 { n_22 += 1; }
            for kind in 0..3 {
                let ncomp = if kind == 2 { 4 } else { 3 };
                let mut got = false;
                for _ in 0..samples {
                    let mut res = None;
                    for _try in 0..8 {
                        let x = match kind { 0 => trapezoid(&mut rng), 1 => random_conf(&mut rng), _ => square(&mut rng) };
                        if let Some((v, s)) = build(n, &ty, &x, &mut rng) { res = Some((x, v, s)); break; }
                    }
                    let Some((x, v, s)) = res else { continue };
                    got = true;
                    let r = ranks(n, &ty, &x, &v, &s, ncomp);
                    hist[kind][r.total] += 1;
                    if r.total < ncomp && deficient.len() < 20 {
                        deficient.push(format!("kind {} type {:?} rank {}", kind, ty, r.total));
                    }
                    if kind == 0 {
                        if (r.c_rank < 4) != t22 { crank_mismatch += 1; }
                        if r.c_rank < 4 && t22 { c_low_22 += 1; }
                        if r.v_only < 3 { if t22 { vonly_def_22 += 1; } else { vonly_def_not22 += 1; } }
                    }
                }
                if got { built[kind] += 1; } else { unbuilt[kind] += 1; }
            }
        }
        println!("\nn = {}: types {}, feasible on O (no vertex with two corners, no closed side with three) {}, of type (2,2): {}", n, n_types, n_feasible, n_22);
        let names = ["F at trapezoid zeros", "F at arbitrary X in O", "H at squares"];
        for kind in 0..3 {
            let need = if kind == 2 { 4 } else { 3 };
            println!("  {:<24} types realised {} (not realised {}); rank histogram 0..4 = {:?}; full rank = {}: {}",
                names[kind], built[kind], unbuilt[kind], hist[kind], need,
                if hist[kind][..need].iter().sum::<usize>() == 0 { "ALL" } else { "NOT ALL" });
        }
        println!("  weight matrix C: rank < 4 exactly in type (2,2)? mismatches {} (samples with rank C < 4 in type (2,2): {})", crank_mismatch, c_low_22);
        println!("  rank with vertex variations only < 3 (at trapezoid zeros): in type (2,2) {} samples, elsewhere {} samples", vonly_def_22, vonly_def_not22);
        for d in &deficient { println!("  DEFICIENT: {}", d); }
    }
}
