//! leangen: emits Lean 4 statements, with proofs by a uniform tactic, of the polynomial sign
//! conditions that say a hub polygon of a one-parameter family is simple for every real
//! m >= m0 (the test of `hubproof`, item 1): for every pair of non-adjacent sides, the two ends
//! of one lie strictly on one side of the line of the other; and no corner is straight.
//!
//! usage: leangen <data file> <m0> <prefix> <module name>   (Lean source on stdout)
//!        leangen <data file> <m0> <prefix> <module name> simple <data module>
//!          (the polygon as a closed curve and its injectivity, from the lemmas of the data module)
//!        leangen <data file> <m0> <prefix> <module name> square <simple module> e0,e1,e2,e3 k:v,...
//!          (the inscribed square on the four sides as rational functions of m, the bound of the
//!          inradius by half the height, and the distances from corner k of the square to corner v)
//!
//! Corner i of the family is m*(x_i, y_i) + (dx_i, dy_i), integers read from the data file.
//! Each orientation determinant is a polynomial of degree at most 2 in m with integer
//! coefficients; with m = m0 + t it is c0 + c1 t + c2 t^2, and the program emits a lemma only
//! when c0 != 0 and c1, c2 have the sign of c0 or vanish (then the sign on t >= 0 is evident,
//! and Lean proves it by `nlinarith`).  Pairs for which neither test has this form are listed
//! on stderr and the program exits with status 1.
use std::env;
use std::fs;

type P = Vec<i128>; // coefficients, low degree first
fn trim(mut p: P) -> P { while p.last().map_or(false, |c| *c == 0) { p.pop(); } p }
fn add(a: &P, b: &P) -> P { let n = a.len().max(b.len()); trim((0..n).map(|i| a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0)).collect()) }
fn neg(a: &P) -> P { a.iter().map(|c| -c).collect() }
fn sub(a: &P, b: &P) -> P { add(a, &neg(b)) }
fn mul(a: &P, b: &P) -> P {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![0i128; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y } }
    trim(r)
}
/// coefficients of p(m0 + t) in t
fn shift(p: &P, m0: i128) -> P {
    let mut r: P = vec![];
    for c in p.iter().rev() { r = add(&mul(&r, &vec![m0, 1]), &trim(vec![*c])) }
    r
}
type V = (P, P);
fn orient(p: &V, r: &V, s: &V) -> P {
    let (ax, ay) = (sub(&r.0, &p.0), sub(&r.1, &p.1));
    let (bx, by) = (sub(&s.0, &p.0), sub(&s.1, &p.1));
    sub(&mul(&ax, &by), &mul(&ay, &bx))
}
/// Some(+1) / Some(-1) if the sign on [m0, infinity) is evident from the shifted coefficients
fn evident(p: &P, m0: i128) -> Option<i32> {
    let s = shift(p, m0);
    if s.is_empty() || s[0] == 0 { return None }
    let sg = if s[0] > 0 { 1 } else { -1 };
    if s.iter().all(|c| *c == 0 || (*c > 0) == (sg > 0)) { Some(sg) } else { None }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    if a.len() < 5 { eprintln!("usage: leangen <data file> <m0> <prefix> <module name>"); std::process::exit(2) }
    let m0: i128 = a[2].parse().expect("m0");
    let pre = &a[3];
    let text = fs::read_to_string(&a[1]).expect("data file");
    let mut rows: Vec<[i128; 4]> = vec![];
    for line in text.lines() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        let v: Vec<i128> = l.split_whitespace().map(|x| x.parse().expect("integer")).collect();
        rows.push([v[0], v[1], v[2], v[3]]);
    }
    let n = rows.len();
    let vs: Vec<V> = rows.iter().map(|r| (trim(vec![r[2], r[0]]), trim(vec![r[3], r[1]]))).collect();
    let lin = |c: i128, d: i128| -> String {
        let cm = if c == 0 { String::new() } else { format!("({}) * m", c) };
        if c == 0 { format!("({})", d) } else { format!("{} + ({})", cm, d) }
    };
    if a.len() >= 9 && a[5] == "square" {
        // third mode: the inscribed square on four given sides, as rational functions of m
        // (usage: leangen <data> <m0> <prefix> <module> square <simple module> e0,e1,e2,e3 k:v,k:v,...)
        // b_k = v_{e_k} + p_k (v_{e_k+1} - v_{e_k}),  b0 + b2 = b1 + b3,  b2 - b1 = i (b1 - b0);
        // p_k = N_k / D by Cramer's rule.  For each pair k:v the inequality
        // W^2 D^2 <= 4 |D (v_v - v_{e_k}) - N_k (v_{e_k+1} - v_{e_k})|^2, W = height of the polygon.
        let es: Vec<usize> = a[7].split(',').map(|x| x.parse().expect("side")).collect();
        let fars: Vec<(usize, usize)> = a[8].split(',').map(|x| { let mut it = x.split(':'); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) }).collect();
        let d: Vec<V> = es.iter().map(|&e| (sub(&vs[(e + 1) % n].0, &vs[e].0), sub(&vs[(e + 1) % n].1, &vs[e].1))).collect();
        let b: Vec<&V> = es.iter().map(|&e| &vs[e]).collect();
        let z: P = vec![];
        let rows4: Vec<[P; 5]> = vec![
            [d[0].0.clone(), neg(&d[1].0), d[2].0.clone(), neg(&d[3].0), neg(&sub(&add(&b[0].0, &b[2].0), &add(&b[1].0, &b[3].0)))],
            [d[0].1.clone(), neg(&d[1].1), d[2].1.clone(), neg(&d[3].1), neg(&sub(&add(&b[0].1, &b[2].1), &add(&b[1].1, &b[3].1)))],
            [neg(&d[0].1), sub(&d[1].1, &d[1].0), d[2].0.clone(), z.clone(), neg(&sub(&add(&b[2].0, &b[1].1), &add(&b[1].0, &b[0].1)))],
            [d[0].0.clone(), neg(&add(&d[1].1, &d[1].0)), d[2].1.clone(), z.clone(), neg(&sub(&add(&b[2].1, &b[0].0), &add(&b[1].1, &b[1].0)))],
        ];
        fn det(mx: &Vec<Vec<P>>) -> P {
            let k = mx.len();
            if k == 1 { return mx[0][0].clone() }
            let mut r: P = vec![];
            for c in 0..k {
                let minor: Vec<Vec<P>> = (1..k).map(|i| (0..k).filter(|j| *j != c).map(|j| mx[i][j].clone()).collect()).collect();
                let t = mul(&mx[0][c], &det(&minor));
                r = if c % 2 == 0 { add(&r, &t) } else { sub(&r, &t) };
            }
            r
        }
        let base: Vec<Vec<P>> = rows4.iter().map(|r| r[..4].to_vec()).collect();
        let dd = det(&base);
        let nn: Vec<P> = (0..4).map(|k| { let mut mx = base.clone(); for i in 0..4 { mx[i][k] = rows4[i][4].clone() } det(&mx) }).collect();
        let ps = |p: &P| -> String {
            if p.is_empty() { return "0".into() }
            p.iter().enumerate().filter(|(_, c)| **c != 0).map(|(k, c)| match k { 0 => format!("({})", c), 1 => format!("({}) * m", c), _ => format!("({}) * m ^ {}", c, k) }).collect::<Vec<_>>().join(" + ")
        };
        let sign_of = |p: &P, what: &str| -> i32 { match evident(p, m0) { Some(s) => s, None => { eprintln!("{}: sign not evident after the shift: {:?}", what, shift(p, m0)); std::process::exit(1) } } };
        let hints = |deg: usize| -> String { let mut h = vec!["ht".to_string()]; for k in 2..=deg { h.push(format!("pow_nonneg ht {}", k)) } h.join(", ") };
        let sd = sign_of(&dd, "determinant");
        // height: lowest and highest corner on [m0, infinity)
        let ys: Vec<&P> = vs.iter().map(|v| &v.1).collect();
        let nonneg = |p: &P| -> bool { shift(p, m0).iter().all(|c| *c >= 0) };
        let lo = (0..n).find(|&j| (0..n).all(|i| nonneg(&sub(ys[i], ys[j])))).expect("lowest corner");
        let hi = (0..n).find(|&j| (0..n).all(|i| nonneg(&sub(ys[j], ys[i])))).expect("highest corner");
        let w = sub(ys[hi], ys[lo]);
        let allxy: String = (0..n).map(|i| format!("{p}x{i}, {p}y{i}", p = pre, i = i)).collect::<Vec<_>>().join(", ");
        println!("import Gap.{}\n", a[6]);
        println!("/-!\n# {}: the inscribed square of the family `{}` on the sides {:?}\n", a[4], a[1].rsplit('/').next().unwrap(), es);
        println!("Generated by `leangen` (mode `square`); do not edit.  The corner on side `e_k` is");
        println!("`{p}b k m = v_(e_k) + {p}p k m • (v_(e_k+1) - v_(e_k))` with `{p}p k m = {p}N k m / {p}D m` (Cramer's rule", p = pre);
        println!("for `b₀ + b₂ = b₁ + b₃`, `b₂ - b₁ = i (b₁ - b₀)`).  For every real `m ≥ {}`: `{p}D m ≠ 0`, `0 < {p}p k m < 1`,", m0, p = pre);
        println!("the four points form a square (`{p}_square`), the inradius of the curve is at most `{p}W m / 2`", p = pre);
        println!("(half the height), and `{p}_dist_k_v`: corner `v` of the polygon is at distance at least `{p}W m / 2`", p = pre);
        println!("from the corner `k` of the square.\n-/\n");
        println!("set_option linter.unusedSimpArgs false\nset_option linter.unnecessarySeqFocus false\n");
        println!("open Set\n\nnamespace Gap\n");
        println!("/-- The determinant of the system. -/\ndef {}D (m : ℝ) : ℝ := {}", pre, ps(&dd));
        for k in 0..4 { println!("/-- Numerator of the parameter of corner {} of the square. -/\ndef {}N{} (m : ℝ) : ℝ := {}", k, pre, k, ps(&nn[k])) }
        println!("/-- The height of the polygon (corner {} minus corner {}). -/\ndef {}W (m : ℝ) : ℝ := {}\n", hi, lo, pre, ps(&w));
        let dg = dd.len().max(nn.iter().map(|p| p.len()).max().unwrap());
        println!("theorem {p}D_sign (m : ℝ) (hm : {m0} ≤ m) : {rel} := by", p = pre, m0 = m0, rel = if sd > 0 { format!("0 < {}D m", pre) } else { format!("{}D m < 0", pre) });
        println!("  have ht : 0 ≤ m - {} := by linarith\n  simp only [{}D]\n  nlinarith [{}]\n", m0, pre, hints(dg));
        println!("theorem {p}D_ne (m : ℝ) (hm : {m0} ≤ m) : {p}D m ≠ 0 := ({p}D_sign m hm){s}\n", p = pre, m0 = m0, s = if sd > 0 { ".ne'" } else { ".ne" });
        for k in 0..4 {
            // 0 < N/D < 1  <=>  N and D - N have the sign of D
            let s1 = sign_of(&nn[k], "numerator");
            let s2 = sign_of(&sub(&dd, &nn[k]), "determinant minus numerator");
            if s1 != sd || s2 != sd { eprintln!("corner {}: parameter not in (0,1)", k); std::process::exit(1) }
            println!("/-- Parameter on side {} of corner {} of the square. -/\nnoncomputable def {p}p{k} (m : ℝ) : ℝ := {p}N{k} m / {p}D m\n", es[k], k, p = pre, k = k);
            println!("theorem {p}p{k}_mem (m : ℝ) (hm : {m0} ≤ m) : 0 < {p}p{k} m ∧ {p}p{k} m < 1 := by", p = pre, k = k, m0 = m0);
            println!("  have ht : 0 ≤ m - {} := by linarith", m0);
            println!("  have hD := {}D_sign m hm", pre);
            if sd < 0 {
                println!("  have h1 : {p}N{k} m < 0 := by\n    simp only [{p}N{k}]\n    nlinarith [{h}]", p = pre, k = k, h = hints(dg));
                println!("  have h2 : {p}D m < {p}N{k} m := by\n    simp only [{p}N{k}, {p}D]\n    nlinarith [{h}]", p = pre, k = k, h = hints(dg));
                println!("  unfold {p}p{k}\n  exact ⟨div_pos_of_neg_of_neg h1 hD, (div_lt_one_of_neg hD).mpr h2⟩\n", p = pre, k = k);
            } else {
                println!("  have h1 : 0 < {p}N{k} m := by\n    simp only [{p}N{k}]\n    nlinarith [{h}]", p = pre, k = k, h = hints(dg));
                println!("  have h2 : {p}N{k} m < {p}D m := by\n    simp only [{p}N{k}, {p}D]\n    nlinarith [{h}]", p = pre, k = k, h = hints(dg));
                println!("  unfold {p}p{k}\n  exact ⟨div_pos h1 hD, (div_lt_one hD).mpr h2⟩\n", p = pre, k = k);
            }
            println!("/-- Corner {k} of the square, on side {e}. -/\nnoncomputable def {p}b{k} (m : ℝ) : ℂ :=\n  ((1 - {p}p{k} m : ℝ) : ℂ) * {p}v m {e} + (({p}p{k} m : ℝ) : ℂ) * {p}v m {e1}\n", p = pre, k = k, e = es[k], e1 = (es[k] + 1) % n);
        }
        println!("/-- **The four points form a square**, positively oriented. -/");
        println!("theorem {p}_square (m : ℝ) (hm : {m0} ≤ m) :\n    {p}b2 m - {p}b1 m = Complex.I * ({p}b1 m - {p}b0 m) ∧\n    {p}b3 m - {p}b2 m = Complex.I * ({p}b2 m - {p}b1 m) := by", p = pre, m0 = m0);
        println!("  have hD := {}D_ne m hm", pre);
        println!("  constructor <;> apply Complex.ext <;>");
        println!("  · simp only [{p}b0, {p}b1, {p}b2, {p}b3, {p}v, {p}p0, {p}p1, {p}p2, {p}p3, Complex.sub_re, Complex.sub_im,\n      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,\n      Complex.I_re, Complex.I_im, {xy}]", p = pre, xy = allxy);
        println!("    field_simp\n    simp only [{p}D, {p}N0, {p}N1, {p}N2, {p}N3]\n    ring\n", p = pre);
        println!("/-- The corners lie in the strip between corner {} and corner {}. -/", lo, hi);
        println!("theorem {p}v_im (m : ℝ) (hm : {m0} ≤ m) :\n    ∀ i < {n}, {p}y{lo} m ≤ ({p}v m i).im ∧ ({p}v m i).im ≤ {p}y{hi} m := by", p = pre, m0 = m0, n = n, lo = lo, hi = hi);
        println!("  intro i hi\n  interval_cases i <;> simp only [{p}v, {xy}] <;> constructor <;> linarith\n", p = pre, xy = allxy);
        println!("/-- **The inradius is at most half the height.** -/");
        println!("theorem {p}_inradius_le (m : ℝ) (hm : {m0} ≤ m) : inradius ({p}curve m) ≤ {p}W m / 2 := by", p = pre, m0 = m0);
        println!("  have := inradius_le_half_height (φ := {p}curve m) (lo := {p}y{lo} m) (hi := {p}y{hi} m)\n    (polyParam_im_mem (by norm_num) _ ({p}v_im m hm))", p = pre, lo = lo, hi = hi);
        println!("  simp only [{p}W, {p}y{lo}, {p}y{hi}] at this ⊢\n  linarith\n", p = pre, lo = lo, hi = hi);
        for (k, v) in &fars {
            let e = es[*k]; let e1 = (e + 1) % n;
            let ax = sub(&mul(&dd, &sub(&vs[*v].0, &vs[e].0)), &mul(&nn[*k], &sub(&vs[e1].0, &vs[e].0)));
            let ay = sub(&mul(&dd, &sub(&vs[*v].1, &vs[e].1)), &mul(&nn[*k], &sub(&vs[e1].1, &vs[e].1)));
            let lhs = mul(&mul(&w, &w), &mul(&dd, &dd));
            let rhs = mul(&vec![4], &add(&mul(&ax, &ax), &mul(&ay, &ay)));
            let diff = sub(&rhs, &lhs);
            let sh = shift(&diff, m0);
            // a negative coefficient c_j between two positive ones with c_j^2 <= 4 c_(j-1) c_(j+1) is
            // absorbed by the square c_(j+1) t^(j-1) (t - alpha)^2, alpha = -c_j / (2 c_(j+1))
            let mut extra: Vec<String> = vec![];
            for j in 0..sh.len() {
                if sh[j] >= 0 { continue }
                let ok = j >= 1 && j + 1 < sh.len() && sh[j - 1] > 0 && sh[j + 1] > 0 && sh[j] * sh[j] <= 4 * sh[j - 1] * sh[j + 1]
                    && (j < 2 || sh[j - 2] >= 0) && (j + 2 >= sh.len() || sh[j + 2] >= 0);
                if !ok { eprintln!("far {}:{}: coefficients after the shift not handled: {:?}", k, v, sh); std::process::exit(1) }
                extra.push(format!("mul_nonneg (pow_nonneg ht {}) (sq_nonneg (m - {} - (({}) / ({}) : ℝ)))", j - 1, m0, -sh[j], 2 * sh[j + 1]));
            }
            let fx = format!("{p}D m * ({p}x{v} m - {p}x{e} m) - {p}N{k} m * ({p}x{e1} m - {p}x{e} m)", p = pre, v = v, e = e, e1 = e1, k = k);
            let fy = format!("{p}D m * ({p}y{v} m - {p}y{e} m) - {p}N{k} m * ({p}y{e1} m - {p}y{e} m)", p = pre, v = v, e = e, e1 = e1, k = k);
            println!("theorem {p}_far_{k}_{v} (m : ℝ) (hm : {m0} ≤ m) :\n    {p}W m ^ 2 * {p}D m ^ 2 ≤ 4 * (({fx}) ^ 2 +\n      ({fy}) ^ 2) := by", p = pre, k = k, v = v, m0 = m0, fx = fx, fy = fy);
            println!("  have ht : 0 ≤ m - {} := by linarith", m0);
            println!("  simp only [{p}W, {p}D, {p}N{k}, {p}x{v}, {p}y{v}, {p}x{e}, {p}y{e}, {p}x{e1}, {p}y{e1}]", p = pre, k = k, v = v, e = e, e1 = e1);
            let mut hs = hints(diff.len().max(2) - 1);
            for e in &extra { hs.push_str(", "); hs.push_str(e) }
            println!("  nlinarith [{}]\n", hs);
            println!("/-- Corner {v} of the polygon is at distance at least half the height from corner {k} of the square. -/", v = v, k = k);
            println!("theorem {p}_dist_{k}_{v} (m : ℝ) (hm : {m0} ≤ m) : {p}W m / 2 ≤ ‖{p}v m {v} - {p}b{k} m‖ := by", p = pre, k = k, v = v, m0 = m0);
            println!("  have hD := {p}D_ne m hm\n  have key := {p}_far_{k}_{v} m hm", p = pre, k = k, v = v);
            println!("  have hre : ({p}v m {v} - {p}b{k} m).re = ({fx}) / {p}D m := by", p = pre, k = k, v = v, fx = fx);
            println!("    simp only [{p}b{k}, {p}v, {p}p{k}, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,\n      Complex.ofReal_im]\n    field_simp\n    ring", p = pre, k = k);
            println!("  have him : ({p}v m {v} - {p}b{k} m).im = ({fy}) / {p}D m := by", p = pre, k = k, v = v, fy = fy);
            println!("    simp only [{p}b{k}, {p}v, {p}p{k}, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,\n      Complex.ofReal_im]\n    field_simp\n    ring", p = pre, k = k);
            println!("  apply le_norm_of_sq_le\n  have h2 : 0 < {p}D m ^ 2 := by positivity\n  rw [hre, him, div_pow, div_pow, div_pow, ← add_div, div_le_div_iff₀ (by norm_num) h2]\n  nlinarith [key]\n", p = pre);
        }
        println!("end Gap");
        return;
    }
    if a.len() >= 7 && a[5] == "simple" {
        // second mode: the polygon as a closed curve, and its injectivity from the lemmas of
        // the data module (usage: leangen <data> <m0> <prefix> <module> simple <data module>)
        let ne = |k: usize| -> String {
            let o = orient(&vs[(k + n - 1) % n], &vs[k], &vs[(k + 1) % n]);
            match evident(&o, m0) {
                Some(sg) => format!("({}_turn_{} m hm){}", pre, k, if sg > 0 { ".ne'" } else { ".ne" }),
                None => { eprintln!("corner {}: sign not evident", k); std::process::exit(1) }
            }
        };
        println!("import Gap.PolygonSimple\nimport Gap.{}\n", a[6]);
        println!("/-!\n# {}: the polygon of the family `{}` as a simple closed curve\n", a[4], a[1].rsplit('/').next().unwrap());
        println!("Generated by `leangen` (mode `simple`); do not edit.  `{pre}v m i` is corner `i` as a complex", pre = pre);
        println!("number, `{pre}curve m` the closed curve `polyParam {n} ({pre}v m)`; `{pre}curve_injOn`: it is", pre = pre, n = n);
        println!("injective on `[0, 1)` for every real `m ≥ {}`, from the {} lemmas of `Gap.{}`.\n-/\n", m0, n * (n - 3) / 2 + n, a[6]);
        println!("namespace Gap\n");
        println!("/-- The corners as complex numbers (`0` beyond index {}). -/", n - 1);
        println!("noncomputable def {}v (m : ℝ) : ℕ → ℂ", pre);
        for i in 0..n { println!("  | {i} => ⟨{p}x{i} m, {p}y{i} m⟩", i = i, p = pre) }
        println!("  | _ => 0\n");
        println!("/-- The polygon as a closed curve of period 1. -/");
        println!("noncomputable def {p}curve (m : ℝ) : ℝ → ℂ := polyParam {n} ({p}v m)\n", p = pre, n = n);
        println!("/-- Consecutive corners are distinct. -/");
        println!("theorem {p}_corner_ne (m : ℝ) (hm : {m0} ≤ m) :\n    ∀ i < {n}, {p}v m i ≠ {p}v m ((i + 1) % {n}) := by", p = pre, m0 = m0, n = n);
        println!("  intro i hi\n  interval_cases i");
        for i in 0..n { println!("  · exact ne_of_turn {}", ne(i)) }
        println!();
        println!("/-- Two different half-open sides do not meet. -/");
        println!("theorem {p}_sides_disjoint (m : ℝ) (hm : {m0} ≤ m) :\n    ∀ i < {n}, ∀ j < {n}, i < j → ∀ t t' : ℝ, 0 ≤ t → t < 1 → 0 ≤ t' → t' < 1 →\n      ((1 - t : ℝ) : ℂ) * {p}v m i + ((t : ℝ) : ℂ) * {p}v m ((i + 1) % {n}) ≠\n        ((1 - t' : ℝ) : ℂ) * {p}v m j + ((t' : ℝ) : ℂ) * {p}v m ((j + 1) % {n}) := by", p = pre, m0 = m0, n = n);
        println!("  intro i hi j hj hij t t' h0 h1 h0' h1'\n  interval_cases i");
        for i in 0..n {
            if i == n - 1 { println!("  · omega"); continue }
            println!("  · interval_cases j");
            for j in (i + 1)..n {
                if j == i + 1 { println!("    · exact seg_ne_of_turn {} h1", ne(j)) }
                else if (j + 1) % n == i { println!("    · exact (seg_ne_of_turn {} h1').symm", ne(i)) }
                else { println!("    · exact seg_ne_of_sepTest ({}_sep_{}_{} m hm) h0 h1.le h0' h1'.le", pre, i, j) }
            }
        }
        println!();
        println!("/-- **The polygon is a simple closed curve**: `{p}curve m` is injective on `[0, 1)`. -/", p = pre);
        println!("theorem {p}curve_injOn (m : ℝ) (hm : {m0} ≤ m) : Set.InjOn ({p}curve m) (Set.Ico 0 1) :=\n  polyParam_injOn (by norm_num) _ ({p}_corner_ne m hm) ({p}_sides_disjoint m hm)\n", p = pre, m0 = m0);
        println!("end Gap");
        return;
    }
    println!("import Mathlib\n");
    println!("/-!\n# {}: the corners of the family `{}` and the sign conditions for simplicity\n", a[4], a[1].rsplit('/').next().unwrap());
    println!("Generated by `leangen` (`rust/src/bin/leangen.rs`) from the data file; do not edit.");
    println!("Corner `i` is `({pre}x i m, {pre}y i m)`.  `{pre}_sep_i_j`: the sides `i` and `j` satisfy the", pre = pre);
    println!("separation test for every real `m ≥ {}`.  `{}_turn_i`: corner `i` is not straight.\n-/\n", m0, pre);
    println!("namespace Gap\n");
    if pre == "hH" {
        println!("/-- The orientation determinant of the points `p`, `r`, `s`. -/");
        println!("def orient2 (px py rx ry sx sy : ℝ) : ℝ := (rx - px) * (sy - py) - (ry - py) * (sx - px)\n");
        println!("/-- The separation test for the segments `pr` and `st`: `s`, `t` strictly on one side of the\nline `pr`, or `p`, `r` strictly on one side of the line `st`. -/");
        println!("def SepTest (px py rx ry sx sy tx ty : ℝ) : Prop :=\n  0 < orient2 px py rx ry sx sy * orient2 px py rx ry tx ty ∨\n    0 < orient2 sx sy tx ty px py * orient2 sx sy tx ty rx ry\n");
    }
    for (i, r) in rows.iter().enumerate() {
        println!("/-- Corner {} of the family, first coordinate. -/\ndef {}x{} (m : ℝ) : ℝ := {}", i, pre, i, lin(r[0], r[2]));
        println!("/-- Corner {} of the family, second coordinate. -/\ndef {}y{} (m : ℝ) : ℝ := {}\n", i, pre, i, lin(r[1], r[3]));
    }
    let pt = |i: usize| format!("({p}x{i} m) ({p}y{i} m)", p = pre, i = i);
    let unf = |ids: &[usize]| -> String {
        let mut v: Vec<usize> = ids.to_vec(); v.sort(); v.dedup();
        v.iter().map(|i| format!("{p}x{i}, {p}y{i}", p = pre, i = i)).collect::<Vec<_>>().join(", ")
    };
    let mut bad = 0;
    let mut names: Vec<String> = vec![];
    for i in 0..n {
        let (pi, ri) = (i, (i + 1) % n);
        let prev = (i + n - 1) % n;
        let o = orient(&vs[prev], &vs[pi], &vs[ri]);
        match evident(&o, m0) {
            Some(sg) => {
                let rel = if sg > 0 { format!("0 < orient2 {} {} {}", pt(prev), pt(pi), pt(ri)) } else { format!("orient2 {} {} {} < 0", pt(prev), pt(pi), pt(ri)) };
                println!("theorem {}_turn_{} (m : ℝ) (hm : {} ≤ m) : {} := by", pre, i, m0, rel);
                println!("  have ht : 0 ≤ m - {} := by linarith", m0);
                println!("  simp only [orient2, {}]", unf(&[prev, pi, ri]));
                println!("  nlinarith [ht, mul_nonneg ht ht]\n");
                names.push(format!("{}_turn_{}", pre, i));
            }
            None => { eprintln!("corner {}: sign not evident", i); bad += 1 }
        }
        for j in (i + 2)..n {
            if (j + 1) % n == i { continue }
            let (sj, tj) = (j, (j + 1) % n);
            let fa = [orient(&vs[pi], &vs[ri], &vs[sj]), orient(&vs[pi], &vs[ri], &vs[tj])];
            let fb = [orient(&vs[sj], &vs[tj], &vs[pi]), orient(&vs[sj], &vs[tj], &vs[ri])];
            let sa = [evident(&fa[0], m0), evident(&fa[1], m0)];
            let sb = [evident(&fb[0], m0), evident(&fb[1], m0)];
            let use_a = sa[0].is_some() && sa[0] == sa[1];
            let use_b = sb[0].is_some() && sb[0] == sb[1];
            if !use_a && !use_b { eprintln!("sides {} and {}: no evident test", i, j); bad += 1; continue }
            let (sg, e1, e2, side, ids) = if use_a {
                (sa[0].unwrap(), format!("orient2 {} {} {}", pt(pi), pt(ri), pt(sj)), format!("orient2 {} {} {}", pt(pi), pt(ri), pt(tj)), "left", vec![pi, ri, sj, tj])
            } else {
                (sb[0].unwrap(), format!("orient2 {} {} {}", pt(sj), pt(tj), pt(pi)), format!("orient2 {} {} {}", pt(sj), pt(tj), pt(ri)), "right", vec![pi, ri, sj, tj])
            };
            println!("theorem {}_sep_{}_{} (m : ℝ) (hm : {} ≤ m) :\n    SepTest {} {} {} {} := by", pre, i, j, m0, pt(pi), pt(ri), pt(sj), pt(tj));
            println!("  have ht : 0 ≤ m - {} := by linarith", m0);
            let rel = |e: &str| if sg > 0 { format!("0 < {}", e) } else { format!("{} < 0", e) };
            println!("  have h1 : {} := by\n    simp only [orient2, {}]\n    nlinarith [ht, mul_nonneg ht ht]", rel(&e1), unf(&ids));
            println!("  have h2 : {} := by\n    simp only [orient2, {}]\n    nlinarith [ht, mul_nonneg ht ht]", rel(&e2), unf(&ids));
            println!("  {}\n  exact {} h1 h2\n", side, if sg > 0 { "mul_pos" } else { "mul_pos_of_neg_of_neg" });
            names.push(format!("{}_sep_{}_{}", pre, i, j));
        }
    }
    println!("end Gap");
    eprintln!("emitted {} lemmas; {} not emitted", names.len(), bad);
    for nm in &names { eprintln!("#print axioms Gap.{}", nm) }
    if bad > 0 { std::process::exit(1) }
}
