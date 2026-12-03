//! barrier: exact certificates that the hypotheses of the scale methods FAIL for a polygon, at
//! every radius or scale, and the facts needed to show that the polygon still satisfies the gap
//! conjecture S >= min(sqrt2 rho, G).  (Task: certified barrier examples, results/barriers/.)
//!
//! All conclusions are exact (rational arithmetic); floating point only PROPOSES pairs.
//!
//! Notation.  For boundary points a != b, m = (a+b)/2, and the two boundary arcs A from a to b:
//!   F(A)    = max_{x in A} |x - m|           (attained at a corner of A or at a, b: d/2)
//!   reachm  = min over the two arcs of F(A)
//!   reach   = min over the two arcs of max_{x in A} |x - a|   (from a; corner of A or b)
//!   E(A)    = min(max_{x in A}|x - a|, max_{x in A}|x - b|)
//!   w(A)    = minimal width of A = width of the convex hull of the corners of A and a, b;
//!             w^2 = min over hull edges e of max over hull points (cross)^2 / |e|^2 (exact).
//!
//! M1 (Theorem mid:B(2)) FAILS: an exact pair with reachm >= rho_hi and 5 d^2 <= 4 rho_lo^2
//!    (then G <= d <= (2/sqrt5) rho).  The same pair gives G <= d; if S^2 >= d^2 and the square
//!    list is complete, then S >= G >= min(sqrt2 rho, G): the conjecture HOLDS.
//! M2 (Corollary mid:scale / Theorem mid:B(1)) FAILS AT EVERY sigma in (0, rho]: G_sigma <
//!    (2/sqrt5) sigma for all such sigma, proved by a covering of (0, rho_hi^2] (in sigma^2) by
//!    (a) CORNER FAMILIES: at a corner A with neighbours P, N: a(t) = A + t u1, b(t) = A + t u2,
//!        u1 = l1 (P - A), u2 = l2 (N - A), 0 < l_i <= 1 rational, t in (0, t1].  The arc
//!        a, A, b has F = t sqrt(C), C = max(|u1+u2|^2/4, |u1-u2|^2/4); d = t |u1 - u2|.  If for
//!        every t in [0, t1] some corner V of the other arc has |V - m(t)|^2 >= C t^2 (a quadratic
//!        in t, checked exactly on dyadic pieces), then reachm(t) = t sqrt(C), continuous, from 0
//!        to t1 sqrt(C); with 5 |u1-u2|^2 < 4 C, for every sigma <= t1 sqrt(C) the pair with
//!        t = sigma / sqrt(C) has reachm = sigma and d < (2/sqrt5) sigma.  Covers (0, t1^2 C].
//!    (b) WITNESS PAIRS: exact pair, covers sigma^2 in (5 d^2 / 4, reachm^2].
//! M4 (Theorem nb:R / Corollary nb:Rgap) FAILS AT EVERY r in (0, rho]: g_r < r/sqrt2: same with
//!    reach (from a): corner family C' = max(|u1|^2, |u1-u2|^2), needs 2 |u1-u2|^2 < C' and
//!    |V - a(t)|^2 >= C' t^2; witness pair covers r^2 in (2 d^2, reach^2].
//! M5 (Theorem J, scale form Corollary J1): a scale tau < (2/sqrt5) rho is BAD (the hypothesis
//!    fails, PROVED) if some pair with d < tau has, for BOTH arcs, 4 F^2 >= 5 tau^2,
//!    (E >= rho_hi or E^2 >= 2 tau^2), and w^2 >= tau^2.  So one exact pair makes every tau^2 in
//!    (d^2, T^2] bad, T^2 = min over arcs of min(4F^2/5, E^2/2 [unless E^2 >= rho_hi^2], w^2).
//!    A chain of pairs covers (tau0, (2/sqrt5) rho_hi]; tau0 is printed.
//! Covering: intervals (lo, hi] of squared values, checked exactly.
//!
//! Also printed, exactly: simplicity, general position (no two sides parallel, no right angle),
//! the complete list of inscribed squares (exact::inscribed_squares; a sliding family makes the
//! list incomplete and is reported), rho enclosure (exact::enclose_rho).
//!
//!   barrier --file PATH [--name NAME] [--grid N] [--rho-eps 1/100000] [--no-squares]
//! Validation block first; exit code 1 if a case fails.
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, parse_q, sqrt_down, sqrt_up, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{One, Signed, ToPrimitive, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn add(a: &Pt, b: &Pt) -> Pt { (&a.0 + &b.0, &a.1 + &b.1) }
fn scl(a: &Pt, s: &Q) -> Pt { (&a.0 * s, &a.1 * s) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn s(x: &Q) -> String { format!("{:.9}", f(x)) }

/// Corner indices of the forward arc (a on edge i, b on edge j: v[i+1..=j]) and the backward arc.
fn arcs(n: usize, i: usize, j: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut fw, mut bw) = (vec![], vec![]);
    let mut k = (i + 1) % n;
    loop { fw.push(k); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw.push(k); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

/// Exact squared width of a finite point set (convex hull, rotating over hull edges).
fn width2(pts: &[Pt]) -> Q {
    let mut p: Vec<Pt> = pts.to_vec();
    p.sort();
    p.dedup();
    if p.len() < 3 { return Q::zero(); }
    let mut h: Vec<Pt> = vec![];
    for pass in 0..2 {
        let start = h.len();
        let it: Vec<&Pt> = if pass == 0 { p.iter().collect() } else { p.iter().rev().collect() };
        for x in it {
            while h.len() >= start + 2 && !cross(&sub(&h[h.len() - 1], &h[h.len() - 2]), &sub(x, &h[h.len() - 2])).is_positive() { h.pop(); }
            h.push(x.clone());
        }
        h.pop();
    }
    if h.len() < 3 { return Q::zero(); }
    let mut best: Option<Q> = None;
    for k in 0..h.len() {
        let (a, b) = (&h[k], &h[(k + 1) % h.len()]);
        let e = sub(b, a);
        let l2 = dot(&e, &e);
        let mut mx = Q::zero();
        for x in &h { let c = cross(&e, &sub(x, a)); let c2 = &c * &c; if c2 > mx { mx = c2; } }
        let w = mx / &l2;
        if best.as_ref().map_or(true, |bb| &w < bb) { best = Some(w); }
    }
    best.unwrap()
}

/// Exact quantities of an arc (corner list) between a and b.
struct ArcQ { f2: Q, ea2: Q, eb2: Q, w2: Q }
fn arc_q(v: &[Pt], corners: &[usize], a: &Pt, b: &Pt) -> ArcQ {
    let m = mid(a, b);
    let dd = d2(a, b);
    let mut f2 = &dd / q(4);
    let (mut ea2, mut eb2) = (dd.clone(), dd.clone());
    let mut pts = vec![a.clone(), b.clone()];
    for &k in corners {
        let x = &v[k];
        f2 = f2.max(d2(x, &m));
        ea2 = ea2.max(d2(x, a));
        eb2 = eb2.max(d2(x, b));
        pts.push(x.clone());
    }
    ArcQ { f2, ea2, eb2, w2: width2(&pts) }
}

struct PairQ { a: Pt, b: Pt, d2: Q, reachm2: Q, reach2: Q, t2: Q }
/// Exact pair quantities; t2 = the M5 bound T^2 (bad scales (d^2, T^2]).
fn pair_q(v: &[Pt], i: usize, si: &Q, j: usize, tj: &Q, rho_hi2: &Q) -> PairQ {
    let (a, b) = (point(v, i, si), point(v, j, tj));
    let (fw, bw) = arcs(v.len(), i, j);
    let (x, y) = (arc_q(v, &fw, &a, &b), arc_q(v, &bw, &a, &b));
    let reachm2 = x.f2.clone().min(y.f2.clone());
    let reach2 = x.ea2.clone().min(y.ea2.clone());
    let tb = |z: &ArcQ| -> Q {
        let e2 = z.ea2.clone().min(z.eb2.clone());
        let mut t = (&z.f2 * q(4) / q(5)).min(z.w2.clone());
        if &e2 < rho_hi2 { t = t.min(e2 / q(2)); }
        t
    };
    let t2 = tb(&x).min(tb(&y));
    PairQ { d2: d2(&a, &b), a, b, reachm2, reach2, t2 }
}

/// Is (start, x] covered by the union of the half-open intervals (lo, hi]?  Returns the largest
/// c with (start, c] covered.
fn cover(start: &Q, iv: &[(Q, Q)]) -> Q {
    let mut cur = start.clone();
    loop {
        let mut best = cur.clone();
        for (lo, hi) in iv { if lo <= &cur && hi > &best { best = hi.clone(); } }
        if best == cur { return cur; }
        cur = best;
    }
}
/// Smallest c with (c, top] covered, descending.
fn cover_down(top: &Q, iv: &[(Q, Q)]) -> Q {
    let mut cur = top.clone();
    loop {
        let mut best = cur.clone();
        for (lo, hi) in iv { if hi >= &cur && lo < &best { best = lo.clone(); } }
        if best == cur { return cur; }
        cur = best;
    }
}

/// Is alpha + beta t + gamma t^2 >= 0 on [t0, t1]?
fn quad_nonneg(al: &Q, be: &Q, ga: &Q, t0: &Q, t1: &Q) -> bool {
    let fv = |t: &Q| al + be * t + ga * t * t;
    if fv(t0).is_negative() || fv(t1).is_negative() { return false; }
    if ga.is_positive() {
        let ts = -be / (q(2) * ga);
        if &ts > t0 && &ts < t1 && fv(&ts).is_negative() { return false; }
    }
    true
}

/// Corner family at corner k.  centre(t) = A + t c (c = w for reachm, u1 for reach),
/// short value^2 = K t^2.  Long arc: every corner except A; also the far end?  We need
/// max over the long arc >= K t^2; corners suffice (a lower bound).  Returns the largest
/// t1 = 2^-e (e <= 12) for which the dyadic pieces of [0, t1] each have one corner V with
/// |V - A - t c|^2 - K t^2 >= 0.
fn family_t1(v: &[Pt], k: usize, c: &Pt, kk: &Q) -> Option<Q> {
    let n = v.len();
    let a = &v[k];
    let others: Vec<usize> = (0..n).filter(|&x| x != k).collect();
    let ok_piece = |t0: &Q, t1: &Q| -> bool {
        others.iter().any(|&o| {
            let va = sub(&v[o], a);
            let al = dot(&va, &va);
            let be = -q(2) * dot(&va, c);
            let ga = dot(c, c) - kk;
            quad_nonneg(&al, &be, &ga, t0, t1)
        })
    };
    let mut t1 = Q::one();
    for _ in 0..13 {
        // pieces of [0, t1]: 64 equal pieces
        let np = 64;
        let all = (0..np).all(|p| ok_piece(&(&t1 * q(p) / q(np)), &(&t1 * q(p + 1) / q(np))));
        if all { return Some(t1); }
        t1 = t1 / q(2);
    }
    None
}

struct Corner { k: usize, u1: Pt, u2: Pt, cover_m2: Option<Q>, cover_m4: Option<Q>, sharp_m: bool, sharp_r: bool }
/// The corner families at corner k (a on edge k-1, b on edge k).
fn corner(v: &[Pt], k: usize) -> Corner {
    let n = v.len();
    let a = &v[k];
    let p = sub(&v[(k + n - 1) % n], a);
    let nn = sub(&v[(k + 1) % n], a);
    let (l1, l2) = (f(&dot(&p, &p)).sqrt(), f(&dot(&nn, &nn)).sqrt());
    let lam = |r: f64| -> Q { let x = (r * 1048576.0).floor().max(1.0) as i64; Q::new(x.into(), 1048576i64.into()).min(Q::one()) };
    let (u1, u2) = if l1 <= l2 { (p.clone(), scl(&nn, &lam(l1 / l2))) } else { (scl(&p, &lam(l2 / l1)), nn.clone()) };
    let dv = sub(&u1, &u2);
    let dd = dot(&dv, &dv);
    let w = scl(&add(&u1, &u2), &rat(1, 2));
    let cm = dot(&w, &w).max(&dd / q(4));
    let sharp_m = q(5) * &dd < q(4) * &cm;
    let cover_m2 = if sharp_m { family_t1(v, k, &w, &cm).map(|t1| &t1 * &t1 * &cm) } else { None };
    let cr = dot(&u1, &u1).max(dd.clone());
    let sharp_r = q(2) * &dd < cr;
    let cover_m4 = if sharp_r { family_t1(v, k, &u1, &cr).map(|t1| &t1 * &t1 * &cr) } else { None };
    Corner { k, u1, u2, cover_m2, cover_m4, sharp_m, sharp_r }
}

// ---------------------------------------------------------------- floating-point proposals
fn ff(p: &Pt) -> (f64, f64) { (f(&p.0), f(&p.1)) }
fn fd2(a: (f64, f64), b: (f64, f64)) -> f64 { (a.0 - b.0).powi(2) + (a.1 - b.1).powi(2) }
fn fwidth2(pts: &mut Vec<(f64, f64)>) -> f64 {
    pts.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let cr = |o: (f64, f64), a: (f64, f64), b: (f64, f64)| (a.0 - o.0) * (b.1 - o.1) - (a.1 - o.1) * (b.0 - o.0);
    let mut h: Vec<(f64, f64)> = vec![];
    for pass in 0..2 {
        let st = h.len();
        let it: Vec<(f64, f64)> = if pass == 0 { pts.clone() } else { pts.iter().rev().cloned().collect() };
        for x in it { while h.len() >= st + 2 && cr(h[h.len() - 2], h[h.len() - 1], x) <= 0.0 { h.pop(); } h.push(x); }
        h.pop();
    }
    if h.len() < 3 { return 0.0; }
    let mut best = f64::INFINITY;
    for k in 0..h.len() {
        let (a, b) = (h[k], h[(k + 1) % h.len()]);
        let l2 = fd2(a, b);
        let mx = h.iter().map(|&x| cr(a, b, x).powi(2)).fold(0.0, f64::max);
        best = best.min(mx / l2);
    }
    best
}
/// (d2, reachm2, reach2 (both orders: max), t2) in floating point.
fn fpair(vf: &[(f64, f64)], i: usize, si: f64, j: usize, tj: f64, rho2: f64) -> (f64, f64, f64, f64) {
    let n = vf.len();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let (a, b) = (pt(i, si), pt(j, tj));
    let m = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
    let dd = fd2(a, b);
    let (fw, bw) = arcs(n, i, j);
    let mut res = [(0.0, 0.0, 0.0, 0.0); 2];
    for (z, arc) in [fw, bw].iter().enumerate() {
        let (mut f2, mut ea, mut eb) = (dd / 4.0, dd, dd);
        let mut pts = vec![a, b];
        for &k in arc { let x = vf[k]; f2 = f2.max(fd2(x, m)); ea = ea.max(fd2(x, a)); eb = eb.max(fd2(x, b)); pts.push(x); }
        let w2 = fwidth2(&mut pts);
        let e2 = ea.min(eb);
        let mut t = (f2 * 0.8).min(w2);
        if e2 < rho2 { t = t.min(e2 / 2.0); }
        res[z] = (f2, ea, eb, t);
    }
    let reachm2 = res[0].0.min(res[1].0);
    let reach_a = res[0].1.min(res[1].1);
    let reach_b = res[0].2.min(res[1].2);
    (dd, reachm2, reach_a.max(reach_b), res[0].3.min(res[1].3))
}

struct Cand { i: usize, si: Q, j: usize, tj: Q, d2: f64, rm2: f64, r2: f64, t2: f64 }

/// Proposals: grid pairs (params k/grid) and, for every corner and every other edge, the foot of
/// the perpendicular and points at small offsets along the edge (rational parameters).
fn candidates(v: &[Pt], grid: i64, rho2: f64) -> Vec<Cand> {
    let vf: Vec<(f64, f64)> = v.iter().map(ff).collect();
    let n = v.len();
    let mut params: Vec<Vec<Q>> = vec![vec![]; n];
    for e in 0..n {
        for a in 0..=grid { params[e].push(Q::new(a.into(), grid.into())); }
    }
    // feet of perpendiculars of corners on other edges, and offsets
    for e in 0..n {
        let (p, r) = (&v[e], &v[(e + 1) % n]);
        let dv = sub(r, p);
        let l2 = dot(&dv, &dv);
        let len = f(&l2).sqrt();
        for k in 0..n {
            let t = dot(&sub(&v[k], p), &dv) / &l2;
            for off in [0.0f64, 0.25, -0.25, 0.5, -0.5, 1.0, -1.0, 2.0, -2.0, 4.0, -4.0, 8.0, -8.0] {
                // offset in absolute length, rounded to a rational parameter with denominator 2^20
                let tt = f(&t) + off / len;
                if !(0.0..=1.0).contains(&tt) { continue; }
                let x = if off == 0.0 { t.clone() } else { Q::new(((tt * 1048576.0).round() as i64).into(), 1048576i64.into()) };
                if x >= Q::zero() && x <= Q::one() { params[e].push(x); }
            }
        }
        params[e].sort();
        params[e].dedup();
    }
    let mut out = vec![];
    for i in 0..n { for j in (i + 1)..n {
        for si in &params[i] { for tj in &params[j] {
            let (dd, rm2, r2, t2) = fpair(&vf, i, f(si), j, f(tj), rho2);
            if dd < 1e-18 { continue; }
            out.push(Cand { i, si: si.clone(), j, tj: tj.clone(), d2: dd, rm2, r2, t2 });
        }}
    }}
    out
}

/// Greedy proposal of a chain covering (0, top] descending; key(c) = (lo, hi) in floats.
fn greedy_down(c: &[Cand], top: f64, floor: f64, key: &dyn Fn(&Cand) -> (f64, f64)) -> Vec<usize> {
    let mut cur = top;
    let mut chain = vec![];
    for _ in 0..200 {
        let mut best: Option<(f64, usize)> = None;
        for (k, x) in c.iter().enumerate() {
            let (lo, hi) = key(x);
            if hi >= cur * (1.0 + 1e-9) && lo < cur && best.map_or(true, |(b, _)| lo < b) { best = Some((lo, k)); }
        }
        match best { Some((lo, k)) => { chain.push(k); cur = lo; if cur <= floor { break } } None => break }
    }
    chain
}

struct Report { lines: Vec<String> }
impl Report { fn p(&mut self, s: String) { println!("{s}"); self.lines.push(s); } }

#[derive(Default)]
struct Outcome { m1_fail: Option<bool>, m2_fail_all: bool, m4_fail_all: bool, m5_tau0: Option<Q>, conj: Option<bool>, g_hi2: Option<Q>, s2: Option<Q>, complete: bool }

fn analyse(v: &[Pt], name: &str, grid: i64, rho_eps: &Q, squares: bool, rep: &mut Report) -> Result<Outcome, String> {
    let n = v.len();
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let mut o = Outcome::default();
    rep.p(format!("== {name}: n = {n}, simple: yes (exact)"));
    // general position
    let mut par = vec![];
    let mut right = vec![];
    for i in 0..n { for j in (i + 1)..n {
        let (e, g) = (sub(&v[(i + 1) % n], &v[i]), sub(&v[(j + 1) % n], &v[j]));
        if cross(&e, &g).is_zero() { par.push(format!("{i}||{j}")); }
    }}
    for k in 0..n {
        let (e, g) = (sub(&v[k], &v[(k + n - 1) % n]), sub(&v[(k + 1) % n], &v[k]));
        if dot(&e, &g).is_zero() { right.push(k); }
    }
    rep.p(format!("{name}: general position (exact): parallel side pairs {} {:?}; right angles {} {:?}", par.len(), par, right.len(), right));
    // rho
    let lo2 = enclose_rho(v, rho_eps, 40_000_000)?;
    let one = Q::one() + rho_eps;
    let hi2 = &lo2 * &one * &one;
    rep.p(format!("{name}: rho in [{}, {}] PROVED (exact::enclose_rho, eps {rho_eps})", s(&sqrt_down(&lo2)), s(&sqrt_up(&hi2))));
    if squares {
        let sq = inscribed_squares(v);
        o.complete = sq.families.is_empty();
        let s2 = sq.squares.first().map(|x| x.side2.clone()).unwrap_or_else(Q::zero);
        rep.p(format!("{name}: inscribed squares (exact): {} squares, sliding families {} -> list {}; S^2 = {} ; S = {}", sq.squares.len(), sq.families.len(), if o.complete { "COMPLETE" } else { "INCOMPLETE (S is a lower bound)" }, s2, s(&sqrt_down(&s2))));
        for (k, x) in sq.squares.iter().enumerate().take(8) {
            rep.p(format!("{name}:   square {k}: side^2 = {} (side {}), edges {:?}", x.side2, s(&sqrt_down(&x.side2)), x.edges));
        }
        if sq.squares.len() > 8 { rep.p(format!("{name}:   ... {} more (smaller)", sq.squares.len() - 8)); }
        o.s2 = Some(s2);
    }
    // corner families
    let corners: Vec<Corner> = (0..n).map(|k| corner(v, k)).collect();
    let mut iv2: Vec<(Q, Q)> = vec![];
    let mut iv4: Vec<(Q, Q)> = vec![];
    for c in &corners {
        if c.sharp_m || c.sharp_r {
            rep.p(format!("{name}: corner {} family u1 = ({}, {}), u2 = ({}, {}): midpoint-sharp {} reach-sharp {}; covers sigma^2 in (0, {}] (M2), r^2 in (0, {}] (M4)",
                c.k, c.u1.0, c.u1.1, c.u2.0, c.u2.1, c.sharp_m, c.sharp_r,
                c.cover_m2.as_ref().map_or("-".into(), |x| s(x)), c.cover_m4.as_ref().map_or("-".into(), |x| s(x))));
        }
        if let Some(x) = &c.cover_m2 { iv2.push((Q::zero(), x.clone())); }
        if let Some(x) = &c.cover_m4 { iv4.push((Q::zero(), x.clone())); }
    }
    // proposals
    let cands = candidates(v, grid, f(&hi2));
    let mk = |c: &Cand| pair_q(v, c.i, &c.si, c.j, &c.tj, &hi2);
    let pr = |name: &str, tag: &str, c: &Cand, p: &PairQ| format!("{name}: {tag} pair edge {} s = {}, edge {} t = {}: a = ({}, {}), b = ({}, {}), d^2 = {}, reachm^2 = {}, reach^2 = {}, T^2 = {}",
        c.i, c.si, c.j, c.tj, s(&p.a.0), s(&p.a.1), s(&p.b.0), s(&p.b.1), s(&p.d2), s(&p.reachm2), s(&p.reach2), s(&p.t2));
    // M1 / G witness
    let mut gbest: Option<(usize, f64)> = None;
    for (k, c) in cands.iter().enumerate() { if c.rm2 >= f(&hi2) * (1.0 + 1e-12) && gbest.map_or(true, |(_, d)| c.d2 < d) { gbest = Some((k, c.d2)); } }
    if let Some((k, _)) = gbest {
        let p = mk(&cands[k]);
        if p.reachm2 >= hi2 {
            rep.p(pr(name, "G-witness", &cands[k], &p));
            rep.p(format!("{name}: G <= d = {} PROVED (reachm^2 >= rho_hi^2 exactly); G/rho <= {}", s(&sqrt_up(&p.d2)), format!("{:.6}", f(&sqrt_up(&(&p.d2 / &lo2))))));
            let m1f = q(5) * &p.d2 <= q(4) * &lo2;
            o.m1_fail = Some(m1f);
            rep.p(format!("{name}: M1 (mid:B(2), needs G > (2/sqrt5) rho): {}", if m1f { "FAILS, PROVED (5 d^2 <= 4 rho_lo^2)" } else { "not decided by this pair" }));
            if let Some(s2) = &o.s2 {
                let ok = s2 >= &p.d2 && o.complete || (s2 >= &p.d2);
                o.conj = Some(s2 >= &p.d2);
                rep.p(format!("{name}: CONJECTURE S >= min(sqrt2 rho, G): {}", if ok { "HOLDS, PROVED (S^2 >= d^2 >= G^2, exact)" } else { "not decided here (S < d of the grid pair; use gapmid)" }));
            }
            o.g_hi2 = Some(p.d2.clone());
        }
    }
    // M2 chain
    let top2 = f(&hi2);
    let chain = greedy_down(&cands, top2, 0.0, &|c: &Cand| (1.25 * c.d2, c.rm2));
    for &k in &chain {
        let p = mk(&cands[k]);
        let iv = (&p.d2 * q(5) / q(4), p.reachm2.clone());
        if iv.0 < iv.1 { rep.p(pr(name, "M2-witness", &cands[k], &p)); iv2.push(iv); }
    }
    let c2 = cover(&Q::zero(), &iv2);
    o.m2_fail_all = c2 >= hi2 && iv2.iter().any(|x| x.0.is_zero());
    rep.p(format!("{name}: M2 (scale version: G_sigma >= (2/sqrt5) sigma for some sigma <= rho): {}",
        if o.m2_fail_all { "FAILS AT EVERY sigma in (0, rho], PROVED (exact covering of (0, rho_hi^2])".to_string() } else { format!("covering reaches sigma <= {} only: NOT DECIDED", s(&sqrt_down(&c2))) }));
    // M4 chain
    let chain = greedy_down(&cands, top2, 0.0, &|c: &Cand| (2.0 * c.d2, c.r2));
    for &k in &chain {
        let c = &cands[k];
        // try both orders exactly
        let p1 = mk(c);
        let p2 = pair_q(v, c.j, &c.tj, c.i, &c.si, &hi2);
        let p = if p1.reach2 >= p2.reach2 { p1 } else { p2 };
        let iv = (&p.d2 * q(2), p.reach2.clone());
        if iv.0 < iv.1 { rep.p(pr(name, "M4-witness", c, &p)); iv4.push(iv); }
    }
    let c4 = cover(&Q::zero(), &iv4);
    o.m4_fail_all = c4 >= hi2 && iv4.iter().any(|x| x.0.is_zero());
    rep.p(format!("{name}: M4 (endpoint gap g_r >= r/sqrt2 for some r <= rho): {}",
        if o.m4_fail_all { "FAILS AT EVERY r in (0, rho], PROVED (exact covering)".to_string() } else { format!("covering reaches r <= {} only: NOT DECIDED", s(&sqrt_down(&c4))) }));
    // M5 bad scales, descending from (2/sqrt5) rho_hi
    let top5 = &hi2 * q(4) / q(5);
    let chain = greedy_down(&cands, f(&top5), 0.0, &|c: &Cand| (c.d2, c.t2));
    let mut iv5 = vec![];
    for &k in &chain {
        let p = mk(&cands[k]);
        if p.d2 < p.t2 { rep.p(pr(name, "M5-bad", &cands[k], &p)); iv5.push((p.d2.clone(), p.t2.clone())); }
    }
    let t0 = cover_down(&top5, &iv5);
    if t0 < top5 {
        rep.p(format!("{name}: M5 (joint theorem, scale form): every tau in ({}, (2/sqrt5) rho) is BAD, PROVED (exact chain); tau0^2 = {}", s(&sqrt_up(&t0)), t0));
        o.m5_tau0 = Some(t0);
    } else {
        rep.p(format!("{name}: M5: no bad scale near (2/sqrt5) rho found (undecided; GOOD scales need a branch and bound, not done here)"));
    }
    Ok(o)
}

fn validate() -> bool {
    let mut ch = Checks::new("barrier");
    // width
    let w = width2(&poly("0,0;4,0;0,3"));
    ch.eq("width^2 of the 3-4-5 triangle (least height 12/5)", rat(144, 25), w);
    let w = width2(&poly("0,0;1,0;2,0"));
    ch.eq("NEGATIVE width^2 of three collinear points (0)", Q::zero(), w);
    // reachm
    let sq = poly("0,0;2,0;2,2;0,2");
    let hi2 = q(1);
    let p = pair_q(&sq, 0, &rat(1, 2), 2, &rat(1, 2), &hi2);
    ch.eq("reachm^2 of (1,0),(1,2) on the 2x2 square", q(2), p.reachm2.clone());
    ch.eq("reach^2 (from a) of (1,0),(1,2) on the 2x2 square (corner (2,2) or (0,2): 1 + 4)", q(5), p.reach2.clone());
    // cover
    let iv = vec![(Q::zero(), q(1)), (q(1), q(2))];
    ch.eq("cover (0,1] u (1,2] reaches 2", q(2), cover(&Q::zero(), &iv));
    let iv = vec![(Q::zero(), q(1)), (rat(3, 2), q(2))];
    ch.eq("NEGATIVE cover (0,1] u (3/2,2] stops at 1", q(1), cover(&Q::zero(), &iv));
    // corners of the 3-4-5 triangle 0,0;4,0;4,3 : angle at (0,0) is 36.87 deg (tan half = 1/3 < 1/sqrt5)
    let t = poly("0,0;4,0;4,3");
    let c0 = corner(&t, 0);
    ch.case("corner of 36.87 deg (tan(alpha/2) = 1/3 < 1/sqrt5) is midpoint-sharp", "true", &c0.sharp_m.to_string(), c0.sharp_m);
    let c2 = corner(&t, 2);
    ch.case("NEGATIVE corner of 53.13 deg (tan(alpha/2) = 1/2 > 1/sqrt5) is not midpoint-sharp", "false", &c2.sharp_m.to_string(), !c2.sharp_m);
    let c1 = corner(&t, 1);
    ch.case("NEGATIVE right angle is neither midpoint- nor reach-sharp", "false false", &format!("{} {}", c1.sharp_m, c1.sharp_r), !c1.sharp_m && !c1.sharp_r);
    let mut rep = Report { lines: vec![] };
    // thin isosceles triangle: M2 and M4 fail at every radius (convex barrier)
    match analyse(&poly("0,0;10,-1;10,1"), "val_thin", 8, &rat(1, 1000), false, &mut rep) {
        Ok(o) => ch.case("thin triangle 0,0;10,-1;10,1 (apex 11.4 deg): M2 and M4 fail at every radius", "true true", &format!("{} {}", o.m2_fail_all, o.m4_fail_all), o.m2_fail_all && o.m4_fail_all),
        Err(e) => ch.case("thin triangle", "ok", &e, false),
    }
    match analyse(&sq, "val_square", 8, &rat(1, 1000), false, &mut rep) {
        Ok(o) => ch.case("NEGATIVE 2x2 square (G_sigma = 2 sigma): M2 must NOT be shown to fail, no bad scale", "false none", &format!("{} {}", o.m2_fail_all, o.m5_tau0.is_some()), !o.m2_fail_all && o.m5_tau0.is_none()),
        Err(e) => ch.case("square", "ok", &e, false),
    }
    // finger dumbbell (note 4.1): corridor pair gives bad scales (1, ...]; finger pair is not bad
    let fd = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let rh2 = q(100);
    let p = pair_q(&fd, 2, &rat(1, 2), 8, &rat(1, 2), &rh2);
    ch.case("dumbbell with finger: corridor pair (41/2,19/2),(41/2,21/2): d^2 = 1 and T^2 >= 80 (bad for tau in (1, 0.894 rho])", "d^2 = 1, T^2 >= 80", &format!("d^2 = {}, T^2 = {}", p.d2, s(&p.t2)), p.d2 == q(1) && p.t2 >= q(80));
    let p = pair_q(&fd, 12, &rat(1, 2), 14, &rat(1, 2), &rh2);
    ch.case("NEGATIVE dumbbell with finger: finger pair (-3/2, 10.01), (-3/2, 9.99): arc round the tip has width 1/50, no bad scale (T^2 <= d^2)", "T^2 <= d^2 = 1/2500", &format!("d^2 = {}, T^2 = {}", p.d2, p.t2), p.d2 == rat(1, 2500) && p.t2 <= p.d2);
    ch.library();
    ch.finish();
    true
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    validate();
    if args.iter().any(|a| a == "--validate") { return; }
    let path = get("--file").expect("--file PATH");
    let text = std::fs::read_to_string(&path).expect("read");
    let v = parse_poly(text.lines().next().unwrap_or("")).expect("parse");
    let name = get("--name").unwrap_or(path.clone());
    let grid: i64 = get("--grid").map(|x| x.parse().unwrap()).unwrap_or(24);
    let eps = get("--rho-eps").map(|x| parse_q(&x).unwrap()).unwrap_or(rat(1, 100000));
    let squares = !args.iter().any(|a| a == "--no-squares");
    let mut rep = Report { lines: vec![] };
    match analyse(&v, &name, grid, &eps, squares, &mut rep) {
        Ok(o) => println!("ROW\t{name}\t{}\tM1fail={:?}\tM2failall={}\tM4failall={}\tM5tau0={}\tconj={:?}\tcomplete={}", v.len(), o.m1_fail, o.m2_fail_all, o.m4_fail_all, o.m5_tau0.map_or("-".into(), |x| s(&sqrt_up(&x))), o.conj, o.complete),
        Err(e) => { println!("ERROR {e}"); std::process::exit(1); }
    }
}
