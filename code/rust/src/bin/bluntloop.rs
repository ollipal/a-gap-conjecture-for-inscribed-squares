//! Blunt loops in the cylinder of pairs (percolation computation for Theorem G' of the
//! UNREFEREED note `midpoint-other-figures.md`).
//!
//! Polygon P oriented positively (counter-clockwise; reversed if given clockwise).  A pair
//! (a, b) of boundary points with its FORWARD arc A (from a in the positive direction to b):
//!   d = |a - b|,   F = max_{x in A} |x - m|,  m = (a + b)/2  (corners of A or a, b; F >= d/2),
//!   BLUNT  iff  5 d^2 > 4 F^2   (strict: Lemma mid:A gives F >= (sqrt5/2) b for the closing
//!   pair of a convex special trapezoid, with equality for a square).
//! Grid: every edge cut into n_e equal sub-segments (all corners are nodes), N sub-segments in
//! all.  Cell (i, k) = {a in sub-segment i, b in sub-segment i + k (lifted)}, k = 1 .. N - 1.
//! Exact cell bounds (rational, no rounding):
//!   d_min^2  = squared distance of the two sub-segments (0 if they touch);
//!   F_max^2  = max over the corners of the arc and over the 4 corners of the midpoint
//!              parallelogram M = (A_i + B_j)/2 of |v - m|^2, and max |a - b|^2 / 4 over the 4
//!              corner pairs (all convex in (a, b): this is the exact sup of F^2 over the cell);
//!   F_low^2  = max( max_v dist(v, M)^2 , d_min^2 / 4 )  <= inf of F^2 over the cell.
//! A cell is CERTIFIED BLUNT iff 5 d_min^2 > 4 F_max^2.
//! Question A: a loop of certified cells that is the graph of a continuous function over t
//! (in each column a vertical run of certified cells; consecutive columns share a row) =
//! CERTIFIED GRAPH LOOP.  Also with the forward arc length < L/2 on every cell (Theorem G'
//! needs l < 1/2 in some parametrisation; arclength is used).  If there is no graph loop:
//! a general 4-connected band of certified cells (would need Theorem G, regions), or else the
//! node grid: an 8-connected path of SHARP nodes (each checked exactly) from the bottom to the
//! top proves that the blunt NODES contain no 4-connected loop going once round (discrete).
//! Question B: largest c such that every cell at or above the loop in its column has
//! d_min >= c or F_low >= rho_hi (so every pair with d < c and F < rho is below the loop),
//! checked exactly; c is capped at G (Theorem G' needs c <= 1 relative to G).
//! Floating point only proposes cells and loops; every reported loop, c and blocking path is
//! re-checked in rational arithmetic.
//!
//!   bluntloop --list FILE [--out DIR] [--budget SECS] [--maxn N]
//!     FILE lines: name|polygon text or @path|G_lo|G_hi|S   (G, S may be empty)
use doorways::exact::{area2, enclose_rho, f, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Signed, Zero};
use std::collections::VecDeque;
use std::io::Write;
use std::time::Instant;

type F2 = (f64, f64);
fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn rq(a: i64, b: i64) -> Q { Q::new(a.into(), b.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn d2f(a: F2, b: F2) -> f64 { (a.0 - b.0).powi(2) + (a.1 - b.1).powi(2) }
fn segd2f(p: F2, a: F2, b: F2) -> f64 {
    let d = (b.0 - a.0, b.1 - a.1);
    let l = d.0 * d.0 + d.1 * d.1;
    let t = if l > 0.0 { (((p.0 - a.0) * d.0 + (p.1 - a.1) * d.1) / l).clamp(0.0, 1.0) } else { 0.0 };
    d2f(p, (a.0 + t * d.0, a.1 + t * d.1))
}
fn midf(a: F2, b: F2) -> F2 { ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn cr(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }

/// Exact squared distance from v to the parallelogram with corners c[0..4] in order
/// (c0, c0+u, c0+u+w, c0+w).
fn para_d2(v: &Pt, c: &[Pt; 4]) -> Q {
    let u = (&c[1].0 - &c[0].0, &c[1].1 - &c[0].1);
    let w = (&c[3].0 - &c[0].0, &c[3].1 - &c[0].1);
    let p = (&v.0 - &c[0].0, &v.1 - &c[0].1);
    let det = cr(&u, &w);
    if !det.is_zero() {
        let al = cr(&p, &w) / &det;
        let be = cr(&u, &p) / &det;
        if !al.is_negative() && al <= Q::one() && !be.is_negative() && be <= Q::one() { return Q::zero(); }
    }
    (0..4).map(|e| seg_d2(v, &c[e], &c[(e + 1) % 4])).min().unwrap()
}
fn para_d2f(v: F2, c: &[F2; 4]) -> f64 {
    let u = (c[1].0 - c[0].0, c[1].1 - c[0].1);
    let w = (c[3].0 - c[0].0, c[3].1 - c[0].1);
    let p = (v.0 - c[0].0, v.1 - c[0].1);
    let det = u.0 * w.1 - u.1 * w.0;
    if det.abs() > 1e-300 {
        let al = (p.0 * w.1 - p.1 * w.0) / det;
        let be = (u.0 * p.1 - u.1 * p.0) / det;
        if (0.0..=1.0).contains(&al) && (0.0..=1.0).contains(&be) { return 0.0; }
    }
    (0..4).map(|e| segd2f(v, c[e], c[(e + 1) % 4])).fold(f64::INFINITY, f64::min)
}

struct Sub { e: usize, a: Pt, b: Pt, af: F2, bf: F2, lup: Q, ldn: Q, lf: f64 }

struct Grid {
    v: Vec<Pt>, vf: Vec<F2>, ne: usize, subs: Vec<Sub>, n: usize,
    pre_up: Vec<Q>, l_dn: Q, l_f: f64, pre_f: Vec<f64>,
}

impl Grid {
    fn new(v: &[Pt], target: usize) -> Grid {
        let ne = v.len();
        let vf: Vec<F2> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
        let lens: Vec<f64> = (0..ne).map(|e| d2f(vf[e], vf[(e + 1) % ne]).sqrt()).collect();
        let l_f: f64 = lens.iter().sum();
        let h = l_f / target as f64;
        let mut subs = Vec::new();
        for e in 0..ne {
            let ne_e = ((lens[e] / h).ceil() as i64).max(1);
            let (p, r) = (&v[e], &v[(e + 1) % ne]);
            let len2 = d2(p, r);
            let (su, sd) = (sqrt_up(&len2), sqrt_down(&len2));
            for k in 0..ne_e {
                let (t0, t1) = (rq(k, ne_e), rq(k + 1, ne_e));
                let pt = |t: &Q| (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1));
                let (a, b) = (pt(&t0), pt(&t1));
                let (af, bf) = ((f(&a.0), f(&a.1)), (f(&b.0), f(&b.1)));
                let dt = rq(1, ne_e);
                subs.push(Sub { e, a, b, af, bf, lup: &dt * &su, ldn: &dt * &sd, lf: lens[e] / ne_e as f64 });
            }
        }
        let n = subs.len();
        let mut pre_up = vec![Q::zero()];
        let mut pre_f = vec![0.0];
        for j in 0..2 * n { let x = pre_up[j].clone() + &subs[j % n].lup; pre_up.push(x); pre_f.push(pre_f[j] + subs[j % n].lf); }
        let l_dn = subs.iter().fold(Q::zero(), |s, x| s + &x.ldn);
        Grid { v: v.to_vec(), vf, ne, subs, n, pre_up, l_dn, l_f, pre_f }
    }
    fn sub(&self, j: usize) -> &Sub { &self.subs[j % self.n] }
    fn edge_l(&self, j: usize) -> usize { self.sub(j).e + self.ne * (j / self.n) }
    /// Corners of the forward arc of cell (i, k): vertex indices e_i + 1 ..= edge_l(i + k).
    fn arc(&self, i: usize, k: usize) -> impl Iterator<Item = usize> + '_ {
        let e0 = self.subs[i].e;
        let e1 = self.edge_l(i + k);
        (e0 + 1..=e1).map(move |x| x % self.ne)
    }
    fn touch(&self, k: usize) -> bool { k <= 1 || k + 1 >= self.n }
    /// Float proposal: (d_min^2, F_max^2).
    fn cell_f(&self, i: usize, k: usize) -> (f64, f64) {
        let (s, t) = (&self.subs[i], self.sub(i + k));
        let dmin2 = if self.touch(k) { 0.0 } else {
            segd2f(s.af, t.af, t.bf).min(segd2f(s.bf, t.af, t.bf)).min(segd2f(t.af, s.af, s.bf)).min(segd2f(t.bf, s.af, s.bf))
        };
        let ms = [midf(s.af, t.af), midf(s.af, t.bf), midf(s.bf, t.af), midf(s.bf, t.bf)];
        let mut fm = (d2f(s.af, t.af).max(d2f(s.af, t.bf)).max(d2f(s.bf, t.af)).max(d2f(s.bf, t.bf))) / 4.0;
        for x in self.arc(i, k) { for m in &ms { fm = fm.max(d2f(self.vf[x], *m)); } }
        (dmin2, fm)
    }
    fn para_f(&self, i: usize, k: usize) -> [F2; 4] {
        let (s, t) = (&self.subs[i], self.sub(i + k));
        [midf(s.af, t.af), midf(s.bf, t.af), midf(s.bf, t.bf), midf(s.af, t.bf)]
    }
    /// Float proposal: F_low^2 and the corner that attains it.
    fn flow_f(&self, i: usize, k: usize, dmin2: f64) -> (f64, usize) {
        let c = self.para_f(i, k);
        let mut best = (dmin2 / 4.0, usize::MAX);
        for x in self.arc(i, k) { let v = para_d2f(self.vf[x], &c); if v > best.0 { best = (v, x); } }
        best
    }
    fn dmin2_q(&self, i: usize, k: usize) -> Q {
        if self.touch(k) { return Q::zero(); }
        let (s, t) = (&self.subs[i], self.sub(i + k));
        seg_d2(&s.a, &t.a, &t.b).min(seg_d2(&s.b, &t.a, &t.b)).min(seg_d2(&t.a, &s.a, &s.b)).min(seg_d2(&t.b, &s.a, &s.b))
    }
    fn fmax2_q(&self, i: usize, k: usize) -> Q {
        let (s, t) = (&self.subs[i], self.sub(i + k));
        let ms = [mid(&s.a, &t.a), mid(&s.a, &t.b), mid(&s.b, &t.a), mid(&s.b, &t.b)];
        let mut fm = d2(&s.a, &t.a).max(d2(&s.a, &t.b)).max(d2(&s.b, &t.a)).max(d2(&s.b, &t.b)) / q(4);
        for x in self.arc(i, k) { for m in &ms { let w = d2(&self.v[x], m); if w > fm { fm = w; } } }
        fm
    }
    fn para_q(&self, i: usize, k: usize) -> [Pt; 4] {
        let (s, t) = (&self.subs[i], self.sub(i + k));
        [mid(&s.a, &t.a), mid(&s.b, &t.a), mid(&s.b, &t.b), mid(&s.a, &t.b)]
    }
    fn flow2_q(&self, i: usize, k: usize) -> Q {
        let c = self.para_q(i, k);
        let mut b = self.dmin2_q(i, k) / q(4);
        for x in self.arc(i, k) { let w = para_d2(&self.v[x], &c); if w > b { b = w; } }
        b
    }
    fn cert_q(&self, i: usize, k: usize) -> bool {
        let d = self.dmin2_q(i, k);
        d.is_positive() && q(5) * &d > q(4) * self.fmax2_q(i, k)
    }
    /// Exact: the forward arc length of every pair of the cell is < L/2.
    fn lam_ok_q(&self, i: usize, k: usize) -> bool {
        let up = &self.pre_up[i + k + 1] - &self.pre_up[i];
        q(2) * up < self.l_dn
    }
    fn lam_ok_f(&self, i: usize, k: usize) -> bool { 2.0 * (self.pre_f[i + k + 1] - self.pre_f[i]) < self.l_f * (1.0 - 1e-9) }
    /// Node pair (node p = start of sub-segment p, node p + k lifted): exact (d^2, F^2, argmax).
    fn node_q(&self, p: usize, k: usize) -> (Q, Q, Option<usize>) {
        let (a, b) = (&self.subs[p].a, &self.sub(p + k).a);
        let dd = d2(a, b);
        let m = mid(a, b);
        let mut fm = &dd / q(4);
        let mut arg = None;
        let (e0, e1) = (self.subs[p].e, self.edge_l(p + k));
        for x in (e0 + 1..=e1).map(|x| x % self.ne) { let w = d2(&self.v[x], &m); if w > fm { fm = w; arg = Some(x); } }
        (dd, fm, arg)
    }
    fn node_sharp_f(&self, p: usize, k: usize) -> bool {
        let (a, b) = (self.subs[p].af, self.sub(p + k).af);
        let dd = d2f(a, b);
        let m = midf(a, b);
        let mut fm = dd / 4.0;
        let (e0, e1) = (self.subs[p].e, self.edge_l(p + k));
        for x in (e0 + 1..=e1).map(|x| x % self.ne) { fm = fm.max(d2f(self.vf[x], m)); }
        5.0 * dd <= 4.0 * fm * (1.0 + 1e-12)
    }
}

/// Exact predicate on a pair given by (edge, parameter); e2 lifted (e2 >= e1; e2 = e1 + ne if
/// the arc goes all round).  Returns (d^2, F^2).
fn pair_q(v: &[Pt], e1: usize, t1: &Q, e2: usize, t2: &Q) -> (Q, Q) {
    let n = v.len();
    let pt = |e: usize, t: &Q| { let (p, r) = (&v[e % n], &v[(e + 1) % n]); (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1)) };
    let (a, b) = (pt(e1, t1), pt(e2, t2));
    let dd = d2(&a, &b);
    let m = mid(&a, &b);
    let mut fm = &dd / q(4);
    for x in e1 + 1..=e2 { fm = fm.max(d2(&v[x % n], &m)); }
    (dd, fm)
}
fn blunt(x: &(Q, Q)) -> bool { q(5) * &x.0 > q(4) * &x.1 }

/// Graph loop in an (n columns) x (offsets 0..=n) grid of allowed cells (ok[i*(n+1)+k]); a
/// horizontal step goes (i, k) -> (i + 1, k - 1).  Returns per column (lo, hi) offsets.
fn graph_loop(n: usize, ok: &[bool]) -> Option<Vec<(usize, usize)>> {
    let w = n + 1;
    let at = |i: usize, k: usize| k >= 1 && k < n && ok[(i % n) * w + k];
    // start column: fewest runs
    let runs = |i: usize| (1..n).filter(|&k| at(i, k) && !at(i, k - 1)).count();
    let s = (0..n).min_by_key(|&i| runs(i)).unwrap();
    let mut k = 1;
    while k < n {
        if !at(s, k) { k += 1; continue; }
        let (r0, mut r1) = (k, k);
        while at(s, r1 + 1) { r1 += 1; }
        k = r1 + 1;
        let mut ent = vec![vec![false; w]; n + 1];
        let mut rea = vec![vec![false; w]; n + 1];
        for x in r0..=r1 { ent[0][x] = true; rea[0][x] = true; }
        let mut alive = true;
        for c in 1..=n {
            let col = (s + c) % n;
            let mut any = false;
            for x in 2..n { if rea[c - 1][x] && at(col, x - 1) { ent[c][x - 1] = true; any = true; } }
            if !any { alive = false; break; }
            let mut x = 1;
            while x < n {
                if !at(col, x) { x += 1; continue; }
                let (a, mut b) = (x, x);
                while at(col, b + 1) { b += 1; }
                if (a..=b).any(|y| ent[c][y]) { for y in a..=b { rea[c][y] = true; } }
                x = b + 1;
            }
        }
        if !alive { continue; }
        let Some(yend) = (r0..=r1).find(|&y| ent[n][y]) else { continue };
        let mut band = vec![(0usize, 0usize); n];
        let mut y_next = yend; // entry offset of column c + 1
        for c in (1..n).rev() {
            let col = (s + c) % n;
            let x = y_next + 1; // exit offset of column c
            let (mut lo, mut hi) = (x, x);
            while at(col, lo - 1) { lo -= 1; }
            while at(col, hi + 1) { hi += 1; }
            let y = (lo..=hi).find(|&y| ent[c][y]).expect("entry");
            band[col] = (x.min(y), x.max(y));
            y_next = y;
        }
        let x0 = y_next + 1;
        band[s] = (x0.min(yend), x0.max(yend));
        return Some(band);
    }
    None
}

/// 8-connected path of `bad` cells from the bottom (offset 0) to the top (offset n).
fn blocking_path(n: usize, bad: &dyn Fn(usize, usize) -> bool) -> Option<Vec<(usize, usize)>> {
    let w = n + 1;
    let mut par: Vec<usize> = vec![usize::MAX; n * w];
    let mut qu = VecDeque::new();
    for i in 0..n { par[i * w] = i * w; qu.push_back((i, 0usize)); }
    while let Some((i, k)) = qu.pop_front() {
        for di in -1i64..=1 { for dj in -1i64..=1 {
            if di == 0 && dj == 0 { continue; }
            let k2 = k as i64 + dj - di;
            let i2 = ((i as i64 + di).rem_euclid(n as i64)) as usize;
            if k2 >= n as i64 {
                let mut path = vec![];
                let mut c = i * w + k;
                while c % w != 0 { path.push((c / w, c % w)); c = par[c]; }
                path.reverse();
                return Some(path);
            }
            if k2 < 1 { continue; }
            let k2 = k2 as usize;
            if par[i2 * w + k2] != usize::MAX || !bad(i2, k2) { continue; }
            par[i2 * w + k2] = i * w + k;
            qu.push_back((i2, k2));
        }}
    }
    None
}

fn angles(vf: &[F2]) -> Vec<f64> {
    let n = vf.len();
    (0..n).map(|i| {
        let (p, c, r) = (vf[(i + n - 1) % n], vf[i], vf[(i + 1) % n]);
        let (u, w) = ((p.0 - c.0, p.1 - c.1), (r.0 - c.0, r.1 - c.1));
        let ang = (w.0 * u.1 - w.1 * u.0).atan2(w.0 * u.0 + w.1 * u.1).to_degrees(); // from w to u, ccw
        if ang < 0.0 { ang + 360.0 } else { ang }
    }).collect()
}

struct Res { lines: Vec<String>, row: String }

fn analyse(name: &str, v0: &[Pt], g: Option<(Q, Q)>, s_known: Option<f64>, budget: f64, maxn: usize) -> Result<Res, String> {
    let t0 = Instant::now();
    if !is_simple(v0) { return Err("NOT SIMPLE".into()); }
    let mut v = v0.to_vec();
    let reversed = area2(&v).is_negative();
    if reversed { v.reverse(); }
    let rho_eps = rq(1, 100000);
    let lo2 = enclose_rho(&v, &rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + &rho_eps);
    let rho_hi2 = &rho_hi * &rho_hi;
    let sqrt2_rho_lo = sqrt_down(&(q(2) * &lo2));
    let mut L: Vec<String> = vec![];
    L.push(format!("polygon {name}: {} corners{}", v.len(), if reversed { " (given clockwise: reversed; corner indices below refer to the reversed list)" } else { "" }));
    L.push(format!("rho in [{:.9}, {:.9}] PROVED", f(&rho_lo), f(&rho_hi)));
    match &g { Some((a, b)) => L.push(format!("G = g_mid in [{:.9}, {:.9}] (certified by gapmid / refined)   G/rho <= {:.6}", f(a), f(b), f(b) / f(&rho_lo))), None => L.push("G: not available".into()) }
    // cap for c: G (c <= 1 in Theorem G'), else sqrt2 rho
    let cap_f = match &g { Some((_, b)) => f(b), None => f(&rho_hi) * 2f64.sqrt() };
    let cap_q = match &g { Some((a, _)) => a.clone(), None => sqrt2_rho_lo.clone() };
    let angs = angles(&v.iter().map(|p| (f(&p.0), f(&p.1))).collect::<Vec<_>>());
    let sharpc: Vec<String> = angs.iter().enumerate().filter(|(_, a)| **a < 48.19).map(|(i, a)| format!("{i}:{a:.1}")).collect();
    L.push(format!("corners with interior angle < 48.19 deg (tip pairs sharp): [{}]", sharpc.join(", ")));

    let mut best_c: Option<(Q, usize, String)> = None; // certified c, N, loop description
    let mut status_a = String::from("UNDECIDED");
    let mut a_detail = String::new();
    let mut block_detail: Vec<String> = vec![];
    let mut last_n = 0;
    let mut target = 64usize;
    let mut level_lines = vec![];
    loop {
        let gr = Grid::new(&v, target);
        let n = gr.n;
        if n > maxn { break; }
        last_n = n;
        let w = n + 1;
        let mut dmin2 = vec![0f64; n * w];
        let mut cert = vec![false; n * w];
        for i in 0..n { for k in 1..n {
            let (d, fm) = gr.cell_f(i, k);
            dmin2[i * w + k] = d;
            cert[i * w + k] = d > 0.0 && 5.0 * d > 4.0 * fm * (1.0 + 1e-9);
        }}
        let lam: Vec<bool> = (0..n * w).map(|x| { let (i, k) = (x / w, x % w); k >= 1 && k < n && gr.lam_ok_f(i, k) }).collect();
        // ---- Question A: graph loop, exact re-check of its cells
        let mut found_a: Option<Vec<(usize, usize)>> = None;
        let mut found_a2: Option<Vec<(usize, usize)>> = None;
        for pass in 0..2 {
            loop {
                let ok: Vec<bool> = (0..n * w).map(|x| cert[x] && (pass == 0 || lam[x])).collect();
                let Some(band) = graph_loop(n, &ok) else { break };
                let mut bad = false;
                for (i, &(lo, hi)) in band.iter().enumerate() { for k in lo..=hi {
                    if !gr.cert_q(i, k) { cert[i * w + k] = false; bad = true; }
                    if pass == 1 && !gr.lam_ok_q(i, k) { cert[i * w + k] = false; bad = true; }
                }}
                if !bad { if pass == 0 { found_a = Some(band) } else { found_a2 = Some(band) }; break; }
            }
        }
        let describe = |band: &Vec<(usize, usize)>| -> String {
            let mut dm: Option<Q> = None; let mut fl: Option<Q> = None;
            let (mut lmin, mut lmax) = (f64::INFINITY, 0f64);
            for (i, &(lo, hi)) in band.iter().enumerate() { for k in lo..=hi {
                let d = gr.dmin2_q(i, k); let fl2 = gr.flow2_q(i, k);
                if dm.as_ref().map_or(true, |x| d < *x) { dm = Some(d); }
                if fl.as_ref().map_or(true, |x| fl2 < *x) { fl = Some(fl2); }
                lmin = lmin.min(gr.pre_f[i + k] - gr.pre_f[i + 1]); lmax = lmax.max(gr.pre_f[i + k + 1] - gr.pre_f[i]);
            }}
            format!("height: d >= {:.6} (exact lower bound), F >= {:.6} (exact lower bound), forward arc length in [{:.4}, {:.4}] L (float)",
                f(&sqrt_down(&dm.unwrap())), f(&sqrt_down(&fl.unwrap())), lmin.max(0.0) / gr.l_f, lmax / gr.l_f)
        };
        let mut lvl = format!("N = {n}:");
        if let Some(b) = &found_a {
            status_a = "CERTIFIED GRAPH LOOP".into();
            a_detail = format!("graph loop (N = {n}): {}", describe(b));
            lvl += " certified graph loop;";
            if let Some(b2) = &found_a2 { a_detail += &format!("\ngraph loop with forward arc < L/2 on every cell (N = {n}): {}", describe(b2)); lvl += " also with arc < L/2;"; }
            else { a_detail += "\nno certified graph loop with forward arc < L/2 at this N"; lvl += " none with arc < L/2;"; }
        } else if status_a != "CERTIFIED GRAPH LOOP" {
            // general band (Theorem G): no 8-path of non-certified cells; certify the separating cells
            let nb = |i: usize, k: usize| !cert[i * w + k];
            match blocking_path(n, &nb) {
                None => {
                    // cells 8-adjacent to the bottom-reachable non-certified region must all be exact-certified
                    let mut ok_all = true;
                    let mut reach = vec![false; n * w];
                    let mut qu = VecDeque::new();
                    for i in 0..n { reach[i * w] = true; qu.push_back((i, 0usize)); }
                    let mut border = vec![];
                    while let Some((i, k)) = qu.pop_front() { for di in -1i64..=1 { for dj in -1i64..=1 {
                        let k2 = k as i64 + dj - di; if k2 < 1 || k2 >= n as i64 { continue; }
                        let (i2, k2) = (((i as i64 + di).rem_euclid(n as i64)) as usize, k2 as usize);
                        if reach[i2 * w + k2] { continue; }
                        if cert[i2 * w + k2] { border.push((i2, k2)); continue; }
                        reach[i2 * w + k2] = true; qu.push_back((i2, k2));
                    }}}
                    border.sort(); border.dedup();
                    for &(i, k) in &border { if !gr.cert_q(i, k) { ok_all = false; } }
                    if ok_all { status_a = "CERTIFIED BAND (not a graph: needs Theorem G, regions)".into(); a_detail = format!("N = {n}: {} certified cells separate bottom from top", border.len()); lvl += " certified non-graph band;"; }
                    else { lvl += " float band failed exact check;"; }
                }
                Some(_) => {
                    // node grid: 8-path of sharp nodes
                    let sharp = |p: usize, k: usize| gr.node_sharp_f(p, k);
                    if let Some(path) = blocking_path(n, &sharp) {
                        let mut ok = true;
                        let mut feats: Vec<(usize, usize, String)> = vec![];
                        let mut verts = std::collections::BTreeSet::new();
                        for &(p, k) in &path {
                            let (dd, fm, arg) = gr.node_q(p, k);
                            if q(5) * &dd > q(4) * &fm { ok = false; }
                            let s = match arg { Some(x) => { verts.insert(x); format!("v{x}") } None => "end".into() };
                            let item = (gr.subs[p].e, gr.sub(p + k).e, s);
                            if feats.last() != Some(&item) { feats.push(item); }
                        }
                        if ok {
                            status_a = "NO LOOP ON THE GRID".into();
                            block_detail = vec![format!("N = {n}: 8-connected path of {} SHARP node pairs (each exact: 5 d^2 <= 4 F^2) from the bottom to the top; the blunt nodes contain no 4-connected loop going once round", path.len())];
                            let fs: Vec<String> = feats.iter().take(60).map(|(a, b, s)| format!("(p on edge {a}, q on edge {b}, F at {s})")).collect();
                            block_detail.push(format!("path features (compressed{}): {}", if feats.len() > 60 { ", first 60" } else { "" }, fs.join(" ")));
                            let vs: Vec<String> = verts.iter().map(|&x| format!("v{x} (angle {:.1})", angs[x])).collect();
                            block_detail.push(format!("corners attaining F on the path: {}", vs.join(", ")));
                            lvl += " NO LOOP on node grid (exact);";
                        } else { lvl += " node path failed exact check;"; }
                    } else { lvl += " cells: no loop, nodes: loop (refine);"; }
                }
            }
        }
        // ---- Question B
        if found_a2.is_some() {
            // b(i,k) float, suffix minima
            let rho_hi2f = f(&rho_hi2);
            let mut bval = vec![f64::INFINITY; n * w];
            let mut vbest = vec![usize::MAX; n * w];
            for i in 0..n { for k in 1..=n {
                let d = if k == n { 0.0 } else { dmin2[i * w + k] };
                if d.sqrt() >= cap_f * (1.0 + 1e-6) { bval[i * w + k] = d.sqrt(); continue; }
                let (fl, vb) = gr.flow_f(i, k, d);
                vbest[i * w + k] = vb;
                bval[i * w + k] = if fl >= rho_hi2f * (1.0 + 1e-9) { f64::INFINITY } else { d.sqrt() };
            }}
            let mut suf = vec![f64::INFINITY; n * w];
            for i in 0..n { let mut m = f64::INFINITY; for k in (1..=n).rev() { m = m.min(bval[i * w + k]); suf[i * w + k] = m; } }
            let mut cands: Vec<f64> = suf.iter().cloned().filter(|x| x.is_finite() && *x < cap_f).collect();
            cands.push(cap_f);
            cands.sort_by(|a, b| a.partial_cmp(b).unwrap()); cands.dedup();
            let okc = |c: f64, cert: &Vec<bool>| -> Vec<bool> { (0..n * w).map(|x| cert[x] && lam[x] && suf[x] >= c).collect() };
            let (mut lo, mut hi) = (0usize, cands.len());
            while lo < hi { let mid = (lo + hi) / 2; if graph_loop(n, &okc(cands[mid], &cert)).is_some() { lo = mid + 1 } else { hi = mid } }
            if lo > 0 {
                let cf = cands[lo - 1];
                let band = graph_loop(n, &okc(cf, &cert)).unwrap();
                // exact: loop cells certified (already for found_a2 cells; re-check this band), lam, then c
                let mut good = true;
                for (i, &(l, h)) in band.iter().enumerate() { for k in l..=h { if !gr.cert_q(i, k) || !gr.lam_ok_q(i, k) { good = false; } } }
                if good {
                    let mut c = Q::from_float(cf * (1.0 - 1e-9)).unwrap().min(cap_q.clone());
                    for (i, &(l, _)) in band.iter().enumerate() { for k in l..=n {
                        let d = if k == n { Q::zero() } else { gr.dmin2_q(i, k) };
                        if d >= &c * &c { continue; }
                        let vb = vbest[i * w + k];
                        let mut fine = vb != usize::MAX && para_d2(&gr.v[vb], &gr.para_q(i, k)) >= rho_hi2;
                        if !fine { fine = gr.flow2_q(i, k) >= rho_hi2; }
                        if !fine { c = sqrt_down(&d); }
                    }}
                    let better = best_c.as_ref().map_or(true, |(b, _, _)| c > *b);
                    lvl += &format!(" c = {:.6} (exact);", f(&c));
                    if better { best_c = Some((c, n, describe(&band))); }
                } else { lvl += " B-loop failed exact check;"; }
            }
        }
        level_lines.push(lvl);
        let el = t0.elapsed().as_secs_f64();
        let done_b = match (&best_c, &g) { (Some((c, _, _)), Some((glo, _))) => *c >= glo * rq(99, 100), _ => false };
        if done_b || el > budget || status_a.starts_with("NO LOOP") && el * 5.0 > budget { break; }
        target *= 2;
    }
    L.push(format!("levels: {}", level_lines.join("  |  ")));
    L.push(format!("QUESTION A: {status_a}"));
    if !a_detail.is_empty() { L.push(a_detail.clone()); }
    for b in &block_detail { L.push(b.clone()); }
    let (cstr, bstr, cls);
    match &best_c {
        Some((c, n, desc)) => {
            let ratio = g.as_ref().map(|(_, gh)| f(c) / f(gh));
            let bound = match &g { Some((glo, _)) => c.clone().min(glo.clone()).min(sqrt2_rho_lo.clone()), None => c.clone().min(sqrt2_rho_lo.clone()) };
            cstr = format!("{:.9}", f(c));
            bstr = format!("{:.9}", f(&bound));
            cls = match ratio { Some(r) if r >= 0.99 => "c>=0.99G", Some(_) => "c<0.99G", None => "noG" };
            L.push(format!("QUESTION B: certified c = {:.9} (N = {n}; exact: every cell at or above the loop has d_min >= c or F_low >= rho_hi; loop cells certified blunt, forward arc < L/2){}",
                f(c), ratio.map_or(String::new(), |r| format!("   c/G_hi >= {r:.6}"))));
            L.push(format!("  loop: {desc}"));
            L.push(format!("  CONDITIONAL on the UNREFEREED Theorem G': S >= min(sqrt2 rho, c, G) >= {:.9}  (min(sqrt2 rho_lo, G_lo) = {}){}", f(&bound),
                g.as_ref().map_or("n/a".into(), |(glo, _)| format!("{:.9}", f(&glo.clone().min(sqrt2_rho_lo.clone())))),
                s_known.map_or(String::new(), |s| format!("   (S = {s:.9} known)"))));
        }
        None => { cstr = "-".into(); bstr = "-".into(); cls = "noBloop"; L.push("QUESTION B: no certified graph loop with forward arc < L/2: no bound".into()); }
    }
    let gstr = g.as_ref().map_or("-".into(), |(a, b)| format!("{:.9}\t{:.9}", f(a), f(b)));
    let row = format!("ROW\t{name}\t{}\t{:.9}\t{gstr}\t{status_a}\t{cls}\t{cstr}\t{bstr}\t{last_n}\t{:.1}s", v.len(), f(&rho_lo), t0.elapsed().as_secs_f64());
    L.push(row.clone());
    Ok(Res { lines: L, row })
}

fn validation() {
    use doorways::selfcheck::{poly, Checks};
    let mut c = Checks::new("bluntloop");
    c.library();
    let sq = poly("0,0;2,0;2,2;0,2");
    let h = rq(1, 2);
    let x = pair_q(&sq, 0, &h, 2, &h);
    c.case("square 2x2: a = (1,0), b = (1,2), forward arc via (2,0), (2,2): d^2 = 4, F^2 = 2", "d^2 4, F^2 2, BLUNT (20 > 8)", &format!("d^2 {}, F^2 {}, {}", x.0, x.1, if blunt(&x) { "BLUNT" } else { "SHARP" }), x.0 == q(4) && x.1 == q(2) && blunt(&x));
    let x = pair_q(&sq, 1, &h, 2, &h);
    c.case("square 2x2: a = (2,1), b = (1,2) across the corner (2,2): d^2 = 2, F^2 = 1/2", "BLUNT (10 > 2)", &format!("d^2 {}, F^2 {}, {}", x.0, x.1, if blunt(&x) { "BLUNT" } else { "SHARP" }), x.0 == q(2) && x.1 == h && blunt(&x));
    let x = pair_q(&sq, 0, &h, 3, &h);
    c.case("NEGATIVE square 2x2: a = (1,0), b = (0,1) with the LONG forward arc via (2,0),(2,2),(0,2): d^2 = 2, F^2 = 9/2", "SHARP (10 <= 18)", &format!("d^2 {}, F^2 {}, {}", x.0, x.1, if blunt(&x) { "BLUNT" } else { "SHARP" }), x.0 == q(2) && x.1 == rq(9, 2) && !blunt(&x));
    // 12 rational points on the unit circle.  Chord with forward arc of angle phi: minor arc
    // F = d/2 (blunt); major arc F = 1 + |cos(phi/2)|, d = 2 sin(phi/2): blunt iff |cos(phi/2)| < 2/3.
    let circ = poly("1,0;4/5,3/5;3/5,4/5;0,1;-3/5,4/5;-4/5,3/5;-1,0;-4/5,-3/5;-3/5,-4/5;0,-1;3/5,-4/5;4/5,-3/5");
    let z = Q::zero();
    let x = pair_q(&circ, 7, &z, 11, &z);
    c.case("circle 12-gon: minor arc (-4/5,-3/5) -> (4/5,-3/5): F = d/2", "F^2 = d^2/4 = 16/25, BLUNT", &format!("F^2 {}, d^2/4 {}, {}", x.1, &x.0 / q(4), if blunt(&x) { "BLUNT" } else { "SHARP" }), x.1 == &x.0 / q(4) && x.1 == rq(16, 25) && blunt(&x));
    let x = pair_q(&circ, 11, &z, 7 + 12, &z);
    c.case("circle 12-gon: major arc (4/5,-3/5) -> (-4/5,-3/5), |cos(phi/2)| = 3/5 < 2/3: F = 8/5 = d", "d^2 = F^2 = 64/25, BLUNT (5 > 4)", &format!("d^2 {}, F^2 {}, {}", x.0, x.1, if blunt(&x) { "BLUNT" } else { "SHARP" }), x.0 == rq(64, 25) && x.1 == rq(64, 25) && blunt(&x));
    let x = pair_q(&circ, 10, &z, 8 + 12, &z);
    c.case("NEGATIVE circle 12-gon: major arc (3/5,-4/5) -> (-3/5,-4/5), |cos(phi/2)| = 4/5 > 2/3: d = 6/5, F = 9/5", "SHARP (180 <= 324 in 25ths)", &format!("d^2 {}, F^2 {}, {}", x.0, x.1, if blunt(&x) { "BLUNT" } else { "SHARP" }), x.0 == rq(36, 25) && x.1 == rq(81, 25) && !blunt(&x));
    // cell bounds against exact values at sample points (circle, N about 24)
    let gr = Grid::new(&circ, 24);
    let mut okb = true; let mut tested = 0;
    for i in (0..gr.n).step_by(5) { for k in (2..gr.n - 1).step_by(3) {
        let (dm, fx, fl) = (gr.dmin2_q(i, k), gr.fmax2_q(i, k), gr.flow2_q(i, k));
        let (s, t) = (&gr.subs[i], gr.sub(i + k));
        let mut fmax_seen = Q::zero();
        for a in 0..=2 { for b in 0..=2 {
            let (ta, tb) = (rq(a, 2), rq(b, 2));
            let pa = (&s.a.0 + &ta * (&s.b.0 - &s.a.0), &s.a.1 + &ta * (&s.b.1 - &s.a.1));
            let pb = (&t.a.0 + &tb * (&t.b.0 - &t.a.0), &t.a.1 + &tb * (&t.b.1 - &t.a.1));
            let dd = d2(&pa, &pb); let m = mid(&pa, &pb);
            let mut ff = &dd / q(4);
            for xx in gr.arc(i, k) { ff = ff.max(d2(&gr.v[xx], &m)); }
            if dd < dm || ff > fx || ff < fl { okb = false; }
            if a != 1 && b != 1 { fmax_seen = fmax_seen.max(ff); }
            tested += 1;
        }}
        if fmax_seen != fx { okb = false; } // F_max^2 is attained at a corner pair (convexity)
    }}
    c.case("cell bounds on the circle 12-gon: d_min^2 <= d^2, F_low^2 <= F^2 <= F_max^2 at 9 exact points per cell, F_max^2 attained at a corner pair", "all hold", &format!("{tested} points: {}", if okb { "all hold" } else { "a violation" }), okb);
    // loop search on synthetic grids
    let n = 10; let w = n + 1;
    let full: Vec<bool> = (0..n * w).map(|x| x % w >= 1 && x % w < n).collect();
    c.case("graph loop on a full grid", "a loop", if graph_loop(n, &full).is_some() { "a loop" } else { "none" }, graph_loop(n, &full).is_some());
    let mut cut = full.clone(); for k in 0..w { cut[3 * w + k] = false; }
    c.case("NEGATIVE graph loop with one empty column", "none", if graph_loop(n, &cut).is_some() { "a loop" } else { "none" }, graph_loop(n, &cut).is_none());
    let bp = blocking_path(n, &|i, _| i == 3);
    c.case("NEGATIVE blocking path through the empty column found (8-connected)", "a path", if bp.is_some() { "a path" } else { "none" }, bp.is_some());
    let bp2 = blocking_path(n, &|_, _| false);
    c.case("no blocking path on the full grid", "none", if bp2.is_some() { "a path" } else { "none" }, bp2.is_none());
    // staircase: only offset 5 in even columns and 4..5 in odd: horizontal steps lower the offset by 1
    let mut st = vec![false; n * w];
    for i in 0..n { st[i * w + 5] = true; st[i * w + 6] = true; }
    c.case("graph loop on a band of offsets 5..6 (each step needs the offset below)", "a loop", if graph_loop(n, &st).is_some() { "a loop" } else { "none" }, graph_loop(n, &st).is_some());
    let mut st1 = vec![false; n * w];
    for i in 0..n { st1[i * w + 5] = true; }
    c.case("NEGATIVE one-offset band (a horizontal step needs offset 4, absent): no graph loop", "none", if graph_loop(n, &st1).is_some() { "a loop" } else { "none" }, graph_loop(n, &st1).is_none());
    // full pipeline: square and circle 12-gon must have a certified graph loop with arc < L/2
    for (nm, p) in [("square 2x2", sq.clone()), ("circle 12-gon", circ.clone())] {
        match analyse(nm, &p, None, None, 1.0, 300) {
            Ok(r) => { let ok = r.row.contains("CERTIFIED GRAPH LOOP") && !r.row.contains("noBloop");
                c.case(&format!("{nm}: pipeline (opposite pairs are blunt by hand)"), "CERTIFIED GRAPH LOOP with arc < L/2", r.row.split('\t').skip(5).take(3).collect::<Vec<_>>().join(" ").as_str(), ok) }
            Err(e) => c.case(nm, "loop", &e, false),
        }
    }
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut list, mut out, mut budget, mut maxn) = (None, String::from("results/blunt"), 20.0f64, 1200usize);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--list" => { list = Some(args[i + 1].clone()); i += 1 }
            "--out" => { out = args[i + 1].clone(); i += 1 }
            "--budget" => { budget = args[i + 1].parse().map_err(|_| "budget")?; i += 1 }
            "--maxn" => { maxn = args[i + 1].parse().map_err(|_| "maxn")?; i += 1 }
            o => return Err(format!("unknown argument {o}")),
        }
        i += 1;
    }
    validation();
    let text = std::fs::read_to_string(list.ok_or("usage: bluntloop --list FILE")?).map_err(|e| e.to_string())?;
    for line in text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let parts: Vec<&str> = line.split('|').collect();
        let name = parts[0].trim().to_string();
        let ptxt = if let Some(p) = parts[1].strip_prefix('@') {
            let b = std::fs::read_to_string(p.trim()).map_err(|e| format!("{p}: {e}"))?;
            b.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty")?.to_string()
        } else { parts[1].to_string() };
        let g = match (parts.get(2), parts.get(3)) {
            (Some(a), Some(b)) if !a.trim().is_empty() && !b.trim().is_empty() => Some((parse_q(a)?, parse_q(b)?)),
            _ => None,
        };
        let s = parts.get(4).and_then(|x| x.trim().parse::<f64>().ok());
        let res = parse_poly(&ptxt).and_then(|v| analyse(&name, &v, g, s, budget, maxn));
        let safe: String = name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.' { c } else { '_' }).collect();
        match res {
            Ok(r) => {
                let mut fh = std::fs::File::create(format!("{out}/{safe}.txt")).map_err(|e| e.to_string())?;
                writeln!(fh, "# bluntloop: blunt loops for Theorem G' (the theorem is UNREFEREED; this file is about whether its hypothesis is met).\n# All statuses below are exact/certified unless labelled float.").ok();
                for l in &r.lines { writeln!(fh, "{l}").ok(); }
                println!("{}", r.row);
            }
            Err(e) => println!("ERROR\t{name}\t{e}"),
        }
        std::io::stdout().flush().ok();
    }
    Ok(())
}

fn main() { if let Err(e) = run() { println!("ERROR {e}"); std::process::exit(1); } }
