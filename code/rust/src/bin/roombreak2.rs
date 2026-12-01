//! roombreak2: round two of the attack on (GAP-door).
//!
//!   M a simple polygon with g(M) = rho(M); P = M with a door of width <= rho/10 cut in one side
//!   and an arc attached outside, rho(P) = rho(M).  Claim: P has a rho-large cyclic inscribed square.
//!
//!   roombreak2 validate
//!   roombreak2 search OUTFILE SECS THREADS      nearly greedy search for one-square rooms
//!   roombreak2 room  "<poly>" NAME              exact data of a room (eps 1e-6): squares, g = rho, nondegeneracy
//!   roombreak2 doors "<poly>" NAME OUTDIR [nobent]   doors at the corners of the big cyclic squares
//!
//! LEVELS.  Floating point only PROPOSES polygons (mutations, the fp prefilter of the search,
//! where a door is cut, the direction of a corridor).  A proposed polygon is written with 6
//! (search) or 9 (doors) decimals and read back as rationals.  Everything REPORTED about it is
//! exact: simplicity, the complete list of inscribed squares (doorways::exact; a sliding family
//! makes the polygon UNDECIDED / rejected), cyclic order, thresholds theta_f, theta_b (rational
//! squared distances), corner on a wall of M (rational), door width (rational), the inradius by a
//! PROVED enclosure [rho_lo, rho_hi], g = rho by the certificate of sqrt2n (copied unchanged:
//! every circle of radius r in [rho_lo, rho_hi] about a boundary point meets the polygon in
//! exactly 2 points), the direction of the line L of a corner and sin^2 of its angle with the
//! wall (rational).  A comparison inside the enclosure is UNDECIDED, never guessed; in the search
//! an undecided polygon is rejected.  Printed decimals are renderings of exact numbers / rho_lo.
use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qcross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len();
    let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len();
    let (ka, kb) = (qkey(a, a, n), qkey(a, b, n));
    let mut m = Q::zero();
    for w in 0..n {
        let kw = qkey(a, &(w, Q::zero()), n);
        if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) }
    }
    m
}
fn on_seg(p: &Pt, a: &Pt, b: &Pt) -> bool {
    let (d, w) = (qsub(b, a), qsub(p, a));
    if !qcross(&d, &w).is_zero() { return false }
    let t = qdot(&w, &d);
    !t.is_negative() && t <= qdot(&d, &d)
}

struct SqRep { side2: Q, cyclic: bool, tf: Q, tb: Q, nm: usize, vertex_corner: bool, edges: [usize; 4], corners: [Pt; 4] }
struct Rep { n: usize, simple: bool, nsq: usize, fam: usize, lo2: Q, hi2: Q, sq: Vec<SqRep> }

/// Exact report (as roombreak::report; `nm` = number of corners on walls of M).
fn report(v: &[Pt], mwall: &[bool], eps: &Q) -> Result<Rep, String> {
    let n = v.len();
    if !exact::is_simple(v) { return Ok(Rep { n, simple: false, nsq: 0, fam: 0, lo2: Q::zero(), hi2: Q::zero(), sq: vec![] }) }
    let res = exact::inscribed_squares(v);
    let lo2 = exact::enclose_rho(v, eps, 40_000_000)?;
    let one_eps = Q::one() + eps;
    let hi2 = &lo2 * &one_eps * &one_eps;
    let mut out = Vec::new();
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: Option<[usize; 4]> = if order == [1, 2, 3] { Some([0, 1, 2, 3]) } else if order == [3, 2, 1] { Some([0, 3, 2, 1]) } else { None };
        let (mut tf, mut tb) = (Q::zero(), Q::zero());
        if let Some(y) = y {
            let (mut f, mut b): (Option<Q>, Option<Q>) = (None, None);
            for i in 0..4 {
                let (a, bb) = (y[i], y[(i + 3) % 4]);
                let rf = qarc(v, &p[a], &p[bb], &s.corners[a]).max(s.side2.clone());
                let rb = qarc(v, &p[a], &p[bb], &s.corners[bb]).max(s.side2.clone());
                f = Some(match f { Some(x) => x.min(rf), None => rf });
                b = Some(match b { Some(x) => x.min(rb), None => rb });
            }
            tf = f.unwrap_or_else(Q::zero);
            tb = b.unwrap_or_else(Q::zero);
        }
        let nm = s.corners.iter().filter(|c| (0..n).any(|e| mwall[e] && on_seg(c, &v[e], &v[(e + 1) % n]))).count();
        let vertex_corner = p.iter().any(|q| q.1.is_zero());
        out.push(SqRep { side2: s.side2.clone(), cyclic: y.is_some(), tf, tb, nm, vertex_corner, edges: s.edges, corners: s.corners.clone() });
    }
    Ok(Rep { n, simple: true, nsq: res.squares.len(), fam: res.families.len(), lo2, hi2, sq: out })
}
/// +1 proved x2 >= c * rho^2, -1 proved x2 < c * rho^2, 0 undecided (c = num/den).
fn st(x2: &Q, r: &Rep, num: i64, den: i64) -> i32 {
    let c = Q::new(num.into(), den.into());
    if x2 >= &(&c * &r.hi2) { 1 } else if x2 < &(&c * &r.lo2) { -1 } else { 0 }
}
struct Verdict { ncyc: usize, nbig: usize, nbig_m: usize, nbig_und: usize, nf: usize, nb: usize, phi_f: f64, phi_b: f64, e1: &'static str, smax_cyc: f64, smax_any: f64, carrier_nm: usize, carrier_side: f64 }
fn verdict(r: &Rep) -> Verdict {
    let rho = exact::f(&r.lo2).sqrt();
    let (mut ncyc, mut nbig_m, mut nbig, mut nbig_und, mut nf, mut nb) = (0, 0, 0, 0, 0, 0);
    let (mut mf, mut mb, mut smax) = (Q::zero(), Q::zero(), Q::zero());
    let (mut und_f, mut und_b) = (false, false);
    let (mut carrier_nm, mut carrier_side, mut best) = (0usize, 0.0, Q::zero());
    for s in r.sq.iter().filter(|s| s.cyclic) {
        ncyc += 1;
        smax = smax.max(s.side2.clone());
        match st(&s.side2, r, 1, 2) { 1 => { nbig += 1; if s.nm == 4 { nbig_m += 1 } } 0 => nbig_und += 1, _ => {} }
        match st(&s.tf, r, 1, 1) { 1 => nf += 1, 0 => und_f = true, _ => {} }
        match st(&s.tb, r, 1, 1) { 1 => nb += 1, 0 => und_b = true, _ => {} }
        let m = s.tf.clone().min(s.tb.clone());
        if m > best { best = m; carrier_nm = s.nm; carrier_side = exact::f(&s.side2).sqrt() / rho; }
        mf = mf.max(s.tf.clone());
        mb = mb.max(s.tb.clone());
    }
    let complete = r.fam == 0;
    let e1 = if nf > 0 && nb > 0 { "holds" } else if und_f || und_b || !complete { "UNDECIDED" } else { "FAILS" };
    let smax_any = r.sq.iter().map(|s| exact::f(&s.side2)).fold(0.0, f64::max).sqrt() / rho;
    Verdict { ncyc, nbig, nbig_m, nbig_und, nf, nb, phi_f: exact::f(&mf).sqrt() / rho, phi_b: exact::f(&mb).sqrt() / rho, e1, smax_cyc: exact::f(&smax).sqrt() / rho, smax_any, carrier_nm, carrier_side }
}

/// Exact: velocities of the four corners along the one-parameter family of squares whose
/// corners k != j stay on the LINES of their edges.  None if that family is not a line.
fn trace_exact(v: &[Pt], edges: [usize; 4], j: usize) -> Option<[Pt; 4]> {
    let n = v.len();
    let mut rows: Vec<[Q; 4]> = Vec::new();
    for k in 0..4 {
        if k == j { continue }
        let (a, b) = (&v[edges[k]], &v[(edges[k] + 1) % n]);
        let (nx, ny) = (-(&b.1 - &a.1), &b.0 - &a.0);
        let rt = (ny.clone(), -nx.clone());
        let av = match k { 0 => (Q::zero(), Q::zero()), 1 => (nx.clone(), ny.clone()), 2 => (&nx + &rt.0, &ny + &rt.1), _ => rt };
        rows.push([nx, ny, av.0, av.1]);
    }
    let det3 = |c: [usize; 3]| -> Q {
        let m = |r: usize, k: usize| &rows[r][c[k]];
        m(0, 0) * (m(1, 1) * m(2, 2) - m(1, 2) * m(2, 1)) - m(0, 1) * (m(1, 0) * m(2, 2) - m(1, 2) * m(2, 0)) + m(0, 2) * (m(1, 0) * m(2, 1) - m(1, 1) * m(2, 0))
    };
    let mut ker: Vec<Q> = Vec::new();
    for i in 0..4 {
        let cols: Vec<usize> = (0..4).filter(|&c| c != i).collect();
        let d = det3([cols[0], cols[1], cols[2]]);
        ker.push(if i % 2 == 0 { d } else { -d });
    }
    if ker.iter().all(Zero::is_zero) { return None }
    let (dp, dv) = ((ker[0].clone(), ker[1].clone()), (ker[2].clone(), ker[3].clone()));
    let rdv = (-dv.1.clone(), dv.0.clone());
    Some([dp.clone(), (&dp.0 + &dv.0, &dp.1 + &dv.1), (&dp.0 + &dv.0 + &rdv.0, &dp.1 + &dv.1 + &rdv.1), (&dp.0 + &rdv.0, &dp.1 + &rdv.1)])
}
/// Exact (sin^2 of the angle between L and the wall of corner j, kappa_j^2 = max_k |v_k|^2 / |v_j|^2).
fn nondeg(v: &[Pt], edges: [usize; 4], j: usize) -> Option<(Q, Q)> {
    let n = v.len();
    let vel = trace_exact(v, edges, j)?;
    let u = qsub(&v[(edges[j] + 1) % n], &v[edges[j]]);
    let vv = qdot(&vel[j], &vel[j]);
    if vv.is_zero() { return None }
    let c = qcross(&vel[j], &u);
    let sin2 = &c * &c / (&vv * qdot(&u, &u));
    let mut k2 = Q::zero();
    for k in 0..4 { if k != j { k2 = k2.max(qdot(&vel[k], &vel[k]) / &vv) } }
    Some((sin2, k2))
}

// ---------------------------------------------------------------- g = rho certificate (copied unchanged from sqrt2n.rs)
mod cert {
    use doorways::exact::{Pt, Q};
    use num_traits::{Signed, Zero, One};
    fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
    fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
    fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
    fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
    fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + (&b.0 - &a.0) * t, &a.1 + (&b.1 - &a.1) * t) }
    fn pseg(p: &Pt, a: &Pt, b: &Pt) -> Q {
        let d = sub(b, a);
        let dd = dot(&d, &d);
        if dd.is_zero() { return d2(p, a); }
        let mut t = dot(&sub(p, a), &d) / dd;
        if t.is_negative() { t = Q::zero(); }
        if t > Q::one() { t = Q::one(); }
        d2(p, &lerp(a, b, &t))
    }
    fn proper_cross(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
        let o = |p: &Pt, q: &Pt, r: &Pt| cross(&sub(q, p), &sub(r, p));
        let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
        ((d1.is_positive() && d2.is_negative()) || (d1.is_negative() && d2.is_positive()))
            && ((d3.is_positive() && d4.is_negative()) || (d3.is_negative() && d4.is_positive()))
    }
    fn segseg(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
        if proper_cross(a, b, c, d) { return Q::zero(); }
        pseg(a, c, d).min(pseg(b, c, d)).min(pseg(c, a, b)).min(pseg(d, a, b))
    }
    #[derive(Clone, Copy, PartialEq)]
    enum St { In, Out, Unk }
    fn count(v: &[Pt], e: usize, a0: &Pt, a1: &Pt, lo2: &Q, hi2: &Q) -> Option<usize> {
        let n = v.len();
        let st: Vec<St> = (0..n)
            .map(|i| {
                let mx = d2(a0, &v[i]).max(d2(a1, &v[i]));
                let mn = pseg(&v[i], a0, a1);
                if &mx < lo2 { St::In } else if &mn > hi2 { St::Out } else { St::Unk }
            })
            .collect();
        let increasing = |i: usize, j: usize| -> bool {
            let d = sub(&v[j], &v[i]);
            dot(&sub(&v[i], a0), &d).is_positive() && dot(&sub(&v[i], a1), &d).is_positive()
        };
        let (_p_own, q_own) = (e, (e + 1) % n);
        let mut total = 0usize;
        let order: Vec<usize> = (0..n).map(|k| (q_own + k) % n).collect();
        let mut seq: Vec<(St, Option<usize>)> = Vec::with_capacity(n + 2);
        seq.push((St::In, None));
        for &i in &order { seq.push((st[i], Some(i))); }
        seq.push((St::In, None));
        let m = seq.len();
        let mut k = 0;
        while k + 1 < m {
            let (s0, i0) = seq[k];
            let (s1, i1) = seq[k + 1];
            match (s0, s1) {
                (St::In, St::In) => {}
                (St::In, St::Out) | (St::Out, St::In) => total += 1,
                (St::Out, St::Out) => {
                    let (i, j) = (i0?, i1?);
                    if &segseg(a0, a1, &v[i], &v[j]) <= hi2 { return None; }
                }
                (_, St::Unk) => {
                    if k + 2 >= m { return None; }
                    let (s2, i2) = seq[k + 2];
                    let mid = i1?;
                    let ok = match (s0, s2) {
                        (St::In, St::Out) => match i2 { Some(j) => increasing(mid, j), None => false },
                        (St::Out, St::In) => match i0 { Some(i) => increasing(mid, i), None => false },
                        _ => false,
                    };
                    if !ok { return None; }
                    total += 1;
                    k += 2;
                    continue;
                }
                (St::Unk, _) => return None,
            }
            k += 1;
        }
        Some(total)
    }
    pub fn certify(v: &[Pt], r_lo: &Q, r_hi: &Q, max_depth: usize) -> Result<(usize, usize), String> {
        let n = v.len();
        let (lo2, hi2) = (r_lo * r_lo, r_hi * r_hi);
        let two = Q::from_integer(2.into());
        let mut pieces = 0usize;
        let mut deepest = 0usize;
        for e in 0..n {
            let (p, q) = (v[e].clone(), v[(e + 1) % n].clone());
            let mut stack: Vec<(Q, Q, usize)> = vec![(Q::zero(), Q::one(), 0)];
            while let Some((t0, t1, depth)) = stack.pop() {
                let (a0, a1) = (lerp(&p, &q, &t0), lerp(&p, &q, &t1));
                match count(v, e, &a0, &a1, &lo2, &hi2) {
                    Some(2) => { pieces += 1; deepest = deepest.max(depth); }
                    Some(c) => return Err(format!("side {e}, parameter [{:.9}, {:.9}]: the circles meet the polygon in {c} points, not 2", doorways::exact::f(&t0), doorways::exact::f(&t1))),
                    None => {
                        if depth >= max_depth { return Err(format!("side {e}, parameter [{:.12}, {:.12}]: undecided at depth {depth}", doorways::exact::f(&t0), doorways::exact::f(&t1))); }
                        let tm = (&t0 + &t1) / &two;
                        stack.push((t0, tm.clone(), depth + 1));
                        stack.push((tm, t1, depth + 1));
                    }
                }
            }
        }
        Ok((pieces, deepest))
    }
}
/// g = rho PROVED for the enclosure of the report (true), or not proved (false).
fn g_equals_rho(v: &[Pt], r: &Rep, depth: usize) -> Result<(usize, usize), String> {
    let r_lo = exact::sqrt_down(&r.lo2);
    let r_hi = exact::sqrt_up(&r.hi2);
    cert::certify(v, &r_lo, &r_hi, depth)
}

// ---------------------------------------------------------------- exact evaluation of a room
struct RoomEv { nbig: usize, s_cyc: f64, s_any: f64, sin2min: f64, kappa: f64, nsq: usize, ncyc: usize }
/// Exact qualification of a room: simple, no sliding family, g = rho proved, the number of
/// cyclic squares of side >= rho/sqrt2 decided, no big-square corner at a vertex.  Err = rejected (reason).
fn room_eval(v: &[Pt], eps: &Q, depth: usize) -> Result<RoomEv, String> {
    let r = report(v, &vec![true; v.len()], eps)?;
    if !r.simple { return Err("not simple".into()) }
    if r.fam > 0 { return Err("sliding family".into()) }
    let w = verdict(&r);
    if w.nbig_und > 0 { return Err("big/small undecided".into()) }
    g_equals_rho(v, &r, depth).map_err(|e| format!("g = rho not proved: {e}"))?;
    let (mut sin2min, mut kmax) = (f64::INFINITY, 0.0f64);
    for s in r.sq.iter().filter(|s| s.cyclic && st(&s.side2, &r, 1, 2) == 1) {
        if s.vertex_corner { return Err("corner of a big square at a vertex".into()) }
        for j in 0..4 {
            let (s2, k2) = nondeg(v, s.edges, j).ok_or("degenerate square")?;
            if s2.is_zero() { return Err("degenerate square".into()) }
            sin2min = sin2min.min(exact::f(&s2));
            kmax = kmax.max(exact::f(&k2).sqrt());
        }
    }
    Ok(RoomEv { nbig: w.nbig, s_cyc: w.smax_cyc, s_any: w.smax_any, sin2min, kappa: kmax, nsq: r.nsq, ncyc: w.ncyc })
}

// ---------------------------------------------------------------- floating point (proposals only)
type V2 = (f64, f64);
fn fl(v: &[Pt]) -> Vec<V2> { v.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect() }
fn enc(v: &[V2], dec: usize) -> String { v.iter().map(|p| format!("{:.*},{:.*}", dec, p.0, dec, p.1)).collect::<Vec<_>>().join(";") }
fn dv(v: &[V2]) -> Vec<DVec2> { v.iter().map(|p| DVec2::new(p.0, p.1)).collect() }
fn fcross(a: DVec2, b: DVec2) -> f64 { a.x * b.y - a.y * b.x }
fn fseg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    (a + d * t - p).length()
}
fn fbdist(v: &[DVec2], p: DVec2) -> f64 { let n = v.len(); (0..n).map(|i| fseg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min) }
fn finside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) { c = !c; }
    }
    c
}
fn fsimple(v: &[DVec2]) -> bool {
    let n = v.len();
    let o = |p: DVec2, q: DVec2, r: DVec2| fcross(q - p, r - p);
    for i in 0..n {
        for j in i + 2..n {
            if i == 0 && j == n - 1 { continue }
            let (a, b, c, d) = (v[i], v[i + 1], v[j], v[(j + 1) % n]);
            let (d1, d2, d3, d4) = (o(c, d, a), o(c, d, b), o(a, b, c), o(a, b, d));
            if (d1 > 0.0) != (d2 > 0.0) && (d3 > 0.0) != (d4 > 0.0) { return false }
        }
    }
    true
}
fn finradius(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 40usize;
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if finside(v, p) { cand.push((fbdist(v, p), p)); }
    } }
    cand.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(6) {
        let (mut d, mut p) = (d0, p0);
        let mut h = (hi - lo).max_element() / g as f64;
        while h > 1e-10 {
            let mut moved = false;
            for k in 0..8 {
                let a = k as f64 * std::f64::consts::PI / 4.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if finside(v, q) { let dq = fbdist(v, q); if dq > d { d = dq; p = q; moved = true; } }
            }
            if !moved { h *= 0.5; }
        }
        best = best.max(d);
    }
    best
}
fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn ftrace_dir(v: &[DVec2], edges: [usize; 4], j: usize) -> Option<DVec2> {
    let n = v.len();
    let mut rows: Vec<[f64; 4]> = Vec::new();
    for k in 0..4 {
        if k == j { continue }
        let (a, b) = (v[edges[k]], v[(edges[k] + 1) % n]);
        let (nx, ny) = (-(b.y - a.y), b.x - a.x);
        let rt = (ny, -nx);
        let av = match k { 0 => (0.0, 0.0), 1 => (nx, ny), 2 => (nx + rt.0, ny + rt.1), _ => rt };
        rows.push([nx, ny, av.0, av.1]);
    }
    let mut ker = [0.0f64; 4];
    for (i, kv) in ker.iter_mut().enumerate() {
        let cols: Vec<usize> = (0..4).filter(|&c| c != i).collect();
        let m = [0, 1, 2].map(|r| [rows[r][cols[0]], rows[r][cols[1]], rows[r][cols[2]]]);
        *kv = if i % 2 == 0 { det3(m) } else { -det3(m) };
    }
    let (dp, dvv) = (DVec2::new(ker[0], ker[1]), DVec2::new(ker[2], ker[3]));
    let rdv = DVec2::new(-dvv.y, dvv.x);
    let d = match j { 0 => dp, 1 => dp + dvv, 2 => dp + dvv + rdv, _ => dp + rdv };
    if d.length() < 1e-14 { None } else { Some(d.normalize()) }
}
/// Floating-point guess of (nbig, S_cyc / rho, sin^2 min); None if the polygon looks unusable.
fn fp_eval(v: &[DVec2]) -> Option<(usize, f64, f64)> {
    let n = v.len();
    if !fsimple(v) { return None }
    let diam = fp::diameter(v);
    for i in 0..n {
        let (a, b, c) = (v[(i + n - 1) % n], v[i], v[(i + 1) % n]);
        if (c - b).length() < diam / 300.0 { return None }
        let s = fcross((b - a).normalize(), (c - b).normalize()).abs();
        if s < 0.02 { return None } // nearly straight or nearly folded vertex
    }
    let rho = finradius(v);
    if rho <= 0.0 || diam > 30.0 * rho { return None }
    let (g1, _, _) = fp::neck_width_r(v, rho, 16);
    if g1 < rho * 0.9999 { return None }
    let (g2, _, _) = fp::neck_width_r(v, rho * 1.002, 16);
    if g2 < rho * 1.0019 { return None }
    let sq = fp::squares(v);
    let (mut nbig, mut smax, mut sin2) = (0usize, 0.0f64, f64::INFINITY);
    for s in &sq {
        let pos: Vec<f64> = (0..4).map(|j| { let e = s.e[j]; let d = v[(e + 1) % n] - v[e]; e as f64 + ((s.c[j] - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0) }).collect();
        let k: Vec<f64> = (1..4).map(|i| (pos[i] - pos[0]).rem_euclid(n as f64)).collect();
        let cyc = (k[0] < k[1] && k[1] < k[2]) || (k[0] > k[1] && k[1] > k[2]);
        if !cyc { continue }
        smax = smax.max(s.side);
        if s.side >= rho / std::f64::consts::SQRT_2 * 0.9995 {
            nbig += 1;
            for j in 0..4 {
                let d = ftrace_dir(v, s.e, j)?;
                let u = (v[(s.e[j] + 1) % n] - v[s.e[j]]).normalize();
                sin2 = sin2.min(fcross(d, u).powi(2));
            }
        }
    }
    if nbig == 0 { return None }
    Some((nbig, smax / rho, sin2))
}

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn gauss(&mut self) -> f64 { let (a, b) = (self.f().max(1e-12), self.f()); (-2.0 * a.ln()).sqrt() * (2.0 * std::f64::consts::PI * b).cos() }
}
fn round6(v: &[DVec2]) -> Vec<DVec2> { v.iter().map(|p| DVec2::new((p.x * 1e6).round() / 1e6, (p.y * 1e6).round() / 1e6)).collect() }
fn fmt6(v: &[DVec2]) -> String { v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";") }
fn mutate(v: &[DVec2], r: &mut Rng, nmin: usize, cap: usize) -> Vec<DVec2> {
    let mut w = v.to_vec();
    let n = w.len();
    let x = r.f();
    if x < 0.06 && n < cap {
        let i = (r.f() * n as f64) as usize % n;
        let t = 0.2 + 0.6 * r.f();
        let p = w[i] + (w[(i + 1) % n] - w[i]) * t + DVec2::new(r.gauss(), r.gauss()) * 0.05;
        w.insert(i + 1, p);
    } else if x < 0.10 && n > nmin {
        let i = (r.f() * n as f64) as usize % n;
        w.remove(i);
    } else {
        let scale = [0.3, 0.1, 0.03, 0.01, 0.003, 0.001][(r.f() * 6.0) as usize % 6];
        let kk = 1 + (r.f() * 2.0) as usize;
        for _ in 0..kk {
            let i = (r.f() * n as f64) as usize % n;
            w[i] += DVec2::new(r.gauss(), r.gauss()) * scale;
        }
    }
    round6(&w)
}
/// One chain.  mode 0: minimise (nbig, S_cyc/rho); mode 1: minimise (nbig, sin^2 min).
/// A move is accepted only after the EXACT evaluation qualifies the polygon and its exact key improves.
fn chain(id: usize, start: &str, mode: u8, cap: usize, secs: f64, seed: u64, log: &Mutex<Vec<String>>) {
    let eps = Q::new(1.into(), 2000.into());
    let Ok(v0) = exact::parse_poly(start) else { return };
    let v0 = ccw(v0);
    let key = |e: &RoomEv| (e.nbig, if mode == 0 { e.s_cyc } else { e.sin2min });
    let mut cur = match room_eval(&v0, &eps, 14) {
        Ok(e) => e,
        Err(e) => { println!("chain {id}: start rejected ({e})"); return }
    };
    let mut v = dv(&fl(&v0));
    let nmin = 4;
    let smax: f64 = std::env::var("RB2_SMAX").ok().and_then(|s| s.parse().ok()).unwrap_or(f64::INFINITY);
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let t0 = std::time::Instant::now();
    let (mut it, mut nex, mut nacc) = (0u64, 0u64, 0u64);
    println!("chain {id} mode {mode} cap {cap} start nbig {} S_cyc/rho {:.5} sin2min {:.5}", cur.nbig, cur.s_cyc, cur.sin2min);
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let w = mutate(&v, &mut rng, nmin, cap);
        let Some((fb, fs, fsin)) = fp_eval(&w) else { continue };
        let fk = (fb, if mode == 0 { fs } else { fsin });
        let ck = key(&cur);
        let better = |k: (usize, f64), c: (usize, f64)| k.0 < c.0 || (k.0 == c.0 && k.1 < c.1 * (1.0 - 1e-6));
        if !better(fk, ck) { continue }
        nex += 1;
        let text = fmt6(&w);
        let Ok(q) = exact::parse_poly(&text) else { continue };
        if exact::area2(&q).is_negative() { continue }
        let Ok(e) = room_eval(&q, &eps, 14) else { continue };
        if e.nbig == 0 { println!("ALERT chain {id}: g = rho proved and NO big cyclic square (contradicts nb:main?): {text}"); continue }
        if e.s_cyc > smax || !better(key(&e), ck) { continue }
        nacc += 1;
        cur = e;
        v = w;
        if nacc % 20 == 0 { println!("TRAJ chain {id} t {:.0} it {it} exact {nex} acc {nacc} n {} nbig {} S_cyc/rho {:.5} sin2min {:.3e}", t0.elapsed().as_secs_f64(), v.len(), cur.nbig, cur.s_cyc, cur.sin2min); }
    }
    let text = fmt6(&v);
    let line = format!("END\tchain {id}\tmode {mode}\tcap {cap}\tn {}\tnbig {}\tS_cyc/rho {:.6}\tS_any/rho {:.6}\tsin2min {:.6e}\tkappa {:.3}\tsquares {} cyclic {}\tit {it} exact {nex} acc {nacc}\t{text}", v.len(), cur.nbig, cur.s_cyc, cur.s_any, cur.sin2min, cur.kappa, cur.nsq, cur.ncyc);
    println!("{line}");
    if let Ok(mut l) = log.lock() { l.push(line) }
}
fn search(outfile: &str, secs: f64, threads: usize) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let starts = [
        "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5",
        "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1",
    ];
    let extra: Vec<String> = std::env::var("RB2_STARTS").map(|s| s.split('|').map(str::to_string).collect()).unwrap_or_default();
    let mut all: Vec<String> = starts.iter().map(|s| (*s).to_string()).collect();
    let only = !extra.is_empty();
    if only { all = extra } else { all.extend(extra) }
    let capenv: Option<usize> = std::env::var("RB2_CAP").ok().and_then(|s| s.parse().ok());
    let caps = [7usize, 9, 14, 9, 14, 6, 9, 14];
    let log = Arc::new(Mutex::new(Vec::new()));
    let mut hs = Vec::new();
    for id in 0..threads {
        let start = all[id % all.len()].clone();
        let mode = if id % 4 == 3 && !only { 1u8 } else { 0 };
        let cap = capenv.unwrap_or(caps[(id / all.len()) % caps.len()]);
        let log = Arc::clone(&log);
        hs.push(std::thread::spawn(move || chain(id, &start, mode, cap, secs, 1000 + id as u64, &log)));
    }
    for h in hs { let _ = h.join(); }
    let l = log.lock().map_err(|e| e.to_string())?;
    std::fs::write(outfile, l.join("\n") + "\n").map_err(|e| e.to_string())?;
    Ok(())
}

// ---------------------------------------------------------------- doors and attachments (floating point proposal)
fn add(q: V2, d: V2, s: f64) -> V2 { (q.0 + d.0 * s, q.1 + d.1 * s) }
fn rotd(d: V2, deg: f64) -> V2 { let a = deg.to_radians(); (d.0 * a.cos() - d.1 * a.sin(), d.0 * a.sin() + d.1 * a.cos()) }
fn unit(d: V2) -> V2 { let l = (d.0 * d.0 + d.1 * d.1).sqrt(); (d.0 / l, d.1 / l) }
/// Room `v` (counter-clockwise) with a door of width w on edge e near p, and a corridor whose
/// centre line leaves the door midpoint along segs[0].0 (length segs[0].1), then turns into
/// segs[1], ...; both walls are parallel to the centre line (mitred at the bends), the first
/// pair of walls starts at the door jambs, so the corridor has perpendicular width
/// w * sin(angle between segs[0] and the wall): a corridor nearly tangent to the wall is thin
/// but legitimate.  The corridor ends in a dead end, or in a skewed chamber of side `chamber`.
fn attach2(v: &[V2], e: usize, p: V2, w: f64, segs: &[(V2, f64)], chamber: Option<f64>) -> Option<(Vec<V2>, Vec<bool>, usize)> {
    let n = v.len();
    let (a0, b0) = (v[e], v[(e + 1) % n]);
    let len = ((b0.0 - a0.0).powi(2) + (b0.1 - a0.1).powi(2)).sqrt();
    if len < 1.3 * w || segs.is_empty() { return None }
    let u = ((b0.0 - a0.0) / len, (b0.1 - a0.1) / len);
    let nrm = (u.1, -u.0);
    let t = ((p.0 - a0.0) * u.0 + (p.1 - a0.1) * u.1).clamp(0.65 * w, len - 0.65 * w);
    let a = add(a0, u, t - w / 2.0);
    let b = add(a0, u, t + w / 2.0);
    let d1 = unit(segs[0].0);
    let s1 = d1.0 * nrm.0 + d1.1 * nrm.1;
    if s1 < 0.002 { return None } // under about 0.115 degrees: refused (the corridor would be thinner than 9 decimals resolve)
    let h = w * s1;
    let m = segs.len();
    let left = |d: V2| (-d.1, d.0);
    let mut c = add(a, u, w / 2.0);
    let (mut wa, mut wb): (Vec<V2>, Vec<V2>) = (Vec::new(), Vec::new());
    for i in 0..m {
        let d = unit(segs[i].0);
        c = add(c, d, segs[i].1);
        let ni = left(d);
        if i + 1 < m {
            let nn = left(unit(segs[i + 1].0));
            let den = 1.0 + ni.0 * nn.0 + ni.1 * nn.1;
            if den < 0.05 { return None }
            let mt = ((ni.0 + nn.0) / den, (ni.1 + nn.1) / den);
            wa.push(add(c, mt, -h / 2.0));
            wb.push(add(c, mt, h / 2.0));
        } else {
            let (am, bm) = (add(c, ni, -h / 2.0), add(c, ni, h / 2.0));
            match chamber {
                None => { wa.push(am); wb.push(add(bm, d, segs[i].1 * 0.013)); }
                Some(size) => {
                    let cc = (size - h) / 2.0;
                    wa.push(am);
                    wa.push(add(add(am, ni, -cc), d, 0.06 * size));
                    wa.push(add(add(am, ni, -1.09 * cc), d, size));
                    wa.push(add(add(bm, ni, 0.87 * cc), d, 1.11 * size));
                    wa.push(add(add(add(bm, d, segs[i].1 * 0.004), ni, cc), d, -0.03 * size));
                    wb.push(add(bm, d, segs[i].1 * 0.004));
                }
            }
        }
    }
    let mut att: Vec<V2> = wa;
    att.extend(wb.into_iter().rev());
    let mut out: Vec<V2> = Vec::new();
    let mut flag: Vec<bool> = Vec::new();
    for q in v.iter().take(e + 1) { out.push(*q); flag.push(true); }
    out.push(a); flag.push(false);
    for q in &att { out.push(*q); flag.push(false); }
    out.push(b); flag.push(true);
    for q in v.iter().skip(e + 1) { out.push(*q); flag.push(true); }
    Some((out, flag, e + 2 + att.len()))
}

fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    Ok(ccw(exact::parse_poly(&text)?))
}
fn eps_env(default: &str) -> Result<Q, String> { exact::parse_q(&std::env::var("ROOMBREAK_EPS").unwrap_or_else(|_| default.into())) }

fn validate() -> Result<bool, String> {
    let mut ok = true;
    let eps = Q::new(1.into(), 1_000_000.into());
    // 1. nonarrow_26b (certificate file, phimin.md): 3 squares, 3 cyclic, sides, rho, phi 3.622; g = rho.
    let p = "1.983040,3.140100;1.921478,2.120907;0.970660,1.700463;0.853208,0.933761;0.600143,1.105926;0.265116,1.470784;0.053833,1.632999;-0.099233,1.722614;-0.423547,0.529675;-0.530988,0.598212;-0.714344,0.656109;-4.425349,0.531271;-4.606511,-0.564663;-4.296352,-0.832757;-1.114974,-0.641707;-0.540985,-0.886757;-0.039832,-0.750603;-0.108108,-1.614110;0.926271,-1.826312;1.148261,-1.708553;1.248578,-0.355541;1.466728,-0.286302;2.306260,-0.496572;3.452763,-0.042615;3.326450,0.989085;3.259974,3.099146";
    let v = ccw(exact::parse_poly(p)?);
    let r = report(&v, &vec![true; v.len()], &eps)?;
    let w = verdict(&r);
    let sides: Vec<f64> = r.sq.iter().map(|s| exact::f(&s.side2).sqrt()).collect();
    let rho = exact::f(&r.lo2).sqrt();
    let g = g_equals_rho(&v, &r, 40).is_ok();
    let t1 = r.nsq == 3 && r.fam == 0 && w.ncyc == 3 && (sides[0] - 1.348666847).abs() < 1e-8 && (sides[2] - 1.316460864).abs() < 1e-8 && (rho - 1.2415473).abs() < 2e-6 && (w.phi_f - 3.622).abs() < 1e-3 && (w.phi_b - 3.622).abs() < 1e-3 && w.nbig == 3 && (w.smax_cyc - 1.0863).abs() < 1e-4 && g;
    println!("VALIDATION 1 (nonarrow_26b: 3 squares, 3 cyclic, 3 of side >= rho/sqrt2, largest/rho 1.0863, rho 1.2415473, phi 3.622/3.622, g = rho certified): got {} squares, {} cyclic, {} big, largest/rho {:.4}, rho {:.7}, phi {:.4}/{:.4}, g = rho {} -> {}", r.nsq, w.ncyc, w.nbig, w.smax_cyc, rho, w.phi_f, w.phi_b, if g { "PROVED" } else { "not proved" }, if t1 { "PASS" } else { "FAIL" });
    ok &= t1;
    // 2. triangle (0,0),(6,0),(2,3): 3 squares, sides^2 4, 8100/1849, 4212/961; rho = 18/(11+sqrt13); g = rho must NOT be provable (acute tips are narrow places).
    let v = ccw(exact::parse_poly("0,0;6,0;2,3")?);
    let r = report(&v, &[true, true, true], &eps)?;
    let rho = exact::f(&r.lo2).sqrt();
    let rho_true = 18.0 / (11.0 + 13f64.sqrt());
    let s0 = r.sq.iter().find(|s| s.side2 == Q::from_integer(4.into()));
    let gt = g_equals_rho(&v, &r, 20).is_ok();
    let t2 = r.fam == 0 && r.nsq == 3 && s0.is_some() && (rho - rho_true).abs() < 1e-6 && r.sq.iter().all(|s| s.nm == 4 && s.cyclic) && r.sq.iter().any(|s| s.side2 == Q::new(4212.into(), 961.into())) && r.sq.iter().any(|s| s.side2 == Q::new(8100.into(), 1849.into())) && !gt;
    println!("VALIDATION 2 (triangle (0,0),(6,0),(2,3): 3 squares, sides^2 exactly 4, 8100/1849, 4212/961, rho = {rho_true:.7}, g = rho NOT provable): got {} squares, sides^2 {:?}, rho {:.7}, g = rho {} -> {}", r.nsq, r.sq.iter().map(|s| s.side2.to_string()).collect::<Vec<_>>(), rho, if gt { "PROVED" } else { "not proved" }, if t2 { "PASS" } else { "FAIL" });
    ok &= t2;
    // 3. exact trace direction: the corner (10/3,2) of the side-2 square moves along the ray from (0,0): cross = 0 exactly;
    //    the other corners move along their sides (cross = 0 exactly); sin^2 of the angle with its wall (direction (-4,3)):
    //    cross((10/3,2),(-4,3))^2 / (|.|^2 |.|^2) = 18^2 / ((136/9) * 25) = 729/850.
    let s0 = s0.ok_or("no square of side 2")?;
    let j = (0..4).find(|&j| s0.corners[j].0 == Q::new(10.into(), 3.into()) && s0.corners[j].1 == Q::from_integer(2.into())).ok_or("no corner (10/3,2)")?;
    let vel = trace_exact(&v, s0.edges, j).ok_or("no trace")?;
    let along = (0..4).all(|k| k == j || qcross(&vel[k], &qsub(&v[(s0.edges[k] + 1) % 3], &v[s0.edges[k]])).is_zero());
    let ray = qcross(&vel[j], &(Q::new(10.into(), 3.into()), Q::from_integer(2.into()))).is_zero() && !qdot(&vel[j], &vel[j]).is_zero();
    let (s2, _) = nondeg(&v, s0.edges, j).ok_or("no nondeg")?;
    let t3 = along && ray && s2 == Q::new(729.into(), 850.into());
    println!("VALIDATION 3 (exact trace of the corner (10/3,2): along the ray from (0,0), other corners along their sides, sin^2 = 729/850): got sin^2 {s2}, ray {ray}, along {along} -> {}", if t3 { "PASS" } else { "FAIL" });
    ok &= t3;
    // 4. pent2 and hept1 (round one, certificate files): 1 square, cyclic, side/rho 1.7248 and 1.9478, g = rho proved (eps 1e-5 here).
    let e5 = Q::new(1.into(), 100_000.into());
    for (name, poly, want) in [("pent2", "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5", 1.7248), ("hept1", "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1", 1.9478)] {
        let v = ccw(exact::parse_poly(poly)?);
        let t = match room_eval(&v, &e5, 40) { Ok(e) => { println!("VALIDATION 4 ({name}: 1 square, 1 big cyclic, side/rho {want}, g = rho): got {} squares, {} big cyclic, side/rho {:.4}, g = rho PROVED -> {}", e.nsq, e.nbig, e.s_cyc, if e.nsq == 1 && e.nbig == 1 && (e.s_cyc - want).abs() < 1e-4 { "PASS" } else { "FAIL" }); e.nsq == 1 && e.nbig == 1 && (e.s_cyc - want).abs() < 1e-4 } Err(e) => { println!("VALIDATION 4 ({name}): rejected: {e} -> FAIL"); false } };
        ok &= t;
    }
    // 5. the builder: a corridor at 5 degrees to the wall on the unit-ish triangle stays simple and keeps the door width.
    let vf = fl(&v);
    let t5 = match attach2(&vf, 0, (3.0, 0.0), 0.1, &[((5f64.to_radians().cos(), -(5f64.to_radians().sin())), 1.0)], None) {
        Some((pf, _, bi)) => { let q = exact::parse_poly(&enc(&pf, 9))?; let d2 = qd2(&q[1], &q[bi]); exact::is_simple(&q) && (exact::f(&d2).sqrt() - 0.1).abs() < 1e-8 && q.len() == 7 }
        None => false,
    };
    println!("VALIDATION 5 (builder: corridor at 5 degrees to the base of the triangle: simple (exact), 7 vertices, door width 0.1): {}", if t5 { "PASS" } else { "FAIL" });
    ok &= t5;
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

fn room(arg: &str, name: &str) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let eps = eps_env("1/1000000")?;
    let v = load(arg)?;
    let n = v.len();
    let r = report(&v, &vec![true; n], &eps)?;
    println!("ROOM {name}  vertices {n}  simple {}  polygon {}", r.simple, enc(&fl(&v), 9));
    if !r.simple { return Ok(()) }
    let rho = exact::f(&r.lo2).sqrt();
    let w = verdict(&r);
    println!("  inscribed squares {}  sliding families {}  rho in [{:.9}, {:.9}] (PROVED enclosure, eps {eps})", r.nsq, r.fam, rho, exact::f(&r.hi2).sqrt());
    match g_equals_rho(&v, &r, 40) { Ok((p, d)) => println!("  g = rho PROVED ({p} pieces, deepest bisection {d})"), Err(e) => println!("  g = rho NOT PROVED: {e}") }
    println!("  cyclic {}  cyclic of side >= rho/sqrt2: {} (undecided {})  largest cyclic / rho {:.6}  largest any / rho {:.6}  phi {:.4}/{:.4}", w.ncyc, w.nbig, w.nbig_und, w.smax_cyc, w.smax_any, w.phi_f, w.phi_b);
    for (k, s) in r.sq.iter().enumerate() {
        let big = match st(&s.side2, &r, 1, 2) { 1 => "BIG", -1 => "small", _ => "UNDECIDED" };
        println!("  #{k} side/rho {:.6} ({big}) {} side^2 = {}  edges {:?}", exact::f(&s.side2).sqrt() / rho, if s.cyclic { "cyclic" } else { "CROSSED" }, s.side2, s.edges);
        println!("     side^2 >= 2 rho^2 (exact, against the enclosure): {}   side/rho_lo {:.9}", match st(&s.side2, &r, 2, 1) { 1 => "PROVED", -1 => "DISPROVED (side < sqrt2 rho)", _ => "UNDECIDED" }, exact::f(&s.side2).sqrt() / rho);
        if s.cyclic && big != "small" {
            for j in 0..4 {
                let (e, t) = qpos(&v, &s.corners[j], s.edges[j]);
                match nondeg(&v, s.edges, j) {
                    Some((s2, k2)) => println!("     corner {j} on side {e} at {:.6} ({:.6},{:.6}): angle(L, wall) {:.4} deg (sin^2 = {:.6e}, exact rational), kappa {:.4}", exact::f(&t), exact::f(&s.corners[j].0), exact::f(&s.corners[j].1), exact::f(&s2).sqrt().asin().to_degrees(), exact::f(&s2), exact::f(&k2).sqrt()),
                    None => println!("     corner {j} on side {e}: DEGENERATE (the three-wall family is not a line, or the corner does not move)"),
                }
            }
        }
    }
    Ok(())
}

struct Job { name: String, e: usize, p: V2, w: f64, segs: Vec<(V2, f64)>, chamber: Option<f64>, pq: Pt }
fn doors(arg: &str, name: &str, outdir: &str, nobent: bool) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let eps = eps_env("1/10000")?;
    let m = load(arg)?;
    let n = m.len();
    let rm = report(&m, &vec![true; n], &eps)?;
    if !rm.simple { return Err("room not simple".into()) }
    let rho = exact::f(&rm.lo2).sqrt();
    let wm = verdict(&rm);
    println!("ROOM {name}: {} vertices, {} squares, {} families, {} cyclic, {} cyclic of side >= rho/sqrt2, largest cyclic/rho {:.6}, rho in [{:.9}, {:.9}], g = rho {}", n, rm.nsq, rm.fam, wm.ncyc, wm.nbig, wm.smax_cyc, rho, exact::f(&rm.hi2).sqrt(), if g_equals_rho(&m, &rm, 40).is_ok() { "PROVED" } else { "NOT PROVED" });
    let mf = fl(&m);
    std::fs::create_dir_all(outdir).map_err(|e| e.to_string())?;
    let mut jobs: Vec<Job> = Vec::new();
    for (k, s) in rm.sq.iter().enumerate() {
        if !s.cyclic || st(&s.side2, &rm, 1, 2) < 0 { continue }
        for j in 0..4 {
            let e = s.edges[j];
            let p = (exact::f(&s.corners[j].0), exact::f(&s.corners[j].1));
            let (a0, b0) = (mf[e], mf[(e + 1) % n]);
            let u = unit((b0.0 - a0.0, b0.1 - a0.1));
            let nrm = (u.1, -u.0);
            let ld = trace_exact(&m, s.edges, j).map(|vel| (exact::f(&vel[j].0), exact::f(&vel[j].1))).filter(|d| d.0.hypot(d.1) > 0.0).map(unit)
                .map(|d| if d.0 * nrm.0 + d.1 * nrm.1 < 0.0 { (-d.0, -d.1) } else { d });
            let ang = ld.map_or(f64::NAN, |d| (d.0 * nrm.0 + d.1 * nrm.1).asin().to_degrees());
            println!("CORNER sq{k} c{j} on side {e} at ({:.6},{:.6}); angle between L and the wall {:.3} deg (rendering of the exact direction)", p.0, p.1, ang);
            for wd in [10.0, 20.0, 50.0] {
                let w = rho / wd * 0.999;
                let mut add_job = |kname: &str, segs: Vec<(V2, f64)>, chamber: Option<f64>| {
                    jobs.push(Job { name: format!("{name}_sq{k}_c{j}_w{}_{kname}", wd as i64), e, p, w, segs, chamber, pq: s.corners[j].clone() });
                };
                add_job("chamber", vec![(nrm, 0.05 * rho)], Some(0.5 * rho));
                add_job("bigch1.7", vec![(nrm, 0.15 * rho)], Some(1.7 * rho));
                add_job("bigch1.9", vec![(nrm, 0.15 * rho)], Some(1.9 * rho));
                for (sg, sn) in [(1.0, "p"), (-1.0, "m")] {
                    for th in [1.0f64, 2.0, 5.0, 10.0] {
                        let d = (sg * th.to_radians().cos() * u.0 + th.to_radians().sin() * nrm.0, sg * th.to_radians().cos() * u.1 + th.to_radians().sin() * nrm.1);
                        add_job(&format!("tan{th}{sn}"), vec![(d, 3.0 * rho)], None);
                        if th == 5.0 { add_job(&format!("tan{th}{sn}ch"), vec![(d, 2.0 * rho)], Some(0.4 * rho)); }
                    }
                }
                if let Some(l) = ld {
                    add_job("L3", vec![(l, 3.0 * rho)], None);
                    add_job("L1ch", vec![(l, rho)], Some(0.4 * rho));
                    add_job("L4ch", vec![(l, 4.0 * rho)], Some(0.4 * rho));
                    add_job("L1big", vec![(l, rho)], Some(1.7 * rho));
                    if !nobent {
                        add_job("bent2a", vec![(l, 0.5 * rho), (rotd(l, 65.0), 2.0 * rho)], None);
                        add_job("bent2b", vec![(l, 0.5 * rho), (rotd(l, -65.0), 2.0 * rho)], None);
                        add_job("bent3", vec![(l, 0.4 * rho), (rotd(l, 60.0), 0.8 * rho), (rotd(l, -30.0), 2.0 * rho)], None);
                        add_job("bent3ch", vec![(l, 0.4 * rho), (rotd(l, -60.0), 0.8 * rho), (rotd(l, 30.0), 2.0 * rho)], Some(0.4 * rho));
                    }
                }
                if !nobent { add_job("bentN", vec![(nrm, 0.3 * rho), (rotd(nrm, 80.0), 1.5 * rho), (rotd(nrm, 10.0), rho)], None); }
            }
        }
    }
    println!("ROW\tname\tn\tsquares\tfamilies\tcyclic\tcyc_big\tcyc_big_4onM\tlarge_f\tlarge_b\tphi_f\tphi_b\tSmax_cyc/rho\tcarrier_side/rho\tcarrier_corners_on_M\trho_P/rho_M\tdoor/rho\tdoor_has_corner\tclass\tP has a rho(P)-large cyclic square");
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let out: Arc<Mutex<Vec<(usize, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let threads: usize = std::env::var("RB2_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(8);
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (jobs, next, out, mf, eps, rm_hi2, rm_lo2, outdir) = (Arc::clone(&jobs), Arc::clone(&next), Arc::clone(&out), mf.clone(), eps.clone(), rm.hi2.clone(), rm.lo2.clone(), outdir.to_string());
        hs.push(std::thread::spawn(move || loop {
            let i = next.fetch_add(1, Ordering::SeqCst);
            if i >= jobs.len() { break }
            let jb = &jobs[i];
            let mut line = format!("SKIP\t{}\tno simple attachment (edge too short, corridor under 0.115 degrees, or collision)", jb.name);
            let (mut sc, mut cs) = (1.0f64, 1.0f64);
            for _try in 0..5 {
                let segs: Vec<(V2, f64)> = jb.segs.iter().map(|s| (s.0, s.1 * sc)).collect();
                let Some((pf, flag, bi)) = attach2(&mf, jb.e, jb.p, jb.w, &segs, jb.chamber.map(|c| c * cs)) else { break };
                let text = enc(&pf, 9);
                let Ok(v) = exact::parse_poly(&text) else { break };
                let r = match report(&v, &flag, &eps) { Ok(r) => r, Err(e) => { line = format!("SKIP\t{}\t{e}", jb.name); break } };
                if !r.simple { if jb.chamber.is_some() { cs *= 0.5 } else { sc *= 0.5 }; continue }
                let (a, b) = (&v[jb.e + 1], &v[bi]);
                let door2 = qd2(a, b);
                let door_ok = &door2 * Q::from_integer(100.into()) <= r.lo2;
                // the corner of the room square lies between the jambs (exact comparison of projections on the door)
                let has = !qdot(&qsub(&jb.pq, a), &qsub(b, a)).is_negative() && !qdot(&qsub(&jb.pq, b), &qsub(a, b)).is_negative();
                let vd = verdict(&r);
                // rho(P) = rho(M) is consistent with the two proved enclosures iff they overlap
                let rho_same = r.lo2 <= rm_hi2 && rm_lo2 <= r.hi2;
                let verdict_s = format!("{}\t{}", if !rho_same { "OUTSIDE (rho(P) > rho(M) proved)" } else if !door_ok { "OUTSIDE (door too wide)" } else { "in class" }, vd.e1);
                line = format!("ROW\t{}{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.5}\t{:.5}\t{:.5}\t{:.5}\t{}\t{:.7}\t{:.5}\t{}\t{}",
                    jb.name, if sc * cs < 1.0 { format!("_x{}", sc * cs) } else { String::new() }, r.n, r.nsq, r.fam, vd.ncyc, vd.nbig, vd.nbig_m, vd.nf, vd.nb, vd.phi_f, vd.phi_b, vd.smax_cyc, vd.carrier_side, vd.carrier_nm,
                    (exact::f(&r.lo2) / exact::f(&rm_lo2)).sqrt(), exact::f(&door2).sqrt() / exact::f(&r.lo2).sqrt(), has, verdict_s);
                let _ = std::fs::write(format!("{outdir}/{}.poly", jb.name), format!("{text}\n"));
                break;
            }
            println!("{line}");
            if let Ok(mut o) = out.lock() { o.push((i, String::new())) }
        }));
    }
    for h in hs { let _ = h.join(); }
    let mut o = out.lock().map_err(|e| e.to_string())?;
    o.sort_by_key(|x| x.0);
    println!("DONE {} polygons", o.len());
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; }
        Some("search") if args.len() >= 4 => search(&args[1], args[2].parse().map_err(|_| "secs")?, args[3].parse().map_err(|_| "threads")?)?,
        Some("room") if args.len() >= 3 => room(&args[1], &args[2])?,
        Some("doors") if args.len() >= 4 => doors(&args[1], &args[2], &args[3], args.get(4).is_some_and(|s| s == "nobent"))?,
        _ => println!("usage: roombreak2 validate | search OUTFILE SECS THREADS | room POLY NAME | doors POLY NAME OUTDIR [nobent]"),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
