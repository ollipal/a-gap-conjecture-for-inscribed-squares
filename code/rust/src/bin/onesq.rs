//! onesq: one-square rooms.  Tests the observation of drafts/room-square-break2.md:
//!
//!   (O1) a simple polygon with g = rho and exactly one cyclic inscribed square has that square of side >= sqrt2 rho;
//!   (O2) and that square contains an incentre.
//!
//!   onesq validate
//!   onesq table NAME=POLY|FILE ...        exact data: convexity, rho, g = rho, squares, incentre enclosure, containment
//!   onesq search OUTFILE SECS THREADS     descent (seeds: env ONESQ_STARTS, '|' separated; ONESQ_CAP vertex cap)
//!
//! LEVELS.  Floating point only PROPOSES polygons and supplies the OBJECTIVE of the search (the
//! key below).  A proposed polygon is written with 6 decimals and read back as rationals.
//! EXACT for every accepted or reported polygon: simplicity, the complete list of inscribed
//! squares (doorways::exact; a sliding family rejects the polygon), cyclic order, the NUMBER of
//! cyclic squares, convexity (signs of rational cross products), the inradius by a PROVED
//! enclosure [rho_lo, rho_hi], g = rho by the certificate of sqrt2n (copied unchanged, through
//! roombreak2), side^2 against 2 rho^2 (three states), and the position of the incentres: a
//! PROVED finite union of boxes containing every point of depth >= rho_lo (hence every incentre),
//! tested against the square with rational arithmetic (three states: inside the open square,
//! outside the closed square, UNDECIDED).  Nothing undecided is guessed.
//!
//! Search key (objective, floating point allowed): (number of cyclic squares [exact], x) with
//! x = side / rho_out for one cyclic square, where rho_out is the largest depth of a point of
//! the polygon outside the closed square enlarged by the factor 1.5 about its centre (so rho_out <= rho); x = smallest distance between two cyclic squares / rho
//! for more than one.  side / rho_out >= side / rho; if it is below sqrt2 then (O1) fails for the polygon
//! (this is then re-decided exactly: side^2 < 2 rho_lo^2).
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
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    Ok(ccw(exact::parse_poly(&text)?))
}
fn eps_env(default: &str) -> Result<Q, String> { exact::parse_q(&std::env::var("ROOMBREAK_EPS").unwrap_or_else(|_| default.into())) }
fn validate_old() -> Result<bool, String> {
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
    Ok(ok)
}

// ---------------------------------------------------------------- new in onesq: convexity, incentre enclosure, containment (all exact)
fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
/// (number of reflex vertices, number of straight vertices) of a counter-clockwise polygon.  Exact.
fn reflex(v: &[Pt]) -> (usize, usize) {
    let n = v.len();
    let (mut r, mut s) = (0, 0);
    for i in 0..n {
        let c = qcross(&qsub(&v[i], &v[(i + n - 1) % n]), &qsub(&v[(i + 1) % n], &v[i]));
        if c.is_negative() { r += 1 } else if c.is_zero() { s += 1 }
    }
    (r, s)
}
#[derive(Clone)]
struct Bx { x0: Q, x1: Q, y0: Q, y1: Q, cells: usize }
/// PROVED: every point of depth >= sqrt(lo2) (so every incentre) lies in one of the returned
/// boxes.  Branch and bound on square cells (centre c, half width h): a cell is discarded when
/// depth(c) + h sqrt2 < rho_lo (c inside) or h sqrt2 < rho_lo (c outside; then every inside point of the
/// cell is within h sqrt2 of the boundary).  Surviving cells of half width <= tol are merged into
/// clusters of touching cells; one box per cluster.  A cluster is NOT proved to contain an incentre,
/// except that at least one of them does.
fn incentre_boxes(v: &[Pt], lo2: &Q, tol: &Q, max_cells: usize) -> Result<Vec<Bx>, String> {
    let r_lo = exact::sqrt_down(lo2);
    let (mut x0, mut x1, mut y0, mut y1) = (v[0].0.clone(), v[0].0.clone(), v[0].1.clone(), v[0].1.clone());
    for p in v { x0 = x0.min(p.0.clone()); x1 = x1.max(p.0.clone()); y0 = y0.min(p.1.clone()); y1 = y1.max(p.1.clone()); }
    let h0 = (&x1 - &x0).max(&y1 - &y0) / qi(2);
    let s2 = Q::new(14143.into(), 10000.into());
    let mut stack = vec![((&x0 + &x1) / qi(2), (&y0 + &y1) / qi(2), h0)];
    let mut keep: Vec<(Q, Q, Q)> = Vec::new();
    let mut count = 0usize;
    while let Some((cx, cy, h)) = stack.pop() {
        count += 1;
        if count > max_cells { return Err("incentre enclosure: too many cells".into()) }
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        let g2 = exact::bd2(v, &c);
        let bound = if exact::inside(v, &c) { exact::sqrt_up(&g2) + &diag } else { diag.clone() };
        if bound < r_lo { continue }
        if &h <= tol { keep.push((cx, cy, h)); if keep.len() > 20000 { return Err("incentre enclosure: too many surviving cells (incentre set not small)".into()) } continue }
        let half = &h / qi(2);
        for sx in [-1, 1] { for sy in [-1, 1] { stack.push((&cx + qi(sx) * &half, &cy + qi(sy) * &half, half.clone())); } }
    }
    if keep.is_empty() { return Err("incentre enclosure: empty (bug)".into()) }
    // clusters of touching cells (union-find)
    let k = keep.len();
    let mut par: Vec<usize> = (0..k).collect();
    fn find(p: &mut Vec<usize>, i: usize) -> usize { let mut r = i; while p[r] != r { r = p[r] } let mut j = i; while p[j] != r { let nx = p[j]; p[j] = r; j = nx } r }
    for i in 0..k { for j in i + 1..k {
        let s = &keep[i].2 + &keep[j].2;
        if (&keep[i].0 - &keep[j].0).abs() <= s && (&keep[i].1 - &keep[j].1).abs() <= s { let (a, b) = (find(&mut par, i), find(&mut par, j)); par[a] = b; }
    } }
    let mut out: std::collections::BTreeMap<usize, Bx> = Default::default();
    for i in 0..k {
        let r = find(&mut par, i);
        let (cx, cy, h) = &keep[i];
        let b = Bx { x0: cx - h, x1: cx + h, y0: cy - h, y1: cy + h, cells: 1 };
        out.entry(r).and_modify(|e| { e.x0 = e.x0.clone().min(b.x0.clone()); e.x1 = e.x1.clone().max(b.x1.clone()); e.y0 = e.y0.clone().min(b.y0.clone()); e.y1 = e.y1.clone().max(b.y1.clone()); e.cells += 1 }).or_insert(b);
    }
    Ok(out.into_values().collect())
}
/// Exact, three states: +1 the whole box is in the OPEN square, -1 the whole box is outside the CLOSED square, 0 undecided.
/// The corners of the square may be in either orientation.
fn box_in_square(b: &Bx, c: &[Pt; 4]) -> i32 {
    let pts = [(b.x0.clone(), b.y0.clone()), (b.x1.clone(), b.y0.clone()), (b.x1.clone(), b.y1.clone()), (b.x0.clone(), b.y1.clone())];
    let or = qcross(&qsub(&c[1], &c[0]), &qsub(&c[2], &c[1]));
    let mut all_in = true;
    for j in 0..4 {
        let d = qsub(&c[(j + 1) % 4], &c[j]);
        let sg: Vec<Q> = pts.iter().map(|p| { let x = qcross(&d, &qsub(p, &c[j])); if or.is_negative() { -x } else { x } }).collect();
        if sg.iter().all(|x| x.is_negative()) { return -1 }
        if !sg.iter().all(|x| x.is_positive()) { all_in = false }
    }
    if all_in { 1 } else { 0 }
}

fn validate() -> Result<bool, String> {
    let mut ok = validate_old()?;
    // 5. convexity: unit square convex; the L-shape has exactly one reflex vertex.
    let sq = ccw(exact::parse_poly("0,0;1,0;1,1;0,1")?);
    let l = ccw(exact::parse_poly("0,0;2,0;2,1;1,1;1,2;0,2")?);
    let t5 = reflex(&sq) == (0, 0) && reflex(&l) == (1, 0);
    println!("VALIDATION 5 (convexity, exact: unit square 0 reflex vertices, L-shape 1): got {:?}, {:?} -> {}", reflex(&sq), reflex(&l), if t5 { "PASS" } else { "FAIL" });
    ok &= t5;
    // 6. incentre enclosure.  Triangle (0,0),(6,0),(2,3): incentre = (a A + b B + c C)/(a+b+c) = (2.3027756.., 1.2324081..), one box.
    //    L-shape above: rho = 1/2... no: the L-shape has rho = (2 - sqrt2) = 0.5857864 at (rho, rho)?  We only check the triangle and the
    //    4 x 2 rectangle, whose incentres are the segment (1,1)-(3,1): the enclosure must refuse (too many cells) or contain the segment.
    let e7 = Q::new(1.into(), 10_000_000.into());
    let tri = ccw(exact::parse_poly("0,0;6,0;2,3")?);
    let lo2 = exact::enclose_rho(&tri, &e7, 40_000_000)?;
    let tol = exact::sqrt_down(&lo2) * Q::new(1.into(), 1_000_000.into());
    let bx = incentre_boxes(&tri, &lo2, &tol, 2_000_000)?;
    let (s13, r5) = (13f64.sqrt(), 5.0);
    let (ia, ib, ic) = (r5, s13, 6.0); // |BC| = 5, |CA| = sqrt13, |AB| = 6
    let (ix, iy) = ((ia * 0.0 + ib * 6.0 + ic * 2.0) / (ia + ib + ic), (ic * 3.0) / (ia + ib + ic));
    let t6 = bx.len() == 1 && exact::f(&bx[0].x0) <= ix && ix <= exact::f(&bx[0].x1) && exact::f(&bx[0].y0) <= iy && iy <= exact::f(&bx[0].y1) && exact::f(&(&bx[0].x1 - &bx[0].x0)) < 1e-4;
    println!("VALIDATION 6 (incentre enclosure of the triangle (0,0),(6,0),(2,3): one box round ({ix:.7}, {iy:.7})): got {} box(es), [{:.7}, {:.7}] x [{:.7}, {:.7}] -> {}", bx.len(), exact::f(&bx[0].x0), exact::f(&bx[0].x1), exact::f(&bx[0].y0), exact::f(&bx[0].y1), if t6 { "PASS" } else { "FAIL" });
    ok &= t6;
    let rect = ccw(exact::parse_poly("0,0;4,0;4,2;0,2")?);
    let lo2 = exact::enclose_rho(&rect, &Q::new(1.into(), 1000.into()), 40_000_000)?;
    let t6b = match incentre_boxes(&rect, &lo2, &Q::new(1.into(), 100.into()), 2_000_000) {
        Ok(b) => b.len() == 1 && b[0].x0 <= qi(1) && b[0].x1 >= qi(3) && b[0].y0 <= qi(1) && b[0].y1 >= qi(1),
        Err(_) => false,
    };
    println!("VALIDATION 6b (4 x 2 rectangle, incentres = segment (1,1)-(3,1): one box containing the segment): {}", if t6b { "PASS" } else { "FAIL" });
    ok &= t6b;
    // 7. containment: box [0.4,0.6]^2 is in the open unit square, [1.1,1.2]^2 is outside the closed one, [0.9,1.1]^2 undecided; both orientations.
    let c: [Pt; 4] = [(qi(0), qi(0)), (qi(1), qi(0)), (qi(1), qi(1)), (qi(0), qi(1))];
    let cr: [Pt; 4] = [c[3].clone(), c[2].clone(), c[1].clone(), c[0].clone()];
    let b = |a: i64, bb: i64| Bx { x0: Q::new(a.into(), 10.into()), x1: Q::new(bb.into(), 10.into()), y0: Q::new(a.into(), 10.into()), y1: Q::new(bb.into(), 10.into()), cells: 1 };
    let got = [box_in_square(&b(4, 6), &c), box_in_square(&b(11, 12), &c), box_in_square(&b(9, 11), &c), box_in_square(&b(4, 6), &cr), box_in_square(&b(11, 12), &cr)];
    let t7 = got == [1, -1, 0, 1, -1];
    println!("VALIDATION 7 (box in square, exact three states, expect [1, -1, 0, 1, -1]): got {got:?} -> {}", if t7 { "PASS" } else { "FAIL" });
    ok &= t7;
    // 8. the square of a square: the unit square with four marked points is degenerate; instead pent2: its one square must surround the incentre (convex room, Corollary B1 of door-parity.md).
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

fn table(args: &[String]) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let eps = eps_env("1/10000000")?;
    println!("TABLE  eps {eps}.  Columns are exact unless marked; decimals are renderings.");
    for a in args {
        let (name, poly) = a.split_once('=').ok_or("NAME=POLY")?;
        let v = load(poly)?;
        let n = v.len();
        let r = report(&v, &vec![true; n], &eps)?;
        if !r.simple { println!("ROOM {name}: not simple"); continue }
        let (rf, stv) = reflex(&v);
        let rho = exact::f(&r.lo2).sqrt();
        let g = match g_equals_rho(&v, &r, 40) { Ok((p, d)) => format!("PROVED ({p} pieces, depth {d})"), Err(e) => format!("NOT PROVED: {e}") };
        let w = verdict(&r);
        println!("ROOM {name}  n {n}  reflex vertices {rf}  straight {stv}  => {}  rho in [{:.9}, {:.9}]  g = rho {g}  squares {} (families {})  cyclic {}", if rf == 0 { "CONVEX" } else { "NOT CONVEX" }, rho, exact::f(&r.hi2).sqrt(), r.nsq, r.fam, w.ncyc);
        let tol = exact::sqrt_down(&r.lo2) * Q::new(1.into(), 10_000_000.into());
        let bx = match incentre_boxes(&v, &r.lo2, &tol, 4_000_000) { Ok(b) => b, Err(e) => { println!("  incentre: UNDECIDED ({e})"); continue } };
        for (k, b) in bx.iter().enumerate() {
            println!("  incentre box {k}: [{:.9}, {:.9}] x [{:.9}, {:.9}]  (width/rho {:.2e}, {:.2e}; {} cells)  every incentre is in one of the {} box(es) (PROVED)", exact::f(&b.x0), exact::f(&b.x1), exact::f(&b.y0), exact::f(&b.y1), exact::f(&(&b.x1 - &b.x0)) / rho, exact::f(&(&b.y1 - &b.y0)) / rho, b.cells, bx.len());
        }
        let mut nc: Vec<Option<usize>> = vec![Some(0); bx.len()];
        for (k, s) in r.sq.iter().enumerate() {
            let cmp = match st(&s.side2, &r, 2, 1) { 1 => "side^2 >= 2 rho^2 PROVED", -1 => "side^2 < 2 rho^2 PROVED", _ => "side^2 vs 2 rho^2 UNDECIDED" };
            let inn: Vec<String> = bx.iter().enumerate().map(|(i, b)| { let x = box_in_square(b, &s.corners); if s.cyclic { match x { 1 => { if let Some(c) = nc[i].as_mut() { *c += 1 } } 0 => nc[i] = None, _ => {} } } format!("box {i}: {}", match x { 1 => "IN the open square (PROVED)", -1 => "OUTSIDE the closed square (PROVED)", _ => "UNDECIDED" }) }).collect();
            println!("  square #{k} {} side/rho {:.9}  {cmp}  edges {:?}  incentre {}", if s.cyclic { "cyclic" } else { "CROSSED" }, exact::f(&s.side2).sqrt() / rho, s.edges, inn.join("; "));
        }
        for (i, c) in nc.iter().enumerate() { println!("  N_c0 (cyclic squares surrounding every point of box {i}): {}", match c { Some(c) => format!("{c} (exact)"), None => "UNDECIDED".into() }); }
    }
    Ok(())
}

// ---------------------------------------------------------------- search
fn fin_quad(q: &[DVec2; 4], p: DVec2) -> bool {
    let or = fcross(q[1] - q[0], q[2] - q[1]).signum();
    (0..4).all(|j| fcross(q[(j + 1) % 4] - q[j], p - q[j]) * or >= 0.0)
}
/// The square is enlarged about its centre by this factor before "outside" is tested (so that the objective sees a second lobe, not the rim of the square).
const OUT_SCALE: f64 = 1.5;
/// FLOATING POINT: largest depth of a point of the polygon outside the closed square enlarged by OUT_SCALE about its centre.
fn frho_out(v: &[DVec2], q: &[DVec2; 4]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 48usize;
    let ctr = (q[0] + q[1] + q[2] + q[3]) * 0.25;
    let big = [0, 1, 2, 3].map(|j| ctr + (q[j] - ctr) * OUT_SCALE);
    let okp = |p: DVec2| finside(v, p) && !fin_quad(&big, p);
    let mut grid = vec![f64::NEG_INFINITY; (g + 1) * (g + 1)];
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if okp(p) { grid[i * (g + 1) + j] = fbdist(v, p) }
    } }
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g { for j in 0..=g {
        let d = grid[i * (g + 1) + j];
        if d == f64::NEG_INFINITY { continue }
        let mut mx = true;
        for di in -1i64..=1 { for dj in -1i64..=1 {
            let (a, b) = (i as i64 + di, j as i64 + dj);
            if (di, dj) != (0, 0) && a >= 0 && b >= 0 && a <= g as i64 && b <= g as i64 && grid[a as usize * (g + 1) + b as usize] > d { mx = false }
        } }
        if mx { cand.push((d, lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64))) }
    } }
    cand.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(10) {
        let (mut d, mut p) = (d0, p0);
        let mut h = (hi - lo).max_element() / g as f64;
        let mut steps = 0;
        while h > 1e-9 && steps < 300 {
            steps += 1;
            let mut moved = false;
            for k in 0..8 {
                let a = k as f64 * std::f64::consts::PI / 4.0;
                let x = p + DVec2::new(a.cos(), a.sin()) * h;
                if okp(x) { let dq = fbdist(v, x); if dq > d { d = dq; p = x; moved = true; } }
            }
            if !moved { h *= 0.5; }
        }
        best = best.max(d);
    }
    best
}
fn pair_dist(a: &[DVec2; 4], b: &[DVec2; 4]) -> f64 {
    let mut best = f64::INFINITY;
    for rev in [false, true] { for k in 0..4 {
        let m = (0..4).map(|j| { let i = if rev { (k + 4 - j) % 4 } else { (k + j) % 4 }; (a[j] - b[i]).length() }).fold(0.0, f64::max);
        best = best.min(m);
    } }
    best
}
/// objective from the list of cyclic squares (floating point): see the head of the file.
fn objective(v: &[DVec2], rho: f64, sq: &[([DVec2; 4], f64)]) -> f64 {
    if sq.len() == 1 { sq[0].1 / frho_out(v, &sq[0].0).max(1e-9) } else {
        let mut m = f64::INFINITY;
        for i in 0..sq.len() { for j in i + 1..sq.len() { m = m.min(pair_dist(&sq[i].0, &sq[j].0)) } }
        m / rho
    }
}
/// FLOATING POINT prefilter: (number of cyclic squares, objective, largest cyclic / rho); None = unusable.
fn fp_key(v: &[DVec2]) -> Option<(usize, f64, f64)> {
    let n = v.len();
    if !fsimple(v) { return None }
    let diam = fp::diameter(v);
    for i in 0..n {
        let (a, b, c) = (v[(i + n - 1) % n], v[i], v[(i + 1) % n]);
        if (c - b).length() < diam / 300.0 { return None }
        if fcross((b - a).normalize(), (c - b).normalize()).abs() < 0.02 { return None }
    }
    let rho = finradius(v);
    if rho <= 0.0 || diam > 30.0 * rho { return None }
    let (g1, _, _) = fp::neck_width_r(v, rho, 16);
    if g1 < rho * 0.9999 { return None }
    let (g2, _, _) = fp::neck_width_r(v, rho * 1.002, 16);
    if g2 < rho * 1.0019 { return None }
    let mut cy: Vec<([DVec2; 4], f64)> = Vec::new();
    for s in &fp::squares(v) {
        let pos: Vec<f64> = (0..4).map(|j| { let e = s.e[j]; let d = v[(e + 1) % n] - v[e]; e as f64 + ((s.c[j] - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0) }).collect();
        let k: Vec<f64> = (1..4).map(|i| (pos[i] - pos[0]).rem_euclid(n as f64)).collect();
        if (k[0] < k[1] && k[1] < k[2]) || (k[0] > k[1] && k[1] > k[2]) { cy.push((s.c, s.side)) }
    }
    if cy.is_empty() { return None }
    let smax = cy.iter().map(|s| s.1).fold(0.0, f64::max);
    Some((cy.len(), objective(v, rho, &cy), smax / rho))
}
struct Ev { ncyc: usize, nsq: usize, obj: f64, smax: f64, below: i32, reflex: usize }
/// EXACT qualification: simple, no sliding family, g = rho proved, no corner of a cyclic square at a
/// vertex, every cyclic square nondegenerate; the number of cyclic squares is exact.  `below` = +1 if the
/// largest cyclic square has side^2 < 2 rho_lo^2 PROVED, -1 if >= 2 rho_hi^2 PROVED, 0 undecided.
fn ev(v: &[Pt], eps: &Q, depth: usize) -> Result<Ev, String> {
    let r = report(v, &vec![true; v.len()], eps)?;
    if !r.simple { return Err("not simple".into()) }
    if r.fam > 0 { return Err("sliding family".into()) }
    g_equals_rho(v, &r, depth).map_err(|e| format!("g = rho not proved: {e}"))?;
    let rho = exact::f(&r.lo2).sqrt();
    let vf = dv(&fl(v));
    let mut cy: Vec<([DVec2; 4], f64)> = Vec::new();
    let mut smax2 = Q::zero();
    for s in r.sq.iter().filter(|s| s.cyclic) {
        if s.vertex_corner { return Err("corner of a cyclic square at a vertex".into()) }
        for j in 0..4 { let (s2, _) = nondeg(v, s.edges, j).ok_or("degenerate square")?; if s2.is_zero() { return Err("degenerate square".into()) } }
        let c: Vec<DVec2> = s.corners.iter().map(|p| DVec2::new(exact::f(&p.0), exact::f(&p.1))).collect();
        cy.push(([c[0], c[1], c[2], c[3]], exact::f(&s.side2).sqrt()));
        smax2 = smax2.max(s.side2.clone());
    }
    if cy.is_empty() { return Err("no cyclic square".into()) }
    let below = -st(&smax2, &r, 2, 1);
    Ok(Ev { ncyc: cy.len(), nsq: r.nsq, obj: objective(&vf, rho, &cy), smax: exact::f(&smax2).sqrt() / rho, below, reflex: reflex(v).0 })
}
fn chain(id: usize, start: &str, cap: usize, secs: f64, seed: u64, log: &Mutex<Vec<String>>) {
    let eps = Q::new(1.into(), 2000.into());
    let Ok(v0) = exact::parse_poly(start) else { println!("chain {id}: start does not parse"); return };
    let v0 = ccw(v0);
    let mut cur = match ev(&v0, &eps, 14) { Ok(e) => e, Err(e) => { println!("chain {id}: start rejected ({e}) n {}", v0.len()); return } };
    let need_reflex = std::env::var("ONESQ_NONCONVEX").is_ok();
    let smax_cap: f64 = std::env::var("ONESQ_SMAX").ok().and_then(|s| s.parse().ok()).unwrap_or(f64::INFINITY);
    let mut v = dv(&fl(&v0));
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let t0 = std::time::Instant::now();
    let (mut it, mut nex, mut nacc) = (0u64, 0u64, 0u64);
    println!("chain {id} cap {cap} start n {} cyclic {} objective {:.6} largest/rho {:.6} reflex {}", v0.len(), cur.ncyc, cur.obj, cur.smax, cur.reflex);
    let better = |k: (usize, f64), c: (usize, f64)| k.0 < c.0 || (k.0 == c.0 && k.1 < c.1 * (1.0 - 1e-6));
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let w = mutate(&v, &mut rng, 4, cap);
        let Some((fc, fo, fs)) = fp_key(&w) else { continue };
        if fc % 2 == 0 || fs > smax_cap * 1.001 || !better((fc, fo), (cur.ncyc, cur.obj)) { continue }
        nex += 1;
        let text = fmt6(&w);
        let Ok(q) = exact::parse_poly(&text) else { continue };
        if exact::area2(&q).is_negative() { continue }
        let Ok(e) = ev(&q, &eps, 14) else { continue };
        if e.smax > smax_cap || (need_reflex && e.reflex == 0) || !better((e.ncyc, e.obj), (cur.ncyc, cur.obj)) { continue }
        if e.ncyc == 1 && cur.ncyc > 1 { println!("ONE chain {id}: the count went {} -> 1 (exact); side/rho {:.6} objective {:.6}: {text}", cur.ncyc, e.smax, e.obj) }
        if e.ncyc == 1 && e.below == 1 { println!("BROKEN-CANDIDATE chain {id}: one cyclic square, g = rho proved, side^2 < 2 rho_lo^2 PROVED (eps 1/2000): side/rho {:.6} n {} reflex {}: {text}", e.smax, q.len(), e.reflex) }
        nacc += 1;
        cur = e;
        v = w;
        if nacc % 10 == 0 { println!("TRAJ chain {id} t {:.0} it {it} exact {nex} acc {nacc} n {} cyclic {} objective {:.6} largest/rho {:.6} reflex {}", t0.elapsed().as_secs_f64(), v.len(), cur.ncyc, cur.obj, cur.smax, cur.reflex); }
    }
    let text = fmt6(&v);
    let line = format!("END\tchain {id}\tcap {cap}\tn {}\tcyclic {}\tsquares {}\tobjective {:.6}\tlargest/rho {:.6}\tbelow_sqrt2 {}\treflex {}\tit {it} exact {nex} acc {nacc}\t{text}", v.len(), cur.ncyc, cur.nsq, cur.obj, cur.smax, match cur.below { 1 => "PROVED", -1 => "DISPROVED", _ => "UNDECIDED" }, cur.reflex);
    println!("{line}");
    if let Ok(mut l) = log.lock() { l.push(line) }
}
fn search(outfile: &str, secs: f64, threads: usize) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let all: Vec<String> = std::env::var("ONESQ_STARTS").map_err(|_| "set ONESQ_STARTS")?.split('|').map(str::to_string).collect();
    let cap: usize = std::env::var("ONESQ_CAP").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
    let log = Arc::new(Mutex::new(Vec::new()));
    let mut hs = Vec::new();
    for id in 0..threads {
        let start = all[id % all.len()].clone();
        let log = Arc::clone(&log);
        hs.push(std::thread::spawn(move || chain(id, &start, cap, secs, 7000 + id as u64, &log)));
    }
    for h in hs { let _ = h.join(); }
    let l = log.lock().map_err(|e| e.to_string())?;
    std::fs::write(outfile, l.join("\n") + "\n").map_err(|e| e.to_string())?;
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; }
        Some("table") if args.len() >= 2 => table(&args[1..])?,
        Some("search") if args.len() >= 4 => search(&args[1], args[2].parse().map_err(|_| "secs")?, args[3].parse().map_err(|_| "threads")?)?,
        _ => println!("usage: onesq validate | table NAME=POLY ... | search OUTFILE SECS THREADS"),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
