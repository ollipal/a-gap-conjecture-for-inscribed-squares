//! roombreak: an attack on statement (E):
//!   "a polygon P that is one dominant room M containing the incircle (inradius rho), plus
//!    anything attached through one door of width <= rho/10, has a cyclic inscribed square of
//!    side >= rho/sqrt2 with all four corners on walls of M",
//! and a measurement of the fallback (E') = (R) in this class (a rho-large cyclic square).
//!
//! The attack: take a room M, list its inscribed squares of side >= rho/sqrt2, and cut the door
//! at a corner of such a square; attach a small chamber, a long corridor along the outward
//! normal, or a corridor along the line L on which that corner moves when the other three
//! corners stay on their walls (dead end, or opening into a small chamber after length 0.5..8 rho).
//!
//! LEVELS.  The construction (where the door goes, the directions) is floating point: it only
//! PROPOSES a polygon, which is then written with 9 decimals and read back as rationals.
//! Everything reported about that polygon is EXACT: simplicity, the list of inscribed squares
//! (doorways::exact), cyclic order, thresholds theta_f, theta_b (rational squared distances),
//! "corner on a wall of M" (rational point-on-segment test), door width <= rho/10 (rational),
//! and the inradius by a PROVED enclosure [rho_lo, rho_hi] (exact::enclose_rho, relative eps 1e-6, or ROOMBREAK_EPS).
//! A comparison that falls inside the enclosure is reported UNDECIDED, never guessed.
//! Printed decimals (side/rho, phi) are renderings of exact numbers divided by rho_lo.
//!
//!   roombreak validate                    known exact answers (nonarrow_26b, a triangle with closed-form squares)
//!   roombreak room  "<poly>" NAME         the closed room: squares, big ones, their corners
//!   roombreak doors "<poly>" NAME OUTDIR  all doors at corners of big squares; one ROW per polygon
//!   roombreak eval  "<poly>" NAME M_EDGES the report for a given polygon; M_EDGES = a-b,c-d (edge index ranges that are walls of M)
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qcross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
// position of a corner on the boundary: (edge, parameter in [0,1)), as in rlarge.rs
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
/// Largest squared distance from `from` to a vertex strictly inside the forward arc a -> b.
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
/// p on the closed segment ab (exact).
fn on_seg(p: &Pt, a: &Pt, b: &Pt) -> bool {
    let (d, w) = (qsub(b, a), qsub(p, a));
    if !qcross(&d, &w).is_zero() { return false }
    let t = qdot(&w, &d);
    !t.is_negative() && t <= qdot(&d, &d)
}

struct SqRep { side2: Q, cyclic: bool, tf: Q, tb: Q, on_m: bool, edges: [usize; 4], corners: [Pt; 4] }
struct Rep { n: usize, simple: bool, nsq: usize, fam: usize, lo2: Q, hi2: Q, sq: Vec<SqRep> }

/// Exact report.  `mwall[e]` says whether edge e is a wall of M.
fn report(v: &[Pt], mwall: &[bool]) -> Result<Rep, String> {
    let n = v.len();
    if !exact::is_simple(v) { return Ok(Rep { n, simple: false, nsq: 0, fam: 0, lo2: Q::zero(), hi2: Q::zero(), sq: vec![] }) }
    let res = exact::inscribed_squares(v);
    let eps = exact::parse_q(&std::env::var("ROOMBREAK_EPS").unwrap_or_else(|_| "1/1000000".into()))?;
    let lo2 = exact::enclose_rho(v, &eps, 40_000_000)?;
    let one_eps = Q::one() + &eps;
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
        let on_m = s.corners.iter().all(|c| (0..n).any(|e| mwall[e] && on_seg(c, &v[e], &v[(e + 1) % n])));
        out.push(SqRep { side2: s.side2.clone(), cyclic: y.is_some(), tf, tb, on_m, edges: s.edges, corners: s.corners.clone() });
    }
    Ok(Rep { n, simple: true, nsq: res.squares.len(), fam: res.families.len(), lo2, hi2, sq: out })
}
/// +1 proved x2 >= c * rho^2, -1 proved x2 < c * rho^2, 0 undecided (c = num/den).
fn st(x2: &Q, r: &Rep, num: i64, den: i64) -> i32 {
    let c = Q::new(num.into(), den.into());
    if x2 >= &(&c * &r.hi2) { 1 } else if x2 < &(&c * &r.lo2) { -1 } else { 0 }
}
struct Verdict { ncyc: usize, nbig_m: usize, nbig_any: usize, nf: usize, nb: usize, phi_f: f64, phi_b: f64, e: &'static str, e1: &'static str, smax_cyc: f64 }
fn verdict(r: &Rep) -> Verdict {
    let rho = exact::f(&r.lo2).sqrt();
    let (mut ncyc, mut nbig_m, mut nbig_any, mut nf, mut nb) = (0, 0, 0, 0, 0);
    let (mut mf, mut mb, mut smax) = (Q::zero(), Q::zero(), Q::zero());
    let (mut und_e, mut und_f, mut und_b) = (false, false, false);
    for s in r.sq.iter().filter(|s| s.cyclic) {
        ncyc += 1;
        smax = smax.max(s.side2.clone());
        let big = st(&s.side2, r, 1, 2); // side^2 >= rho^2 / 2
        if big == 1 { nbig_any += 1; if s.on_m { nbig_m += 1 } }
        if big == 0 && s.on_m { und_e = true }
        match st(&s.tf, r, 1, 1) { 1 => nf += 1, 0 => und_f = true, _ => {} }
        match st(&s.tb, r, 1, 1) { 1 => nb += 1, 0 => und_b = true, _ => {} }
        mf = mf.max(s.tf.clone());
        mb = mb.max(s.tb.clone());
    }
    let complete = r.fam == 0;
    let e = if nbig_m > 0 { "holds" } else if und_e || !complete { "UNDECIDED" } else { "FAILS" };
    let e1 = if nf > 0 && nb > 0 { "holds" } else if und_f || und_b || !complete { "UNDECIDED" } else { "FAILS" };
    Verdict { ncyc, nbig_m, nbig_any, nf, nb, phi_f: exact::f(&mf).sqrt() / rho, phi_b: exact::f(&mb).sqrt() / rho, e, e1, smax_cyc: exact::f(&smax).sqrt() / rho }
}
fn print_rep(name: &str, r: &Rep) {
    println!("polygon {name}  vertices {}  simple {}", r.n, r.simple);
    if !r.simple { return }
    let rho = exact::f(&r.lo2).sqrt();
    println!("inscribed squares {}  sliding families {}  rho in [{:.9}, {:.9}] (PROVED enclosure)", r.nsq, r.fam, rho, exact::f(&r.hi2).sqrt());
    for (k, s) in r.sq.iter().enumerate() {
        let big = match st(&s.side2, r, 1, 2) { 1 => "BIG", -1 => "small", _ => "UNDECIDED" };
        if s.cyclic {
            println!("  #{k} side/rho {:.6} ({big})  cyclic  theta_f/rho {:.6}  theta_b/rho {:.6}  all corners on M: {}  edges {:?}", exact::f(&s.side2).sqrt() / rho, exact::f(&s.tf).sqrt() / rho, exact::f(&s.tb).sqrt() / rho, s.on_m, s.edges);
        } else {
            println!("  #{k} side/rho {:.6} ({big})  CROSSED  all corners on M: {}  edges {:?}", exact::f(&s.side2).sqrt() / rho, s.on_m, s.edges);
        }
    }
    let w = verdict(r);
    println!("cyclic {}  cyclic of side >= rho/sqrt2: {} (with all corners on M: {})  rho-large fwd {} bwd {}  phi fwd {:.6} bwd {:.6}", w.ncyc, w.nbig_any, w.nbig_m, w.nf, w.nb, w.phi_f, w.phi_b);
    println!("(E) {}   (E') {}", w.e, w.e1);
}

// ------------------------------------------------------------------ construction (floating point proposal)

type V2 = (f64, f64);
fn fl(v: &[Pt]) -> Vec<V2> { v.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect() }
fn enc(v: &[V2]) -> String { v.iter().map(|p| format!("{:.9},{:.9}", p.0, p.1)).collect::<Vec<_>>().join(";") }
fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
/// Direction in which corner j moves when the other three corners stay on the lines of their
/// edges (square p, p+v, p+v+Rv, p+Rv; unknowns (p, v); kernel of the 3 x 4 system).
fn trace_dir(v: &[V2], edges: [usize; 4], j: usize) -> Option<V2> {
    let n = v.len();
    let mut rows: Vec<[f64; 4]> = Vec::new();
    for k in 0..4 {
        if k == j { continue }
        let (a, b) = (v[edges[k]], v[(edges[k] + 1) % n]);
        let nx = -(b.1 - a.1);
        let ny = b.0 - a.0;
        // corner k = p + A_k v, A_0 = 0, A_1 = I, A_2 = I + R, A_3 = R, R(x,y) = (-y,x); row = (N, A_k^T N)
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
    let (dp, dv) = ((ker[0], ker[1]), (ker[2], ker[3]));
    let rdv = (-dv.1, dv.0);
    let d = match j { 0 => dp, 1 => (dp.0 + dv.0, dp.1 + dv.1), 2 => (dp.0 + dv.0 + rdv.0, dp.1 + dv.1 + rdv.1), _ => (dp.0 + rdv.0, dp.1 + rdv.1) };
    let l = (d.0 * d.0 + d.1 * d.1).sqrt();
    if l < 1e-12 { None } else { Some((d.0 / l, d.1 / l)) }
}
/// Room `v` (counter-clockwise) with a door of width w centred as near to `p` on edge e as the
/// edge allows, and an attachment.  kind 0: chamber of side `size` behind a wall of thickness
/// size/10; kind 1: corridor of length `size` along the outward normal; kind 2: corridor of
/// length `size` along `dir`.  Returns the polygon and the flags "edge is a wall of M".
fn attach(v: &[V2], e: usize, p: V2, w: f64, kind: u8, size: f64, dir: Option<V2>, len: f64) -> Option<(Vec<V2>, Vec<bool>)> {
    let n = v.len();
    let (a0, b0) = (v[e], v[(e + 1) % n]);
    let len = ((b0.0 - a0.0).powi(2) + (b0.1 - a0.1).powi(2)).sqrt();
    if len < 1.3 * w { return None }
    let u = ((b0.0 - a0.0) / len, (b0.1 - a0.1) / len);
    let nrm = (u.1, -u.0); // outward for a counter-clockwise polygon
    let mut t = (p.0 - a0.0) * u.0 + (p.1 - a0.1) * u.1;
    t = t.clamp(0.65 * w, len - 0.65 * w);
    let a = (a0.0 + (t - w / 2.0) * u.0, a0.1 + (t - w / 2.0) * u.1);
    let b = (a0.0 + (t + w / 2.0) * u.0, a0.1 + (t + w / 2.0) * u.1);
    let add = |q: V2, d: V2, s: f64| (q.0 + d.0 * s, q.1 + d.1 * s);
    let mut att: Vec<V2> = Vec::new();
    match kind {
        0 => {
            let (h, c) = (size / 10.0, (size - w) / 2.0);
            let (a1, b1) = (add(a, nrm, h), add(b, nrm, h));
            // skewed on purpose: no wall of the chamber is parallel to another or to the door wall
            att.push(a1);
            att.push(add(add(a1, u, -c), nrm, 0.06 * size));
            att.push(add(add(a1, u, -1.09 * c), nrm, size));
            att.push(add(add(b1, u, 0.87 * c), nrm, 1.11 * size));
            att.push(add(add(b1, u, c), nrm, -0.03 * size));
            att.push(b1);
        }
        3 => {
            // corridor along the trace line L (both walls parallel to L), length len, opening into a skewed chamber
            let mut d = dir?;
            if d.0 * nrm.0 + d.1 * nrm.1 < 0.0 { d = (-d.0, -d.1) }
            if d.0 * nrm.0 + d.1 * nrm.1 < 0.2 { return None }
            let c = (size - w) / 2.0;
            let (a1, b1) = (add(a, d, len), add(b, d, len * 1.004));
            att.push(a1);
            att.push(add(add(a1, u, -c), d, 0.06 * size));
            att.push(add(add(a1, u, -1.09 * c), d, size));
            att.push(add(add(b1, u, 0.87 * c), d, 1.11 * size));
            att.push(add(add(b1, u, c), d, -0.03 * size));
            att.push(b1);
        }
        _ => {
            let mut d = if kind == 2 { dir? } else { nrm };
            if d.0 * nrm.0 + d.1 * nrm.1 < 0.0 { d = (-d.0, -d.1) }
            if d.0 * nrm.0 + d.1 * nrm.1 < 0.2 { return None } // too flat a corridor
            // slightly unequal lengths: the end wall is not parallel to the door
            att.push(add(a, d, size));
            att.push(add(b, d, size * 1.013));
        }
    }
    let mut out: Vec<V2> = Vec::new();
    let mut flag: Vec<bool> = Vec::new(); // flag of the edge starting at each vertex
    for i in 0..=e { out.push(v[i]); flag.push(true); }
    out.push(a); flag.push(false);
    for q in &att { out.push(*q); flag.push(false); }
    out.push(b); flag.push(true);
    for i in e + 1..n { out.push(v[i]); flag.push(true); }
    Some((out, flag))
}

fn ccw(v: Vec<Pt>) -> Vec<Pt> {
    if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v }
}
fn load(arg: &str) -> Result<Vec<Pt>, String> {
    let text = if std::path::Path::new(arg).exists() { std::fs::read_to_string(arg).map_err(|e| e.to_string())?.lines().next().unwrap_or("").to_string() } else { arg.to_string() };
    Ok(ccw(exact::parse_poly(&text)?))
}

fn validate() -> Result<bool, String> {
    let mut ok = true;
    // 1. nonarrow_26b: certificate file says 3 squares, 0 families, sides 1.348666847, 1.333419658,
    //    1.316460864, rho in [1.2415473102, 1.2415485517]; phimin.md says 3 cyclic, phi = 3.622 both ways.
    let p = "1.983040,3.140100;1.921478,2.120907;0.970660,1.700463;0.853208,0.933761;0.600143,1.105926;0.265116,1.470784;0.053833,1.632999;-0.099233,1.722614;-0.423547,0.529675;-0.530988,0.598212;-0.714344,0.656109;-4.425349,0.531271;-4.606511,-0.564663;-4.296352,-0.832757;-1.114974,-0.641707;-0.540985,-0.886757;-0.039832,-0.750603;-0.108108,-1.614110;0.926271,-1.826312;1.148261,-1.708553;1.248578,-0.355541;1.466728,-0.286302;2.306260,-0.496572;3.452763,-0.042615;3.326450,0.989085;3.259974,3.099146";
    let v = ccw(exact::parse_poly(p)?);
    let r = report(&v, &vec![true; v.len()])?;
    let w = verdict(&r);
    let sides: Vec<f64> = r.sq.iter().map(|s| exact::f(&s.side2).sqrt()).collect();
    let rho = exact::f(&r.lo2).sqrt();
    let t1 = r.nsq == 3 && r.fam == 0 && w.ncyc == 3 && (sides[0] - 1.348666847).abs() < 1e-8 && (sides[1] - 1.333419658).abs() < 1e-8 && (sides[2] - 1.316460864).abs() < 1e-8
        && (rho - 1.2415473).abs() < 2e-6 && (w.phi_f - 3.622).abs() < 1e-3 && (w.phi_b - 3.622).abs() < 1e-3 && w.nbig_m == 3;
    println!("VALIDATION 1 (nonarrow_26b: 3 squares, 3 cyclic, sides 1.348666847/1.333419658/1.316460864, rho 1.2415473, phi 3.622/3.622): got {} squares, {} cyclic, sides {:.9}/{:.9}/{:.9}, rho {:.7}, phi {:.4}/{:.4}  -> {}",
        r.nsq, w.ncyc, sides[0], sides[1], sides[2], rho, w.phi_f, w.phi_b, if t1 { "PASS" } else { "FAIL" });
    ok &= t1;
    // 2. hand-checkable: the acute triangle (0,0),(6,0),(2,3), sides 6, 5, sqrt13, twice the area 18.
    //    It has exactly three inscribed squares, one on each side a, of side 18/(a + 18/a); the one
    //    on the base has side exactly 2 (the others: side^2 = 8100/1849 and 4212/961), corners (4/3,0),(10/3,0),(10/3,2),(4/3,2).
    //    rho = 18/(11 + sqrt13).
    let v = ccw(exact::parse_poly("0,0;6,0;2,3")?);
    let r = report(&v, &[true, true, true])?;
    let rho = exact::f(&r.lo2).sqrt();
    let rho_true = 18.0 / (11.0 + 13f64.sqrt());
    let s0 = r.sq.iter().find(|s| s.side2 == Q::from_integer(4.into()));
    let t2 = r.fam == 0 && r.nsq == 3 && s0.is_some() && (rho - rho_true).abs() < 1e-6 && r.sq.iter().all(|s| s.on_m && s.cyclic)
        && r.sq.iter().any(|s| s.side2 == Q::new(4212.into(), 961.into())) && r.sq.iter().any(|s| s.side2 == Q::new(8100.into(), 1849.into()));
    println!("VALIDATION 2 (triangle (0,0),(6,0),(2,3): 3 squares, 0 families, all cyclic, sides^2 exactly 4, 8100/1849, 4212/961, rho = 18/(11+sqrt13) = {rho_true:.7}): got {} squares, {} families, sides^2 {:?}, rho {:.7} -> {}",
        r.nsq, r.fam, r.sq.iter().map(|s| s.side2.to_string()).collect::<Vec<_>>(), rho, if t2 { "PASS" } else { "FAIL" });
    ok &= t2;
    // 3. the wall test: with the base declared "not a wall of M" no square has all corners on M
    //    (each of the three squares has corners on all three sides).
    let r3 = report(&v, &[false, true, true])?;
    let t3 = r3.sq.iter().all(|s| !s.on_m);
    println!("VALIDATION 3 (same triangle, base declared not a wall of M: no square has all corners on M): {}", if t3 { "PASS" } else { "FAIL" });
    ok &= t3;
    // 4. trace direction: free the corner (10/3,2) of the side-2 square (the one on the edge from
    //    (6,0) to (2,3)); the other three corners stay on the base and the left side, so the square
    //    is scaled from the vertex (0,0) and the free corner moves along (10/3,2)/|.| = (0.857493, 0.514496).
    let vf = fl(&v);
    let s0 = s0.ok_or("no square of side 2")?;
    let j = (0..4).find(|&j| s0.corners[j].0 == Q::new(10.into(), 3.into()) && s0.corners[j].1 == Q::from_integer(2.into())).ok_or("no corner (10/3,2)")?;
    let d = trace_dir(&vf, s0.edges, j).ok_or("no direction")?;
    let l = (100.0f64 / 9.0 + 4.0).sqrt();
    let t4 = (d.0.abs() - 10.0 / 3.0 / l).abs() < 1e-9 && (d.1.abs() - 2.0 / l).abs() < 1e-9 && d.0 * d.1 > 0.0;
    println!("VALIDATION 4 (trace direction of the corner (10/3,2) is +-(0.857493, 0.514496)): got ({:.6}, {:.6}) -> {}", d.0, d.1, if t4 { "PASS" } else { "FAIL" });
    ok &= t4;
    println!("VALIDATION {}", if ok { "ALL PASS" } else { "FAILED" });
    Ok(ok)
}

fn doors(arg: &str, name: &str, outdir: &str) -> Result<(), String> {
    if !validate()? { return Err("validation failed".into()) }
    let m = load(arg)?;
    let n = m.len();
    let rm = report(&m, &vec![true; n])?;
    print_rep(&format!("{name} (closed room M)"), &rm);
    if !rm.simple { return Ok(()) }
    let rho = exact::f(&rm.lo2).sqrt();
    let mf = fl(&m);
    std::fs::create_dir_all(outdir).map_err(|e| e.to_string())?;
    println!("ROW\tname\tn\tsquares\tfamilies\tcyclic\tcyc_big\tcyc_big_on_M\tlarge_f\tlarge_b\tphi_f\tphi_b\tSmax_cyc/rho\trho_P/rho_M\tdoor/rho\t(E)\t(E')");
    let big: Vec<usize> = (0..rm.sq.len()).filter(|&k| st(&rm.sq[k].side2, &rm, 1, 2) >= 0).collect();
    for &k in &big {
        let s = &rm.sq[k];
        for j in 0..4 {
            let p = (exact::f(&s.corners[j].0), exact::f(&s.corners[j].1));
            let dir = trace_dir(&mf, s.edges, j);
            for (wn, wd) in [(1.0, 10.0), (1.0, 20.0), (1.0, 50.0)] {
                let w = rho * wn / wd * 0.999;
                for (kind, kname, size0, len) in [(0u8, "chamber", 0.5 * rho, 0.0), (1, "corridor", 3.0 * rho, 0.0), (2, "tracecorr", 3.0 * rho, 0.0), (3, "L0.5", 0.4 * rho, 0.5 * rho), (3, "L1", 0.4 * rho, rho), (3, "L2", 0.4 * rho, 2.0 * rho), (3, "L4", 0.4 * rho, 4.0 * rho), (3, "L8", 0.4 * rho, 8.0 * rho)] {
                    let mut size = size0;
                    let mut done = false;
                    for _try in 0..4 {
                        let Some((pf, flag)) = attach(&mf, s.edges[j], p, w, kind, size, dir, len) else { break };
                        let text = enc(&pf);
                        let v = exact::parse_poly(&text)?;
                        let r = report(&v, &flag)?;
                        if !r.simple { size *= 0.5; continue }
                        let pname = format!("{name}_sq{k}_c{j}_w{}_{kname}", wd as i64);
                        // door width, exactly: |a - b|^2 <= rho_lo^2 / 100
                        let e = s.edges[j];
                        let (a, b) = (&v[e + 1], &v[e + 1 + if kind == 0 || kind == 3 { 7 } else { 3 }]);
                        let door2 = qd2(a, b);
                        let door_ok = &door2 * Q::from_integer(100.into()) <= r.lo2;
                        let vd = verdict(&r);
                        println!("ROW\t{pname}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.5}\t{:.5}\t{:.5}\t{:.7}\t{:.5}{}\t{}\t{}",
                            r.n, r.nsq, r.fam, vd.ncyc, vd.nbig_any, vd.nbig_m, vd.nf, vd.nb, vd.phi_f, vd.phi_b, vd.smax_cyc,
                            (exact::f(&r.lo2) / exact::f(&rm.lo2)).sqrt(), exact::f(&door2).sqrt() / exact::f(&r.lo2).sqrt(), if door_ok { "" } else { " TOO WIDE" }, vd.e, vd.e1);
                        std::fs::write(format!("{outdir}/{pname}.poly"), format!("{text}\n")).map_err(|e| e.to_string())?;
                        done = true;
                        break;
                    }
                    if !done { println!("SKIP\t{name}_sq{k}_c{j}_w{}_{kname}\tno simple attachment (edge too short, corridor too flat, or collision)", wd as i64) }
                }
            }
        }
    }
    Ok(())
}

fn parse_ranges(s: &str, n: usize) -> Vec<bool> {
    let mut f = vec![false; n];
    for part in s.split(',') {
        let (a, b) = part.split_once('-').unwrap_or((part, part));
        if let (Ok(a), Ok(b)) = (a.trim().parse::<usize>(), b.trim().parse::<usize>()) {
            for x in f.iter_mut().take(b.min(n - 1) + 1).skip(a) { *x = true }
        }
    }
    f
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("validate") => { validate()?; }
        Some("room") if args.len() >= 3 => {
            if !validate()? { return Err("validation failed".into()) }
            let m = load(&args[1])?;
            let r = report(&m, &vec![true; m.len()])?;
            print_rep(&args[2], &r);
            let n = m.len();
            for (k, s) in r.sq.iter().enumerate() {
                let pos: Vec<String> = (0..4).map(|j| { let (e, t) = qpos(&m, &s.corners[j], s.edges[j]); format!("e{e}@{:.4}({:.4},{:.4})", exact::f(&t), exact::f(&s.corners[j].0), exact::f(&s.corners[j].1)) }).collect();
                println!("  #{k} corners {}", pos.join(" "));
            }
            let _ = n;
        }
        Some("doors") if args.len() >= 4 => doors(&args[1], &args[2], &args[3])?,
        Some("eval") if args.len() >= 4 => {
            if !validate()? { return Err("validation failed".into()) }
            let v = load(&args[1])?;
            let flag = parse_ranges(&args[3], v.len());
            let r = report(&v, &flag)?;
            print_rep(&args[2], &r);
            // inspection: exact corner positions (edge, M wall or attachment, parameter, coordinates; decimals of exact rationals)
            for (k, s) in r.sq.iter().enumerate() {
                let pos: Vec<String> = (0..4).map(|j| { let (e, t) = qpos(&v, &s.corners[j], s.edges[j]); format!("e{e}{}@{:.6}({:.9},{:.9})", if flag[e] { "M" } else { "a" }, exact::f(&t), exact::f(&s.corners[j].0), exact::f(&s.corners[j].1)) }).collect();
                println!("  #{k} corners {}", pos.join(" "));
            }
        }
        _ => println!("usage: roombreak validate | room POLY NAME | doors POLY NAME OUTDIR | eval POLY NAME M_EDGES"),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
