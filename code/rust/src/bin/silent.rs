//! silent: the SILENT LEVEL test.
//!
//! M is a room with one big inscribed square Q.  A door is cut at a corner of Q and the door
//! segment is deformed into an attachment: a one-parameter family of simple polygons P_t,
//! t in [0,1], P_0 = M with the door closed, P_1 = M with the final attachment.  Squares are born
//! and die in pairs, so N_t(s0) = number of inscribed squares of side > s0 changes parity only
//! when a square of P_t has side exactly s0.  A level s0 in [rho/sqrt2, side(Q)) that no square
//! of any P_t crosses is SILENT; then N_1(s0) is odd.
//!
//! LEVELS.
//! * The final polygons P_1 are the filed polygons of roombreak / tracegap (rational).  The
//!   vertices of P_t are rational functions (piecewise linear) of the rational t.  For every P_t
//!   that is evaluated, EXACT: simplicity, the complete list of inscribed squares
//!   (doorways::exact), side^2 (rational), cyclic order, thresholds theta_f/theta_b, corners on
//!   walls of M, "c0 in the closed square", centre distance.  Comparisons with rho use a PROVED
//!   enclosure of rho(M') (M' = P_1 without the attachment) and have three states.
//! * GRID STATEMENTS (not proofs for all t): everything said about the whole deformation is said
//!   about the finite set of evaluated times (the grid, refined by bisection wherever the list of
//!   wall quadruples changes).  Between two consecutive evaluated times a branch is assumed to
//!   sweep only the interval between its two sides.
//! * Floating point: only the choice of the stage breaks of the bent corridor, the proposal of
//!   the point c0 (its depth is then exact), and the printing of decimals.
//!
//!   silent validate
//!   silent run ROOM [NAME-FILTER] [STEPS] [BISECTIONS] [RHO-EVERY]
use doorways::exact::{self, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const BASE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");   // the directory code/
const DOOR: usize = 100_000;

fn qi(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn qr(a: i64, b: i64) -> Q { Q::new(BigInt::from(a), BigInt::from(b)) }
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qcross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn lerp(a: &Pt, b: &Pt, s: &Q) -> Pt { (&a.0 + s * (&b.0 - &a.0), &a.1 + s * (&b.1 - &a.1)) }
// --- copied from roombreak.rs (cyclic order and thresholds) ---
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
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn load(path: &str) -> Result<Vec<Pt>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    Ok(ccw(exact::parse_poly(text.lines().next().unwrap_or(""))?))
}

type Key = [usize; 4];
fn norm_key(k: Key) -> Key {
    let mut best = k;
    for r in 1..4 {
        let c = [k[r % 4], k[(r + 1) % 4], k[(r + 2) % 4], k[(r + 3) % 4]];
        if c < best { best = c }
    }
    best
}
/// The two wall quadruples differ in the wall of exactly one corner (after a rotation).
fn adjacent(a: &Key, b: &Key) -> bool {
    (0..4).any(|r| (0..4).filter(|&i| a[i] != b[(i + r) % 4]).count() == 1)
}

#[derive(Clone)]
struct Sq { key: Key, side2: Q, cyclic: bool, tf: Q, tb: Q, onw: u8, has_c0: bool, cen2: Q, vertex: bool }
#[derive(Clone)]
struct Eval { t: Q, grid: bool, n: usize, simple: bool, fam: usize, sq: Vec<Sq>, rho: Option<Q> }

#[derive(Clone, Copy, PartialEq)]
enum Rule { Scale, Trunc, Widen }
struct Deform { name: String, filed: Option<String>, fin: Vec<Pt>, ia: usize, ib: usize, rule: Rule, breaks: Vec<Q> }
impl Deform {
    fn mw(&self, label: usize) -> bool { label < self.ia || label >= self.ib }
    /// P_t and, for each of its edges, the index of the edge of P_1 that carries it (DOOR at t = 0).
    fn poly_at(&self, t: &Q) -> (Vec<Pt>, Vec<usize>) {
        let (f, ia, ib, n) = (&self.fin, self.ia, self.ib, self.fin.len());
        let m = ib - ia - 1;
        let kk = m / 2;
        let mut v: Vec<Pt> = f[..=ia].to_vec();
        let mut lab: Vec<usize> = (0..ia).collect();
        if t.is_zero() {
            lab.push(DOOR);
        } else {
            match self.rule {
                Rule::Scale => {
                    for k in 1..=m { v.push(lerp(if k <= kk { &f[ia] } else { &f[ib] }, &f[ia + k], t)) }
                    lab.extend(ia..ib);
                }
                Rule::Widen => {
                    for k in 1..=kk { v.push(f[ia + k].clone()) }
                    for k in (1..=kk).rev() { v.push(lerp(&f[ia + k], &f[ib - k], t)) }
                    lab.extend(ia..ib);
                }
                Rule::Trunc => {
                    let mut k = 0;
                    while k + 1 < kk && t > &self.breaks[k + 1] { k += 1 }
                    let s = (t - &self.breaks[k]) / (&self.breaks[k + 1] - &self.breaks[k]);
                    for j in 1..=k { v.push(f[ia + j].clone()) }
                    v.push(lerp(&f[ia + k], &f[ia + k + 1], &s));
                    v.push(lerp(&f[ib - k], &f[ib - k - 1], &s));
                    for j in (1..=k).rev() { v.push(f[ib - j].clone()) }
                    for j in 0..=k { lab.push(ia + j) }
                    lab.push(ia + kk);
                    for j in (0..=k).rev() { lab.push(ib - 1 - j) }
                }
            }
        }
        if self.rule == Rule::Widen && !t.is_zero() { v.push(lerp(&f[ia], &f[ib], t)) } else { v.push(f[ib].clone()) }
        v.extend_from_slice(&f[ib + 1..]);
        lab.extend(ib..n);
        (v, lab)
    }
}

struct Room { name: String, m: Vec<Pt>, lo2: Q, hi2: Q, c0: Pt, c0_d2: Q }

fn evaluate(d: &Deform, room: &Room, t: &Q, grid: bool, rho_eps: Option<&Q>) -> Result<Eval, String> {
    let (v, lab) = d.poly_at(t);
    let n = v.len();
    if !exact::is_simple(&v) { return Ok(Eval { t: t.clone(), grid, n, simple: false, fam: 0, sq: vec![], rho: None }) }
    let res = exact::inscribed_squares(&v);
    let mut out = Vec::new();
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(&v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: Option<[usize; 4]> = if order == [1, 2, 3] { Some([0, 1, 2, 3]) } else if order == [3, 2, 1] { Some([0, 3, 2, 1]) } else { None };
        let (mut tf, mut tb) = (Q::zero(), Q::zero());
        if let Some(y) = y {
            let (mut f, mut b): (Option<Q>, Option<Q>) = (None, None);
            for i in 0..4 {
                let (a, bb) = (y[i], y[(i + 3) % 4]);
                let rf = qarc(&v, &p[a], &p[bb], &s.corners[a]).max(s.side2.clone());
                let rb = qarc(&v, &p[a], &p[bb], &s.corners[bb]).max(s.side2.clone());
                f = Some(match f { Some(x) => x.min(rf), None => rf });
                b = Some(match b { Some(x) => x.min(rb), None => rb });
            }
            tf = f.unwrap_or_else(Q::zero);
            tb = b.unwrap_or_else(Q::zero);
        }
        let onw = s.corners.iter().filter(|c| (0..n).any(|e| d.mw(lab[e]) && on_seg(c, &v[e], &v[(e + 1) % n]))).count() as u8;
        let has_c0 = (0..4).all(|j| {
            let (a, b) = (&s.corners[j], &s.corners[(j + 1) % 4]);
            !qcross(&qsub(b, a), &qsub(&room.c0, a)).is_negative()
        });
        let cen = ((&s.corners[0].0 + &s.corners[2].0) / qi(2), (&s.corners[0].1 + &s.corners[2].1) / qi(2));
        let vertex = s.corners.iter().any(|c| v.iter().any(|w| w == c));
        let key = norm_key([lab[s.edges[0]], lab[s.edges[1]], lab[s.edges[2]], lab[s.edges[3]]]);
        out.push(Sq { key, side2: s.side2.clone(), cyclic: y.is_some(), tf, tb, onw, has_c0, cen2: qd2(&cen, &room.c0), vertex });
    }
    let rho = match rho_eps { Some(eps) => Some(exact::enclose_rho(&v, eps, 40_000_000)?), None => None };
    Ok(Eval { t: t.clone(), grid, n, simple: true, fam: res.families.len(), sq: out, rho })
}
fn keyset(e: &Eval) -> Vec<Key> { let mut k: Vec<Key> = e.sq.iter().map(|s| s.key).collect(); k.sort(); k }
fn refine(d: &Deform, room: &Room, e0: &Eval, e1: &Eval, depth: u32) -> Result<Vec<Eval>, String> {
    if depth == 0 || (e0.simple == e1.simple && keyset(e0) == keyset(e1)) { return Ok(vec![]) }
    let tm = (&e0.t + &e1.t) / qi(2);
    let mid = evaluate(d, room, &tm, false, None)?;
    let mut out = refine(d, room, e0, &mid, depth - 1)?;
    let right = refine(d, room, &mid, e1, depth - 1)?;
    out.push(mid);
    out.extend(right);
    Ok(out)
}
/// +1 proved x2 >= c rho^2, -1 proved x2 < c rho^2, 0 undecided.
fn st(x2: &Q, room: &Room, num: i64, den: i64) -> i32 {
    let c = qr(num, den);
    if x2 >= &(&c * &room.hi2) { 1 } else if x2 < &(&c * &room.lo2) { -1 } else { 0 }
}
fn large(s: &Sq, room: &Room) -> i32 {
    if !s.cyclic { return -1 }
    let (a, b) = (st(&s.tf, room, 1, 1), st(&s.tb, room, 1, 1));
    if a == 1 && b == 1 { 1 } else if a == -1 || b == -1 { -1 } else { 0 }
}
fn sr(x2: &Q, room: &Room) -> f64 { (exact::f(x2) / exact::f(&room.lo2)).sqrt() }
fn srh(x2: &Q, room: &Room) -> f64 { (exact::f(x2) / exact::f(&room.hi2)).sqrt() }

fn make_room(name: &str) -> Result<Room, String> {
    let m = load(&format!("{BASE}/results/roombreak/{name}.poly"))?;
    let eps = qr(1, 1_000_000);
    let lo2 = exact::enclose_rho(&m, &eps, 40_000_000)?;
    let one = Q::one() + &eps;
    let hi2 = &lo2 * &one * &one;
    // floating-point proposal of a deep point (M is convex: depth = least distance to the side lines)
    let mf: Vec<(f64, f64)> = m.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect();
    let depth = |p: (f64, f64)| {
        let mut best = f64::INFINITY;
        for i in 0..mf.len() {
            let (a, b) = (mf[i], mf[(i + 1) % mf.len()]);
            let l = ((b.0 - a.0).powi(2) + (b.1 - a.1).powi(2)).sqrt();
            best = best.min(((b.0 - a.0) * (p.1 - a.1) - (b.1 - a.1) * (p.0 - a.0)) / l);
        }
        best
    };
    // the deepest point of a convex polygon is equidistant from three side lines: try every triple
    let nm = mf.len();
    let line = |i: usize| { let (a, b) = (mf[i], mf[(i + 1) % nm]); let l = ((b.0 - a.0).powi(2) + (b.1 - a.1).powi(2)).sqrt(); let nx = -(b.1 - a.1) / l; let ny = (b.0 - a.0) / l; (nx, ny, nx * a.0 + ny * a.1) };
    let mut p = mf[0];
    let mut best = -1.0;
    for i in 0..nm { for j in i + 1..nm { for k in j + 1..nm {
        // n.p - r = c for the three lines, unknowns (px, py, r)
        let (l1, l2, l3) = (line(i), line(j), line(k));
        let det = |m: [[f64; 3]; 3]| m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        let d = det([[l1.0, l1.1, -1.0], [l2.0, l2.1, -1.0], [l3.0, l3.1, -1.0]]);
        if d.abs() < 1e-12 { continue }
        let x = det([[l1.2, l1.1, -1.0], [l2.2, l2.1, -1.0], [l3.2, l3.1, -1.0]]) / d;
        let y = det([[l1.0, l1.2, -1.0], [l2.0, l2.2, -1.0], [l3.0, l3.2, -1.0]]) / d;
        let r = depth((x, y));
        if r > best { best = r; p = (x, y) }
    } } }
    let c0 = (exact::parse_q(&format!("{:.9}", p.0))?, exact::parse_q(&format!("{:.9}", p.1))?);
    if !exact::inside(&m, &c0) { return Err("c0 not inside M".into()) }
    let c0_d2 = exact::bd2(&m, &c0);
    // exact check of the proposal: c0 is at depth at least (1 - 1e-6) rho_lo
    if c0_d2 < &lo2 * qr(999_999, 1_000_000) * qr(999_999, 1_000_000) { return Err("the proposed c0 is not a deepest point".into()) }
    Ok(Room { name: name.into(), m, lo2, hi2, c0, c0_d2 })
}

/// ia, ib: the jambs = first and last vertex of P_1 that is not a vertex of M.
fn jambs(fin: &[Pt], m: &[Pt]) -> Result<(usize, usize), String> {
    let non: Vec<usize> = (0..fin.len()).filter(|&i| !m.contains(&fin[i])).collect();
    let (ia, ib) = (*non.first().ok_or("no attachment")?, *non.last().ok_or("no attachment")?);
    if ib - ia + 1 != non.len() || non.len() + m.len() != fin.len() || (ib - ia - 1) % 2 != 0 { return Err("attachment is not one run of vertices".into()) }
    Ok((ia, ib))
}
fn deforms(room: &Room) -> Result<Vec<Deform>, String> {
    let mut out = Vec::new();
    let rn = &room.name;
    for j in 0..4 {
        for (tag, file, rule) in [("a_pocket", "corridor", Rule::Scale), ("b_chamber", "chamber", Rule::Scale), ("n_normalcorr", "corridor", Rule::Scale), ("c_Lcorr", "tracecorr", Rule::Scale),
            ("d_Lchamber", "L2", Rule::Scale), ("e_bent", "bent", Rule::Trunc), ("c_Lcorr_WIDEN", "tracecorr", Rule::Widen), ("n_normalcorr_WIDEN", "corridor", Rule::Widen), ("e_bent_SCALE", "bent", Rule::Scale), ("e_bent_WIDEN", "bent", Rule::Widen)] {
            let fname = format!("{rn}_sq0_c{j}_w20_{file}");
            let path = if file == "bent" { format!("{BASE}/results/tracegap/{fname}.poly") } else { format!("{BASE}/results/roombreak/{rn}/{fname}.poly") };
            if !std::path::Path::new(&path).exists() { continue }
            let mut fin = load(&path)?;
            let (ia, ib) = jambs(&fin, &room.m)?;
            let mut filed = Some(fname);
            if tag == "a_pocket" {
                // the pocket: the corridor along the normal (length 3 rho) cut down to depth rho/10 = 2 door widths
                let s = qr(1, 30);
                fin[ia + 1] = lerp(&fin[ia], &fin[ia + 1], &s);
                fin[ib - 1] = lerp(&fin[ib], &fin[ib - 1], &s);
                filed = None;
            }
            let kk = (ib - ia - 1) / 2;
            let mut breaks = vec![Q::zero()];
            if rule == Rule::Trunc {
                // floating point: stage breaks proportional to the lengths of the corridor segments, in hundredths
                let fx = |i: usize| (exact::f(&fin[i].0), exact::f(&fin[i].1));
                let lens: Vec<f64> = (0..kk).map(|k| { let (a, b) = (fx(ia + k), fx(ia + k + 1)); ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt() }).collect();
                let tot: f64 = lens.iter().sum();
                let (mut acc, mut last) = (0.0, 0i64);
                for k in 0..kk {
                    acc += lens[k];
                    let mut b = (acc / tot * 100.0).round() as i64;
                    if b < last + 2 { b = last + 2 }
                    if k == kk - 1 { b = 100 }
                    b = b.min(100 - 2 * (kk - 1 - k) as i64);
                    breaks.push(qr(b, 100));
                    last = b;
                }
            }
            out.push(Deform { name: format!("{rn}_c{j}_{tag}"), filed, fin, ia, ib, rule, breaks });
        }
    }
    Ok(out)
}

/// The filed numbers of a polygon: (squares, families, phi_f, phi_b) and, for roombreak rows, (cyclic, cyc_big, large_f, large_b).
fn filed(room: &str, name: &str) -> Option<(usize, usize, f64, f64, Option<(usize, usize, usize, usize)>)> {
    if name.ends_with("bent") {
        let text = std::fs::read_to_string(format!("{BASE}/results/tracegap/run.txt")).ok()?;
        let line = text.lines().find(|l| l.starts_with(&format!("BENT RESULT\t{name}\t")))?;
        let get = |k: &str| line.split('\t').find_map(|f| f.strip_prefix(k).map(str::to_string));
        Some((get("squares=")?.parse().ok()?, get("families=")?.parse().ok()?, get("phi_f=")?.parse().ok()?, get("phi_b=")?.parse().ok()?, None))
    } else {
        let text = std::fs::read_to_string(format!("{BASE}/results/roombreak/doors_{room}.txt")).ok()?;
        let line = text.lines().find(|l| l.starts_with(&format!("ROW\t{name}\t")))?;
        let f: Vec<&str> = line.split('\t').collect();
        Some((f[3].parse().ok()?, f[4].parse().ok()?, f[10].parse().ok()?, f[11].parse().ok()?, Some((f[5].parse().ok()?, f[6].parse().ok()?, f[8].parse().ok()?, f[9].parse().ok()?))))
    }
}

fn validate_lib() -> Result<bool, String> {
    let v = ccw(exact::parse_poly("0,0;6,0;2,3")?);
    let r = exact::inscribed_squares(&v);
    let ok = r.families.is_empty() && r.squares.len() == 3 && [qi(4), qr(8100, 1849), qr(4212, 961)].iter().all(|x| r.squares.iter().any(|s| &s.side2 == x));
    println!("VALIDATION lib (triangle (0,0),(6,0),(2,3): exactly 3 squares, side^2 = 4, 8100/1849, 4212/961, no family): got {} squares, side^2 {:?}, {} families -> {}",
        r.squares.len(), r.squares.iter().map(|s| s.side2.to_string()).collect::<Vec<_>>(), r.families.len(), if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

fn parallel<T: Send, F: Fn(usize) -> T + Sync>(n: usize, threads: usize, f: F) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let out: Mutex<Vec<Option<T>>> = Mutex::new((0..n).map(|_| None).collect());
    std::thread::scope(|sc| {
        for _ in 0..threads.min(n.max(1)) {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= n { break }
                let r = f(i);
                if let Ok(mut g) = out.lock() { g[i] = Some(r) }
            });
        }
    });
    out.into_inner().map(|v| v.into_iter().flatten().collect()).unwrap_or_default()
}

struct Uf(Vec<usize>);
impl Uf {
    fn find(&mut self, mut x: usize) -> usize { while self.0[x] != x { self.0[x] = self.0[self.0[x]]; x = self.0[x] } x }
    fn join(&mut self, a: usize, b: usize) { let (a, b) = (self.find(a), self.find(b)); if a != b { self.0[a] = b } }
}
fn merge(mut iv: Vec<(Q, Q)>) -> Vec<(Q, Q)> {
    iv.sort();
    let mut out: Vec<(Q, Q)> = Vec::new();
    for (a, b) in iv {
        match out.last_mut() { Some(l) if a <= l.1 => { if b > l.1 { l.1 = b } } _ => out.push((a, b)) }
    }
    out
}

/// The analysis of one deformation; returns (detailed text, summary row).
fn analyse(d: &Deform, room: &Room, ev: &[Eval], q0: &Q) -> (String, String) {
    let mut o = String::new();
    let tf = |t: &Q| exact::f(t);
    let off: Vec<usize> = ev.iter().scan(0usize, |a, e| { let x = *a; *a += e.sq.len(); Some(x) }).collect();
    let total: usize = ev.iter().map(|e| e.sq.len()).sum();
    let mut uf = Uf((0..total).collect());
    let mut iv: Vec<(Q, Q)> = Vec::new();
    let hull = |a: &Q, b: &Q| if a <= b { (a.clone(), b.clone()) } else { (b.clone(), a.clone()) };
    let (mut ntrans, mut nbirth, mut ndeath, mut nun, mut nnonadj, mut nbigun) = (0, 0, 0, 0, 0, 0usize);
    let mut evtext = String::new();
    let nonsimple: Vec<f64> = ev.iter().filter(|e| !e.simple).map(|e| tf(&e.t)).collect();
    for e in ev { for s in &e.sq { iv.push((s.side2.clone(), s.side2.clone())) } }
    for i in 0..ev.len().saturating_sub(1) {
        let (e0, e1) = (&ev[i], &ev[i + 1]);
        if !e0.simple || !e1.simple { continue }
        let mut used1 = vec![false; e1.sq.len()];
        let mut u0: Vec<usize> = Vec::new();
        for (a, s) in e0.sq.iter().enumerate() {
            match (0..e1.sq.len()).find(|&b| !used1[b] && e1.sq[b].key == s.key) {
                Some(b) => { used1[b] = true; uf.join(off[i] + a, off[i + 1] + b); iv.push(hull(&s.side2, &e1.sq[b].side2)) }
                None => u0.push(a),
            }
        }
        let mut u1: Vec<usize> = (0..e1.sq.len()).filter(|&b| !used1[b]).collect();
        if u0.is_empty() && u1.is_empty() { continue }
        let diff = |a: &Q, b: &Q| (a - b).abs();
        let desc = |s: &Sq| format!("{:?} side/rho {:.6} onW {}", s.key, sr(&s.side2, room), s.onw);
        for pass in 0..2 {
            // transits: one square leaves a wall quadruple, one square appears on another
            let mut k = 0;
            while k < u0.len() {
                let s = &e0.sq[u0[k]];
                let cand = u1.iter().enumerate().filter(|&(_, &b)| if pass == 0 { adjacent(&s.key, &e1.sq[b].key) } else { exact::f(&diff(&s.side2, &e1.sq[b].side2)) < 1e-3 * exact::f(&s.side2).max(1e-12) })
                    .min_by(|x, y| diff(&s.side2, &e1.sq[*x.1].side2).cmp(&diff(&s.side2, &e1.sq[*y.1].side2))).map(|(p, _)| p);
                if let Some(p) = cand {
                    let b = u1.remove(p);
                    uf.join(off[i] + u0[k], off[i + 1] + b);
                    iv.push(hull(&s.side2, &e1.sq[b].side2));
                    ntrans += 1;
                    if pass == 1 { nnonadj += 1 }
                    let _ = writeln!(evtext, "  t in [{:.7},{:.7}] TRANSIT{} {} -> {}", tf(&e0.t), tf(&e1.t), if pass == 1 { " (walls not adjacent)" } else { "" }, desc(s), desc(&e1.sq[b]));
                    u0.remove(k);
                } else { k += 1 }
            }
            // pairs: two squares die together (in u0) or are born together (in u1)
            for side in 0..2 {
                let (e, u, base) = if side == 0 { (e0, &mut u0, off[i]) } else { (e1, &mut u1, off[i + 1]) };
                let mut k = 0;
                while k < u.len() {
                    let s = &e.sq[u[k]];
                    let cand = (k + 1..u.len()).filter(|&p| if pass == 0 { adjacent(&s.key, &e.sq[u[p]].key) } else { exact::f(&diff(&s.side2, &e.sq[u[p]].side2)) < 1e-3 * exact::f(&s.side2).max(1e-12) })
                        .min_by(|&x, &y| diff(&s.side2, &e.sq[u[x]].side2).cmp(&diff(&s.side2, &e.sq[u[y]].side2)));
                    if let Some(p) = cand {
                        let b = u.remove(p);
                        uf.join(base + u[k], base + b);
                        iv.push(hull(&s.side2, &e.sq[b].side2));
                        if side == 0 { ndeath += 1 } else { nbirth += 1 }
                        if pass == 1 { nnonadj += 1 }
                        let _ = writeln!(evtext, "  t in [{:.7},{:.7}] {} PAIR{} {} + {}", tf(&e0.t), tf(&e1.t), if side == 0 { "DEATH" } else { "BIRTH" }, if pass == 1 { " (walls not adjacent)" } else { "" }, desc(s), desc(&e.sq[b]));
                        u.remove(k);
                    } else { k += 1 }
                }
            }
        }
        for &a in &u0 { nun += 1; let _ = writeln!(evtext, "  t in [{:.7},{:.7}] UNPAIRED DISAPPEARS {}{}", tf(&e0.t), tf(&e1.t), desc(&e0.sq[a]), if e0.sq[a].vertex { " (corner at a vertex)" } else { "" }); }
        for &b in &u1 { nun += 1; let _ = writeln!(evtext, "  t in [{:.7},{:.7}] UNPAIRED APPEARS {}{}", tf(&e0.t), tf(&e1.t), desc(&e1.sq[b]), if e1.sq[b].vertex { " (corner at a vertex)" } else { "" }); }
        // conservative: squares left unpaired in the same interval are taken as one branch that sweeps
        // every side between them (a fast exchange near a sliding family is invisible on the grid)
        let left: Vec<(usize, &Sq)> = u0.iter().map(|&a| (off[i] + a, &e0.sq[a])).chain(u1.iter().map(|&b| (off[i + 1] + b, &e1.sq[b]))).collect();
        nbigun += left.iter().filter(|x| x.1.side2 >= &room.hi2 / qi(2)).count();
        if left.len() >= 2 {
            let (mn, mx) = (left.iter().map(|x| &x.1.side2).min().cloned().unwrap_or_default(), left.iter().map(|x| &x.1.side2).max().cloned().unwrap_or_default());
            for x in &left[1..] { uf.join(left[0].0, x.0) }
            let _ = writeln!(evtext, "  t in [{:.7},{:.7}] the {} unpaired squares above are joined: sides {:.6}..{:.6} rho counted as swept", tf(&e0.t), tf(&e1.t), left.len(), sr(&mn, room), sr(&mx, room));
            iv.push((mn, mx));
        }
    }
    let ngrid = ev.iter().filter(|e| e.grid).count();
    let _ = writeln!(o, "DEFORMATION {}  rule {}  final polygon {} vertices  evaluated times {} ({} grid + {} bisection)", d.name, match d.rule { Rule::Scale => "SCALE (attachment scaled from the jambs, door width fixed)", Rule::Trunc => "TRUNC (corridor cut at a growing length, walls fixed)", Rule::Widen => "WIDEN (full length, width growing from 0)" }, d.fin.len(), ev.len(), ngrid, ev.len() - ngrid);
    let _ = writeln!(o, "simple (exact) at {} of {} evaluated times{}", ev.len() - nonsimple.len(), ev.len(), if nonsimple.is_empty() { String::new() } else { format!("; NOT simple at t = {:?}", nonsimple) });
    // rho
    let eps1 = qr(10001, 10000);
    let rc: Vec<&Eval> = ev.iter().filter(|e| e.rho.is_some()).collect();
    let bad: Vec<f64> = rc.iter().filter(|e| e.rho.as_ref().is_some_and(|lo| lo > &room.hi2 || &(lo * &eps1 * &eps1) < &room.lo2)).map(|e| tf(&e.t)).collect();
    let _ = writeln!(o, "rho(P_t) enclosure [lo, lo(1+1e-4)] (PROVED) meets the enclosure of rho(M) at {} of {} checked grid times{}", rc.len() - bad.len(), rc.len(), if bad.is_empty() { String::new() } else { format!("; NOT at t = {:?}", bad) });
    let fams: Vec<f64> = ev.iter().filter(|e| e.fam > 0).map(|e| tf(&e.t)).collect();
    let _ = writeln!(o, "sliding families reported at {} evaluated times{}", fams.len(), if fams.is_empty() { String::new() } else { format!(": t = {:?} (lists there are INCOMPLETE)", &fams[..fams.len().min(12)]) });
    // total parity
    let evens: Vec<&Eval> = ev.iter().filter(|e| e.simple && e.sq.len() % 2 == 0).collect();
    let _ = writeln!(o, "total number of squares: range {}..{}; EVEN at {} evaluated times", ev.iter().filter(|e| e.simple).map(|e| e.sq.len()).min().unwrap_or(0), ev.iter().map(|e| e.sq.len()).max().unwrap_or(0), evens.len());
    let ev_fam = evens.iter().filter(|e| e.fam > 0).count();
    let ev_vtx = evens.iter().filter(|e| e.fam == 0 && e.sq.iter().any(|s| s.vertex)).count();
    if !evens.is_empty() {
        let _ = writeln!(o, "  of the even times: {} with a sliding family, {} more with a square through a vertex, {} with neither; first even times t = {:?}", ev_fam, ev_vtx, evens.len() - ev_fam - ev_vtx, evens.iter().take(10).map(|e| tf(&e.t)).collect::<Vec<_>>());
    }
    // components
    let mut comp: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    for (i, e) in ev.iter().enumerate() { for j in 0..e.sq.len() { let r = uf.find(off[i] + j); comp.entry(r).or_default().push((i, j)) } }
    let lo_level = &room.hi2 / qi(2);
    let _ = writeln!(o, "events (between consecutive evaluated times): {ntrans} transits, {nbirth} birth pairs, {ndeath} death pairs, {nun} unpaired ({nbigun} of them of side >= rho/sqrt2), {nnonadj} linked by side only");
    let _ = writeln!(o, "branches (continuation components on the evaluated times) reaching side >= rho/sqrt2:");
    let mut comps: Vec<&Vec<(usize, usize)>> = comp.values().collect();
    comps.sort_by(|a, b| a[0].cmp(&b[0]));
    let mut qcomp = String::new();
    for c in &comps {
        let sides: Vec<&Q> = c.iter().map(|&(i, j)| &ev[i].sq[j].side2).collect();
        let (mn, mx) = (sides.iter().min().map(|x| (*x).clone()).unwrap_or_default(), sides.iter().max().map(|x| (*x).clone()).unwrap_or_default());
        if mx < lo_level { continue }
        let (first, last) = (c[0], c[c.len() - 1]);
        let (sf, sl) = (&ev[first.0].sq[first.1], &ev[last.0].sq[last.1]);
        let mut keys: Vec<Key> = c.iter().map(|&(i, j)| ev[i].sq[j].key).collect();
        keys.dedup();
        let onw: Vec<u8> = c.iter().map(|&(i, j)| ev[i].sq[j].onw).collect();
        let lg: Vec<i32> = c.iter().map(|&(i, j)| large(&ev[i].sq[j], room)).collect();
        let cyc = c.iter().filter(|&&(i, j)| ev[i].sq[j].cyclic).count();
        let line = format!("  t {:.6}..{:.6}  side/rho from {:.6} to {:.6}, min {:.6} max {:.6}  corners on W {}..{} (first {}, last {})  cyclic at {}/{}  rho-large: yes {} no {} undecided {}  walls {:?}{}",
            tf(&ev[first.0].t), tf(&ev[last.0].t), sr(&sf.side2, room), sr(&sl.side2, room), sr(&mn, room), sr(&mx, room), onw.iter().min().unwrap_or(&0), onw.iter().max().unwrap_or(&0), sf.onw, sl.onw,
            cyc, c.len(), lg.iter().filter(|&&x| x == 1).count(), lg.iter().filter(|&&x| x == -1).count(), lg.iter().filter(|&&x| x == 0).count(), &keys[..keys.len().min(8)], if keys.len() > 8 { " ..." } else { "" });
        let _ = writeln!(o, "{line}");
        if first.0 == 0 { qcomp = line }
    }
    // swept set and silent windows
    let swept = merge(iv);
    let _ = writeln!(o, "side values swept (side/rho, union of intervals; GRID STATEMENT): {}", swept.iter().map(|(a, b)| format!("[{:.6},{:.6}]", sr(a, room), sr(b, room))).collect::<Vec<_>>().join(" "));
    let mut windows: Vec<(Q, Q)> = Vec::new();
    let mut cur = lo_level.clone();
    for (a, b) in &swept {
        if b < &cur { continue }
        if a > q0 { break }
        if a > &cur { windows.push((cur.clone(), a.clone())) }
        if b > &cur { cur = b.clone() }
    }
    if &cur < q0 { windows.push((cur, q0.clone())) }
    let _ = writeln!(o, "range of levels: s0/rho in [{:.6}, {:.6}] (rho/sqrt2 .. side of Q)", srh(&lo_level, room), sr(q0, room));
    let mut all_odd = true;
    let (mut widest, mut wtot) = (None::<(f64, f64)>, 0.0);
    for (a, b) in &windows {
        // conservative decimals: lower end rounded up (divide by rho_lo), upper end rounded down (divide by rho_hi)
        let (fa, fb) = (sr(a, room), srh(b, room));
        let mid = (a + b) / qi(2);
        let counts: Vec<usize> = ev.iter().filter(|e| e.simple).map(|e| e.sq.iter().filter(|s| s.side2 > mid).count()).collect();
        let odd = counts.iter().all(|c| c % 2 == 1);
        all_odd &= odd;
        let last = &ev[ev.len() - 1];
        let above: Vec<&Sq> = last.sq.iter().filter(|s| s.side2 > mid).collect();
        let _ = writeln!(o, "SILENT WINDOW s0/rho in ({:.6}, {:.6})  width {:.6} rho  N_t(s0) over the evaluated times: {}..{}, odd throughout: {}  at t=1: {} squares above (cyclic {}, rho-large yes {} / no {} / undecided {}; corners on W {:?})",
            fa, fb, fb - fa, counts.iter().min().unwrap_or(&0), counts.iter().max().unwrap_or(&0), odd, above.len(), above.iter().filter(|s| s.cyclic).count(),
            above.iter().filter(|s| large(s, room) == 1).count(), above.iter().filter(|s| large(s, room) == -1).count(), above.iter().filter(|s| large(s, room) == 0).count(), above.iter().map(|s| s.onw).collect::<Vec<_>>());
        wtot += fb - fa;
        if widest.is_none_or(|w| fb - fa > w.1 - w.0) { widest = Some((fa, fb)) }
    }
    if windows.is_empty() { let _ = writeln!(o, "NO SILENT LEVEL: every s0 in the range is crossed.  Branch of Q: {qcomp}"); }
    // filters
    let mut filt = String::new();
    for which in 0..2 {
        let cnt: Vec<(usize, usize)> = ev.iter().filter(|e| e.simple).map(|e| if which == 0 { (e.sq.iter().filter(|s| s.has_c0).count(), 0) } else {
            (e.sq.iter().filter(|s| st(&s.cen2, room, 1, 4) == -1).count(), e.sq.iter().filter(|s| st(&s.cen2, room, 1, 4) == 0).count()) }).collect();
        let ts: Vec<f64> = ev.iter().filter(|e| e.simple).map(|e| tf(&e.t)).collect();
        let changes: Vec<String> = (1..cnt.len()).filter(|&i| cnt[i].0 % 2 != cnt[i - 1].0 % 2).map(|i| format!("{:.5}:{}->{}", ts[i], cnt[i - 1].0, cnt[i].0)).collect();
        let und = cnt.iter().filter(|c| c.1 > 0).count();
        let name = if which == 0 { "FILTER (i) squares with c0 in the closed square" } else { "FILTER (ii) squares with centre within rho/2 of c0 (proved)" };
        let odd_all = cnt.iter().all(|c| c.0 % 2 == 1);
        let _ = writeln!(o, "{name}: count range {}..{}, at t=0: {}, at t=1: {}; odd at every evaluated time: {}; parity changes {}{}{}", cnt.iter().map(|c| c.0).min().unwrap_or(0), cnt.iter().map(|c| c.0).max().unwrap_or(0),
            cnt.first().map_or(0, |c| c.0), cnt.last().map_or(0, |c| c.0), odd_all, changes.len(), if changes.is_empty() { String::new() } else { format!(" at t = {}", changes[..changes.len().min(12)].join(", ")) },
            if which == 1 { format!("; times with an undecided square: {und}") } else { String::new() });
        let _ = write!(filt, "\t{}\t{}\t{}", odd_all, changes.len(), cnt.last().map_or(0, |c| c.0));
    }
    let _ = writeln!(o, "event list:");
    o.push_str(&evtext);
    let _ = writeln!(o, "squares at t = 1:");
    for s in &ev[ev.len() - 1].sq {
        let _ = writeln!(o, "  side/rho in [{:.6},{:.6}]  {}  rho-large {}  corners on W {}  c0 inside {}  walls {:?}", srh(&s.side2, room), sr(&s.side2, room), if s.cyclic { "cyclic" } else { "CROSSED" }, match large(s, room) { 1 => "yes", -1 => "no", _ => "UNDECIDED" }, s.onw, s.has_c0, s.key);
    }
    let row = format!("SUMMARY\t{}\t{}\t{}\t{}\t{}/{}\t{}\t{}..{}\t{}/{}/{}/{}({nbigun})\t{}\t{}\t{}\t{}\t{}{}",
        d.name, d.fin.len(), ev.len(), nonsimple.len(), rc.len() - bad.len(), rc.len(), fams.len(),
        ev.iter().filter(|e| e.simple).map(|e| e.sq.len()).min().unwrap_or(0), ev.iter().map(|e| e.sq.len()).max().unwrap_or(0), ntrans, nbirth, ndeath, nun, evens.len(),
        if nonsimple.is_empty() { windows.len().to_string() } else { "INVALID(not simple)".to_string() }, widest.map_or("-".to_string(), |w| format!("({:.6},{:.6}) w={:.6}", w.0, w.1, w.1 - w.0)), format!("{:.6}", wtot), if windows.is_empty() { "-".to_string() } else { all_odd.to_string() }, filt);
    (o, row)
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if !validate_lib()? { return Err("library validation failed".into()) }
    if args.first().map(String::as_str) != Some("run") || args.len() < 2 { println!("usage: silent validate | run ROOM [NAME-FILTER] [STEPS] [BISECTIONS] [RHO-EVERY]"); return Ok(()) }
    let room = make_room(&args[1])?;
    let filter = args.get(2).cloned().unwrap_or_default();
    let steps: i64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(200);
    let bis: u32 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(8);
    let rho_every: i64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(20);
    let threads: usize = std::env::var("SILENT_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(12);
    let mres = exact::inscribed_squares(&room.m);
    println!("ROOM {}: {} vertices, {} inscribed squares, {} families; rho in [{:.7},{:.7}] (PROVED, relative 1e-6); c0 = ({:.9},{:.9}) (floating-point proposal, rational), depth of c0 / rho_lo = {:.9} (exact depth; VALIDATION c0: depth >= (1 - 1e-6) rho_lo PASS)",
        room.name, room.m.len(), mres.squares.len(), mres.families.len(), exact::f(&room.lo2).sqrt(), exact::f(&room.hi2).sqrt(), exact::f(&room.c0.0), exact::f(&room.c0.1), (exact::f(&room.c0_d2) / exact::f(&room.lo2)).sqrt());
    if mres.squares.len() != 1 || !mres.families.is_empty() { return Err("the room does not have exactly one square".into()) }
    let mq = &mres.squares[0];
    let all = deforms(&room)?;
    let ds: Vec<&Deform> = all.iter().filter(|d| filter.split(',').any(|f| d.name.contains(f)) && (filter.contains("WIDEN") || filter.contains("SCALE") || !(d.name.ends_with("WIDEN") || d.name.ends_with("SCALE")))).collect();
    println!("deformations: {}; grid {} steps, bisection depth {}, rho every {} steps (eps 1e-4), threads {}", ds.len(), steps, bis, rho_every, threads);
    let eps4 = qr(1, 10000);
    // phase 1: the grid
    let tasks: Vec<(usize, i64)> = (0..ds.len()).flat_map(|k| (0..=steps).map(move |i| (k, i))).collect();
    let t0 = std::time::Instant::now();
    let grid: Vec<Result<Eval, String>> = parallel(tasks.len(), threads, |x| {
        let (k, i) = tasks[x];
        evaluate(ds[k], &room, &qr(i, steps), true, if i % rho_every == 0 { Some(&eps4) } else { None })
    });
    let mut per: Vec<Vec<Eval>> = ds.iter().map(|_| Vec::new()).collect();
    for (x, e) in grid.into_iter().enumerate() { per[tasks[x].0].push(e?) }
    println!("grid done in {:.0} s", t0.elapsed().as_secs_f64());
    // phase 2: bisection around every change in the list of wall quadruples
    let rt: Vec<(usize, usize)> = (0..ds.len()).flat_map(|k| (0..steps as usize).map(move |i| (k, i))).collect();
    let refined: Vec<Result<Vec<Eval>, String>> = parallel(rt.len(), threads, |x| { let (k, i) = rt[x]; refine(ds[k], &room, &per[k][i], &per[k][i + 1], bis) });
    let mut extra: Vec<Vec<Eval>> = ds.iter().map(|_| Vec::new()).collect();
    for (x, e) in refined.into_iter().enumerate() { extra[rt[x].0].extend(e?) }
    println!("bisection done at {:.0} s", t0.elapsed().as_secs_f64());
    std::fs::create_dir_all(format!("{BASE}/results/silent")).map_err(|e| e.to_string())?;
    println!("SUMMARY\tname\tn_final\ttimes\tnot_simple\trho_ok\tfamily_times\tsquares\ttransit/birth/death/unpaired(big unpaired)\teven_total_times\twindows\twidest window (s0/rho)\ttotal silent width/rho\tN odd throughout\t(i) odd always\t(i) parity changes\t(i) at t=1\t(ii) odd always\t(ii) parity changes\t(ii) at t=1");
    for (k, d) in ds.iter().enumerate() {
        let mut ev: Vec<Eval> = std::mem::take(&mut per[k]);
        ev.append(&mut extra[k]);
        ev.sort_by(|a, b| a.t.cmp(&b.t));
        let mut head = String::new();
        // validation at t = 0 and t = 1
        let e0 = &ev[0];
        let v0 = e0.simple && e0.sq.len() == 1 && e0.fam == 0 && e0.sq[0].onw == 4;
        let rel = if v0 { ((exact::f(&e0.sq[0].side2) - exact::f(&mq.side2)) / exact::f(&mq.side2)).abs() } else { 1.0 };
        let _ = writeln!(head, "VALIDATION t=0 ({}): P_0 = M with the jambs as vertices must have exactly M's one square: {} squares, {} families, side^2 relative difference to M's square {:.2e} (the jambs are 9-decimal points, not exactly on the wall) -> {}", d.name, e0.sq.len(), e0.fam, rel, if v0 && rel < 1e-8 { "PASS" } else { "FAIL" });
        let e1 = &ev[ev.len() - 1];
        let same = d.poly_at(&Q::one()).0 == d.fin;
        match d.filed.as_ref().and_then(|n| filed(&room.name, n).map(|x| (n, x))) {
            Some((n, (nsq, fam, pf, pb, more))) => {
                let cyc: Vec<&Sq> = e1.sq.iter().filter(|s| s.cyclic).collect();
                let mf = cyc.iter().map(|s| s.tf.clone()).max().unwrap_or_default();
                let mb = cyc.iter().map(|s| s.tb.clone()).max().unwrap_or_default();
                let (gf, gb) = (sr(&mf, &room), sr(&mb, &room));
                let mine = (cyc.len(), cyc.iter().filter(|s| st(&s.side2, &room, 1, 2) == 1).count(), cyc.iter().filter(|s| st(&s.tf, &room, 1, 1) == 1).count(), cyc.iter().filter(|s| st(&s.tb, &room, 1, 1) == 1).count());
                let ok = same && e1.sq.len() == nsq && e1.fam == fam && (gf - pf).abs() < 2e-4 && (gb - pb).abs() < 2e-4 && more.is_none_or(|m| m == mine);
                let _ = writeln!(head, "VALIDATION t=1 ({}): P_1 equals the filed polygon {n} exactly: {same}; filed: {nsq} squares, {fam} families, phi {pf}/{pb}{}; got: {} squares, {} families, phi {:.5}/{:.5}, cyclic/big/large_f/large_b {:?} -> {}",
                    d.name, more.map_or(String::new(), |m| format!(", cyclic/big/large_f/large_b {:?}", m)), e1.sq.len(), e1.fam, gf, gb, mine, if ok { "PASS" } else { "FAIL" });
            }
            None => { let _ = writeln!(head, "VALIDATION t=1 ({}): no filed list for this final polygon (not validated at t = 1); P_1 built as intended: {same}", d.name); }
        }
        let (text, row) = analyse(d, &room, &ev, &e0.sq.first().map_or(mq.side2.clone(), |s| s.side2.clone()));
        print!("{head}");
        println!("{row}");
        std::fs::write(format!("{BASE}/results/silent/{}.txt", d.name), format!("{head}{text}")).map_err(|e| e.to_string())?;
    }
    println!("total {:.0} s", t0.elapsed().as_secs_f64());
    Ok(())
}
fn main() {
    if let Err(e) = run() { println!("ERROR: {e}") }
}
