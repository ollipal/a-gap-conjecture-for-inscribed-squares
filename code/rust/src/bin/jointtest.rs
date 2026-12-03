//! jointtest: data test of the unrefereed note `open-case-joint.md`.
//!
//! (L) the polygon bound  S >= min(lambda_0, rho),  lambda_0 = least distance between two
//!     non-adjacent sides (closed segments; +infinity for a triangle).
//! (Z) Lemma Z: a cyclic inscribed square of side s < sqrt2 rho has a short arc that is not
//!     an h-set.  Tested with respect to a rational interior point c of exact depth r_c
//!     (r_c <= rho): the proof of Lemma Z uses only "c interior, every point of J at distance
//!     >= r_c from c", so the lemma for c reads "all four short arcs h-sets => c in the open
//!     square and s >= sqrt2 r_c"; a square with s^2 < 2 r_c^2 and four h-set arcs refutes it.
//!
//! Everything deciding is exact (BigRational).  Floats only (a) propose the point c and
//! (b) print ratios, labelled "float".
//!
//! Usage: jointtest LISTFILE [MAXN]   (LISTFILE: lines "path" to a .poly file or "name|poly")
//!        jointtest --validate

use doorways::exact::*;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

fn qi(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn sub(a: &Pt, b: &Pt) -> Pt {
    (&a.0 - &b.0, &a.1 - &b.1)
}
fn cross(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.1 - &a.1 * &b.0
}
fn dot(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.0 + &a.1 * &b.1
}

// ------------------------------------------------------------ lambda_0, two methods

/// Method 1: closed segments touch -> 0, else min of the four endpoint-to-segment distances.
fn segseg_d2_a(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
    if segments_cross(a, b, c, d) {
        return Q::zero();
    }
    let m = [seg_d2(a, c, d), seg_d2(b, c, d), seg_d2(c, a, b), seg_d2(d, a, b)];
    m.into_iter().min().unwrap()
}

/// Method 2 (independent code): own orientation intersection test, own point-segment distance
/// via the foot formula |cross|^2/|d|^2.
fn pseg2(p: &Pt, a: &Pt, b: &Pt) -> Q {
    let d = sub(b, a);
    let w = sub(p, a);
    let t = dot(&w, &d);
    let dd = dot(&d, &d);
    if !t.is_positive() {
        return dot(&w, &w);
    }
    if t >= dd {
        let w2 = sub(p, b);
        return dot(&w2, &w2);
    }
    let cr = cross(&d, &w);
    &cr * &cr / dd
}
fn orient(a: &Pt, b: &Pt, c: &Pt) -> i32 {
    let x = cross(&sub(b, a), &sub(c, a));
    if x.is_positive() { 1 } else if x.is_negative() { -1 } else { 0 }
}
fn onseg(p: &Pt, a: &Pt, b: &Pt) -> bool {
    orient(a, b, p) == 0 && !dot(&sub(p, a), &sub(p, b)).is_positive()
}
fn segseg_d2_b(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
    let (o1, o2, o3, o4) = (orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b));
    if (o1 * o2 < 0 && o3 * o4 < 0) || onseg(c, a, b) || onseg(d, a, b) || onseg(a, c, d) || onseg(b, c, d) {
        return Q::zero();
    }
    let mut m = pseg2(a, c, d);
    for x in [pseg2(b, c, d), pseg2(c, a, b), pseg2(d, a, b)] {
        if x < m {
            m = x;
        }
    }
    m
}

/// lambda_0^2 (None = +infinity, a triangle). Returns (value, pair) and asserts both methods agree.
fn lambda0_2(v: &[Pt]) -> Option<(Q, (usize, usize))> {
    let n = v.len();
    let mut best: Option<(Q, (usize, usize))> = None;
    for i in 0..n {
        for j in i + 1..n {
            if j == i + 1 || (j + 1) % n == i {
                continue;
            }
            let (a, b, c, d) = (&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]);
            let x = segseg_d2_a(a, b, c, d);
            let y = segseg_d2_b(a, b, c, d);
            assert!(x == y, "lambda_0 methods disagree on sides {i},{j}");
            if best.as_ref().map_or(true, |b| x < b.0) {
                best = Some((x, (i, j)));
            }
        }
    }
    best
}

// ------------------------------------------------------------ h-sets

/// Exact: the finite set `pts` lies in an open half-plane whose closure... precisely: c is NOT
/// in the closed convex hull of pts  <=>  the vectors p - c lie in an open half-plane through 0.
fn is_hset(pts: &[Pt], c: &Pt) -> bool {
    let u: Vec<Pt> = pts.iter().map(|p| sub(p, c)).collect();
    if u.iter().any(|x| x.0.is_zero() && x.1.is_zero()) {
        return false;
    }
    'k: for k in 0..u.len() {
        for j in 0..u.len() {
            let cr = cross(&u[k], &u[j]);
            if cr.is_negative() || (cr.is_zero() && !dot(&u[k], &u[j]).is_positive()) {
                continue 'k;
            }
        }
        return true;
    }
    false
}

// ------------------------------------------------------------ deep point (floats propose)

fn fbd(vf: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = vf.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        let (dx, dy) = (bx - ax, by - ay);
        let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
    }
    best
}
fn finside(vf: &[(f64, f64)], p: (f64, f64)) -> bool {
    let n = vf.len();
    let mut odd = false;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        if (ay > p.1) != (by > p.1) && p.0 < ax + (p.1 - ay) * (bx - ax) / (by - ay) {
            odd = !odd;
        }
    }
    odd
}
/// A rational point strictly inside with its exact squared depth.
fn deep_point(v: &[Pt]) -> Option<(Pt, Q)> {
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let (mut x0, mut y0, mut x1, mut y1) = (f64::MAX, f64::MAX, f64::MIN, f64::MIN);
    for p in &vf {
        x0 = x0.min(p.0);
        y0 = y0.min(p.1);
        x1 = x1.max(p.0);
        y1 = y1.max(p.1);
    }
    let g = 80;
    let mut cands: Vec<(f64, (f64, f64))> = vec![];
    for i in 0..g {
        for j in 0..g {
            let p = (x0 + (i as f64 + 0.5) * (x1 - x0) / g as f64, y0 + (j as f64 + 0.5) * (y1 - y0) / g as f64);
            if finside(&vf, p) {
                cands.push((fbd(&vf, p), p));
            }
        }
    }
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best: Option<(Pt, Q)> = None;
    for &(_, p0) in cands.iter().take(8) {
        let mut p = p0;
        let mut val = fbd(&vf, p);
        let mut step = (x1 - x0).max(y1 - y0) / g as f64;
        while step > 1e-13 * (x1 - x0).max(y1 - y0) {
            let mut moved = false;
            for k in 0..16 {
                let a = k as f64 * std::f64::consts::PI / 8.0;
                let q = (p.0 + step * a.cos(), p.1 + step * a.sin());
                if finside(&vf, q) {
                    let w = fbd(&vf, q);
                    if w > val {
                        val = w;
                        p = q;
                        moved = true;
                    }
                }
            }
            if !moved {
                step *= 0.5;
            }
        }
        let pq = (BigRational::from_float(p.0)?, BigRational::from_float(p.1)?);
        if inside(v, &pq) {
            let d2 = bd2(v, &pq);
            if best.as_ref().map_or(true, |b| d2 > b.1) {
                best = Some((pq, d2));
            }
        }
    }
    best
}

// ------------------------------------------------------------ squares: cyclic order, arcs

fn edge_key(v: &[Pt], e: usize, p: &Pt) -> Q {
    let n = v.len();
    let (a, b) = (&v[e], &v[(e + 1) % n]);
    let d = sub(b, a);
    let t = dot(&sub(p, a), &d) / dot(&d, &d);
    qi(e as i64) + t
}

/// For a cyclic square: the four short arcs as point lists; None if not cyclic.
fn short_arcs(v: &[Pt], sq: &Square) -> Option<Vec<Vec<Pt>>> {
    let n = v.len();
    let mut ks: Vec<(Q, usize)> = (0..4).map(|i| (edge_key(v, sq.edges[i], &sq.corners[i]), i)).collect();
    ks.sort_by(|a, b| a.0.cmp(&b.0));
    for w in 0..4 {
        if ks[w].0 == ks[(w + 1) % 4].0 {
            return None; // coincident positions: degenerate
        }
    }
    let lab: Vec<usize> = ks.iter().map(|x| x.1).collect();
    let fwd = (0..4).all(|w| (lab[w] + 1) % 4 == lab[(w + 1) % 4]);
    let bwd = (0..4).all(|w| (lab[(w + 1) % 4] + 1) % 4 == lab[w]);
    if !fwd && !bwd {
        return None;
    }
    let total = qi(n as i64);
    let mut arcs = vec![];
    for w in 0..4 {
        let (ka, ia) = (&ks[w].0, ks[w].1);
        let (kb, ib) = (&ks[(w + 1) % 4].0, ks[(w + 1) % 4].1);
        let kb2 = if kb > ka { kb.clone() } else { kb + &total };
        let mut pts = vec![sq.corners[ia].clone()];
        // vertex j has key j (and j + n)
        for jj in 0..(2 * n) {
            let kj = qi(jj as i64);
            if &kj > ka && kj < kb2 {
                pts.push(v[jj % n].clone());
            }
        }
        pts.push(sq.corners[ib].clone());
        arcs.push(pts);
    }
    Some(arcs)
}

fn in_open_square(c: &Pt, sq: &Square) -> bool {
    // corners counter-clockwise (or clockwise): c strictly on the same side of all four sides
    let s: Vec<i32> = (0..4).map(|i| orient(&sq.corners[i], &sq.corners[(i + 1) % 4], c)).collect();
    s.iter().all(|&x| x > 0) || s.iter().all(|&x| x < 0)
}

// ------------------------------------------------------------ per polygon

struct Res {
    line: String,
    zlines: Vec<String>,
    verdict: u8, // 0 fails proved, 1 holds proved, 2 undecided, 3 skipped
    ratio: f64,
    census: [usize; 5],
    zviol: usize,
    noncyc: usize,
    families: bool,
}

fn rho_enc(v: &[Pt], eps: &Q) -> Option<(Q, Q)> {
    let lo2 = enclose_rho(v, eps, 20_000_000).ok()?;
    let one = Q::one() + eps;
    let hi2 = &lo2 * &one * &one;
    Some((lo2, hi2))
}

fn analyse_poly(name: &str, v: &[Pt]) -> Res {
    let n = v.len();
    let skip = |why: &str| Res { line: format!("SKIP\t{name}\t{n}\t{why}"), zlines: vec![], verdict: 3, ratio: f64::NAN, census: [0; 5], zviol: 0, noncyc: 0, families: false };
    if !is_simple(v) {
        return skip("not simple");
    }
    let lam = lambda0_2(v);
    let sqs = inscribed_squares(v);
    let fam = !sqs.families.is_empty();
    let s2 = sqs.squares.iter().map(|s| s.side2.clone()).max().unwrap_or_else(Q::zero);
    // rho: coarse, refine if needed
    let mut verdict = 2u8;
    let mut rr = None;
    for eps in [Q::new(1.into(), 1000.into()), Q::new(1.into(), 100000.into())] {
        let Some((lo2, hi2)) = rho_enc(v, &eps) else { continue };
        let m_hi = match &lam { Some((l, _)) => l.clone().min(hi2.clone()), None => hi2.clone() };
        let m_lo = match &lam { Some((l, _)) => l.clone().min(lo2.clone()), None => lo2.clone() };
        rr = Some((lo2.clone(), hi2.clone()));
        if s2 >= m_hi {
            verdict = 1;
            break;
        }
        if !fam && s2 < m_lo {
            verdict = 0;
            break;
        }
    }
    let Some((lo2, hi2)) = rr else { return skip("rho enclosure failed") };
    let lamf = lam.as_ref().map_or(f64::INFINITY, |l| f(&l.0).sqrt());
    let rhof = f(&lo2).sqrt();
    let ratio = f(&s2).sqrt() / lamf.min(rhof);
    let line = format!(
        "ROW\t{name}\t{n}\tsquares={}\tfamilies={}\tS={:.9}\tlambda0={}\tpair={}\trho=[{:.9},{:.9}]\tS/min(lam,rho)={:.6}(float)\tlam/rho={:.4}(float)\t{}",
        sqs.squares.len(),
        sqs.families.len(),
        f(&s2).sqrt(),
        lam.as_ref().map_or("inf".into(), |l| format!("{:.9}", f(&l.0).sqrt())),
        lam.as_ref().map_or("-".into(), |l| format!("{},{}", l.1.0, l.1.1)),
        rhof,
        f(&hi2).sqrt(),
        ratio,
        lamf / rhof,
        ["L_FAILS_PROVED", "L_HOLDS_PROVED", "L_UNDECIDED"][verdict as usize]
    );
    // Lemma Z
    let mut census = [0usize; 5];
    let mut zviol = 0;
    let mut noncyc = 0;
    let mut zlines = vec![];
    if let Some((c, rc2)) = deep_point(v) {
        let two_rc2 = &rc2 * qi(2);
        for sq in &sqs.squares {
            if sq.side2 >= two_rc2 {
                continue;
            }
            let Some(arcs) = short_arcs(v, sq) else {
                noncyc += 1;
                continue;
            };
            let k = arcs.iter().filter(|a| is_hset(a, &c)).count();
            census[k] += 1;
            if k == 4 {
                zviol += 1;
                zlines.push(format!(
                    "ZVIOLATION\t{name}\ts={:.9}\tr_c={:.9}\tc_in_open_square={}\tc=({},{})",
                    f(&sq.side2).sqrt(),
                    f(&rc2).sqrt(),
                    in_open_square(&c, sq),
                    c.0,
                    c.1
                ));
            }
        }
        zlines.push(format!("ZROW\t{name}\tr_c/rho_lo={:.9}\tcensus(0..4 h-set arcs)={:?}\tnoncyclic_small={noncyc}", (f(&rc2) / f(&lo2)).sqrt(), census));
    } else {
        zlines.push(format!("ZROW\t{name}\tno deep point found (Z not tested)"));
    }
    Res { line, zlines, verdict, ratio, census, zviol, noncyc, families: fam }
}

// ------------------------------------------------------------ validation

fn poly(s: &str) -> Vec<Pt> {
    parse_poly(s).unwrap()
}
fn check(ok: bool, what: &str) {
    println!("VALIDATE {} {what}", if ok { "ok  " } else { "FAIL" });
    if !ok {
        eprintln!("validation failed: {what}");
        std::process::exit(1);
    }
}
fn validate() {
    // lambda_0
    let rect = poly("0,0;4,0;4,1;0,1");
    check(lambda0_2(&rect).unwrap().0 == qi(1), "rectangle 4x1: lambda0^2 = 1");
    check(lambda0_2(&rect).unwrap().0 != qi(16), "NEGATIVE rectangle 4x1: lambda0^2 != 16");
    let rect2 = poly("0,0;2,0;2,3;0,3");
    check(lambda0_2(&rect2).unwrap().0 == qi(4), "rectangle 2x3: lambda0^2 = 4");
    // L-shape: (0,0)(2,0)(2,1)(1,1)(1,2)(0,2): non-adjacent pairs; side (2,1)-(1,1) vs (0,0)-(2,0): 1;
    // side (1,1)-(1,2) vs (0,2)-(0,0): 1; side (2,0)-(2,1) vs (1,1)-(1,2): dist 1; (1,2)-(0,2) vs (0,0)-(2,0): 2.
    let l = poly("0,0;2,0;2,1;1,1;1,2;0,2");
    check(lambda0_2(&l).unwrap().0 == qi(1), "L-shape: lambda0^2 = 1");
    // thin L: arms of width 1/2: reflex vertex (1/2,1/2): sides at distance 1/2
    let l2 = poly("0,0;3,0;3,1/2;1/2,1/2;1/2,3;0,3");
    check(lambda0_2(&l2).unwrap().0 == Q::new(1.into(), 4.into()), "thin L: lambda0^2 = 1/4");
    // L where the closest non-adjacent pair is vertex-to-vertex: side (2,0)-(2,1) and (1,2)-(0,2): (2,1)-(1,2): 2
    let tri = poly("0,0;3,0;0,4");
    check(lambda0_2(&tri).is_none(), "triangle: lambda0 = +inf");
    let quad = poly("0,0;4,0;4,4;0,4");
    check(lambda0_2(&quad).unwrap().0 == qi(16), "square 4: lambda0^2 = 16");
    // segment distances: crossing -> 0 (both methods); skew
    check(segseg_d2_a(&(qi(0), qi(0)), &(qi(2), qi(2)), &(qi(0), qi(2)), &(qi(2), qi(0))).is_zero(), "crossing segments distance 0 (a)");
    check(segseg_d2_b(&(qi(0), qi(0)), &(qi(2), qi(2)), &(qi(0), qi(2)), &(qi(2), qi(0))).is_zero(), "crossing segments distance 0 (b)");
    check(segseg_d2_b(&(qi(0), qi(0)), &(qi(1), qi(0)), &(qi(3), qi(1)), &(qi(5), qi(7))) == qi(5), "skew segments d^2 = 5 (b)");
    // h-set
    let c = (qi(0), qi(0));
    check(!is_hset(&poly("-1,-1;1,-1;0,2"), &c), "triangle around c: not h-set");
    check(is_hset(&poly("1,-1;2,0;1,1"), &c), "arc to the right of c: h-set");
    check(!is_hset(&poly("1,0;0,1;-1,0"), &c), "NEGATIVE: half circle through c's line (c on hull boundary): not h-set");
    check(is_hset(&poly("1,0;0,1;-1,1/100"), &c), "nearly half circle, strictly above: h-set");
    check(!is_hset(&[(qi(1), qi(1)), (qi(-1), qi(-1))], &c), "segment through c: not h-set");
    // squares, rho, verdicts
    let r = analyse_poly("rect4x1", &rect);
    check(r.verdict == 1, "rectangle 4x1: (L) holds (S=1 >= min(1, 1/2))");
    let r = analyse_poly("tri", &tri);
    check(r.verdict == 1, "3-4-5 triangle: (L) holds (S = 12/7 >= rho = 1)");
    let s = inscribed_squares(&tri);
    check(s.squares.iter().map(|x| x.side2.clone()).max().unwrap() == Q::new(144.into(), 49.into()), "3-4-5 triangle: S = 12/7 exactly");
    let lo2 = enclose_rho(&tri, &Q::new(1.into(), 100000.into()), 20_000_000).unwrap();
    check(lo2 <= qi(1) && lo2 * Q::new(100002.into(), 100000.into()).pow(2) >= qi(1), "3-4-5 triangle: rho = 1 enclosed");
    // NEGATIVE: a verdict comparator test with a fake S that should FAIL
    let fake_s2 = Q::new(1.into(), 10.into());
    check(fake_s2 < lambda0_2(&rect).unwrap().0.min(Q::new(1.into(), 4.into())), "NEGATIVE: fake S=sqrt(0.1) < min(1, 1/2) detected as failure");
    // cyclic arcs of the unit square's own squares: the square itself (corners at vertices) has degenerate arcs
    let dp = deep_point(&quad).unwrap();
    check(dp.1 >= Q::new(399.into(), 100.into()), "square 4: deep point depth^2 >= 3.99");
    // short arcs: unit square in the 4x1 rectangle, c = (2, 1/2): the long arc (via (4,0),(4,1)) is not an h-set, the other three are
    let sq = Square { side2: qi(1), corners: [(qi(0), qi(0)), (qi(1), qi(0)), (qi(1), qi(1)), (qi(0), qi(1))], edges: [3, 0, 2, 2] };
    let arcs = short_arcs(&rect, &sq).expect("cyclic");
    let cc = (qi(2), Q::new(1.into(), 2.into()));
    check(arcs.iter().filter(|a| is_hset(a, &cc)).count() == 3, "rectangle: unit corner square has exactly 3 h-set short arcs about (2,1/2)");
    check(arcs.iter().any(|a| a.len() == 4), "NEGATIVE: the long arc carries the two far vertices");
    check(in_open_square(&(Q::new(1.into(), 2.into()), Q::new(1.into(), 2.into())), &sq) && !in_open_square(&cc, &sq), "open-square test");
    println!("VALIDATE all passed");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    validate();
    if args.len() < 2 || args[1] == "--validate" {
        return;
    }
    let maxn: usize = args.get(2).map_or(40, |s| s.parse().unwrap());
    let text = std::fs::read_to_string(&args[1]).unwrap();
    let mut items: Vec<(String, Vec<Pt>)> = vec![];
    let mut seen = std::collections::HashSet::new();
    let mut dup = 0;
    let mut big = 0;
    let mut bad = 0;
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let (name, ptxt) = if let Some((a, b)) = line.split_once('|') {
            (a.to_string(), b.to_string())
        } else {
            match std::fs::read_to_string(line) {
                Ok(t) => {
                    let first = t.lines().find(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).unwrap_or("");
                    (line.to_string(), first.rsplit('|').next().unwrap_or(first).to_string())
                }
                Err(_) => {
                    bad += 1;
                    continue;
                }
            }
        };
        let Ok(v) = parse_poly(&ptxt) else {
            bad += 1;
            continue;
        };
        let key = format!("{v:?}");
        if !seen.insert(key) {
            dup += 1;
            continue;
        }
        if v.len() > maxn {
            big += 1;
            continue;
        }
        items.push((name, v));
    }
    println!("INPUT {} polygons; duplicates {dup}; more than {maxn} vertices {big}; unreadable {bad}", items.len());
    let idx = AtomicUsize::new(0);
    let out: Mutex<Vec<(usize, Res)>> = Mutex::new(vec![]);
    let threads: usize = std::env::var("JT_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = idx.fetch_add(1, Ordering::SeqCst);
                if i >= items.len() {
                    break;
                }
                let r = analyse_poly(&items[i].0, &items[i].1);
                eprintln!("{i}/{} {}", items.len(), items[i].0);
                out.lock().unwrap().push((i, r));
            });
        }
    });
    let mut out = out.into_inner().unwrap();
    out.sort_by_key(|x| x.0);
    let mut cnt = [0usize; 4];
    let mut census = [0usize; 5];
    let (mut zv, mut nc, mut famc) = (0, 0, 0);
    for (_, r) in &out {
        println!("{}", r.line);
        for z in &r.zlines {
            println!("{z}");
        }
        cnt[r.verdict as usize] += 1;
        for k in 0..5 {
            census[k] += r.census[k];
        }
        zv += r.zviol;
        nc += r.noncyc;
        if r.families {
            famc += 1;
        }
    }
    let mut ranked: Vec<&(usize, Res)> = out.iter().filter(|x| x.1.verdict < 3).collect();
    ranked.sort_by(|a, b| a.1.ratio.partial_cmp(&b.1.ratio).unwrap());
    println!("SUMMARY (L): HOLDS_PROVED {} FAILS_PROVED {} UNDECIDED {} SKIPPED {} (with sliding families: {famc})", cnt[1], cnt[0], cnt[2], cnt[3]);
    println!("SUMMARY (L): smallest S/min(lambda0,rho) (float ranking):");
    for x in ranked.iter().take(15) {
        println!("  {:.6}  {}", x.1.ratio, x.1.line.split('\t').nth(1).unwrap());
    }
    println!("SUMMARY (Z): violations (four h-set short arcs, s^2 < 2 r_c^2) {zv}; census of cyclic squares with s^2 < 2 r_c^2 by number of h-set short arcs 0..4: {census:?}; non-cyclic/degenerate small squares {nc}");
}
