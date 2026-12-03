//! gapj: decide, for a polygon with rational corners and a rational scale tau, the hypothesis of
//! the joint theorem in scale form (Corollary J1 of drafts/open-case-joint.md, refereed):
//!
//!   0 < tau < (2/sqrt5) rho, and every two points p != q of the polygon with |p - q| < tau are
//!   joined by an arc A that is CONFINED at pi_tau = (sigma, r, c) = ((sqrt5/2) tau,
//!   min(sqrt2 tau, rho), tau):
//!     F(A) = max_{x in A} |x - m| < sigma          (m = (p+q)/2), or
//!     max_{x in A} |x - p| < r  or  max_{x in A} |x - q| < r, or
//!     w(A) < tau   (minimal width: width of the convex hull of A).
//!   Then S >= tau.
//!
//! Output, three states:
//!   GOOD       every cell of pairs closed (PROVED, exact rational arithmetic throughout);
//!   BAD        an exact pair with |p - q| < tau neither of whose arcs is confined (PROVED);
//!   UNDECIDED  a cell open at the depth limit and its centre pair not bad.
//!
//! Method (all exact, squared quantities only, no square roots):
//!  pairs on one edge: the arc is the segment, width 0: confined.
//!  cell = (sub-segment [a0,a1] of edge i) x (sub-segment [b0,b1] of edge j), i < j; closed if
//!   FAR   squared distance of the two sub-segments >= tau^2;
//!   or for ONE of the two arcs (its corner set V is fixed in the cell):
//!   MID   max over v in V and over the 4 corner midpoints m_kl = (a_k + b_l)/2 of |v - m_kl|^2,
//!         and max |a_k - b_l|^2 / 4, is < (5/4) tau^2   (|v - m|^2 is convex in m, m ranges over
//!         the parallelogram of the m_kl; |a - b|^2 is convex in (a, b));
//!   END   max over v in V u {b_0, b_1} and a in {a_0, a_1} of |v - a|^2 < r^2 (or the same from b),
//!         r^2 = min(2 tau^2, rho_lo^2) (r <= rho; a smaller r confines fewer arcs: sound);
//!   WIDTH width^2 of the hull of V u {a0, a1, b0, b1} < tau^2 (a superset of the arc's hull).
//!  Otherwise the longer sub-segment is halved.  rho_lo from exact::enclose_rho.
//!  BAD test (exact) on a pair: d^2 < tau^2 and for both arcs F^2 >= (5/4) tau^2, E^2 >= r_hi^2
//!  with r_hi^2 = min(2 tau^2, rho_hi^2), and w^2 >= tau^2 (w = exact hull width).
//!  Also checked: 5 tau^2 < 4 rho_lo^2 (tau < (2/sqrt5) rho).
//!
//!   gapj --file PATH (--tau T[,T..] | --tau2 T^2[,..]) [--name N] [--depth 40] [--max-cells 5000000] [--rho-eps 1/100000]
//! Validation block first; exit code 1 if a case fails.
use doorways::exact::{enclose_rho, f, parse_poly, parse_q, seg_d2, segments_cross, sqrt_down, sqrt_up, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn arcs(n: usize, i: usize, j: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut fw, mut bw) = (vec![], vec![]);
    let mut k = (i + 1) % n;
    loop { fw.push(k); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw.push(k); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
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
fn segseg_d2(a0: &Pt, a1: &Pt, b0: &Pt, b1: &Pt) -> Q {
    if segments_cross(a0, a1, b0, b1) { return Q::zero(); }
    seg_d2(a0, b0, b1).min(seg_d2(a1, b0, b1)).min(seg_d2(b0, a0, a1)).min(seg_d2(b1, a0, a1))
}

struct Par { tau2: Q, sig2: Q, r2_lo: Q, r2_hi: Q }

/// One arc (corner set) confined for every pair of the cell?
fn arc_confined_cell(v: &[Pt], cs: &[usize], a: &[Pt; 2], b: &[Pt; 2], p: &Par) -> Option<&'static str> {
    // MID
    let ms = [mid(&a[0], &b[0]), mid(&a[0], &b[1]), mid(&a[1], &b[0]), mid(&a[1], &b[1])];
    let mut mx = Q::zero();
    for x in a { for y in b { mx = mx.max(d2(x, y) / q(4)); } }
    let mut ok = mx < p.sig2;
    if ok { 'o: for &k in cs { for m in &ms { if d2(&v[k], m) >= p.sig2 { ok = false; break 'o; } } } }
    if ok { return Some("MID"); }
    // END from a, from b
    for (from, to) in [(a, b), (b, a)] {
        let mut ok = true;
        'e: for x in from {
            for y in to { if d2(x, y) >= p.r2_lo { ok = false; break 'e; } }
            for &k in cs { if d2(&v[k], x) >= p.r2_lo { ok = false; break 'e; } }
        }
        if ok { return Some("END"); }
    }
    // WIDTH
    let mut pts: Vec<Pt> = cs.iter().map(|&k| v[k].clone()).collect();
    pts.extend([a[0].clone(), a[1].clone(), b[0].clone(), b[1].clone()]);
    if width2(&pts) < p.tau2 { return Some("WIDTH"); }
    None
}

/// Exact BAD test of one pair.  Returns true if d < tau and neither arc is confined.
fn pair_bad(v: &[Pt], i: usize, a: &Pt, j: usize, b: &Pt, p: &Par) -> bool {
    if d2(a, b) >= p.tau2 || a == b { return false; }
    let (fw, bw) = arcs(v.len(), i, j);
    let m = mid(a, b);
    for cs in [fw, bw] {
        let dd = d2(a, b);
        let mut f2 = &dd / q(4);
        let (mut ea, mut eb) = (dd.clone(), dd.clone());
        let mut pts = vec![a.clone(), b.clone()];
        for &k in &cs { f2 = f2.max(d2(&v[k], &m)); ea = ea.max(d2(&v[k], a)); eb = eb.max(d2(&v[k], b)); pts.push(v[k].clone()); }
        if f2 < p.sig2 || ea < p.r2_hi || eb < p.r2_hi || width2(&pts) < p.tau2 { return false; }
    }
    true
}

enum Res { Good(usize), Bad(String), Undecided(String, usize) }

fn decide(v: &[Pt], tau2: &Q, rho_lo2: &Q, rho_hi2: &Q, depth: usize, max_cells: usize) -> Res {
    let n = v.len();
    let tau2 = tau2.clone();
    let p = Par { sig2: &tau2 * q(5) / q(4), r2_lo: (&tau2 * q(2)).min(rho_lo2.clone()), r2_hi: (&tau2 * q(2)).min(rho_hi2.clone()), tau2 };
    // BAD proposals first: exact test of grid pairs (params k/32) with d < tau.
    let g = 32i64;
    for i in 0..n { for j in (i + 1)..n {
        for x in 0..=g { for y in 0..=g {
            let (sx, ty) = (Q::new(x.into(), g.into()), Q::new(y.into(), g.into()));
            let (pa, pb) = (point(v, i, &sx), point(v, j, &ty));
            if d2(&pa, &pb) < p.tau2 && pair_bad(v, i, &pa, j, &pb, &p) {
                return Res::Bad(format!("edge {i} s = {sx}, edge {j} t = {ty}: p = ({:.9}, {:.9}), q = ({:.9}, {:.9}), d^2 = {} < tau^2, neither arc confined (exact)", f(&pa.0), f(&pa.1), f(&pb.0), f(&pb.1), d2(&pa, &pb)));
            }
        }}
    }}
    let mut cells = 0usize;
    for i in 0..n { for j in (i + 1)..n {
        let (fw, bw) = arcs(n, i, j);
        let mut stack: Vec<(Q, Q, Q, Q, usize)> = vec![(Q::zero(), Q::one(), Q::zero(), Q::one(), 0)];
        while let Some((s0, s1, t0, t1, dp)) = stack.pop() {
            cells += 1;
            if cells > max_cells { return Res::Undecided(format!("cell budget {max_cells} exhausted at edges ({i},{j})"), cells); }
            let a = [point(v, i, &s0), point(v, i, &s1)];
            let b = [point(v, j, &t0), point(v, j, &t1)];
            if segseg_d2(&a[0], &a[1], &b[0], &b[1]) >= p.tau2 { continue; }
            if arc_confined_cell(v, &fw, &a, &b, &p).is_some() || arc_confined_cell(v, &bw, &a, &b, &p).is_some() { continue; }
            let (sm, tm) = ((&s0 + &s1) / q(2), (&t0 + &t1) / q(2));
            let (pa, pb) = (point(v, i, &sm), point(v, j, &tm));
            if pair_bad(v, i, &pa, j, &pb, &p) {
                return Res::Bad(format!("edge {i} s = {sm}, edge {j} t = {tm}: p = ({:.9}, {:.9}), q = ({:.9}, {:.9}), d^2 = {} < tau^2, neither arc confined (exact)", f(&pa.0), f(&pa.1), f(&pb.0), f(&pb.1), d2(&pa, &pb)));
            }
            if dp >= depth {
                for (ss, tt) in [(&s0, &t0), (&s0, &t1), (&s1, &t0), (&s1, &t1)] {
                    let (qa, qb) = (point(v, i, ss), point(v, j, tt));
                    if pair_bad(v, i, &qa, j, &qb, &p) {
                        return Res::Bad(format!("edge {i} s = {ss}, edge {j} t = {tt}: p = ({:.9}, {:.9}), q = ({:.9}, {:.9}), d^2 = {} < tau^2, neither arc confined (exact)", f(&qa.0), f(&qa.1), f(&qb.0), f(&qb.1), d2(&qa, &qb)));
                    }
                }
                return Res::Undecided(format!("cell open at depth {dp}: edge {i} [{s0}, {s1}], edge {j} [{t0}, {t1}]"), cells); }
            let la = d2(&a[0], &a[1]); let lb = d2(&b[0], &b[1]);
            if la >= lb { stack.push((s0.clone(), sm.clone(), t0.clone(), t1.clone(), dp + 1)); stack.push((sm, s1, t0, t1, dp + 1)); }
            else { stack.push((s0.clone(), s1.clone(), t0.clone(), tm.clone(), dp + 1)); stack.push((s0, s1, tm, t1, dp + 1)); }
        }
    }}
    Res::Good(cells)
}

fn run_one(v: &[Pt], tau2: &Q, eps: &Q, depth: usize, max_cells: usize) -> Result<(String, String), String> {
    let lo2 = enclose_rho(v, eps, 40_000_000)?;
    let one = Q::one() + eps;
    let hi2 = &lo2 * &one * &one;
    if !(q(5) * tau2 < q(4) * &lo2) { return Ok(("OUT".into(), format!("tau not < (2/sqrt5) rho_lo (rho_lo = {:.9})", f(&sqrt_down(&lo2))))); }
    let rho = format!("rho in [{:.9}, {:.9}]", f(&sqrt_down(&lo2)), f(&sqrt_up(&hi2)));
    Ok(match decide(v, tau2, &lo2, &hi2, depth, max_cells) {
        Res::Good(c) => ("GOOD".into(), format!("{rho}; all {c} cells closed: every pair closer than tau has a confined arc, S >= tau PROVED (Corollary J1)")),
        Res::Bad(w) => ("BAD".into(), format!("{rho}; witness {w}")),
        Res::Undecided(w, c) => ("UNDECIDED".into(), format!("{rho}; {w} ({c} cells)")),
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let depth: usize = get("--depth").map(|x| x.parse().unwrap()).unwrap_or(40);
    let maxc: usize = get("--max-cells").map(|x| x.parse().unwrap()).unwrap_or(5_000_000);
    let mut ch = Checks::new("gapj");
    let e3 = rat(1, 1000);
    let sq = poly("0,0;4,0;4,4;0,4");
    let fd = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let ea = poly("0,0;20,0;20,19/2;21,19/2;21,0;41,0;41,20;21,20;21,21/2;20,21/2;20,20;1001/100,20;1001/100,401/20;53/5,401/20;10,106/5;47/5,401/20;999/100,401/20;999/100,20;0,20;0,1001/100;-3,1001/100;-3,999/100;0,999/100");
    let tri = poly("0,0;4,0;4,3");
    let cases: Vec<(&str, &Vec<Pt>, Q, &str)> = vec![
        ("4x4 square (rho 2), tau = 1 (pairs closer than 1 lie on one side or on adjacent sides: two-segment arcs, width < 1)", &sq, q(1), "GOOD"),
        ("dumbbell with finger (note 4.1), tau = 1 (gap_w(1) >= 1 by hand)", &fd, q(1), "GOOD"),
        ("NEGATIVE dumbbell with finger, tau = 101/100 (corridor pair at distance 1: both arcs contain a 20 x 20 square)", &fd, rat(101, 100), "BAD"),
        ("Example A (note 4.2: door 1/50, triangular room diam < sqrt2), tau = 1 (Claim A1 by hand)", &ea, q(1), "GOOD"),
        ("NEGATIVE Example A, tau = 11/10 (corridor pair at distance 1)", &ea, rat(11, 10), "BAD"),
        ("3-4-5 triangle 0,0;4,0;4,3, tau = 1/2 (convex; pairs closer than 1/2 near a corner: two-segment arcs)", &tri, rat(1, 2), "GOOD"),
    ];
    for (nm, v, tau, want) in &cases {
        let got = run_one(v, &(tau * tau), &e3, depth, maxc).map(|x| x.0).unwrap_or_else(|e| e);
        ch.case(&format!("gapj {nm}"), want, &got, &got == want);
    }
    // NEGATIVE: tau beyond (2/sqrt5) rho must be refused
    let got2 = run_one(&tri, &q(1), &e3, depth, maxc).map(|x| x.0).unwrap_or_default();
    ch.case("NEGATIVE 3-4-5 triangle (rho = 1), tau = 1 > (2/sqrt5) rho: refused", "OUT", &got2, got2 == "OUT");
    ch.library();
    ch.finish();
    if args.iter().any(|a| a == "--validate") { return; }
    let path = get("--file").expect("--file PATH");
    let text = std::fs::read_to_string(&path).expect("read");
    let v = parse_poly(text.lines().next().unwrap_or("")).expect("parse");
    let name = get("--name").unwrap_or(path.clone());
    let eps = get("--rho-eps").map(|x| parse_q(&x).unwrap()).unwrap_or(rat(1, 100000));
    let (list, sq) = match get("--tau2") { Some(x) => (x, true), None => (get("--tau").expect("--tau T[,T2,...] or --tau2 T2[,...]"), false) };
    for t in list.split(',') {
        let x = parse_q(t).expect("tau");
        let tau2 = if sq { x.clone() } else { &x * &x };
        match run_one(&v, &tau2, &eps, depth, maxc) {
            Ok((st, msg)) => println!("ROW\t{name}\ttau^2 = {tau2} (tau = {:.9})\t{st}\t{msg}", f(&tau2).sqrt()),
            Err(e) => { println!("ERROR {e}"); std::process::exit(1); }
        }
    }
}
