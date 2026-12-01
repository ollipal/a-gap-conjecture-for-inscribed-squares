//! twinfold: designed attack on a twins-only state (odd class, the only rho-large cyclic squares
//! one twin pair at a vertex) and on closing its fold.  See drafts/twin-fold.md (notes repo).
//!
//! EVERYTHING printed by this program is EXACT, with a three-state answer for "rho-large":
//!   squares: doorways::exact::inscribed_squares (complete list; a sliding family is reported and
//!     makes the row UNDECIDED);  heights^2: rational (as oddfold census: forward = distances from
//!     the first point of T_i; backward = the same on the reversed vertex list);
//!   rho: PROVED enclosure rho_lo <= rho <= rho_hi (exact::enclose_rho), relative width 1e-4,
//!     refined to 1e-6 and 1e-8 while a height lies inside it;
//!   a square is LARGE if all four heights are > rho_hi, NOT LARGE if one is < rho_lo, else UNDECIDED.
//! Decimals (side/rho, h/rho) are renderings against rho_lo and decide nothing.
//! T is NOT computed here: use `oddfold census` on the printed polygon.  With N odd and no square
//! with two small labellings, the law T + B even gives: class ODD iff n_L even (the row prints this
//! as "class(law)"; it is a consequence of the law, not a computation of T).
//! Twin pair: two cyclic squares whose side lists agree in three sides, the fourth sides adjacent.
//!
//!   twinfold validate
//!   twinfold fam M K0 K1 K2 [detail]        P(M) with room j scaled by Kj (handover.rs data "P")
//!   twinfold hfam M K0 K1 K2 [detail]       the same for H(M)
//!   twinfold row FILE                       every polygon of FILE (lines name|poly), detail
//!   twinfold grid P|H M  K0LO K0HI N0  K1LO K1HI N1  K2LO K2HI N2  threads
//!   twinfold kscan P|H M K0 K1 K2 ROOM KLO KHI steps halvings threads      one k varies
//!   twinfold vscan FILE index VERTEX DX DY TLO THI steps halvings threads  vertex moved by t (DX, DY)
//!   twinfold vall FILE index TMAX steps threads     every vertex, eight directions, t in (0, TMAX]: states met
use doorways::exact::{self, f, inscribed_squares, parse_poly, parse_q, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::io::Write;
use std::sync::Mutex;

fn q(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn n2(a: &Pt) -> Q { dot(a, a) }
fn d2(a: &Pt, b: &Pt) -> Q { n2(&sub(a, b)) }
fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1)) }

// ---- copied unchanged from oddfold.rs (B(r), exact) ----
#[derive(Clone, PartialEq, PartialOrd)]
struct Pos { e: usize, t: Q }
fn pos_of(v: &[Pt], e: usize, c: &Pt) -> Pos {
    let n = v.len();
    let d = sub(&v[(e + 1) % n], &v[e]);
    let t = dot(&sub(c, &v[e]), &d) / n2(&d);
    if t >= Q::one() { Pos { e: (e + 1) % n, t: Q::zero() } } else if t.is_negative() { Pos { e, t: Q::zero() } } else { Pos { e, t } }
}
fn point(v: &[Pt], p: &Pos) -> Pt { lerp(&v[p.e], &v[(p.e + 1) % v.len()], &p.t) }
fn arcmax2(v: &[Pt], a: &Pos, b: &Pos) -> Q {
    let n = v.len();
    let pa = point(v, a);
    let mut m = d2(&pa, &point(v, b));
    if !(a.e == b.e && b.t > a.t) {
        let mut e = a.e;
        loop {
            e = (e + 1) % n;
            if e == b.e {
                if b.t.is_positive() { m = m.max(d2(&pa, &v[e])) }
                break;
            }
            m = m.max(d2(&pa, &v[e]));
        }
    }
    m
}
// ---- end of the copied part ----

/// heights^2 of a cyclic square in the listed direction (None: crossed square), and whether a corner is at a vertex
fn heights(v: &[Pt], edges: &[usize; 4], corners: &[Pt; 4]) -> Option<([Q; 4], bool)> {
    let mut ps: Vec<(Pos, usize)> = (0..4).map(|k| (pos_of(v, edges[k], &corners[k]), k)).collect();
    ps.sort_by(|a, b| (a.0.e, &a.0.t).partial_cmp(&(b.0.e, &b.0.t)).unwrap());
    let tie = (0..3).any(|k| ps[k].0 == ps[k + 1].0);
    let idx: Vec<usize> = ps.iter().map(|x| x.1).collect();
    let fwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 1) % 4);
    let bwd = (0..4).all(|k| idx[(k + 1) % 4] == (idx[k] + 3) % 4);
    if !(fwd || bwd) { return None }
    let at_vertex = tie || ps.iter().any(|p| p.0.t.is_zero());
    Some((std::array::from_fn(|i| arcmax2(v, &ps[i].0, &ps[(i + 3) % 4].0)), at_vertex))
}

#[derive(Clone)]
struct Sq { edges: Vec<usize>, side2: Q, hf: [Q; 4], hb: [Q; 4], lf: i8, lb: i8, c0: Pt, at_vertex: bool }
#[derive(Clone)]
struct Row { n: usize, simple: bool, total: usize, families: usize, sq: Vec<Sq>, lo2: Q, hi2: Q, eps: String, err: String }

fn min4(h: &[Q; 4]) -> Q { h.iter().cloned().min().unwrap() }
/// +1 large, -1 not large, 0 undecided
fn state(h: &[Q; 4], lo2: &Q, hi2: &Q) -> i8 { let m = min4(h); if &m > hi2 { 1 } else if &m < lo2 { -1 } else { 0 } }

fn row(v: &[Pt]) -> Row {
    let n = v.len();
    let mut r = Row { n, simple: exact::is_simple(v), total: 0, families: 0, sq: vec![], lo2: Q::zero(), hi2: Q::zero(), eps: String::new(), err: String::new() };
    if !r.simple { r.err = "NOT SIMPLE".into(); return r }
    let s = inscribed_squares(v);
    r.total = s.squares.len();
    r.families = s.families.len();
    let mut vr = v.to_vec();
    vr.reverse();
    for x in &s.squares {
        let Some((hf, at_vertex)) = heights(v, &x.edges, &x.corners) else { continue };
        let er: [usize; 4] = std::array::from_fn(|k| (2 * n - 2 - x.edges[k]) % n);
        let Some((hb, _)) = heights(&vr, &er, &x.corners) else { r.err = "cyclic in one direction only".into(); continue };
        let mut e = x.edges.to_vec();
        e.sort();
        r.sq.push(Sq { edges: e, side2: x.side2.clone(), hf, hb, lf: 0, lb: 0, c0: x.corners[0].clone(), at_vertex });
    }
    for inv in [10_000u64, 1_000_000, 100_000_000] {
        let eps = Q::new(BigInt::one(), BigInt::from(inv));
        match exact::enclose_rho(v, &eps, 20_000_000) {
            Ok(lo2) => {
                let e1 = Q::one() + &eps;
                r.hi2 = &lo2 * &e1 * &e1;
                r.lo2 = lo2;
                r.eps = format!("1/{inv}");
            }
            Err(e) => { if r.lo2.is_zero() { r.err = format!("RHO FAILED {e}"); return r } else { break } }
        }
        let mut und = 0;
        for s in r.sq.iter_mut() {
            s.lf = state(&s.hf, &r.lo2, &r.hi2);
            s.lb = state(&s.hb, &r.lo2, &r.hi2);
            if s.lf == 0 || s.lb == 0 { und += 1 }
        }
        if und == 0 { break }
    }
    r.sq.sort_by(|a, b| a.edges.cmp(&b.edges).then(a.side2.cmp(&b.side2)));
    r
}
/// three sides equal, the fourth adjacent (multisets)
fn twin(a: &[usize], b: &[usize], n: usize) -> bool {
    let (mut x, mut y) = (a.to_vec(), b.to_vec());
    let mut i = 0;
    while i < x.len() {
        if let Some(j) = y.iter().position(|&e| e == x[i]) { x.remove(i); y.remove(j); } else { i += 1 }
    }
    x.len() == 1 && ((x[0] + 1) % n == y[0] || (y[0] + 1) % n == x[0])
}
struct Sum { nc: usize, nlf: (usize, usize), nlb: (usize, usize), twins_f: usize, twins_b: usize, multi: usize, decided: bool }
fn summary(r: &Row) -> Sum {
    let cnt = |get: &dyn Fn(&Sq) -> i8| (r.sq.iter().filter(|s| get(s) == 1).count(), r.sq.iter().filter(|s| get(s) >= 0).count());
    let tw = |get: &dyn Fn(&Sq) -> i8| {
        let l: Vec<&Sq> = r.sq.iter().filter(|s| get(s) == 1).collect();
        let mut c = 0;
        for i in 0..l.len() { for j in 0..i { if twin(&l[i].edges, &l[j].edges, r.n) { c += 1 } } }
        c
    };
    let nlf = cnt(&|s| s.lf);
    let nlb = cnt(&|s| s.lb);
    // squares with two small labellings (at rho_lo: certainly small)
    let multi = r.sq.iter().filter(|s| s.hf.iter().filter(|h| *h < &r.lo2).count() >= 2 || s.hb.iter().filter(|h| *h < &r.lo2).count() >= 2).count();
    Sum { nc: r.sq.len(), nlf, nlb, twins_f: tw(&|s| s.lf), twins_b: tw(&|s| s.lb), multi, decided: r.err.is_empty() && r.families == 0 && nlf.0 == nlf.1 && nlb.0 == nlb.1 }
}
fn nl(x: (usize, usize)) -> String { if x.0 == x.1 { format!("{}", x.0) } else { format!("{}..{}", x.0, x.1) } }
fn class(x: (usize, usize), s: &Sum) -> &'static str { if x.0 != x.1 || !s.decided || s.nc % 2 == 0 || s.multi > 0 { "?" } else if x.0 % 2 == 0 { "ODD" } else { "even" } }
/// signature: what changes at an event
fn sig(r: &Row) -> String {
    if !r.simple { return "NOT SIMPLE".into() }
    let s = summary(r);
    let mut t = format!("sq {} cyc {} fam {} nLf {} nLb {} |", r.total, s.nc, r.families, nl(s.nlf), nl(s.nlb));
    for x in &r.sq { t += &format!(" {:?}{}{}", x.edges, ["s", "?", "L"][(x.lf + 1) as usize], ["s", "?", "L"][(x.lb + 1) as usize]); }
    t
}
fn line(r: &Row) -> String {
    if !r.simple { return "NOT SIMPLE".into() }
    if r.lo2.is_zero() { return r.err.clone() }
    let s = summary(r);
    let only_f = s.nlf == (2, 2) && s.twins_f == 1;
    let only_b = s.nlb == (2, 2) && s.twins_b == 1;
    format!("squares {} cyclic {} families {} n_L f/b {} / {} class(law) {} / {} twin pairs among large {} / {} multi {} {}{}{}{}",
        r.total, s.nc, r.families, nl(s.nlf), nl(s.nlb), class(s.nlf, &s), class(s.nlb, &s), s.twins_f, s.twins_b, s.multi,
        if s.decided { "decided" } else { "UNDECIDED" },
        if only_f || only_b { "  TWINS-ONLY" } else { "" },
        if s.decided && (s.nlf.1 == 0 || s.nlb.1 == 0) { "  N_L = 0 !!!" } else { "" },
        if r.err.is_empty() { String::new() } else { format!("  [{}]", r.err) })
}
fn detail(r: &Row) -> String {
    let mut o = String::new();
    if r.lo2.is_zero() { return o }
    let rl = f(&r.lo2).sqrt();
    o += &format!("  rho in [{:.9}, {:.9}] PROVED (eps {})\n", rl, f(&r.hi2).sqrt(), r.eps);
    for (i, s) in r.sq.iter().enumerate() {
        let tw: Vec<usize> = (0..r.sq.len()).filter(|&j| j != i && twin(&s.edges, &r.sq[j].edges, r.n)).collect();
        let hs = |h: &[Q; 4]| h.iter().map(|x| format!("{:.4}", f(x).sqrt() / rl)).collect::<Vec<_>>().join(" ");
        o += &format!("  #{i} sides {:?} side/rho {:.4} fwd {} [{}] bwd {} [{}] twin of {:?}{} at ({:.3},{:.3})\n", s.edges, f(&s.side2).sqrt() / rl,
            ["small", "UNDECIDED", "LARGE"][(s.lf + 1) as usize], hs(&s.hf), ["small", "UNDECIDED", "LARGE"][(s.lb + 1) as usize], hs(&s.hb), tw,
            if s.at_vertex { " CORNER AT A VERTEX" } else { "" }, f(&s.c0.0), f(&s.c0.1));
    }
    o
}
fn enc(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

// ---- the families of handover.rs (data copied unchanged), every room with its own factor ----
fn data(fam: &str) -> Vec<[i64; 5]> {
    match fam {
        "P" => vec![[-8, 0, 0, 3, 2], [0, 0, -3, -3, 9], [-6, 0, 3, -1, 0], [-6, -6, -2, 1, 0], [0, -6, 4, -2, 0], [0, 0, 3, -16, 9],
            [0, -7, 7, -1, 1], [6, -8, 8, 2, 1], [6, 0, 5, 1, 1], [0, 0, 9, 0, 9], [0, 0, 0, 9, 9], [0, 6, 4, 1, 2], [-7, 6, -8, 1, 2]],
        "H" => vec![[-8, 0, -4, 15, 2], [0, 0, 15, 15, 9], [0, 0, -128, -21, 9], [-6, 0, 39, -2, 0], [-6, -6, 6, 16, 0], [0, -6, 39, 13, 0],
            [0, 0, 12, -95, 9], [0, 0, 41, -12, 9], [0, -7, 55, 4, 1], [6, -8, 49, -3, 1], [6, 0, 38, 14, 1], [0, 0, 71, 11, 9],
            [0, 0, -10, 101, 9], [0, 6, 25, 6, 2], [-7, 6, -3, -10, 2], [-8, 3, 5, -3, 2]],
        _ => panic!("family P or H"),
    }
}
fn build(fam: &str, m: &Q, k: &[Q; 3]) -> Vec<Pt> {
    data(fam).iter().map(|r| {
        let s = if r[4] == 9 { Q::zero() } else { m * &k[r[4] as usize] };
        (&s * q(r[0]) + q(r[2]), &s * q(r[1]) + q(r[3]))
    }).collect()
}

/// rows at the parameters ts (in parallel, at most `threads`)
fn rows_at(path: &(dyn Fn(&Q) -> Vec<Pt> + Sync), ts: &[Q], threads: usize) -> Vec<Row> {
    let out: Mutex<Vec<Option<Row>>> = Mutex::new(vec![None; ts.len()]);
    let next = Mutex::new(0usize);
    std::thread::scope(|sc| {
        for _ in 0..threads.clamp(1, 4) {
            sc.spawn(|| loop {
                let k = { let mut g = next.lock().unwrap(); let k = *g; *g += 1; k };
                if k >= ts.len() { break }
                let r = row(&path(&ts[k]));
                out.lock().unwrap()[k] = Some(r);
            });
        }
    });
    out.into_inner().unwrap().into_iter().map(|x| x.unwrap()).collect()
}
/// grid scan with bisection of every change of signature
fn scan(path: &(dyn Fn(&Q) -> Vec<Pt> + Sync), lo: &Q, hi: &Q, steps: usize, halvings: usize, threads: usize) {
    let ts: Vec<Q> = (0..=steps).map(|i| lo + (hi - lo) * q(i as i64) / q(steps as i64)).collect();
    let rs = rows_at(path, &ts, threads);
    println!("GRID (exact rows; statements hold at the listed parameters only)");
    let mut prev = String::new();
    for (t, r) in ts.iter().zip(&rs) {
        let s = sig(r);
        if s != prev { println!("t = {:.6}\t{}\n      {}", f(t), line(r), s); prev = s; }
    }
    println!("EVENTS (each change of signature bisected {halvings} times; the event lies between the two parameters)");
    for i in 0..steps {
        if sig(&rs[i]) == sig(&rs[i + 1]) { continue }
        let (mut a, mut b, mut ra, mut rb) = (ts[i].clone(), ts[i + 1].clone(), rs[i].clone(), rs[i + 1].clone());
        for _ in 0..halvings {
            let mid = (&a + &b) / q(2);
            let rm = row(&path(&mid));
            let sm = sig(&rm);
            if sm == sig(&ra) { a = mid; ra = rm } else if sm == sig(&rb) { b = mid; rb = rm } else {
                // a third state in between: follow the first change, report
                println!("  (more than one event between {:.9} and {:.9}; following the first)", f(&a), f(&b));
                b = mid; rb = rm
            }
        }
        println!("EVENT between t = {} ({:.9}) and t = {} ({:.9})", a, f(&a), b, f(&b));
        println!("  before: {}\n{}  after:  {}\n{}", line(&ra), detail(&ra), line(&rb), detail(&rb));
        println!("  polygon before|{}\n  polygon after|{}", enc(&path(&a)), enc(&path(&b)));
        std::io::stdout().flush().ok();
    }
}

fn validate() -> bool {
    let mut ok = true;
    let one = Q::one();
    let mut chk = |name: &str, v: Vec<Pt>, want: (usize, usize, usize), src: &str| {
        let r = row(&v);
        let s = summary(&r);
        let good = s.decided && s.nc == want.0 && s.nlf == (want.1, want.1) && s.nlb == (want.2, want.2);
        println!("VALIDATION {name}: cyclic {} n_L f/b {} / {} (filed, {src}: {} {} / {}): {}", s.nc, nl(s.nlf), nl(s.nlb), want.0, want.1, want.2, if good { "ok" } else { "FAILED" });
        ok &= good;
    };
    let m = q(40);
    let k = |a: &str, b: &str, c: &str| [parse_q(a).unwrap(), parse_q(b).unwrap(), parse_q(c).unwrap()];
    chk("P(40)", build("P", &m, &[one.clone(), one.clone(), one.clone()]), (1, 1, 1), "oddfold census");
    chk("P(40) room 1 k = 3.23", build("P", &m, &k("1", "3.23", "1")), (3, 3, 3), "handover scan");
    chk("P(40) room 1 k = 3.24", build("P", &m, &k("1", "3.24", "1")), (3, 1, 1), "handover scan");
    chk("P(40) room 0 k = 4.72", build("P", &m, &k("4.72", "1", "1")), (7, 3, 6), "handover scan");
    chk("H(135)", build("H", &q(135), &[one.clone(), one.clone(), one.clone()]), (7, 5, 5), "oddfold census");
    chk("H(135) room 1 k = 4.66", build("H", &q(135), &k("1", "4.66", "1")), (11, 4, 2), "handover scan");
    let d15 = parse_poly("3961684,-3968026;5758602,-9042692;8030711,-15282331;10872687,-14463503;9666997,-15146041;9448073,-15288887;11225358,-14913795;11463219,-12966197;3893865,-1239119;1093717,4516602;-3727596,5620333;-11795028,-827505;-1517341,-7651861;-1212533,-7380722;1183803,-5169756").unwrap();
    chk("D15", d15, (3, 2, 2), "oddfold census");
    println!("VALIDATION twin test: [9,13,17,21]~[9,13,18,21] {} ; [1,42,58,77]~[2,42,58,77] {} ; [0,5,5,9]~[0,5,6,9] {} ; [1,2,28,28]~[2,3,28,28] {} (want true true true false)",
        twin(&[9, 13, 17, 21], &[9, 13, 18, 21], 30), twin(&[1, 42, 58, 77], &[2, 42, 58, 77], 90), twin(&[0, 5, 5, 9], &[0, 5, 6, 9], 12), twin(&[1, 2, 28, 28], &[2, 3, 28, 28], 30));
    ok &= twin(&[9, 13, 17, 21], &[9, 13, 18, 21], 30) && twin(&[0, 5, 5, 9], &[0, 5, 6, 9], 12) && !twin(&[1, 2, 28, 28], &[2, 3, 28, 28], 30);
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED: results below are not to be used" });
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pq = |i: usize| parse_q(&a[i]).expect("rational");
    let pu = |i: usize| a[i].parse::<usize>().expect("integer");
    match a.get(1).map(|s| s.as_str()) {
        Some("validate") => { validate(); }
        Some("fam") | Some("hfam") => {
            let fam = if a[1] == "fam" { "P" } else { "H" };
            let v = build(fam, &pq(2), &[pq(3), pq(4), pq(5)]);
            let r = row(&v);
            println!("{fam}({}) k = ({}, {}, {}): {}\n{}poly|{}", a[2], a[3], a[4], a[5], line(&r), detail(&r), enc(&v));
        }
        Some("row") => {
            let body = std::fs::read_to_string(&a[2]).expect("file");
            for l in body.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
                let (name, poly) = l.split_once('|').unwrap_or(("poly", l));
                match parse_poly(poly) { Ok(v) => { let r = row(&v); println!("{name}: n {} {}\n{}", v.len(), line(&r), detail(&r)); } Err(e) => println!("{name}: PARSE ERROR {e}") }
            }
        }
        Some("grid") => {
            if !validate() { return }
            let (fam, m) = (a[2].clone(), pq(3));
            let ax = |i: usize| -> Vec<Q> { let (lo, hi, n) = (pq(i), pq(i + 1), pu(i + 2)); (0..n).map(|j| if n == 1 { lo.clone() } else { &lo + (&hi - &lo) * q(j as i64) / q(n as i64 - 1) }).collect() };
            let (k0, k1, k2) = (ax(4), ax(7), ax(10));
            let mut cells: Vec<Q> = vec![];
            let mut ks: Vec<[Q; 3]> = vec![];
            for x in &k0 { for y in &k1 { for z in &k2 { cells.push(q(ks.len() as i64)); ks.push([x.clone(), y.clone(), z.clone()]); } } }
            let path = |t: &Q| build(&fam, &m, &ks[f(t) as usize]);
            let rs = rows_at(&path, &cells, pu(13));
            let mut hist = std::collections::BTreeMap::<String, usize>::new();
            for (k, r) in ks.iter().zip(&rs) {
                let s = summary(r);
                let key = if !r.simple { "not simple".to_string() } else if !s.decided { "undecided".to_string() } else { format!("n_L f/b {}/{}", s.nlf.0, s.nlb.0) };
                *hist.entry(key).or_default() += 1;
                let small = r.simple && (s.nlf.0 <= 2 || s.nlb.0 <= 2);
                println!("{}k {:.4} {:.4} {:.4}\t{}", if small { "* " } else { "  " }, f(&k[0]), f(&k[1]), f(&k[2]), line(r));
            }
            println!("HISTOGRAM over {} cells:", ks.len());
            for (k, c) in &hist { println!("  {k}: {c}") }
        }
        Some("kscan") => {
            if !validate() { return }
            let (fam, m) = (a[2].clone(), pq(3));
            let base = [pq(4), pq(5), pq(6)];
            let room = pu(7);
            let path = |t: &Q| { let mut k = base.clone(); k[room] = t.clone(); build(&fam, &m, &k) };
            println!("kscan {fam}({}) base k = ({}, {}, {}), room {room} varies", a[3], a[4], a[5], a[6]);
            scan(&path, &pq(8), &pq(9), pu(10), pu(11), pu(12));
        }
        Some("vscan") => {
            if !validate() { return }
            let body = std::fs::read_to_string(&a[2]).expect("file");
            let l = body.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).nth(pu(3)).expect("index");
            let (name, poly) = l.split_once('|').unwrap_or(("poly", l));
            let v0 = parse_poly(poly).expect("poly");
            let (vx, dx, dy) = (pu(4), pq(5), pq(6));
            println!("vscan {name}: vertex {vx} = ({}, {}) moved by t ({}, {})", v0[vx].0, v0[vx].1, a[5], a[6]);
            let path = |t: &Q| { let mut v = v0.clone(); v[vx] = (&v[vx].0 + t * &dx, &v[vx].1 + t * &dy); v };
            scan(&path, &pq(7), &pq(8), pu(9), pu(10), pu(11));
        }
        Some("vall") => {
            // every vertex, eight directions, t in [0, TMAX] on a grid: the run-length list of states, flagged rows in full
            if !validate() { return }
            let body = std::fs::read_to_string(&a[2]).expect("file");
            let l = body.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).nth(pu(3)).expect("index");
            let (name, poly) = l.split_once('|').unwrap_or(("poly", l));
            let v0 = parse_poly(poly).expect("poly");
            let (tmax, steps, threads) = (pq(4), pu(5), pu(6));
            let r0 = row(&v0);
            println!("vall {name}: start {}\n{}", line(&r0), detail(&r0));
            let dirs: [(i64, i64); 8] = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)];
            let mut hist = std::collections::BTreeMap::<String, usize>::new();
            for vx in 0..v0.len() {
                for d in dirs {
                    let path = |t: &Q| { let mut v = v0.clone(); v[vx] = (&v[vx].0 + t * q(d.0), &v[vx].1 + t * q(d.1)); v };
                    let ts: Vec<Q> = (1..=steps).map(|i| &tmax * q(i as i64) / q(steps as i64)).collect();
                    let rs = rows_at(&path, &ts, threads);
                    let mut runs: Vec<(String, f64)> = vec![];
                    for (t, r) in ts.iter().zip(&rs) {
                        let s = summary(r);
                        let key = if !r.simple { "X".to_string() } else if !s.decided { "?".to_string() } else { format!("{}:{}/{}{}", s.nc, s.nlf.0, s.nlb.0, if (s.nlf == (2, 2) && s.twins_f == 1) || (s.nlb == (2, 2) && s.twins_b == 1) { "T" } else { "" }) };
                        *hist.entry(key.clone()).or_default() += 1;
                        if runs.last().map_or(true, |x| x.0 != key) { runs.push((key.clone(), f(t))) }
                        let ln = line(r);
                        if ln.contains("TWINS-ONLY") || ln.contains("N_L = 0") { println!("FLAG vertex {vx} dir {d:?} t = {}: {ln}\n{}poly|{}", t, detail(r), enc(&path(t))); }
                    }
                    println!("v{vx} {d:?}: {}", runs.iter().map(|(k, t)| format!("{k}@{t:.1}")).collect::<Vec<_>>().join(" "));
                    std::io::stdout().flush().ok();
                }
            }
            println!("HISTOGRAM of rows (cyclic:n_L fwd/n_L bwd, T = twins-only in a direction, X = not simple, ? = undecided):");
            for (k, c) in &hist { println!("  {k}: {c}") }
        }
        _ => eprintln!("usage: see the head of src/bin/twinfold.rs"),
    }
}
