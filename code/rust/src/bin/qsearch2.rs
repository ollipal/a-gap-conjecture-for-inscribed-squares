//! Round 2 of qsearch (copy of qsearch.rs plus: list, tfam, hubfam, csearch).
//! Search for a simple polygon with NO m-large cyclic square.
//!
//! For a cyclic inscribed square with corners y0..y3 in boundary order and each i:
//!   T_i = boundary arc from y_i forward through the other corners to y_{i+3},
//!   m_i = midpoint of y_i y_{i+3},  FT_i = max_{x in T_i} |x - m_i|   (at a polygon vertex
//!   strictly inside T_i, or side/2 at its ends).
//!   mu(square) = min_i FT_i;  the square is m-large iff mu >= rho.
//!   F(J) = max over cyclic squares of mu / rho.  J has an m-large square iff F >= 1.
//! The exact part (squares, FT_i) is a copy of code/results/sharp/mlarge (referee checker);
//! rho by exact::enclose_rho.  The float part only proposes.
//!
//!   qsearch validate
//!   qsearch scan LISTFILE OUT            float F for every polygon (FLOAT, proposals)
//!   qsearch cert FILE... [--eps 1/10^k]  exact squares + rho enclosure: certified F interval
//!   qsearch gen OUTDIR                   seeds
//!   qsearch search SEED_FILE SEED SECS OUT   descent on F (float objective, exact qualification)
use doorways::exact::{self, enclose_rho, f, inscribed_squares, is_simple, parse_poly, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Zero};
use std::time::Instant;

// ---------------- exact (copied from results/sharp/mlarge/src/main.rs) ----------------
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len(); let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len(); let (ka, kb) = (qkey(a, a, n), qkey(a, b, n)); let mut m = Q::zero();
    for w in 0..n { let kw = qkey(a, &(w, Q::zero()), n); if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) } }
    m
}
/// (side2, mu^2, FT_i^2) for every cyclic square; number of squares; number of families
fn cyclic(v: &[Pt]) -> (Vec<(Q, Q, Vec<Q>)>, usize, usize) {
    let n = v.len(); let res = inscribed_squares(v); let mut out = vec![];
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let h = &s.side2 / Q::from_integer(4.into());
        let mut l = vec![];
        for i in 0..4 { let (a, b) = (y[i], y[(i + 3) % 4]);
            let m = ((&s.corners[a].0 + &s.corners[b].0) / Q::from_integer(2.into()), (&s.corners[a].1 + &s.corners[b].1) / Q::from_integer(2.into()));
            l.push(qarc(v, &p[a], &p[b], &m).max(h.clone())); }
        let mu = l.iter().min().unwrap().clone();
        out.push((s.side2.clone(), mu, l));
    }
    (out, res.squares.len(), res.families.len())
}

struct Cert { n: usize, nsq: usize, nfam: usize, ncyc: usize, rho_lo: f64, f_lo: f64, f_hi: f64, nlarge: usize, nund: usize, s_rho: f64, best: String, status: String }
fn certify(v: &[Pt], eps: &Q) -> Result<Cert, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    let lo2 = enclose_rho(v, eps, 40_000_000)?;
    let e1 = Q::one() + eps; let hi2 = &lo2 * &e1 * &e1;
    let (c, nsq, nfam) = cyclic(v);
    let (rl, rh) = (f(&lo2).sqrt(), f(&hi2).sqrt());
    let (mut nlarge, mut nund, mut fl, mut fh) = (0, 0, 0.0f64, 0.0f64);
    let mut best = String::new(); let mut bm = -1.0;
    let mut s_max = 0.0f64;
    for (s2, mu, l) in &c {
        if mu >= &hi2 { nlarge += 1 } else if mu >= &lo2 { nund += 1 }
        let m = f(mu).sqrt(); fl = fl.max(m / rh); fh = fh.max(m / rl);
        if m > bm { bm = m; best = format!("side/rho {:.6} FT/rho {:?}", f(s2).sqrt() / rl, l.iter().map(|x| (f(x).sqrt() / rl * 1e6).round() / 1e6).collect::<Vec<_>>()); }
    }
    for s in inscribed_squares(v).squares.iter().take(1) { s_max = f(&s.side2).sqrt() / rl; }
    let status = if nlarge > 0 { "HAS m-large square (certified)".to_string() }
        else if nund > 0 { "UNDECIDED (mu within rho enclosure)".to_string() }
        else if nfam > 0 { "no m-large square among isolated squares, but SLIDING FAMILIES: list incomplete".to_string() }
        else { "NO m-LARGE SQUARE (certified)".to_string() };
    Ok(Cert { n: v.len(), nsq, nfam, ncyc: c.len(), rho_lo: rl, f_lo: fl, f_hi: fh, nlarge, nund, s_rho: s_max, best, status })
}

// ---------------- float (proposals) ----------------
fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a; let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - (a + d * t)).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 { let n = v.len(); (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min) }
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len(); let mut c = false;
    for i in 0..n { let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) * (b.x - a.x) / (b.y - a.y) { c = !c; } }
    c
}
/// float inradius (copied from midsearch.rs, grid 60)
fn rho(v: &[DVec2]) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v { lo = lo.min(*p); hi = hi.max(*p); }
    let g = 60; let mut cand: Vec<(f64, DVec2)> = vec![];
    for i in 0..=g { for j in 0..=g {
        let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
        if inside(v, p) { cand.push((bdist(v, p), p)); } } }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(d0, p0) in cand.iter().take(8) {
        let (mut d, mut p, mut h) = (d0, p0, (hi - lo).max_element() / g as f64);
        while h > 1e-10 * (hi - lo).max_element() {
            let mut moved = false;
            for k in 0..8 { let a = k as f64 * std::f64::consts::PI / 4.0;
                let q = p + DVec2::new(a.cos(), a.sin()) * h;
                if inside(v, q) { let e = bdist(v, q); if e > d { d = e; p = q; moved = true; } } }
            if !moved { h *= 0.5; }
        }
        best = best.max(d);
    }
    best
}
fn fkey(a: (usize, f64), p: (usize, f64), n: usize) -> f64 { let off = (p.0 + n - a.0) % n; let k = off as f64 + p.1; if off == 0 && p.1 < a.1 { k + n as f64 } else { k } }
/// float F: (max mu/rho, number of m-large (float), number cyclic, S/rho, rho)
fn ffloat(v: &[DVec2]) -> (f64, usize, usize, f64, f64) {
    let n = v.len(); let r = rho(v); let sq = fp::squares(v);
    let (mut fmax, mut nl, mut nc) = (0.0f64, 0, 0);
    for s in &sq {
        let p: Vec<(usize, f64)> = (0..4).map(|j| { let e = s.e[j]; let d = v[(e + 1) % n] - v[e]; (e, ((s.c[j] - v[e]).dot(d) / d.length_squared()).clamp(0.0, 1.0)) }).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| fkey(p[0], p[a], n).partial_cmp(&fkey(p[0], p[b], n)).unwrap());
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        nc += 1;
        let mut mu = f64::INFINITY;
        for i in 0..4 { let (a, b) = (y[i], y[(i + 3) % 4]); let m = (s.c[a] + s.c[b]) * 0.5;
            let (ka, kb) = (fkey(p[a], p[a], n), fkey(p[a], p[b], n));
            let mut ft = s.side / 2.0;
            for w in 0..n { let kw = fkey(p[a], (w, 0.0), n); if kw > ka && kw < kb { ft = ft.max((v[w] - m).length()) } }
            mu = mu.min(ft); }
        if mu >= r { nl += 1 }
        fmax = fmax.max(mu / r);
    }
    (fmax, nl, nc, sq.first().map_or(0.0, |q| q.side) / r, r)
}

fn to_text(v: &[DVec2]) -> String { v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";") }
fn tof(e: &[Pt]) -> Vec<DVec2> { e.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect() }
fn read(path: &str) -> String {
    let b = std::fs::read_to_string(path).expect("read");
    let l = b.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).expect("empty");
    l.split_once('|').map_or(l, |x| x.1).trim().to_string()
}
struct Rng(u64);
impl Rng { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn n(&mut self) -> f64 { let (a, b) = (self.u().max(1e-300), self.u()); (-2.0 * a.ln()).sqrt() * (6.283185307179586 * b).cos() } }

// ---------------- seeds ----------------
fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
/// P(m) with one scale per room (copy of midattack.rs `hub`)
fn hub(ms: i64, me: i64, mn: i64) -> String {
    let v = [(-8 * mn, 3), (-3, -3), (-6 * ms + 3, -1), (-6 * ms - 2, -6 * ms + 1), (4, -6 * ms - 2), (3, -16), (7, -7 * me - 1), (6 * me + 8, -8 * me + 2), (6 * me + 5, 1), (9, 0), (0, 9), (4, 6 * mn + 1), (-7 * mn - 8, 6 * mn + 1)];
    v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";")
}
fn family(path: &str, m: i64) -> String {
    let b = std::fs::read_to_string(path).unwrap();
    b.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| { let x: Vec<i64> = l.split_whitespace().map(|t| t.parse().unwrap()).collect();
        format!("{},{}", m * x[0] + x[2], m * x[1] + x[3]) }).collect::<Vec<_>>().join(";")
}

fn validate() {
    println!("validation: qsearch (exact F: copy of results/sharp/mlarge; float F: proposals only)");
    let eps = exact::parse_q("1/10000").unwrap();
    let mut fail = 0;
    let mut chk = |name: &str, ok: bool, msg: String| { println!("validation: {name}: {msg}: {}", if ok { "PASS" } else { "FAIL" }); if !ok { fail += 1 } };
    // 1. 3-4-5 triangle: known by hand in mlarge, mu^2 = 369/49 for the square in the right angle
    let t = parse_poly("0,0;4,0;0,3").unwrap(); let (c, _, _) = cyclic(&t);
    let s2 = exact::parse_q("144/49").unwrap();
    let got = c.iter().find(|x| x.0 == s2).map(|x| x.1.clone());
    chk("3-4-5 triangle", got == Some(exact::parse_q("369/49").unwrap()) && c.len() == 2, format!("expected mu^2 369/49, 2 cyclic; got {:?}, {}", got.map(|x| x.to_string()), c.len()));
    // 2. 2x2 square perturbed: one square ~ the polygon, mu/rho ~ sqrt5 = 2.236
    let p = "0,0;2,0;2.01,2.003;0.002,1.99";
    let ce = certify(&parse_poly(p).unwrap(), &eps).unwrap(); let fl = ffloat(&tof(&parse_poly(p).unwrap()));
    chk("perturbed 2x2 square", ce.nlarge >= 1 && ce.nfam == 0 && (ce.f_hi - 5f64.sqrt()).abs() < 0.1 && (fl.0 - ce.f_hi).abs() < 1e-3,
        format!("expected m-large, F ~ sqrt5 = 2.2361 (tol 0.1); got squares {} cyclic {} m-large {} F in [{:.6},{:.6}], float F {:.6}", ce.nsq, ce.ncyc, ce.nlarge, ce.f_lo, ce.f_hi, fl.0));
    // 3. P(100): one square, m-large
    let p100 = family("data/rooms13.txt", 100);
    let ce = certify(&parse_poly(&p100).unwrap(), &eps).unwrap(); let fl = ffloat(&tof(&parse_poly(&p100).unwrap()));
    chk("P(100)", ce.nsq == 1 && ce.nlarge == 1 && ce.nfam == 0 && (fl.0 - ce.f_hi).abs() < 1e-3,
        format!("expected 1 square, m-large; got squares {} m-large {} F in [{:.6},{:.6}] ({}), float F {:.6}", ce.nsq, ce.nlarge, ce.f_lo, ce.f_hi, ce.best, fl.0));
    // 4. NEGATIVE: room 0..100 x 0..100 (rho 50) with a 4.5-wide, 6-deep pocket (slightly skewed) in its floor.
    //    The pocket square has its long arc inside the pocket, within ~6.5 of its door midpoint < 50: NOT m-large.
    let neg = "0,0;47.9,0;47.6,-6;52.3,-6.4;51.8,0.1;100.7,0.4;101,99;-0.5,100.3";
    let v = parse_poly(neg).unwrap(); let (c, _, nfam) = cyclic(&v); let lo2 = enclose_rho(&v, &eps, 40_000_000).unwrap();
    let small: Vec<f64> = c.iter().filter(|x| f(&x.0).sqrt() < 10.0).map(|x| f(&x.1).sqrt() / f(&lo2).sqrt()).collect();
    let ok = !small.is_empty() && small.iter().all(|&m| m < 0.2) && nfam == 0;
    chk("NEGATIVE pocket square", ok, format!("expected >= 1 pocket square with mu/rho < 0.2 (not m-large); got pocket squares mu/rho {:?}, families {nfam}, rho {:.4}", small, f(&lo2).sqrt()));
    if fail > 0 { println!("validation FAILED"); std::process::exit(1) }
    println!("validation: all PASS");
}


// ---------------- round 2 ----------------
/// deterministic small jitter (exact decimals): vertex i moves by ((7i mod 11) - 5, (5i mod 13) - 6) * amp
fn jitter(t: &str, amp: f64) -> String {
    let e = parse_poly(t).unwrap();
    e.iter().enumerate().map(|(i, p)| format!("{:.6},{:.6}", f(&p.0) + ((7 * i % 11) as f64 - 5.0) * amp, f(&p.1) + ((5 * i % 13) as f64 - 6.0) * amp)).collect::<Vec<_>>().join(";")
}
/// jitter until the exact list has no sliding family; returns (text, amp)
fn general(t: &str) -> Option<(String, f64)> {
    for amp in [0.0, 0.001, 0.003, 0.01, 0.03] { let j = if amp == 0.0 { t.to_string() } else { jitter(t, amp) };
        let e = parse_poly(&j).ok()?; if !is_simple(&e) { continue } if inscribed_squares(&e).families.is_empty() { return Some((j, amp)) } }
    None
}
fn tpoly(door: f64, depth: f64, barw: f64, barh: f64, neck: f64) -> String {
    // the 12-gon of open-case-iota.md: door 11 at y=0, narrowing to `neck` at y=depth, bar from y=depth to depth+barh, half width barw/2
    let (a, n2, b) = (door / 2.0, neck / 2.0, barw / 2.0);
    format!("-60,-120;61,-121;60,-1;{a},0;{n2},{depth};{b},{depth};{b},{};{},{};{},{depth};{},{depth};{},0;-60,-2", depth + barh, -b, depth + barh, -b, -n2, -a)
}
fn list(v: &[Pt], eps: &Q) {
    let lo2 = enclose_rho(v, eps, 40_000_000).unwrap(); let rl = f(&lo2).sqrt();
    let e1 = Q::one() + eps; let hi2 = &lo2 * &e1 * &e1;
    let n = v.len(); let res = inscribed_squares(v);
    println!("  rho in [{:.6}, {:.6}]  squares {}  families {}", rl, f(&hi2).sqrt(), res.squares.len(), res.families.len());
    for (k, s) in res.squares.iter().enumerate() {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else {
            println!("  #{k} side/rho {:.6} NOT cyclic", f(&s.side2).sqrt() / rl); continue };
        let h = &s.side2 / Q::from_integer(4.into()); let mut desc = vec![]; let mut mu: Option<Q> = None;
        for i in 0..4 { let (a, b) = (y[i], y[(i + 3) % 4]);
            let m = ((&s.corners[a].0 + &s.corners[b].0) / Q::from_integer(2.into()), (&s.corners[a].1 + &s.corners[b].1) / Q::from_integer(2.into()));
            let (ka, kb) = (qkey(&p[a], &p[a], n), qkey(&p[a], &p[b], n)); let mut best = (h.clone(), usize::MAX);
            for w in 0..n { let kw = qkey(&p[a], &(w, Q::zero()), n); if kw > ka && kw < kb { let d = qd2(&v[w], &m); if d > best.0 { best = (d, w) } } }
            desc.push(format!("T{i}: edges {}..{} FT/rho {:.4} at v{}", p[a].0, p[b].0, f(&best.0).sqrt() / rl, if best.1 == usize::MAX { "end".into() } else { best.1.to_string() }));
            mu = Some(match mu { Some(x) => x.min(best.0), None => best.0 }); }
        let mu = mu.unwrap();
        println!("  #{k} side/rho {:.6} mu/rho {:.6} {}  corners on edges {:?}  {}", f(&s.side2).sqrt() / rl, f(&mu).sqrt() / rl,
            if mu >= hi2 { "m-LARGE" } else if mu < lo2 { "confined" } else { "UNDECIDED" }, s.edges, desc.join("; "));
    }
}
fn famrow(name: &str, t: &str, eps: &Q) {
    match general(t) { None => println!("FAM\t{name}\tno general-position jitter found (or not simple)"),
        Some((j, amp)) => match certify(&parse_poly(&j).unwrap(), eps) {
            Ok(c) => println!("FAM\t{name}\tjitter {amp}\tn {}\tsquares {}\tcyclic {}\tm-large {}\tundecided {}\tF in [{:.6}, {:.6}]\tS/rho {:.4}\t{}", c.n, c.nsq, c.ncyc, c.nlarge, c.nund, c.f_lo, c.f_hi, c.s_rho, c.status),
            Err(e) => println!("FAM\t{name}\tERROR {e}") } }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    validate();
    match a[0].as_str() {
        "validate" => {}
        "list" => { let eps = exact::parse_q("1/100000").unwrap(); for p in &a[1..] { let t = read(p); let (j, amp) = general(&t).expect("general");
            println!("LIST {p} (jitter {amp})"); list(&parse_poly(&j).unwrap(), &eps); } }
        "tpoly" => println!("{}", tpoly(a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap())),
        "tfam" => { let eps = exact::parse_q("1/100000").unwrap();
            famrow("T base door 11 depth 20 bar 25x6 neck 10", &tpoly(11.0, 20.0, 25.0, 6.0, 10.0), &eps);
            for d in [5.0, 8.0, 11.0, 14.0, 20.0, 30.0] { famrow(&format!("T door {d}"), &tpoly(d, 20.0, 25.0, 6.0, 10.0), &eps); }
            for dp in [5.0, 10.0, 30.0, 50.0, 80.0] { famrow(&format!("T depth {dp}"), &tpoly(11.0, dp, 25.0, 6.0, 10.0), &eps); }
            for nk in [4.0, 7.0, 11.0, 16.0] { famrow(&format!("T neck {nk}"), &tpoly(11.0, 20.0, 25.0, 6.0, nk), &eps); }
            for bw in [12.0, 18.0, 35.0, 50.0, 80.0] { famrow(&format!("T barw {bw}"), &tpoly(11.0, 20.0, bw, 6.0, 10.0), &eps); }
            for bh in [2.0, 4.0, 10.0, 15.0, 25.0] { famrow(&format!("T barh {bh}"), &tpoly(11.0, 20.0, 25.0, bh, 10.0), &eps); } }
        "hubfam" => { let eps = exact::parse_q("1/10000").unwrap();
            for big in ["s", "e", "n"] { for k in [100i64, 70, 50, 35, 25, 15, 10] { let (mb, ms) = (100, k);
                let (x, y, z) = match big { "s" => (mb, ms, ms), "e" => (ms, mb, ms), _ => (ms, ms, mb) };
                famrow(&format!("hub big {big} small/big {:.2}", k as f64 / 100.0), &hub(x, y, z), &eps); } } }
        "csearch" => { // checkpointed search: float filter, exact check every K float-accepted moves, roll back on failure
            let txt = read(&a[1]); let mut rng = Rng(a[2].parse::<u64>().unwrap() * 2654435761 + 31);
            let secs: f64 = a[3].parse().unwrap(); let out = &a[4]; let k: usize = a[5].parse().unwrap();
            let mut v = tof(&parse_poly(&txt).unwrap()); let r0 = rho(&v); for p in v.iter_mut() { *p *= 100.0 / r0; }
            let qual = |w: &[DVec2]| -> Option<(Vec<DVec2>, f64, usize)> {
                let e = parse_poly(&to_text(w)).ok()?; if !is_simple(&e) { return None }
                let (c, _, nfam) = cyclic(&e); if nfam > 0 || c.is_empty() { return None }
                let wf = tof(&e); let r = rho(&wf);
                Some((wf, c.iter().map(|x| f(&x.1).sqrt() / r).fold(0.0, f64::max), c.iter().filter(|x| f(&x.1).sqrt() >= r).count())) };
            let t0 = Instant::now();
            let (vv, mut cur, mut nl0) = qual(&v).expect("seed fails exact qualification"); v = vv; let start = cur;
            println!("start: exact F {cur:.6} (float rho)  m-large {nl0}  [{:.0}s]", t0.elapsed().as_secs_f64());
            let (mut fcur, mut w) = (ffloat(&v).0, v.clone()); let mut pend = 0; let sig = 0.5; let (mut ck, mut ckok) = (0, 0);
            while t0.elapsed().as_secs_f64() < secs {
                let mut x = w.clone(); let n = x.len(); let sc = sig * [0.2, 1.0, 4.0][(rng.u() * 3.0) as usize % 3];
                match (rng.u() * 3.0) as usize { 0 | 1 => { let i = (rng.u() * n as f64) as usize % n; x[i] += DVec2::new(rng.n(), rng.n()) * sc; }
                    _ => { let i = (rng.u() * n as f64) as usize % n; let d = DVec2::new(rng.n(), rng.n()) * sc; for j in 0..n { let o = ((j + n - i) % n).min((i + n - j) % n) as f64; x[j] += d * (-(o * o) / 4.0).exp(); } } }
                let Ok(e) = parse_poly(&to_text(&x)) else { continue }; if !is_simple(&e) { continue }
                let ff = ffloat(&x).0; if !(ff < fcur) { continue } fcur = ff; w = x; pend += 1;
                if pend >= k { ck += 1; pend = 0;
                    match qual(&w) { Some((wf, fm, nl)) if fm < cur => { cur = fm; nl0 = nl; v = wf; ckok += 1; std::fs::write(out, to_text(&v) + "\n").unwrap();
                            println!("checkpoint {ck}: ACCEPT exact F {cur:.6} m-large {nl}  [{:.0}s]", t0.elapsed().as_secs_f64()); }
                        r => { println!("checkpoint {ck}: ROLLBACK (exact {})  [{:.0}s]", r.map_or("fails qualification".into(), |x| format!("F {:.6}", x.1)), t0.elapsed().as_secs_f64()); w = v.clone(); fcur = ffloat(&v).0; } } }
            }
            println!("CSEARCH\t{}\tstart F {start:.6}\tbest F {cur:.6} (exact squares, float rho: unconfirmed)\tm-large {nl0}\tcheckpoints {ck} accepted {ckok}\t-> {out}", a[1]);
        }

        "scan" => { // float F of every polygon in LISTFILE
            let list = std::fs::read_to_string(&a[1]).unwrap(); let mut out = String::new();
            let mut seen = std::collections::HashSet::new();
            for path in list.lines() {
                let txt = read(path); if !seen.insert(txt.clone()) { continue }
                let Ok(e) = parse_poly(&txt) else { continue }; if e.len() > 120 || !is_simple(&e) { continue }
                let v = tof(&e); let (fm, nl, nc, s, r) = ffloat(&v);
                out += &format!("{path}\tn {}\tF {fm:.6}\tmlarge {nl}\tcyclic {nc}\tS/rho {s:.6}\trho {r:.6}\t(float, unconfirmed)\n", v.len());
            }
            std::fs::write(&a[2], out).unwrap();
        }
        "cert" => {
            let mut eps = exact::parse_q("1/1000000").unwrap(); let mut files = vec![];
            let mut i = 1; while i < a.len() { if a[i] == "--eps" { eps = exact::parse_q(&a[i + 1]).unwrap(); i += 2 } else { files.push(a[i].clone()); i += 1 } }
            for p in files { let t0 = Instant::now();
                match certify(&parse_poly(&read(&p)).unwrap(), &eps) {
                    Ok(c) => println!("CERT\t{p}\tn {}\trho_lo {:.6}\tsquares {} families {} cyclic {}\tF in [{:.6}, {:.6}]\tm-large {} undecided {}\tS/rho_lo {:.6}\t{}\tbest: {}\t{:.1}s",
                        c.n, c.rho_lo, c.nsq, c.nfam, c.ncyc, c.f_lo, c.f_hi, c.nlarge, c.nund, c.s_rho, c.status, c.best, t0.elapsed().as_secs_f64()),
                    Err(e) => println!("CERT\t{p}\tERROR {e}") } }
        }
        "gen" => {
            let d = &a[1]; let w = |n: &str, s: String| std::fs::write(format!("{d}/{n}.poly"), s + "\n").unwrap();
            w("P100", family("data/rooms13.txt", 100)); w("H100", family("data/hub16.txt", 100));
            for (nm, s, e, n) in [("lobeS", 160, 100, 100), ("lobeE", 100, 160, 100), ("lobeN", 100, 100, 160), ("lobeS2", 250, 100, 100), ("small2", 100, 70, 70), ("small1", 100, 100, 70)] { w(nm, hub(s, e, n)); }
            // (c) near-circle 48-gon of radius 1000 with 4 inward slits at the corners of the inscribed square
            //     plus a neck: a second, smaller disc attached by a corridor (keeps G small).
            for (nm, l, k) in [("slit4_400", 400.0, 4usize), ("slit4_700", 700.0, 4), ("slit8_500", 500.0, 8)] {
                let n = 48usize; let mut v = vec![];
                for i in 0..n { let t = std::f64::consts::TAU * (i as f64 + 0.5) / n as f64; v.push(DVec2::new(1000.0 * t.cos(), 1000.0 * t.sin()));
                    if i % (n / k) == n / k - 1 { let tt = std::f64::consts::TAU * (i as f64 + 1.0) / n as f64; let (c, s) = (tt.cos(), tt.sin()); let r0 = 1000.0 * (std::f64::consts::PI / n as f64).cos();
                        let pt = |r: f64, o: f64| DVec2::new(r * c - o * s, r * s + o * c); v.push(pt(r0, -8.0)); v.push(pt(r0 - l, 0.0)); v.push(pt(r0, 8.0)); } }
                w(nm, to_text(&v)); }
            // (b) finger: a square room 200x200 with a finger 30 wide, 150 long, and a dovetail at its end
            w("finger", "0,0;200,0;200,200;115,200;115,350;140,380;60,380;85,350;85,200;0,200".into());
            w("dumbbell_finger", "0,0;200,0;200,90;260,90;260,0;400,0;400,200;260,200;260,110;200,110;200,200;115,200;115,330;135,360;65,360;85,330;85,200;0,200".into());
        }
        "search" => {
            let txt = read(&a[1]); let mut rng = Rng(a[2].parse::<u64>().unwrap() * 2654435761 + 977);
            let secs: f64 = a[3].parse().unwrap(); let out = &a[4];
            let e0 = parse_poly(&txt).unwrap(); assert!(is_simple(&e0), "seed not simple");
            let mut v = tof(&e0);
            // normalise: rho -> 100
            let r0 = rho(&v); for p in v.iter_mut() { *p *= 100.0 / r0; }
            // exact qualification + exact squares (float rho): returns F computed from the EXACT list
            let qual = |w: &[DVec2]| -> Option<(Vec<DVec2>, f64, usize)> {
                let e = parse_poly(&to_text(w)).ok()?; if !is_simple(&e) { return None }
                let (c, _, nfam) = cyclic(&e); if nfam > 0 || c.is_empty() { return None }
                let wf = tof(&e); let r = rho(&wf);
                let fm = c.iter().map(|x| f(&x.1).sqrt() / r).fold(0.0, f64::max);
                let nl = c.iter().filter(|x| f(&x.1).sqrt() >= r).count();
                Some((wf, fm, nl)) };
            let mut jit = 0; let first = loop { if let Some(x) = qual(&v) { break x } // seed in special position: jitter to general position
                jit += 1; assert!(jit < 50, "seed fails exact qualification"); for p in v.iter_mut() { *p += DVec2::new(rng.n(), rng.n()) * 0.05; } };
            if jit > 0 { println!("seed jittered {jit} times (noise 0.05 at rho 100) to remove sliding families"); }
            let (vv, mut cur, mut nl0) = first;
            v = vv; let start = cur; let t0 = Instant::now();
            let mut sig = 3.0; let (mut acc, mut tries, mut evals) = (0usize, 0usize, 0usize);
            std::fs::write(out, to_text(&v) + "\n").unwrap();
            while t0.elapsed().as_secs_f64() < secs {
                tries += 1;
                let mut w = v.clone(); let n = w.len();
                let sc = sig * [0.1, 1.0, 5.0][(rng.u() * 3.0) as usize % 3];
                match (rng.u() * 7.0) as usize {
                    0 | 1 => { let k = (rng.u() * n as f64) as usize % n; w[k] += DVec2::new(rng.n(), rng.n()) * sc; }
                    2 => { let k = (rng.u() * n as f64) as usize % n; let d = DVec2::new(rng.n(), rng.n()) * sc; let wd = 1.0 + rng.u() * 3.0;
                        for j in 0..n { let o = ((j + n - k) % n).min((k + n - j) % n) as f64; w[j] += d * (-(o * o) / (wd * wd)).exp(); } }
                    3 if n < 40 => { let k = (rng.u() * n as f64) as usize % n; let p = (w[k] + w[(k + 1) % n]) * 0.5 + DVec2::new(rng.n(), rng.n()) * sc; w.insert(k + 1, p); }
                    4 if n > 6 => { let k = (rng.u() * n as f64) as usize % n; w.remove(k); }
                    5 => { // scale a run of vertices (a lobe) about its centroid
                        let k = (rng.u() * n as f64) as usize % n; let len = 2 + (rng.u() * (n as f64 / 2.0)) as usize; let s = 1.0 + 0.05 * rng.n() * sig.min(10.0) / 3.0;
                        let idx: Vec<usize> = (0..len).map(|j| (k + j) % n).collect(); let c = idx.iter().map(|&j| w[j]).sum::<DVec2>() / len as f64;
                        for &j in &idx { w[j] = c + (w[j] - c) * s; } }
                    6 => { // tilt a run (a finger) about its first vertex
                        let k = (rng.u() * n as f64) as usize % n; let len = 2 + (rng.u() * (n as f64 / 3.0)) as usize; let th = 0.03 * rng.n();
                        let o = w[k]; let (c, s) = (th.cos(), th.sin());
                        for j in 1..len { let i = (k + j) % n; let d = w[i] - o; w[i] = o + DVec2::new(c * d.x - s * d.y, s * d.x + c * d.y); } }
                    _ => continue,
                }
                // float pre-screen (proposal only)
                let (ff, _, nc, _, _) = ffloat(&w); if nc == 0 || !(ff < cur + 1e-9) { if tries % 300 == 0 { if acc < 3 { sig = (sig * 0.7).max(0.01) } else { sig = (sig * 1.3).min(30.0) } acc = 0 } continue }
                evals += 1;
                let Some((wf, fm, nl)) = qual(&w) else { continue };
                if fm < cur { cur = fm; nl0 = nl; v = wf; acc += 1; std::fs::write(out, to_text(&v) + "\n").unwrap(); }
            }
            println!("SEARCH\t{}\tseed {}\tstart F {:.6}\tbest F {:.6} (exact squares, float rho: unconfirmed)\tm-large(float rho) {}\tn {}\ttries {} exact evals {}\t-> {}", a[1], a[2], start, cur, nl0, v.len(), tries, evals, out);
        }
        _ => panic!("mode"),
    }
    let _ = qi(0);
}
