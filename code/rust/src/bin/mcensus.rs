//! Census of m-large squares (paper C, Definition mid:mlarge), EXACT.
//!
//! For a simple polygon with a complete list of inscribed squares (no sliding family):
//!  * a square is cyclic if its corners, in their order along the polygon, are in the cyclic
//!    order of the square (either sense); y_0..y_3 = the corners in the order of the vertex list;
//!  * type (paper gap_m06_law, Section "The law by type"): eps = sign det(x_2 - x_1, x_3 - x_2)
//!    for the corners x_1..x_4 in the order of the vertex list, o = sign of the area (the vertex
//!    order is the positive direction iff o = +1); type I iff eps = o, type III otherwise;
//!  * T_i = the arc from y_i through the two other corners to y_{i-1}, m_i = (y_i + y_{i-1})/2,
//!    FT_i = mrad(T_i)^2 = max(|y_i - y_{i-1}|^2 / 4, max over polygon corners strictly inside T_i
//!    of |v - m_i|^2) (the farthest point of a polygonal arc from m is a corner or an end);
//!  * m-large at rho iff min_i FT_i >= rho^2.  rho^2 is enclosed in [lo2, hi2] (exact::enclose_rho):
//!    min FT >= hi2: m-large PROVED; < lo2: not m-large PROVED; otherwise UNDECIDED (retried
//!    with a finer enclosure).
//! Counts are exact.  The flag "G > (2/sqrt5) rho" is read from results/refined/library.txt
//! (PROVED enclosures of that run: 0 no, 1 yes ... see below), not recomputed.
//!
//!   mcensus --list FILE [--library results/refined/library.txt] [--threads N] [--max-n 40]
//! Validation first; exit code 1 if it fails.  One ROW per polygon, then the summary.
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, area2, parse_poly, Pt, Q};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn qq(n: i64) -> Q { Q::from_integer(n.into()) }
fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn qd2(a: &Pt, b: &Pt) -> Q { let d = qsub(a, b); qdot(&d, &d) }
/// position of a point on edge e as (edge, t in [0, 1)); t = 1 is the next vertex.
fn qpos(v: &[Pt], c: &Pt, e: usize) -> (usize, Q) {
    let n = v.len(); let d = qsub(&v[(e + 1) % n], &v[e]);
    let t = qdot(&qsub(c, &v[e]), &d) / qdot(&d, &d);
    if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t) }
}
/// key of position p measured forward from position a (a itself has key (0, t_a)).
fn qkey(a: &(usize, Q), p: &(usize, Q), n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
/// largest squared distance from `from` to a polygon corner strictly inside the forward arc a -> b
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len(); let (ka, kb) = (qkey(a, a, n), qkey(a, b, n)); let mut m = Q::zero();
    for w in 0..n { let kw = qkey(a, &(w, Q::zero()), n); if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) } }
    m
}

struct Cyc { side2: Q, ft: [Q; 4], mu: Q, type1: bool }

/// The cyclic squares (exact), the number of squares and of families.
fn cyclic(v: &[Pt]) -> (Vec<Cyc>, usize, usize) {
    let n = v.len(); let res = inscribed_squares(v); let mut out = vec![];
    let o = area2(v).is_positive();
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let x: Vec<&Pt> = y.iter().map(|&k| &s.corners[k]).collect();
        let (d1, d2) = (qsub(x[1], x[0]), qsub(x[2], x[1]));
        let det = &d1.0 * &d2.1 - &d1.1 * &d2.0;
        let type1 = det.is_positive() == o;
        let h = &s.side2 / qq(4);
        let mut ft: [Q; 4] = Default::default();
        for i in 0..4 {
            let (a, b) = (y[i], y[(i + 3) % 4]);
            let m = ((&s.corners[a].0 + &s.corners[b].0) / qq(2), (&s.corners[a].1 + &s.corners[b].1) / qq(2));
            ft[i] = qarc(v, &p[a], &p[b], &m).max(h.clone());
        }
        let mu = ft.iter().min().unwrap().clone();
        out.push(Cyc { side2: s.side2.clone(), ft, mu, type1 });
    }
    (out, res.squares.len(), res.families.len())
}

/// +1 m-large, -1 not, 0 undecided
fn status(mu: &Q, lo2: &Q, hi2: &Q) -> i32 { if mu >= hi2 { 1 } else if mu < lo2 { -1 } else { 0 } }

#[derive(Clone, Default)]
struct Row { name: String, n: usize, verdict: String, nsq: usize, n1: usize, n3: usize, m1: usize, m3: usize, und: usize, small: String }

fn census(v: &[Pt], name: &str, max_n: usize) -> Row {
    let mut r = Row { name: name.into(), n: v.len(), ..Default::default() };
    if v.len() > max_n { r.verdict = "SKIP_N".into(); return r }
    if !is_simple(v) { r.verdict = "NOTSIMPLE".into(); return r }
    let (c, nsq, nfam) = cyclic(v);
    r.nsq = nsq;
    if nfam > 0 { r.verdict = "INCOMPLETE".into(); return r }
    let stages = [(1_000i64, 4_000_000usize), (1_000_000, 40_000_000), (1_000_000_000, 200_000_000)];
    for (round, (den, cells)) in stages.iter().enumerate() {
        let eps = Q::new(1.into(), (*den).into());
        let lo2 = match enclose_rho(v, &eps, *cells) { Ok(x) => x, Err(_) => { r.verdict = "RHO_UNDECIDED".into(); return r } };
        let e1 = Q::one() + &eps; let hi2 = &lo2 * &e1 * &e1;
        let (mut n1, mut n3, mut m1, mut m3, mut und) = (0, 0, 0, 0, 0);
        for s in &c {
            if s.type1 { n1 += 1 } else { n3 += 1 }
            match status(&s.mu, &lo2, &hi2) { 1 => if s.type1 { m1 += 1 } else { m3 += 1 }, 0 => und += 1, _ => {} }
        }
        r.n1 = n1; r.n3 = n3; r.m1 = m1; r.m3 = m3; r.und = und;
        if und == 0 || round == 2 { break }
    }
    r.verdict = if r.und > 0 { "UNDECIDED".into() } else { "OK".into() };
    r
}

fn validation() {
    use doorways::selfcheck::{poly, rat, Checks, BOWTIE, TRI131415, TRI345, UNIT};
    let mut c = Checks::new("mcensus");
    c.library();
    // 3-4-5, square in the right angle, corners p1 = (0,0), p2 = (12/7,0), p3 = (12/7,12/7),
    // p4 = (0,12/7) in the order of the vertex list.  By hand:
    //   side p4 p1, m = (0, 6/7):  T through (4,0), (0,3): |(4,0) - m|^2 = 16 + 36/49 = 820/49
    //   side p1 p2, m = (6/7, 0):  T through (4,0), (0,3): (22/7)^2 = 484/49 (vs 477/49)
    //   side p2 p3, m = (12/7, 6/7): T through (0,3), (0,0): 144/49 + 225/49 = 369/49
    //   side p3 p4, m = (6/7, 12/7): T through (0,0), (4,0): 484/49 + 144/49 = 628/49
    // mu = 369/49 > 1 = rho^2: m-large.  Corners in list order go counterclockwise round the
    // square and the list is counterclockwise: type I.
    let want: Vec<Q> = [369, 484, 628, 820].iter().map(|&k| rat(k, 49)).collect();
    let s2 = rat(144, 49);
    let chk = |c: &mut Checks, nm: &str, txt: &str| {
        let (cy, _, _) = cyclic(&poly(txt));
        let sq = cy.iter().find(|s| s.side2 == s2);
        let (got, ty) = match sq { Some(s) => { let mut l = s.ft.to_vec(); l.sort(); (l, s.type1) } None => (vec![], false) };
        c.case(nm, "FT 369/49 484/49 628/49 820/49, type I", &format!("FT {}, type {}", got.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), if ty { "I" } else { "III" }), got == want && ty);
    };
    chk(&mut c, "3-4-5 counterclockwise, square in the right angle (by hand)", TRI345);
    // the same triangle listed clockwise: same arcs, same type (the type refers to the positive direction)
    chk(&mut c, "3-4-5 listed clockwise 0,0;0,3;4,0 (same square, same type I)", "0,0;0,3;4,0");
    // mirror image x -> -x listed clockwise: a reflection reverses both senses: type I
    chk(&mut c, "mirror image of 3-4-5, 0,0;-4,0;0,3 (clockwise list; type I)", "0,0;-4,0;0,3");
    // 13-14-15 (acute): exactly 3 squares, one on each side (library case).  Each has two corners on
    // its side, in the order of the list, then one on the next side and one on the previous side:
    // the corners in list order go counterclockwise round the square, the list is counterclockwise:
    // 3 cyclic squares, all of type I.  (The 3-4-5 triangle has sliding families: excluded.)
    let r = census(&poly(TRI131415), "13-14-15", 40);
    c.case("census of 13-14-15 (3 cyclic squares, all type I)", "verdict OK, type I 3, type III 0", &format!("verdict {}, type I {}, type III {}", r.verdict, r.n1, r.n3), r.verdict == "OK" && r.n1 == 3 && r.n3 == 0);
    // NEGATIVE: the comparison direction and the undecided band
    let mu = rat(369, 49);
    c.case("NEGATIVE status with rho^2 = 10 > mu = 369/49 (must be: not m-large)", "-1", &status(&mu, &rat(10, 1), &rat(11, 1)).to_string(), status(&mu, &rat(10, 1), &rat(11, 1)) == -1);
    c.case("NEGATIVE status with mu = 369/49 inside [lo2, hi2] = [369/49, 370/49] (must be undecided)", "0", &status(&mu, &mu, &rat(370, 49)).to_string(), status(&mu, &mu, &rat(370, 49)) == 0);
    let r = census(&poly(UNIT), "unit", 40);
    c.case("NEGATIVE unit square (sliding families: list incomplete, must be excluded)", "INCOMPLETE", &r.verdict, r.verdict == "INCOMPLETE");
    let r = census(&poly(BOWTIE), "bowtie", 40);
    c.case("NEGATIVE bow-tie (not simple, must be refused)", "NOTSIMPLE", &r.verdict, r.verdict == "NOTSIMPLE");
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut list, mut lib, mut threads, mut max_n) = (None, String::from("results/refined/library.txt"), 1usize, 40usize);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--list" => { list = Some(args[i + 1].clone()); i += 1 }
            "--library" => { lib = args[i + 1].clone(); i += 1 }
            "--threads" => { threads = args[i + 1].parse().map_err(|_| "threads")?; i += 1 }
            "--max-n" => { max_n = args[i + 1].parse().map_err(|_| "max-n")?; i += 1 }
            o => return Err(format!("unknown argument {o}")),
        }
        i += 1;
    }
    validation();
    // flag G > (2/sqrt5) rho from the earlier certified run: last entry of the verdict list,
    // "small: G <= (2/sqrt5) rho, 1 yes, 0 no, 2 undecided"
    let mut small: HashMap<String, String> = HashMap::new();
    if let Ok(t) = std::fs::read_to_string(&lib) {
        for l in t.lines().filter(|l| l.starts_with("ROW\t")) {
            let c: Vec<&str> = l.split('\t').collect();
            if let Some(fl) = c.last().and_then(|x| x.trim_end_matches(']').rsplit(',').next()) {
                small.insert(c[1].to_string(), match fl.trim() { "1" => "below", "0" => "above", _ => "threshold-undecided" }.to_string());
            }
        }
    }
    let text = std::fs::read_to_string(list.ok_or("usage: mcensus --list FILE")?).map_err(|e| e.to_string())?;
    let mut seen: HashSet<String> = HashSet::new();
    let mut jobs: Vec<(String, Vec<Pt>)> = vec![];
    let (mut dup, mut unparsable) = (0, 0);
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let b = std::fs::read_to_string(l).map_err(|e| format!("{l}: {e}"))?;
        let Some(p) = b.lines().find(|x| !x.trim().is_empty() && !x.starts_with('#')) else { unparsable += 1; continue };
        match parse_poly(p) {
            Ok(v) => { let key = v.iter().map(|x| format!("{},{}", x.0, x.1)).collect::<Vec<_>>().join(";"); if !seen.insert(key) { dup += 1; continue } jobs.push((l.to_string(), v)) }
            Err(_) => unparsable += 1,
        }
    }
    println!("mcensus: {} distinct polygons ({dup} duplicates of an earlier vertex list dropped, {unparsable} unparsable), max n {max_n}, threads {threads}", jobs.len());
    println!("# ROW name n verdict squares cyclic_I cyclic_III mlarge_I mlarge_III undecided G_vs_threshold");
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let rows = Arc::new(Mutex::new(Vec::<Row>::new()));
    let small = Arc::new(small);
    let hs: Vec<_> = (0..threads).map(|_| { let (jobs, next, rows, small) = (jobs.clone(), next.clone(), rows.clone(), small.clone()); std::thread::spawn(move || loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= jobs.len() { break }
        let (nm, v) = &jobs[k];
        let t0 = std::time::Instant::now();
        eprintln!("START\t{nm}");
        let mut r = census(v, nm, max_n);
        let secs = t0.elapsed().as_secs_f64();
        r.small = small.get(nm).cloned().unwrap_or_else(|| "unknown".into());
        let mut g = rows.lock().unwrap();
        println!("ROW\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.1}s", r.name, r.n, r.verdict, r.nsq, r.n1, r.n3, r.m1, r.m3, r.und, r.small, secs);
        g.push(r);
    }) }).collect();
    for h in hs { h.join().map_err(|_| "thread panicked")?; }
    let rows = rows.lock().unwrap();
    // summary (exact counts)
    let mut vc: BTreeMap<String, usize> = BTreeMap::new();
    for r in rows.iter() { *vc.entry(r.verdict.clone()).or_default() += 1; }
    println!("SUMMARY verdicts: {:?}", vc);
    for grp in ["below", "above", "threshold-undecided", "unknown", "ALL"] {
        let rs: Vec<&Row> = rows.iter().filter(|r| r.verdict == "OK" && (grp == "ALL" || r.small == grp)).collect();
        let und = rows.iter().filter(|r| r.verdict == "UNDECIDED" && (grp == "ALL" || r.small == grp)).count();
        let mut dm: BTreeMap<usize, usize> = BTreeMap::new();
        let mut d1: BTreeMap<usize, usize> = BTreeMap::new();
        let mut d3: BTreeMap<usize, usize> = BTreeMap::new();
        let mut nn1: BTreeMap<String, usize> = BTreeMap::new();
        for r in &rs { *dm.entry(r.m1 + r.m3).or_default() += 1; *d1.entry(r.m1).or_default() += 1; *d3.entry(r.m3).or_default() += 1;
            *nn1.entry(format!("N_I {} N_III {}", if r.n1 % 2 == 1 { "odd" } else { "even" }, if r.n3 % 2 == 1 { "odd" } else { "even" })).or_default() += 1; }
        let odd = rs.iter().filter(|r| (r.m1 + r.m3) % 2 == 1).count();
        println!("SUMMARY [{grp}] decided {} (undecided {und}): M distribution {:?}; M odd {odd}, M even {}; M_I distribution {:?}; M_III distribution {:?}; cyclic-square parities {:?}",
            rs.len(), dm, rs.len() - odd, d1, d3, nn1);
    }
    for r in rows.iter().filter(|r| r.verdict == "OK" && r.m1 + r.m3 == 0) { println!("M=0\t{}\t{}\tcyclic {} + {}\t{}", r.name, r.n, r.n1, r.n3, r.small); }
    for r in rows.iter().filter(|r| r.verdict == "OK" && (r.m1 + r.m3) % 2 == 0) { println!("M_EVEN\t{}\tn {}\tM_I {} M_III {}\tcyclic {} + {}\t{}", r.name, r.n, r.m1, r.m3, r.n1, r.n3, r.small); }
    for r in rows.iter().filter(|r| r.verdict == "UNDECIDED") { println!("UNDEC\t{}\tn {}\tM_I {} M_III {} undecided {}\t{}", r.name, r.n, r.m1, r.m3, r.und, r.small); }
    Ok(())
}

fn main() { if let Err(e) = run() { println!("ERROR {e}"); std::process::exit(1); } }
