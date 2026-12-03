//! Referee check: m-large cyclic squares.  EXACT (rational); rho by exact::enclose_rho.
//! For each cyclic square with corners y0..y3 in boundary order and each i:
//!   T_i = boundary arc from y_i forward through the other corners to y_{i+3}, G_i = the other arc,
//!   m_i = (y_i + y_{i+3}) / 2,  FT_i = max_{x in T_i} |x - m_i|^2,  FG_i likewise over G_i
//! (maximum over a polygonal arc: at an interior polygon vertex of the arc or at an end, side^2/4).
//! mu = min_i FT_i.  The square is m-large at rho iff mu >= rho^2.
//!   mlarge "<poly>" [name]
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Zero};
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
/// largest squared distance from `from` to a polygon vertex strictly inside the forward arc a -> b
fn qarc(v: &[Pt], a: &(usize, Q), b: &(usize, Q), from: &Pt) -> Q {
    let n = v.len(); let (ka, kb) = (qkey(a, a, n), qkey(a, b, n)); let mut m = Q::zero();
    for w in 0..n { let kw = qkey(a, &(w, Q::zero()), n); if kw > ka && kw < kb { m = m.max(qd2(&v[w], from)) } }
    m
}
/// (side2, mu, list of (FT_i, FG_i)) for every cyclic square
fn cyclic(v: &[Pt]) -> (Vec<(Q, Q, Vec<(Q, Q)>)>, usize, usize) {
    let n = v.len(); let res = exact::inscribed_squares(v); let mut out = vec![];
    for s in &res.squares {
        let p: Vec<(usize, Q)> = (0..4).map(|j| qpos(v, &s.corners[j], s.edges[j])).collect();
        let mut order = vec![1usize, 2, 3];
        order.sort_by(|&a, &b| qkey(&p[0], &p[a], n).cmp(&qkey(&p[0], &p[b], n)));
        let y: [usize; 4] = if order == [1, 2, 3] { [0, 1, 2, 3] } else if order == [3, 2, 1] { [0, 3, 2, 1] } else { continue };
        let h = &s.side2 / Q::from_integer(4.into());
        let mut l = vec![]; let mut mu: Option<Q> = None;
        for i in 0..4 { let (a, b) = (y[i], y[(i + 3) % 4]);
            let m = ((&s.corners[a].0 + &s.corners[b].0) / Q::from_integer(2.into()), (&s.corners[a].1 + &s.corners[b].1) / Q::from_integer(2.into()));
            let ft = qarc(v, &p[a], &p[b], &m).max(h.clone());
            let fg = qarc(v, &p[b], &p[a], &m).max(h.clone());
            mu = Some(match mu { Some(x) => x.min(ft.clone()), None => ft.clone() });
            l.push((ft, fg)); }
        out.push((s.side2.clone(), mu.unwrap(), l));
    }
    (out, res.squares.len(), res.families.len())
}
fn main() {
    // validation: 3-4-5 triangle, square in the right angle: side^2 144/49, FT = 820/49, 484/49, 369/49, 628/49 (by hand), mu = 369/49
    let t = exact::parse_poly("0,0;4,0;0,3").unwrap();
    let (c, _, _) = cyclic(&t);
    let want = exact::parse_q("369/49").unwrap(); let s2 = exact::parse_q("144/49").unwrap();
    let got = c.iter().find(|x| x.0 == s2).map(|x| x.1.clone());
    let mut fts: Vec<Q> = c.iter().find(|x| x.0 == s2).map(|x| x.2.iter().map(|y| y.0.clone()).collect()).unwrap_or_default(); fts.sort();
    let wl: Vec<Q> = ["369/49", "484/49", "628/49", "820/49"].iter().map(|s| exact::parse_q(s).unwrap()).collect();
    let ok = got.as_ref() == Some(&want) && fts == wl && c.len() == 2;
    println!("validation: mlarge, 3-4-5 triangle, square in the right angle: expected mu^2 369/49, FT^2 369/49 484/49 628/49 820/49, 2 cyclic squares; got mu^2 {:?}, {} cyclic: {}", got.map(|x| x.to_string()), c.len(), if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1) }
    let a: Vec<String> = std::env::args().skip(1).collect();
    let v = exact::parse_poly(&a[0]).expect("polygon"); let name = a.get(1).cloned().unwrap_or("polygon".into());
    if !exact::is_simple(&v) { println!("NOT SIMPLE"); return }
    let eps = exact::parse_q("1/1000000").unwrap();
    let lo2 = exact::enclose_rho(&v, &eps, 40_000_000).expect("rho");
    let e1 = Q::one() + &eps; let hi2 = &lo2 * &e1 * &e1;
    let st = |t2: &Q| if t2 >= &hi2 { 1 } else if t2 < &lo2 { -1 } else { 0 };
    let (c, nsq, nfam) = cyclic(&v);
    let rho = exact::f(&lo2).sqrt();
    let mut best = -1; let mut bestmu = 0.0f64; let mut qfail = 0;
    for (k, (s2, mu, l)) in c.iter().enumerate() {
        let s = st(mu); if s > best { best = s } bestmu = bestmu.max(exact::f(mu).sqrt() / rho);
        let gmax = l.iter().map(|x| x.1.clone()).fold(Q::zero(), |a, b| a.max(b));
        // Lemma Q'(1): side < sqrt2 rho  =>  some G_i leaves B(m_i, rho)
        let two = Q::from_integer(2.into());
        if s2 < &(&two * &lo2) && gmax < lo2 { qfail += 1 }
        println!("  #{k} side/rho {:.6}  mu/rho {:.6} ({})  max_i FG_i/rho {:.6}  FT/rho {:?}", exact::f(s2).sqrt() / rho, exact::f(mu).sqrt() / rho,
            match s { 1 => "m-LARGE", -1 => "not", _ => "UNDECIDED" }, exact::f(&gmax).sqrt() / rho, l.iter().map(|x| (exact::f(&x.0).sqrt() / rho * 1e4).round() / 1e4).collect::<Vec<_>>());
    }
    println!("MROW\t{name}\tn {}\trho_lo {:.9}\tsquares {nsq}\tfamilies {nfam}\tcyclic {}\tbest mu/rho {:.6}\tm-large square: {}\tLemma Q'(1) violations: {qfail}", v.len(), rho, c.len(), bestmu,
        match best { 1 => "YES (proved)", 0 => "UNDECIDED", _ => if nfam == 0 { "NO (proved, list complete)" } else { "none found (families: list incomplete)" } });
}
