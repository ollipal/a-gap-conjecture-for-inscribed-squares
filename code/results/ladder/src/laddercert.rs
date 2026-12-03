// laddercert: exact certificates that markings of inscribed squares of a rational polygon lie in
// a component of the fat set Phi that reaches the top of the cylinder of pairs.
// (Note moonshot-ladders-size.md, Theorem T and Proposition N.)
//
// All decisions are exact (integer arithmetic on scaled coordinates, BigInt; rational arithmetic
// for the squares).  Floating point is used for display only.  What the program cannot certify it
// reports as NOT CERTIFIED; it never decides that a pair is NOT fat or NOT connected to the top.
//
// Definitions.  Polygon v_0..v_{n-1}, positively oriented; side i = [v_i, v_{i+1}].  A pair is
// (p, q), p != q; its forward arc runs from p in the positive direction to q; d = |p - q|.
//   fat:  w(A) > d,  E(A) > sqrt2 d,  F(A) > (sqrt5/2) d      (A the forward arc; w width,
//         E = min(max |x - p|, max |x - q|), F = max |x - m|, m the chord midpoint).
// Cells.  Each side is cut into M equal pieces; a cell is (piece of side i) x (piece of side j),
// p in the first, q in the second.  For a cell let V be the set of vertices v_{i+1}, ..., v_j
// (cyclically; all n vertices if i = j and the piece of q is before the piece of p).  V lies on
// the forward arc of every pair of the cell.  Let D2 = max |p - q|^2 over the cell (attained at
// one of the four corner pairs, |p - q|^2 being convex in the two parameters).
// SUFFICIENT TEST (cell certified fat) :
//   (w)  width(V)^2 > D2;
//   (pF) some z in V with  50 dist(z, piece of p)^2 > 131 D2   [then |z - p| > 1.6186 d, so
//        |z - m| >= |z - p| - d/2 > 1.1186 d > (sqrt5/2) d  and  |z - p| > sqrt2 d];
//   (q)  some z' in V with  dist(z', piece of q)^2 > 2 D2.
// Then every pair (p, q), p != q, of the closed cell is fat.
// Two closed cells that have a common pair are in one component of Phi if both are certified.
// A certified cell (piece u of side i) x (piece u-1 of side i) [or the piece before, across the
// vertex v_i] contains pairs whose backward arc is arbitrarily short: a TOP cell.
// Output: for each cyclic inscribed square, how many of its four markings (p_i, p_{i-1}) lie in a
// certified cell that is joined to a TOP cell by a chain of certified cells.
//
//   laddercert --file PATH --m M [--glo2 NUM/DEN] [--validate-file common21b.poly]
use doorways::exact::{area2, inscribed_squares, is_simple, parse_poly, parse_q, Pt, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::VecDeque;

type Z = BigInt;
type P = (Z, Z);
fn zi(n: i64) -> Z { Z::from(n) }
fn sub(a: &P, b: &P) -> P { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &P, b: &P) -> Z { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &P, b: &P) -> Z { &a.0 * &b.1 - &a.1 * &b.0 }
fn n2(a: &P) -> Z { dot(a, a) }
fn d2(a: &P, b: &P) -> Z { n2(&sub(a, b)) }
/// squared distance from z to the segment ab, as a fraction (num, den), den > 0; a != b
fn ps2(z: &P, a: &P, b: &P) -> (Z, Z) {
    let ab = sub(b, a); let az = sub(z, a);
    let u = dot(&az, &ab); let l = n2(&ab);
    if !u.is_positive() { (n2(&az), Z::one()) } else if u >= l { (d2(z, b), Z::one()) } else { let c = cross(&az, &ab); (&c * &c, l) }
}
/// convex hull (Andrew), exact; returns hull vertices counter-clockwise without repetition
fn hull(pts: &[P]) -> Vec<P> {
    let mut p: Vec<P> = pts.to_vec();
    p.sort(); p.dedup();
    if p.len() < 3 { return p; }
    let mut h: Vec<P> = Vec::new();
    for pass in 0..2 {
        let start = h.len();
        let it: Box<dyn Iterator<Item = &P>> = if pass == 0 { Box::new(p.iter()) } else { Box::new(p.iter().rev()) };
        for q in it {
            while h.len() >= start + 2 && !cross(&sub(&h[h.len() - 1], &h[h.len() - 2]), &sub(q, &h[h.len() - 1])).is_positive() { h.pop(); }
            h.push(q.clone());
        }
        h.pop();
    }
    h
}
/// squared width of a finite point set as a fraction (num, den); (0,1) if the hull is degenerate
fn width2(pts: &[P]) -> (Z, Z) {
    let h = hull(pts);
    if h.len() < 3 { return (Z::zero(), Z::one()); }
    let mut best: Option<(Z, Z)> = None;
    for i in 0..h.len() {
        let a = &h[i]; let b = &h[(i + 1) % h.len()];
        let e = sub(b, a); let l = n2(&e);
        let mut mx = Z::zero();
        for z in &h { let c = cross(&e, &sub(z, a)); let c2 = &c * &c; if c2 > mx { mx = c2; } }
        let better = match &best { None => true, Some((bn, bd)) => &mx * bd < bn * &l };
        if better { best = Some((mx, l)); }
    }
    best.unwrap()
}
fn gt(a: &(Z, Z), b: &Z) -> bool { a.0 > b * &a.1 } // a > b, a a fraction with positive denominator

struct Poly { n: usize, m: usize, v: Vec<P>, /* sub-division points: pt[i][u], u = 0..=m */ pt: Vec<Vec<P>>, w2: Vec<Vec<(Z, Z)>> }

/// vertex indices of V(i, j, wrap): v_{i+1}, ..., v_j cyclically; all n if wrap
fn vset(n: usize, i: usize, j: usize, wrap: bool) -> Vec<usize> {
    let mut out = vec![];
    if i == j && !wrap { return out; }
    let mut k = (i + 1) % n;
    loop { out.push(k); if k == j { break; } k = (k + 1) % n; }
    out
}
impl Poly {
    fn new(q: &[Pt], m: usize) -> Poly {
        let n = q.len();
        let mut l = Z::one();
        for p in q { l = l.lcm(p.0.denom()); l = l.lcm(p.1.denom()); }
        let sc = &l * zi(m as i64);
        let toz = |x: &Q| -> Z { let y = x * Q::from_integer(sc.clone()); assert!(y.is_integer()); y.to_integer() };
        let v: Vec<P> = q.iter().map(|p| (toz(&p.0), toz(&p.1))).collect();
        let mut pt = vec![];
        for i in 0..n {
            let (a, b) = (&v[i], &v[(i + 1) % n]);
            let mut row = vec![];
            for u in 0..=m {
                // a + (u/m)(b - a): exact because the coordinates are multiples of m
                let f = |x: &Z, y: &Z| -> Z { let t = (y - x) * zi(u as i64); assert!((&t % zi(m as i64)).is_zero()); x + t / zi(m as i64) };
                row.push((f(&a.0, &b.0), f(&a.1, &b.1)));
            }
            pt.push(row);
        }
        // widths of the vertex sets V(i, j); index j = i means the wrap set (all vertices)
        let mut w2 = vec![vec![(Z::zero(), Z::one()); n]; n];
        for i in 0..n { for j in 0..n {
            let idx = vset(n, i, j, true);
            let pts: Vec<P> = idx.iter().map(|&k| v[k].clone()).collect();
            w2[i][j] = width2(&pts);
        }}
        Poly { n, m, v, pt, w2 }
    }
    /// global piece index of (side i, piece u)
    fn g(&self, i: usize, u: usize) -> usize { i * self.m + u }
    /// the sufficient test for the cell (piece gs of p) x (piece gt of q)
    fn cert(&self, gs: usize, gt_: usize) -> bool {
        let (n, m) = (self.n, self.m);
        let nm = n * m;
        if gs == gt_ { return false; }
        let (i, u, j, w) = (gs / m, gs % m, gt_ / m, gt_ % m);
        let wrap = i == j && w < u;
        if i == j && !wrap { return false; } // forward arc is a segment: never fat
        let _ = nm;
        let (p0, p1, q0, q1) = (&self.pt[i][u], &self.pt[i][u + 1], &self.pt[j][w], &self.pt[j][w + 1]);
        let mut dd = d2(p0, q0);
        for x in [d2(p0, q1), d2(p1, q0), d2(p1, q1)] { if x > dd { dd = x; } }
        if !gt(&self.w2[i][j], &dd) { return false; }
        let idx = vset(n, i, j, wrap);
        let lim_p = &dd * zi(131);
        let (mut okp, mut okq) = (false, false);
        for &k in &idx {
            let z = &self.v[k];
            if !okp { let (a, b) = ps2(z, p0, p1); if &a * zi(50) > &lim_p * &b { okp = true; } }
            if !okq { let (a, b) = ps2(z, q0, q1); if a > zi(2) * &dd * &b { okq = true; } }
            if okp && okq { return true; }
        }
        false
    }
    /// exact evaluation of the definition of fat at the pair (p, q) given as points with the
    /// vertex set of the forward arc (used for validation only)
    fn fat_exact(&self, p: &P, q: &P, idx: &[usize]) -> bool {
        if p == q { return false; }
        let d = d2(p, q);
        let mut arc: Vec<P> = vec![p.clone(), q.clone()];
        for &k in idx { arc.push(self.v[k].clone()); }
        let w = width2(&arc);
        if !gt(&w, &d) { return false; }
        // F: 4 |x - m|^2 = |2x - p - q|^2 > 5 d^2
        let s = (&p.0 + &q.0, &p.1 + &q.1);
        let fmax = arc.iter().map(|x| { let y = (zi(2) * &x.0 - &s.0, zi(2) * &x.1 - &s.1); n2(&y) }).max().unwrap();
        if !(fmax > zi(5) * &d) { return false; }
        let ep = arc.iter().map(|x| d2(x, p)).max().unwrap();
        let eq = arc.iter().map(|x| d2(x, q)).max().unwrap();
        let e = if ep < eq { ep } else { eq };
        e > zi(2) * &d
    }
}

struct Grid { nm: usize, cert: Vec<bool>, top: Vec<bool>, dist: Vec<i32>, par: Vec<u32> }
fn build(poly: &Poly) -> Grid {
    let nm = poly.n * poly.m;
    let mut cert = vec![false; nm * nm];
    for s in 0..nm { for t in 0..nm { cert[s * nm + t] = poly.cert(s, t); } }
    // TOP cells: t = s - 1 (cyclically): the corner (start of piece s, end of piece s-1) is p = q, approached with backward arc -> 0
    let mut top = vec![false; nm * nm];
    let mut dist = vec![-1i32; nm * nm];
    let mut par = vec![u32::MAX; nm * nm];
    let mut qu = VecDeque::new();
    for s in 0..nm { let t = (s + nm - 1) % nm; if cert[s * nm + t] { top[s * nm + t] = true; dist[s * nm + t] = 0; qu.push_back((s, t)); } }
    while let Some((s, t)) = qu.pop_front() {
        for ds in [nm - 1, 0, 1] { for dt in [nm - 1, 0, 1] {
            if ds == 0 && dt == 0 { continue; }
            let (s2, t2) = ((s + ds) % nm, (t + dt) % nm);
            if !cert[s2 * nm + t2] || dist[s2 * nm + t2] >= 0 { continue; }
            // two closed cells that touch only in a corner: the corner must be a pair (p != q).
            // corner parameters: p at the common end of pieces s, s2; q at the common end of t, t2.
            if ds != 0 && dt != 0 {
                let cp = if ds == 1 { (s + 1) % nm } else { s }; // boundary point index (start of piece cp)
                let cq = if dt == 1 { (t + 1) % nm } else { t };
                if cp == cq { continue; }
            }
            dist[s2 * nm + t2] = dist[s * nm + t] + 1; par[s2 * nm + t2] = (s * nm + t) as u32; qu.push_back((s2, t2));
        }}
    }
    Grid { nm, cert, top, dist, par }
}

fn qsub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn qdot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn fl(x: &Q) -> f64 { x.to_f64().unwrap_or(f64::NAN) }

struct SqRep { side2: Q, cyclic: bool, marks: [i32; 4], edges: [usize; 4], order: [usize; 4] }
/// for each square: cyclic?, and for each marking the least chain length to a TOP cell (-1: not certified)
fn squares(q: &[Pt], poly: &Poly, grid: &Grid) -> (Vec<SqRep>, usize) {
    let (n, m) = (poly.n, poly.m);
    let nm = n * m;
    let res = inscribed_squares(q);
    let mut out = vec![];
    for s in &res.squares {
        // position of each corner: (edge, t), global parameter edge + t
        let mut pos: Vec<(Q, usize)> = (0..4).map(|k| { let e = s.edges[k]; let a = &q[e]; let b = &q[(e + 1) % n]; let ab = qsub(b, a); let t = qdot(&qsub(&s.corners[k], a), &ab) / qdot(&ab, &ab); let g = Q::from_integer(zi(e as i64)) + t; let g = if g >= Q::from_integer(zi(n as i64)) { g - Q::from_integer(zi(n as i64)) } else { g }; (g, k) }).collect();
        pos.sort();
        let ord: Vec<usize> = pos.iter().map(|x| x.1).collect();
        let distinct = (0..4).all(|k| pos[k].0 != pos[(k + 1) % 4].0);
        let up = (0..4).all(|k| (ord[(k + 1) % 4] + 4 - ord[k]) % 4 == 1);
        let down = (0..4).all(|k| (ord[(k + 1) % 4] + 4 - ord[k]) % 4 == 3);
        let cyclic = distinct && (up || down);
        let mut marks = [-1i32; 4];
        if cyclic {
            for k in 0..4 {
                // marking at the k-th corner along the polygon: pair (p, q) = (pos[k], pos[k-1])
                let cells = |g: &Q| -> Vec<usize> {
                    let x = g * Q::from_integer(zi(m as i64));
                    let fl_ = x.floor().to_integer().to_usize().unwrap() % nm;
                    let mut c = vec![fl_];
                    if x.is_integer() { c.push((fl_ + nm - 1) % nm); }
                    c
                };
                let mut best = -1i32;
                for &cs in &cells(&pos[k].0) { for &ct in &cells(&pos[(k + 3) % 4].0) {
                    let d = grid.dist[cs * nm + ct];
                    if grid.cert[cs * nm + ct] && d >= 0 && (best < 0 || d < best) { best = d; }
                }}
                marks[k] = best;
            }
        }
        out.push(SqRep { side2: s.side2.clone(), cyclic, marks, edges: s.edges, order: [ord[0], ord[1], ord[2], ord[3]] });
    }
    (out, res.families.len())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let m: usize = get("--m").map_or(4, |s| s.parse().unwrap());
    let mut ok = true;
    let mut chk = |name: &str, got: bool| { println!("validation: {}: {}", name, if got { "PASS" } else { "FAIL" }); ok &= got; };
    // ---- validation: answers known independently ----
    let zp = |x: i64, y: i64| -> P { (zi(x), zi(y)) };
    chk("width^2 of the 2x2 square = 4", width2(&[zp(0, 0), zp(2, 0), zp(2, 2), zp(0, 2), zp(1, 1)]) == (zi(16), zi(4)) || { let w = width2(&[zp(0, 0), zp(2, 0), zp(2, 2), zp(0, 2), zp(1, 1)]); w.0 == zi(4) * &w.1 });
    chk("width^2 of the 3-4-5 triangle = 144/25 (least altitude)", { let w = width2(&[zp(0, 0), zp(4, 0), zp(4, 3)]); &w.0 * zi(25) == zi(144) * &w.1 });
    chk("NEGATIVE width^2 of three points on a line = 0", width2(&[zp(0, 0), zp(1, 1), zp(3, 3)]).0.is_zero());
    chk("point (3,4) to segment (0,0)-(10,0): d^2 = 16", { let v = ps2(&zp(3, 4), &zp(0, 0), &zp(10, 0)); v.0 == zi(16) * &v.1 });
    chk("point (-3,4) to segment (0,0)-(10,0): d^2 = 25 (end point)", { let v = ps2(&zp(-3, 4), &zp(0, 0), &zp(10, 0)); v.0 == zi(25) * &v.1 });
    {
        // the square polygon (0,0),(2,0),(2,2),(0,2): the arc of three sides from (2,0) to (0,0) has w = d,
        // F = (sqrt5/2) d, E = sqrt2 d exactly: NOT fat (all three inequalities are equalities)
        let sq: Vec<Pt> = parse_poly("0,0;2,0;2,2;0,2").unwrap();
        let p = Poly::new(&sq, 2);
        chk("NEGATIVE fat_exact: three sides of a square (equality in all three criteria) is not fat", !p.fat_exact(&p.v[1].clone(), &p.v[0].clone(), &[2, 3]));
        chk("NEGATIVE fat_exact: two sides of a square from (2,0) to (2,2)... one side, a segment, is not fat", !p.fat_exact(&p.v[1].clone(), &p.v[2].clone(), &[]));
        chk("NEGATIVE cell test: cells on one side (segment) and on adjacent sides (two segments) are never certified",
            (0..8).all(|s| !p.cert(s, s) && !p.cert(s, (s + 1) % 8) && !p.cert(s, (s + 2) % 8)));
        // top cell of the square polygon with M = 2: p on piece 1 of side 0, q on piece 0 of side 0: D2 = (2)^2 at the corner pair ((2,0),(0,0));
        // width(V)^2 = 4 is not > 4: not certified (correctly cautious).  With M = 8 the top cells have D2 = (1/2)^2: certified.
        chk("NEGATIVE cell test: the coarse top cell of the 2x2 square (M = 2, D = 2 = width) is not certified", !p.cert(1, 0));
        let p8 = Poly::new(&sq, 8);
        chk("cell test: the fine top cell of the 2x2 square (M = 8) is certified; exact definition agrees at its far corner",
            p8.cert(1, 0) && p8.fat_exact(&p8.pt[0][2].clone(), &p8.pt[0][0].clone(), &[1, 2, 3, 0]));
    }
    // common21b: the refereed test case (Proposition 4.1 of moonshot-variable-scale.md, refvscale.txt)
    let c21 = "0,0;20,1/7;201/10,8;32,81/10;319/10,1/9;41,-3/100;389/10,-1;39,-7;451/10,-71/10;449/10,-11/10;207/5,-9/250;52,-1/5;523/10,20;32,199/10;321/10,12;199/10,121/10;20,20;-1/10,203/10;0,21/2;-20,10;1/10,19/2";
    {
        let q = parse_poly(c21).unwrap();
        let p = Poly::new(&q, 4);
        chk("common21b: door pair (v5, v10), forward arc through v6..v9: fat by the exact definition", p.fat_exact(&p.v[5].clone(), &p.v[10].clone(), &[6, 7, 8, 9]));
        chk("NEGATIVE common21b: frontier pair (v4, v8) of the box of Proposition 4.1 is not fat (refvscale B2)", !p.fat_exact(&p.v[4].clone(), &p.v[8].clone(), &[5, 6, 7]));
        let g = build(&p);
        let (sq, fam) = squares(&q, &p, &g);
        let all4: Vec<&SqRep> = sq.iter().filter(|s| s.cyclic && s.marks.iter().all(|&d| d >= 0)).collect();
        let lim = parse_q("1521/100").unwrap();
        chk("common21b: 15 squares, no family, all cyclic (refvscale A)", sq.len() == 15 && fam == 0 && sq.iter().all(|s| s.cyclic));
        let room = |s: &SqRep| { let mut e = s.edges; e.sort(); e == [4, 6, 8, 10] || e == [6, 7, 8, 9] };
        chk("NEGATIVE common21b: the two squares of the small room (a marking in the box of Proposition 4.1) are not certified with four markings at the top",
            sq.iter().filter(|s| room(s)).count() == 2 && sq.iter().filter(|s| room(s)).all(|s| s.marks.iter().any(|&d| d < 0)));
        chk("common21b: every square certified with four markings at the top has side >= 39/10 (it must, by Proposition 4.1)", all4.iter().all(|s| s.side2 >= lim));
        println!("validation: (information) common21b, M = 4: {} of 15 squares have all four markings certified at the top; least side among them {:.6}",
            all4.len(), all4.iter().map(|s| fl(&s.side2).sqrt()).fold(f64::INFINITY, f64::min));
    }
    if !ok { println!("VALIDATION FAILED; no result is reported"); std::process::exit(1); }
    println!("validation: all PASS");
    let Some(path) = get("--file") else { return; };
    let text = std::fs::read_to_string(&path).unwrap();
    let line = text.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).unwrap();
    let line = line.split('|').nth(if line.contains('|') && !line.split('|').next().unwrap().contains(',') { 1 } else { 0 }).unwrap();
    let q = parse_poly(line).unwrap();
    let n = q.len();
    let simple = is_simple(&q);
    let pos = area2(&q).is_positive();
    println!("POLYGON {}: n = {}, simple: {}, positively oriented: {}", path, n, simple, pos);
    if !simple || !pos { println!("UNDECIDED: the polygon must be simple and positively oriented"); std::process::exit(1); }
    let poly = Poly::new(&q, m);
    let grid = build(&poly);
    let nm = grid.nm;
    let ncert = grid.cert.iter().filter(|&&c| c).count();
    let ntop = grid.top.iter().filter(|&&c| c).count();
    let nconn = grid.dist.iter().filter(|&&d| d >= 0).count();
    println!("CELLS M = {}: {} cells; certified fat {}; TOP cells certified {} of {}; certified cells joined to a TOP cell {}", m, nm * nm, ncert, ntop, nm, nconn);
    // internal consistency: the exact definition at the corners and the centre-ish points of certified cells
    {
        let (mut tested, mut bad) = (0u64, 0u64);
        for s in 0..nm { for t in 0..nm { if !grid.cert[s * nm + t] { continue; }
            let (i, u, j, w) = (s / m, s % m, t / m, t % m);
            let idx = vset(n, i, j, i == j && w < u);
            for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                let (p, qq) = (&poly.pt[i][u + a], &poly.pt[j][w + b]);
                if p == qq { continue; }
                tested += 1; if !poly.fat_exact(p, qq, &idx) { bad += 1; }
            }
        }}
        println!("CONSISTENCY: exact definition of fat at the corner pairs of all certified cells: {} tested, {} not fat (must be 0)", tested, bad);
        if bad > 0 { println!("INCONSISTENT: no result is reported"); std::process::exit(1); }
    }
    let (sq, fam) = squares(&q, &poly, &grid);
    println!("SQUARES: {} in the exact list; sliding families {} (the list is complete only if 0; completeness is not used below)", sq.len(), fam);
    let glo2 = get("--glo2").map(|s| parse_q(&s).unwrap());
    let mut ncyc = 0; let mut nall = 0; let mut best: Option<usize> = None;
    for (k, s) in sq.iter().enumerate() {
        if s.cyclic { ncyc += 1; }
        let all = s.cyclic && s.marks.iter().all(|&d| d >= 0);
        if all { nall += 1; if best.map_or(true, |b| s.side2 < sq[b].side2) { best = Some(k); } }
        println!("square {k}: side {:.6} (display), side^2 = {}, sides of the polygon {:?}, cyclic: {}, chain lengths of the four markings to a TOP cell (-1: not certified): {:?}{}",
            fl(&s.side2).sqrt(), s.side2, s.edges, s.cyclic, s.marks, if all { "  ALL FOUR AT THE TOP" } else { "" });
    }
    println!("RESULT: cyclic squares {}; with all four markings certified in a component of Phi that reaches the top: {}", ncyc, nall);
    if let Some(b) = best {
        let s = &sq[b];
        println!("RESULT: least such square: square {}, side^2 = {} (side {:.6}, display)", b, s.side2, fl(&s.side2).sqrt());
        if let Some(g2) = &glo2 {
            println!("RESULT: side^2 < glo2 = {} : {}", g2, s.side2 < *g2);
        }
        // print the chains of the least square, as sequences of (side of p, side of q)
        let res = inscribed_squares(&q);
        let sqr = &res.squares[b];
        let mut pos: Vec<(Q, usize)> = (0..4).map(|k| { let e = sqr.edges[k]; let a = &q[e]; let bb = &q[(e + 1) % n]; let ab = qsub(bb, a); let t = qdot(&qsub(&sqr.corners[k], a), &ab) / qdot(&ab, &ab); (Q::from_integer(zi(e as i64)) + t, k) }).collect();
        pos.sort();
        for k in 0..4 {
            let cell = |g: &Q| -> usize { (g * Q::from_integer(zi(m as i64))).floor().to_integer().to_usize().unwrap() % nm };
            let (cs, ct) = (cell(&pos[k].0), cell(&pos[(k + 3) % 4].0));
            let mut cur = cs * nm + ct;
            if grid.dist[cur] < 0 { println!("CHAIN marking {k}: starts on a cell boundary; chain not printed"); continue; }
            let mut seq: Vec<(usize, usize)> = vec![];
            loop { let (i, j) = ((cur / nm) / m, (cur % nm) / m); if seq.last() != Some(&(i, j)) { seq.push((i, j)); } if grid.par[cur] == u32::MAX { break; } cur = grid.par[cur] as usize; }
            println!("CHAIN marking {k}: p = corner at parameter {:.4}, q = corner at parameter {:.4} (display); {} cells; sides (p,q) visited: {:?}", fl(&pos[k].0), fl(&pos[(k + 3) % 4].0), grid.dist[cs * nm + ct] + 1, seq);
        }
    }
}
