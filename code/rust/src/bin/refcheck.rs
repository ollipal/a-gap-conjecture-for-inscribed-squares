//! refcheck: an INDEPENDENT checker of the grid-curve results of `refined`
//! (results/refined/grid_total.txt).  Written without reusing refined.rs, gapmid.rs, gridall.rs or
//! exact.rs code: enumeration, boundary, rho, G, g and S are all computed here by other methods.
//! Exact arithmetic only (BigRational and i128 integers); f64 is used nowhere in a decision.
//!
//! DEFINITIONS (as in refined.rs and paper B).  J a closed curve, rho its inradius.
//!   G = g_mid = inf |a-b| over pairs a != b such that BOTH arcs of J from a to b leave the OPEN
//!       disc B(m, rho), m = (a+b)/2, i.e. reach_m(arc) := max_{x in arc} |x - m| >= rho.
//!   g = inf |a-b| over ordered pairs with both arcs leaving the open disc B(a, rho).
//!   S = side of the largest inscribed square.
//!
//! ENUMERATION (`enum`).  Free polyominoes grown cell by cell from the monomino, deduplicated by
//! a canonical form (least sorted cell list over the 8 signed coordinate permutations).  A
//! polyomino is a CURVE if the complement has no bounded component (flood fill of a box one
//! larger) and no 2 x 2 window is a diagonal pair (no pinch).  Its boundary is traced from the
//! directed unit edges (inside on the left), checked to be ONE cycle through all of them, and
//! compressed to its corners.  (refined uses Redelmeier + a different trace.)
//!
//! RHO (method of candidate centres, not refined's dyadic cells).  rho = max of depth(p) =
//! dist(p, J) over the closed region.  Lemma: some maximiser p has at least three distinct
//! nearest boundary points.  Proof: at a maximiser p, p lies in the convex hull of its nearest
//! points N (else a direction u with u.(p-x) > 0 for all x in N increases the depth).  |N| = 1
//! is then impossible; |N| = 2 means N = {x, y} antipodal.  If both x, y are vertices, moving
//! perpendicular to xy increases both distances: not a maximum.  If x is a foot on an edge line
//! and y a vertex, move by e parallel to the line, then by eta << e^2 away from the line: the
//! depth exceeds rho.  If both are feet on two parallel edge lines, move parallel to them: the
//! depth stays rho (a maximiser) until a third nearest point appears, which happens before
//! leaving the bounded region.  Every nearest point is a foot on an edge line (site = the LINE)
//! or a vertex; a convex vertex is never a nearest point of an interior point (the far end of
//! an adjacent edge, or the foot on it, is strictly nearer), so vertex sites are REFLEX vertices.
//! So rho = max depth over the points equidistant to three sites from {edge lines, reflex
//! vertices}: LLL (2 parallel + 1 perpendicular, rational), LLP (parallel pair: quadratic;
//! perpendicular pair: quadratic), LPP (quadratic), PPP (circumcentre, rational).  Every sign
//! choice and both roots are kept: a spurious candidate only adds a point of the region, whose
//! depth is <= rho, so it cannot spoil the maximum.  Irrational roots are enclosed (sqrt to
//! 2^-64 by integer square root); a candidate c in a box with centre q and L1 half-width delta
//! has |depth(c) - depth(q)| <= delta (1-Lipschitz); depth(q)^2 is exact; inside(q) is exact
//! (ray casting) and equals inside(c) when depth(q) > delta.  Result: rho^2 in [lo2, hi2],
//! equal when the best candidate is rational.
//!
//! G AND g (a Lipschitz branch and bound over pairs of MAXIMAL edges, not refined's corner-box
//! tests over unit edges).  Lengths in units 2^-20 (i128).  For a on edge i, b on edge j, the two
//! arcs are a, V_{i+1}, ..., V_j, b and b, V_{j+1}, ..., V_i, a; the distance from a fixed point
//! is convex on each segment, so reach over an arc is the max over a, b and its corners.  In
//! doubled coordinates R4 = max(|a-b|^2, max_V |2V - a - b|^2) = 4 reach_m^2 (mode M) and
//! RA4 = max(4|a-b|^2, max_V |2V - 2a|^2) = 4 reach_a^2 (mode A).  A pair QUALIFIES iff both
//! arcs have R4 >= 4 rho^2 (closed: the disc is open).
//!   upper: G^2 <= 4 rho^2 (a pair at distance exactly 2 rho exists by continuity, diameter >=
//!          2 rho, and qualifies since |a - m| = rho); g^2 <= rho^2 likewise.  Explicit pairs
//!          (all half-integer positions on both edges, then every cell centre) with both
//!          R4 >= ceil(4 rho_hi^2) are witnesses: G^2 <= |a-b|^2.
//!   lower: a cell [u0,u1] x [w0,w1] (a, b move at most hu, hw) is dropped if
//!          (FAR) the exact distance between the two sub-segments is >= the current upper bound;
//!          (OUT) for one arc ceil(sqrt(R4(centre))) + Lip < floor(2 rho_lo) with
//!                Lip = hu + hw (mode M) or 2 (hu + hw) (mode A): every pair of the cell fails.
//!          A cell of width <= 16 units (2^-16) contributes its exact sub-segment distance.
//!   pairs on two ADJACENT edges: the common corner c has (c-a).(c-b) = 0 (perpendicular edges),
//!   so that arc has reach_m = |a-b|/2, reach_a = |a-b|: treated like pairs on one edge (below).
//!   pairs on ONE maximal edge: one arc is the segment, reach_m = |a-b|/2, reach_a = |a-b|: such
//!   a pair qualifies only if |a-b| >= 2 rho (M) or >= rho (A), not below the upper bounds above.
//!   So G^2 in [min(U, leaves, 4 rho_lo^2), U] and g^2 likewise with rho_lo^2.
//!
//! S.  Largest lattice square with its four corners on boundary lattice points (computed here
//! from scratch).  That this is the largest inscribed square of a grid curve is the completeness
//! lemma of gridall.rs (Pettersson-Tverberg-Ostergard, Theorem 2), checked there by gridall2
//! `lemma`; refcheck does not re-prove it.
//!
//!   refcheck validate
//!   refcheck enum NMAX CELLSFILE      (independent enumeration; counts; cells of all curves)
//!   refcheck check DUMPFILE THREADS   (DUMP = output of `refdump cells`: refined's values)
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

type Q = BigRational;
type Cl = (i32, i32);
type P = (i64, i64);
const SH: u32 = 20;
const S: i128 = 1 << SH;
const LEAF: i128 = 16;

fn qi(n: i64) -> Q { Q::from_integer(BigInt::from(n)) }
fn qr(n: i64, d: i64) -> Q { Q::new(BigInt::from(n), BigInt::from(d)) }
fn q128(n: i128) -> Q { Q::from_integer(BigInt::from(n)) }
fn qmax(a: Q, b: Q) -> Q { if a >= b { a } else { b } }

// ===================================================================== enumeration
fn canon(c: &[Cl]) -> Vec<Cl> {
    let mut best: Option<Vec<Cl>> = None;
    for k in 0..8 {
        let mut t: Vec<Cl> = c.iter().map(|&(x, y)| {
            let (x, y) = if k & 1 == 1 { (y, x) } else { (x, y) };
            (if k & 2 == 2 { -x } else { x }, if k & 4 == 4 { -y } else { y })
        }).collect();
        let mx = t.iter().map(|p| p.0).min().unwrap();
        let my = t.iter().map(|p| p.1).min().unwrap();
        for p in t.iter_mut() { p.0 -= mx; p.1 -= my; }
        t.sort();
        if best.as_ref().map_or(true, |b| t < *b) { best = Some(t) }
    }
    best.unwrap()
}
fn enumerate(nmax: usize) -> Vec<Vec<Vec<Cl>>> {
    let mut lv: Vec<Vec<Vec<Cl>>> = vec![vec![], vec![vec![(0, 0)]]];
    for n in 2..=nmax {
        let mut set: HashSet<Vec<Cl>> = HashSet::new();
        for p in &lv[n - 1] {
            let hs: HashSet<Cl> = p.iter().copied().collect();
            for &(x, y) in p { for nb in [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)] {
                if !hs.contains(&nb) { let mut q = p.clone(); q.push(nb); set.insert(canon(&q)); }
            } }
        }
        let mut v: Vec<Vec<Cl>> = set.into_iter().collect();
        v.sort();
        lv.push(v);
    }
    lv
}
/// No hole (flood fill of the complement in a box one larger) and no pinch (diagonal 2 x 2).
fn is_curve(c: &[Cl]) -> bool {
    let hs: HashSet<Cl> = c.iter().copied().collect();
    let (x0, x1) = (c.iter().map(|p| p.0).min().unwrap() - 1, c.iter().map(|p| p.0).max().unwrap() + 1);
    let (y0, y1) = (c.iter().map(|p| p.1).min().unwrap() - 1, c.iter().map(|p| p.1).max().unwrap() + 1);
    let total_empty = ((x1 - x0 + 1) * (y1 - y0 + 1)) as usize - hs.len();
    let mut seen: HashSet<Cl> = HashSet::new();
    let mut st = vec![(x0, y0)];
    seen.insert((x0, y0));
    while let Some((x, y)) = st.pop() {
        for nb in [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)] {
            if nb.0 < x0 || nb.0 > x1 || nb.1 < y0 || nb.1 > y1 || hs.contains(&nb) || seen.contains(&nb) { continue }
            seen.insert(nb); st.push(nb);
        }
    }
    if seen.len() != total_empty { return false }
    for x in x0..x1 { for y in y0..y1 {
        let (a, b, cc, d) = (hs.contains(&(x, y)), hs.contains(&(x + 1, y)), hs.contains(&(x, y + 1)), hs.contains(&(x + 1, y + 1)));
        if (a && d && !b && !cc) || (b && cc && !a && !d) { return false }
    } }
    true
}
/// Corners of the boundary, counter-clockwise (inside on the left); None if not one cycle.
fn boundary(c: &[Cl]) -> Option<Vec<P>> {
    let hs: HashSet<Cl> = c.iter().copied().collect();
    let mut nx: HashMap<P, P> = HashMap::new();
    for &(x, y) in c {
        let (x, y) = (x as i64, y as i64);
        let mut add = |a: P, b: P| -> bool { nx.insert(a, b).is_none() };
        if !hs.contains(&(x as i32, y as i32 - 1)) && !add((x, y), (x + 1, y)) { return None }
        if !hs.contains(&(x as i32 + 1, y as i32)) && !add((x + 1, y), (x + 1, y + 1)) { return None }
        if !hs.contains(&(x as i32, y as i32 + 1)) && !add((x + 1, y + 1), (x, y + 1)) { return None }
        if !hs.contains(&(x as i32 - 1, y as i32)) && !add((x, y + 1), (x, y)) { return None }
    }
    let start = *nx.keys().min_by_key(|p| (p.1, p.0))?;
    let mut pts = vec![start];
    let mut p = nx[&start];
    while p != start { pts.push(p); if pts.len() > nx.len() { return None } p = *nx.get(&p)?; }
    if pts.len() != nx.len() { return None }
    let m = pts.len();
    let v: Vec<P> = (0..m).filter(|&i| {
        let (a, b, cc) = (pts[(i + m - 1) % m], pts[i], pts[(i + 1) % m]);
        (b.0 - a.0, b.1 - a.1) != (cc.0 - b.0, cc.1 - b.1)
    }).map(|i| pts[i]).collect();
    Some(v)
}

// ===================================================================== S: lattice squares
fn lattice_s2(v: &[P]) -> i64 {
    let k = v.len();
    let mut pts: HashSet<P> = HashSet::new();
    for i in 0..k {
        let (a, b) = (v[i], v[(i + 1) % k]);
        let (dx, dy) = ((b.0 - a.0).signum(), (b.1 - a.1).signum());
        let mut p = a;
        while p != b { pts.insert(p); p = (p.0 + dx, p.1 + dy); }
    }
    let list: Vec<P> = pts.iter().copied().collect();
    let mut best = 0;
    for &p in &list { for &q in &list { if p < q {
        let d = (q.0 - p.0, q.1 - p.1);
        for r in [(-d.1, d.0), (d.1, -d.0)] {
            if pts.contains(&(q.0 + r.0, q.1 + r.1)) && pts.contains(&(p.0 + r.0, p.1 + r.1)) { best = best.max(d.0 * d.0 + d.1 * d.1) }
        }
    } } }
    best
}

// ===================================================================== rho by candidate centres
#[derive(Clone, Debug)]
struct Iv { lo: Q, hi: Q }
impl Iv {
    fn ex(x: Q) -> Iv { Iv { lo: x.clone(), hi: x } }
    fn add(&self, o: &Iv) -> Iv { Iv { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi } }
    fn sub(&self, o: &Iv) -> Iv { Iv { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo } }
    fn scale(&self, k: &Q) -> Iv { let (a, b) = (&self.lo * k, &self.hi * k); if a <= b { Iv { lo: a, hi: b } } else { Iv { lo: b, hi: a } } }
    fn shift(&self, k: &Q) -> Iv { Iv { lo: &self.lo + k, hi: &self.hi + k } }
    fn sq(&self) -> Iv {
        let (a, b) = (&self.lo * &self.lo, &self.hi * &self.hi);
        if self.lo.is_negative() && self.hi.is_positive() { Iv { lo: Q::zero(), hi: qmax(a, b) } } else if a <= b { Iv { lo: a, hi: b } } else { Iv { lo: b, hi: a } }
    }
}
fn big_isqrt(n: &BigInt) -> BigInt { n.sqrt() }
/// sqrt of a rational x >= 0: exact if x is a square of a rational, else an interval of width 2^-64.
fn sqrt_iv(x: &Q) -> Option<Iv> {
    if x.is_negative() { return None }
    if x.is_zero() { return Some(Iv::ex(Q::zero())) }
    let (n, d) = (x.numer(), x.denom());
    let (sn, sd) = (big_isqrt(n), big_isqrt(d));
    if &(&sn * &sn) == n && &(&sd * &sd) == d { return Some(Iv::ex(Q::new(sn, sd))) }
    let k = BigInt::one() << 64u32;
    let t = (n * &k * &k).div_floor(d);
    let s = big_isqrt(&t);
    Some(Iv { lo: Q::new(s.clone(), k.clone()), hi: Q::new(s + 1, k) })
}
fn sqrt_down(x: &Q) -> Q { sqrt_iv(x).map(|i| i.lo).unwrap_or_else(Q::zero) }
fn sqrt_up(x: &Q) -> Q { sqrt_iv(x).map(|i| i.hi).unwrap_or_else(Q::zero) }
/// Roots of A x^2 + B x + C = 0 (all real roots, enclosed).
fn roots(a: &Q, b: &Q, c: &Q) -> Vec<Iv> {
    if a.is_zero() { return if b.is_zero() { vec![] } else { vec![Iv::ex(-c / b)] } }
    let disc = b * b - qi(4) * a * c;
    let Some(s) = sqrt_iv(&disc) else { return vec![] };
    let k = Q::one() / (qi(2) * a);
    let mb = Iv::ex(-b.clone());
    vec![mb.add(&s).scale(&k), mb.sub(&s).scale(&k)]
}
fn seg_d2(q: &(Q, Q), a: P, b: P) -> Q {
    let cl = |t: &Q, u: i64, w: i64| -> Q { let (lo, hi) = (qi(u.min(w)), qi(u.max(w))); if *t < lo { lo } else if *t > hi { hi } else { t.clone() } };
    let fx = cl(&q.0, a.0, b.0);
    let fy = cl(&q.1, a.1, b.1);
    let (dx, dy) = (&q.0 - fx, &q.1 - fy);
    &dx * &dx + &dy * &dy
}
fn depth2(v: &[P], q: &(Q, Q)) -> Q {
    let k = v.len();
    (0..k).map(|i| seg_d2(q, v[i], v[(i + 1) % k])).min().unwrap()
}
/// Point strictly inside (q not on the boundary): crossings of the rightward ray with vertical edges.
fn inside(v: &[P], q: &(Q, Q)) -> bool {
    let k = v.len();
    let mut c = false;
    for i in 0..k {
        let (a, b) = (v[i], v[(i + 1) % k]);
        if a.0 != b.0 { continue }
        let (y0, y1) = (a.1.min(b.1), a.1.max(b.1));
        if qi(a.0) > q.0 && qi(y0) <= q.1 && q.1 < qi(y1) { c = !c }
    }
    c
}
struct Rho { lo2: Q, hi2: Q, ncand: usize }
fn rho(v: &[P]) -> Rho {
    let k = v.len();
    let mut vl: BTreeSet<i64> = BTreeSet::new();
    let mut hl: BTreeSet<i64> = BTreeSet::new();
    for i in 0..k { let (a, b) = (v[i], v[(i + 1) % k]); if a.0 == b.0 { vl.insert(a.0); } else { hl.insert(a.1); } }
    let mut refl: Vec<P> = Vec::new();
    for i in 0..k {
        let (a, b, c) = (v[(i + k - 1) % k], v[i], v[(i + 1) % k]);
        let cr = (b.0 - a.0) * (c.1 - b.1) - (b.1 - a.1) * (c.0 - b.0);
        if cr < 0 { refl.push(b) }
    }
    let vl: Vec<i64> = vl.into_iter().collect();
    let hl: Vec<i64> = hl.into_iter().collect();
    let mut cand: Vec<(Iv, Iv)> = Vec::new();
    // generic half: "first" lines are x = const (vertical), "second" y = const; swap mirrors.
    let half = |xl: &[i64], yl: &[i64], pts: &[P], swap: bool, out: &mut Vec<(Iv, Iv)>| {
        let mut push = |x: Iv, y: Iv| { if swap { out.push((y, x)) } else { out.push((x, y)) } };
        // LLL: x = a, x = b (a < b), y = c
        for (ia, &a) in xl.iter().enumerate() { for &b in &xl[ia + 1..] { for &c in yl {
            let r = qr(b - a, 2); let cx = qr(a + b, 2);
            push(Iv::ex(cx.clone()), Iv::ex(qi(c) + &r)); push(Iv::ex(cx), Iv::ex(qi(c) - &r));
        } } }
        // LLP parallel pair x = a, x = b and a point
        for (ia, &a) in xl.iter().enumerate() { for &b in &xl[ia + 1..] { for &p in pts {
            let r = qr(b - a, 2); let cx = qr(a + b, 2);
            let dx = &cx - qi(p.0);
            if let Some(s) = sqrt_iv(&(&r * &r - &dx * &dx)) {
                push(Iv::ex(cx.clone()), s.shift(&qi(p.1))); push(Iv::ex(cx.clone()), Iv::ex(qi(p.1)).sub(&s));
            }
        } } }
        // LLP perpendicular x = a, y = c and a point: centre (a + sr, c + tr),
        // r^2 + 2 (s A + t B) r + A^2 + B^2 = 0, A = a - px, B = c - py.  (only in the unswapped half)
        if !swap { for &a in xl { for &c in yl { for &p in pts {
            let (aa, bb) = (qi(a - p.0), qi(c - p.1));
            for s in [-1i64, 1] { for t in [-1i64, 1] {
                let lin = qi(2) * (qi(s) * &aa + qi(t) * &bb);
                for r in roots(&Q::one(), &lin, &(&aa * &aa + &bb * &bb)) {
                    push(r.scale(&qi(s)).shift(&qi(a)), r.scale(&qi(t)).shift(&qi(c)));
                }
            } }
        } } } }
        // LPP: x = a, points P, Q; centre (a + s r, y):  2 s X r + X^2 + (y - Py)^2 = 0, X = a - Px.
        for &a in xl { for (ip, &p) in pts.iter().enumerate() { for &qq in &pts[ip + 1..] {
            let (x1, x2) = (qi(a - p.0), qi(a - qq.0));
            let (py, qy) = (qi(p.1), qi(qq.1));
            let ys: Vec<Iv> = if x1.is_zero() && x2.is_zero() { vec![] } else if x1.is_zero() { vec![Iv::ex(py.clone())] } else if x2.is_zero() { vec![Iv::ex(qy.clone())] } else {
                // x2 (x1^2 + (y-py)^2) = x1 (x2^2 + (y-qy)^2)
                let qa = &x2 - &x1;
                let qb = qi(-2) * &x2 * &py + qi(2) * &x1 * &qy;
                let qc = &x2 * &x1 * &x1 + &x2 * &py * &py - &x1 * &x2 * &x2 - &x1 * &qy * &qy;
                roots(&qa, &qb, &qc)
            };
            for y in ys {
                for s in [-1i64, 1] {
                    // r from the equation of a point with X != 0
                    let (xx, yy) = if !x1.is_zero() { (&x1, &py) } else { (&x2, &qy) };
                    let num = y.shift(&-yy.clone()).sq().shift(&(xx * xx));
                    let r = num.scale(&(-Q::one() / (qi(2) * qi(s) * xx)));
                    push(r.scale(&qi(s)).shift(&qi(a)), y.clone());
                }
            }
        } } }
    };
    half(&vl, &hl, &refl, false, &mut cand);
    let sw: Vec<P> = refl.iter().map(|p| (p.1, p.0)).collect();
    half(&hl, &vl, &sw, true, &mut cand);
    // PPP: circumcentres
    for i in 0..refl.len() { for j in i + 1..refl.len() { for l in j + 1..refl.len() {
        let (a, b, c) = (refl[i], refl[j], refl[l]);
        let (bx, by, cx, cy) = (b.0 - a.0, b.1 - a.1, c.0 - a.0, c.1 - a.1);
        let d = 2 * (bx * cy - by * cx);
        if d == 0 { continue }
        let (b2, c2) = (bx * bx + by * by, cx * cx + cy * cy);
        let ux = qr(cy * b2 - by * c2, d) + qi(a.0);
        let uy = qr(bx * c2 - cx * b2, d) + qi(a.1);
        cand.push((Iv::ex(ux), Iv::ex(uy)));
    } } }
    let (xmin, xmax) = (qi(v.iter().map(|p| p.0).min().unwrap()), qi(v.iter().map(|p| p.0).max().unwrap()));
    let (ymin, ymax) = (qi(v.iter().map(|p| p.1).min().unwrap()), qi(v.iter().map(|p| p.1).max().unwrap()));
    let (mut lo2, mut hi2) = (Q::zero(), Q::zero());
    let half_q = qr(1, 2);
    for (x, y) in &cand {
        if x.hi < xmin || x.lo > xmax || y.hi < ymin || y.lo > ymax { continue } // certainly outside
        let q = ((&x.lo + &x.hi) * &half_q, (&y.lo + &y.hi) * &half_q);
        let delta = ((&x.hi - &x.lo) + (&y.hi - &y.lo)) * &half_q;
        let d2 = depth2(v, &q);
        if delta.is_zero() {
            if d2.is_positive() && inside(v, &q) { if d2 > lo2 { lo2 = d2.clone() } if d2 > hi2 { hi2 = d2 } }
        } else {
            let (dl, du) = (sqrt_down(&d2), sqrt_up(&d2));
            let up = &du + &delta;
            if dl > delta {
                if inside(v, &q) { let l = &dl - &delta; let l2 = &l * &l; if l2 > lo2 { lo2 = l2 } let u2 = &up * &up; if u2 > hi2 { hi2 = u2 } }
            } else { let u2 = &up * &up; if u2 > hi2 { hi2 = u2 } }
        }
    }
    Rho { lo2, hi2, ncand: cand.len() }
}

// ===================================================================== G and g (integer B&B)
fn isqrt_floor(x: i128) -> i128 {
    if x <= 0 { return 0 }
    let mut r = (x as f64).sqrt() as i128; // proposal only; corrected exactly below
    while r * r > x { r -= 1 }
    while (r + 1) * (r + 1) <= x { r += 1 }
    r
}
fn isqrt_ceil(x: i128) -> i128 { let r = isqrt_floor(x); if r * r == x { r } else { r + 1 } }
fn q_floor(x: &Q) -> i128 { let f = x.numer().div_floor(x.denom()); i128::try_from(f).unwrap() }
fn q_ceil(x: &Q) -> i128 { let f = x.numer().div_ceil(x.denom()); i128::try_from(f).unwrap() }

#[derive(Clone, Copy, PartialEq, Debug)]
enum Mode { M, A }
struct Gap { lo: i128, hi: i128, cells: u64, hit: bool }
fn gap(v: &[P], rlo2: &Q, rhi2: &Q, mode: Mode, budget: u64) -> Gap {
    let k = v.len();
    let s2 = q128(S * S);
    let th = q_ceil(&(qi(4) * rhi2 * &s2));
    let tls = isqrt_floor(q_floor(&(qi(4) * rlo2 * &s2)));
    let (mut u, same) = match mode {
        Mode::M => (th, q_floor(&(qi(4) * rlo2 * &s2))),
        Mode::A => (q_ceil(&(rhi2 * &s2)), q_floor(&(rlo2 * &s2))),
    };
    let vs: Vec<(i128, i128)> = v.iter().map(|p| (p.0 as i128 * S, p.1 as i128 * S)).collect();
    let dirs: Vec<(i128, i128)> = (0..k).map(|i| { let (a, b) = (v[i], v[(i + 1) % k]); ((b.0 - a.0).signum() as i128, (b.1 - a.1).signum() as i128) }).collect();
    let lens: Vec<i128> = (0..k).map(|i| { let (a, b) = (v[i], v[(i + 1) % k]); ((b.0 - a.0).abs() + (b.1 - a.1).abs()) as i128 * S }).collect();
    let at = |i: usize, t: i128| (vs[i].0 + dirs[i].0 * t, vs[i].1 + dirs[i].1 * t);
    // corner index lists of the two arcs between edge i and edge j
    let arcs = |i: usize, j: usize| -> (Vec<usize>, Vec<usize>) {
        let mut fw = Vec::new(); let mut x = i; loop { x = (x + 1) % k; fw.push(x); if x == j { break } }
        let mut bw = Vec::new(); let mut x = j; loop { x = (x + 1) % k; bw.push(x); if x == i { break } }
        (fw, bw)
    };
    let r4 = |arc: &[usize], a: (i128, i128), b: (i128, i128), d2: i128| -> i128 {
        match mode {
            Mode::M => { let (mx, my) = (a.0 + b.0, a.1 + b.1); let mut r = d2; for &c in arc { let (dx, dy) = (2 * vs[c].0 - mx, 2 * vs[c].1 - my); r = r.max(dx * dx + dy * dy) } r }
            Mode::A => { let mut r = 4 * d2; for &c in arc { let (dx, dy) = (2 * (vs[c].0 - a.0), 2 * (vs[c].1 - a.1)); r = r.max(dx * dx + dy * dy) } r }
        }
    };
    let dist2 = |a: (i128, i128), b: (i128, i128)| { let (dx, dy) = (a.0 - b.0, a.1 - b.1); dx * dx + dy * dy };
    let gap1 = |a0: i128, a1: i128, b0: i128, b1: i128| -> i128 { if b0 > a1 { b0 - a1 } else if a0 > b1 { a0 - b1 } else { 0 } };
    // ADJACENT edges i, i+1 (perpendicular, common corner c): for every a on edge i, b on edge i+1,
    // (c - a).(c - b) = 0, so c lies on the circle with diameter ab and the arc a, c, b has
    // reach_m = |a-b|/2 and reach_a = max(|a-b|, |c-a|) = |a-b|.  Such a pair qualifies only if
    // |a-b| >= 2 rho (M) or |a-b| >= rho (A): covered by the bound `same`, so these pairs are skipped.
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..k { for j in 0..k { if i != j && (mode == Mode::A || i < j) && j != (i + 1) % k && i != (j + 1) % k { pairs.push((i, j)) } } }
    let arcl: Vec<(Vec<usize>, Vec<usize>)> = pairs.iter().map(|&(i, j)| arcs(i, j)).collect();
    // witnesses at half-integer positions
    for (pi, &(i, j)) in pairs.iter().enumerate() {
        let (fw, bw) = &arcl[pi];
        let mut s = 0; while s <= lens[i] { let mut t = 0; while t <= lens[j] {
            let (a, b) = (at(i, s), at(j, t)); let d = dist2(a, b);
            if d > 0 && d < u && r4(fw, a, b, d) >= th && r4(bw, a, b, d) >= th { u = d }
            t += S / 2 } s += S / 2 }
    }
    let (mut lo_leaf, mut cells, mut hit) = (i128::MAX, 0u64, false);
    for (pi, &(i, j)) in pairs.iter().enumerate() {
        let (fw, bw) = &arcl[pi];
        let mut st: Vec<(i128, i128, i128, i128)> = vec![(0, lens[i], 0, lens[j])];
        while let Some((u0, u1, w0, w1)) = st.pop() {
            cells += 1;
            let (a0, a1, b0, b1) = (at(i, u0), at(i, u1), at(j, w0), at(j, w1));
            let gx = gap1(a0.0.min(a1.0), a0.0.max(a1.0), b0.0.min(b1.0), b0.0.max(b1.0));
            let gy = gap1(a0.1.min(a1.1), a0.1.max(a1.1), b0.1.min(b1.1), b0.1.max(b1.1));
            let dmin = gx * gx + gy * gy;
            if dmin >= u { continue }
            let (uc, wc) = ((u0 + u1) / 2, (w0 + w1) / 2);
            let (hu, hw) = (((u1 - u0) + 1) / 2, ((w1 - w0) + 1) / 2);
            let (a, b) = (at(i, uc), at(j, wc));
            let d = dist2(a, b);
            let (rf, rb) = (r4(fw, a, b, d), r4(bw, a, b, d));
            if d > 0 && d < u && rf >= th && rb >= th { u = d; if dmin >= u { continue } }
            let lip = match mode { Mode::M => hu + hw, Mode::A => 2 * (hu + hw) };
            if isqrt_ceil(rf) + lip < tls || isqrt_ceil(rb) + lip < tls { continue }
            if (u1 - u0 <= LEAF && w1 - w0 <= LEAF) || cells > budget { if cells > budget { hit = true } lo_leaf = lo_leaf.min(dmin); continue }
            if u1 - u0 >= w1 - w0 { st.push((u0, uc, w0, w1)); st.push((uc, u1, w0, w1)); } else { st.push((u0, u1, w0, wc)); st.push((u0, u1, wc, w1)); }
        }
    }
    Gap { lo: u.min(lo_leaf).min(same), hi: u, cells, hit }
}

// ===================================================================== per-curve analysis
struct Res { s2: i64, rho: Rho, gm: Gap, ga: Gap }
fn analyse(v: &[P]) -> Res {
    let rho = rho(v);
    let gm = gap(v, &rho.lo2, &rho.hi2, Mode::M, 50_000_000);
    let ga = gap(v, &rho.lo2, &rho.hi2, Mode::A, 50_000_000);
    Res { s2: lattice_s2(v), rho, gm, ga }
}
/// Three-state verdicts (1 holds, 0 fails, 2 undecided) of (R), (W), (T), (O).
fn verdicts(r: &Res) -> [u8; 4] {
    let sc = q128(S * S);
    let s = qi(r.s2) * &sc;
    let (rl, rh) = (&r.rho.lo2 * &sc, &r.rho.hi2 * &sc);
    let (gl, gh) = (q128(r.gm.lo), q128(r.gm.hi));
    let (el, eh) = (q128(r.ga.lo), q128(r.ga.hi));
    let two = qi(2);
    let rr = if s >= &two * &rh || s >= gh { 1 } else if s < &two * &rl && s < gl { 0 } else { 2 };
    let w = if &two * &s >= gh || s >= &two * &rh { 1 } else if &two * &s < gl { 0 } else { 2 };
    let big = if qi(5) * &gl > qi(4) * &rh { 1 } else if qi(5) * &gh <= qi(4) * &rl { 0 } else { 2 };
    let t = if rr == 1 || big == 0 { 1 } else if rr == 0 && big == 1 { 0 } else { 2 };
    let o = if gl >= eh { 1 } else if gh < el { 0 } else { 2 };
    [rr, w, t, o]
}
fn cells_str(c: &[Cl]) -> String { c.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }
fn parse_cells(s: &str) -> Vec<Cl> { s.split(';').map(|p| { let mut it = p.split(','); (it.next().unwrap().trim().parse().unwrap(), it.next().unwrap().trim().parse().unwrap()) }).collect() }
fn f40(x: &Q) -> String { format!("{:.9}", num_traits::ToPrimitive::to_f64(x).unwrap_or(f64::NAN)) } // display only

// ===================================================================== validation
fn validate() -> (bool, String) {
    let mut out = String::new();
    let (mut ok, mut tot) = (0, 0);
    let mut case = |name: &str, exp: String, got: String, pass: bool, out: &mut String| {
        tot += 1; if pass { ok += 1 }
        out.push_str(&format!("validation: {name}: expected {exp}, got {got}: {}\n", if pass { "PASS" } else { "FAIL" }));
    };
    let sc = q128(S * S);
    let poly = |c: &[Cl]| boundary(c).unwrap();
    // exact cases: (name, cells, rho^2, G^2, g^2, S^2)
    // unit cell: rho = 1/2 (disc in a unit square); G = 1: pairs on one or two adjacent edges have the
    //   corner on the circle with diameter ab, so the arc through it has reach_m = |a-b|/2 < rho
    //   unless |a-b| >= 1; pairs on opposite edges have |a-b| >= 1; (1/2,0),(1/2,1) qualifies.  g = 1/2 = rho
    //   (adjacent edges: |a-b| >= |a - corner|).  S = 1.
    // 2 x 2 block: the same argument with rho = 1: G = 2, g = 1, S = 2.
    // 1 x 2 domino: rho = 1/2 (height 1); edges at distance < 1 are equal or adjacent (bottom-top 1,
    //   left-right 2), so as above G >= 1 = 2 rho >= G: G = 1; g = 1/2; S = 1 (a square in a strip of
    //   height 1 has side <= 1).
    let exact_cases: Vec<(&str, Vec<Cl>, Q, Q, Q, i64)> = vec![
        ("unit cell", vec![(0, 0)], qr(1, 4), qi(1), qr(1, 4), 1),
        ("2 x 2 block", vec![(0, 0), (1, 0), (0, 1), (1, 1)], qi(1), qi(4), qi(1), 4),
        ("1 x 2 domino", vec![(0, 0), (1, 0)], qr(1, 4), qi(1), qr(1, 4), 1),
    ];
    for (nm, c, r2, g2, e2, s2) in &exact_cases {
        let r = analyse(&poly(c));
        case(&format!("{nm} rho^2 (hand)"), r2.to_string(), format!("[{}, {}]", r.rho.lo2, r.rho.hi2), r.rho.lo2 == *r2 && r.rho.hi2 == *r2, &mut out);
        let gi = g2 * &sc; let ei = e2 * &sc;
        case(&format!("{nm} G^2 (hand)"), g2.to_string(), format!("[{}, {}]/2^40", r.gm.lo, r.gm.hi), q128(r.gm.lo) == gi && q128(r.gm.hi) == gi, &mut out);
        case(&format!("{nm} g^2 (hand)"), e2.to_string(), format!("[{}, {}]/2^40", r.ga.lo, r.ga.hi), q128(r.ga.lo) == ei && q128(r.ga.hi) == ei, &mut out);
        case(&format!("{nm} S^2"), s2.to_string(), r.s2.to_string(), r.s2 == *s2, &mut out);
    }
    // L-tromino: rho = 2 - sqrt2 (centre (r, r) equidistant from x = 0, y = 0 and the reflex corner
    //   (1,1): sqrt2 (1 - r) = r), rho^2 = 6 - 4 sqrt2 in (0.3431457, 0.3431458); S^2 = 2 (lattice
    //   square (1,0),(2,1),(1,2),(0,1)); G = 1: every two non-adjacent edges are at distance >= 1 and
    //   pairs on one or adjacent edges need |a-b| >= 2 rho > 1, and a = (3/2,0), b = (3/2,1) qualifies
    //   (corner (2,0) at distance sqrt(1/2) > rho from m).
    {
        let r = analyse(&poly(&[(0, 0), (1, 0), (0, 1)]));
        let (l, h) = (qr(3431457, 10_000_000), qr(3431458, 10_000_000));
        case("L-tromino rho^2 = 6 - 4 sqrt2 (hand)", "in (0.3431457, 0.3431458)".into(), format!("[{}, {}]", f40(&r.rho.lo2), f40(&r.rho.hi2)), r.rho.lo2 > l && r.rho.hi2 < h && &r.rho.hi2 - &r.rho.lo2 < qr(1, 1_000_000_000), &mut out);
        case("L-tromino G^2 = 1 (hand)", "1".into(), format!("[{}, {}]/2^40", r.gm.lo, r.gm.hi), r.gm.lo == S * S && r.gm.hi == S * S, &mut out);
        case("L-tromino S^2 = 2", "2".into(), r.s2.to_string(), r.s2 == 2, &mut out);
    }
    // dumbbell of gapmid's validation scaled by 2 (integer corners): rooms 8 x 8, corridor width 2:
    //   rho = 4, G = 2 (hand derivation in results/verify2/hand_values.txt).
    {
        let v: Vec<P> = vec![(0, 0), (8, 0), (8, 3), (12, 3), (12, 0), (20, 0), (20, 8), (12, 8), (12, 5), (8, 5), (8, 8), (0, 8)];
        let r = analyse(&v);
        case("dumbbell x2 rho^2 = 16 (hand; upper end may exceed by < 1e-15 from irrational candidates)", "16".into(), format!("[{}, {}]", f40(&r.rho.lo2), f40(&r.rho.hi2)), r.rho.lo2 == qi(16) && r.rho.hi2 >= qi(16) && &r.rho.hi2 - qi(16) < qr(1, 1_000_000_000_000_000), &mut out);
        case("dumbbell x2 G^2 = 4 (hand)", "4".into(), format!("[{}, {}]/2^40", r.gm.lo, r.gm.hi), r.gm.lo == 4 * S * S && r.gm.hi == 4 * S * S, &mut out);
    }
    // enumeration: counts of free polyominoes (A000105: 1,1,2,5,12,35,108,369) and of curves
    // (hole-free, A000104: 1,1,2,5,12,35,107,363), n = 1..8.
    {
        let lv = enumerate(8);
        let free: Vec<usize> = (1..=8).map(|n| lv[n].len()).collect();
        let curves: Vec<usize> = (1..=8).map(|n| lv[n].iter().filter(|c| is_curve(c) && boundary(c).is_some()).count()).collect();
        case("free polyominoes n = 1..8 (A000105)", "[1, 1, 2, 5, 12, 35, 108, 369]".into(), format!("{free:?}"), free == vec![1, 1, 2, 5, 12, 35, 108, 369], &mut out);
        case("curves n = 1..8 (A000104)", "[1, 1, 2, 5, 12, 35, 107, 363]".into(), format!("{curves:?}"), curves == vec![1, 1, 2, 5, 12, 35, 107, 363], &mut out);
    }
    // NEGATIVE cases: a ring of 8 cells (hole) and two diagonal cells joined round (pinch) must be
    // rejected as curves; a false claim G^2 = 1 + 2^-10 for the unit cell must fall outside the enclosure.
    {
        let ring: Vec<Cl> = vec![(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (0, 2), (1, 2), (2, 2)];
        case("NEGATIVE: 8-cell ring (hole) rejected", "rejected".into(), if is_curve(&ring) { "accepted".into() } else { "rejected".into() }, !is_curve(&ring), &mut out);
        let pinch: Vec<Cl> = vec![(0, 0), (1, 1), (1, 2), (0, 2), (-1, 2), (-1, 1), (-1, 0)];
        let pin_ok = !is_curve(&pinch);
        case("NEGATIVE: 7-cell loop through a corner touch (pinch and hole) rejected", "rejected".into(), if pin_ok { "rejected".into() } else { "accepted".into() }, pin_ok, &mut out);
        let r = analyse(&poly(&[(0, 0)]));
        let claim = S * S + (S * S >> 10);
        let rejected = claim > r.gm.hi || claim < r.gm.lo;
        case("NEGATIVE: unit cell, false claim G^2 = 1 + 2^-10 rejected", "rejected".into(), if rejected { "rejected".into() } else { "accepted".into() }, rejected, &mut out);
        let wrong_rho = r.rho.hi2 < qr(26, 100) && r.rho.lo2 > qr(24, 100);
        case("NEGATIVE: unit cell rho^2 enclosure excludes 0.26", "excluded".into(), if wrong_rho { "excluded".into() } else { "not excluded".into() }, wrong_rho, &mut out);
    }
    let all = ok == tot;
    out.push_str(&format!("validation: refcheck: {ok} of {tot} cases PASS{}\n", if all { "" } else { " -- FAIL; nothing is computed" }));
    (all, out)
}

// ===================================================================== modes
fn check_dump(path: &str, threads: usize) {
    let text = std::fs::read_to_string(path).expect("read dump");
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).collect();
    let next = AtomicUsize::new(0);
    #[derive(Default)]
    struct Tot { n: usize, agree: usize, disagree: Vec<String>, v: [[usize; 3]; 4], rho_exact_both: usize, g_exact_ref: usize, g_exact_ref_in: usize, cells: u64, hit: usize, s_diff: usize, widest_g: f64, listing: Vec<String> }
    let tot: Mutex<Tot> = Mutex::new(Tot::default());
    let sc = q128(S * S);
    std::thread::scope(|scope| { for _ in 0..threads { scope.spawn(|| {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed); if i >= lines.len() { break }
            let f: Vec<&str> = lines[i].split('|').collect();
            let cells = parse_cells(f[0]);
            let nums: Vec<i128> = f[1..8].iter().map(|x| x.parse().unwrap()).collect();
            let (rs2, rlo2, rhi2, mlo2, mhi2, glo2, ghi2) = (nums[0], nums[1], nums[2], nums[3], nums[4], nums[5], nums[6]);
            let mut why: Vec<String> = Vec::new();
            if !is_curve(&cells) { why.push("not a curve by refcheck".into()) }
            let Some(v) = boundary(&cells) else { tot.lock().unwrap().disagree.push(format!("{}: boundary not one cycle", f[0])); continue };
            let r = analyse(&v);
            let (mrl, mrh) = (&r.rho.lo2 * &sc, &r.rho.hi2 * &sc);
            if mrl > q128(rhi2) || mrh < q128(rlo2) { why.push(format!("rho^2 disjoint: refined [{rlo2},{rhi2}] refcheck [{},{}]", f40(&mrl), f40(&mrh))) }
            if r.gm.lo > mhi2 || r.gm.hi < mlo2 { why.push(format!("G^2 disjoint: refined [{mlo2},{mhi2}] refcheck [{},{}]", r.gm.lo, r.gm.hi)) }
            if r.ga.lo > ghi2 || r.ga.hi < glo2 { why.push(format!("g^2 disjoint: refined [{glo2},{ghi2}] refcheck [{},{}]", r.ga.lo, r.ga.hi)) }
            if r.s2 as i128 != rs2 { why.push(format!("S^2 refined {rs2} refcheck {}", r.s2)) }
            let vd = verdicts(&r);
            let mut t = tot.lock().unwrap();
            t.n += 1; t.cells += r.gm.cells + r.ga.cells; if r.gm.hit || r.ga.hit { t.hit += 1 }
            for k in 0..4 { t.v[k][match vd[k] { 0 => 0, 1 => 1, _ => 2 }] += 1 }
            if r.rho.lo2 == r.rho.hi2 && rlo2 == rhi2 { t.rho_exact_both += 1 }
            if mlo2 == mhi2 { t.g_exact_ref += 1; if r.gm.lo <= mlo2 && mlo2 <= r.gm.hi { t.g_exact_ref_in += 1 } }
            let w = (r.gm.hi - r.gm.lo) as f64 / (S * S) as f64; if w > t.widest_g { t.widest_g = w }
            if std::env::var("REFCHECK_LIST").is_ok() {
                t.listing.push(format!("  {} | S^2 {} | rho^2 [{}, {}] (refined [{rlo2},{rhi2}]/2^40) | G^2 [{}, {}]/2^40 (refined [{mlo2},{mhi2}]) | g^2 [{}, {}]/2^40 (refined [{glo2},{ghi2}]) | verdicts R W T O {:?}",
                    f[0], r.s2, f40(&r.rho.lo2), f40(&r.rho.hi2), r.gm.lo, r.gm.hi, r.ga.lo, r.ga.hi, vd));
            }
            if why.is_empty() { t.agree += 1 } else { t.disagree.push(format!("{}: {}", f[0], why.join("; "))) }
        }
    }); } });
    let t = tot.into_inner().unwrap();
    println!("curves {}  agree (rho^2, G^2, g^2 enclosures overlap, S^2 equal) {}  DISAGREE {}", t.n, t.agree, t.disagree.len());
    println!("refcheck's own verdicts [fails PROVED, holds PROVED, undecided]: (R) {:?} (W) {:?} (T) {:?} (O) {:?}", t.v[0], t.v[1], t.v[2], t.v[3]);
    println!("rho^2 exact in both programs {}; refined G^2 exact {} of which inside refcheck's enclosure {}; widest refcheck G^2 enclosure {:.3e} (display); B&B cells {}; budget hit {}", t.rho_exact_both, t.g_exact_ref, t.g_exact_ref_in, t.widest_g, t.cells, t.hit);
    for d in &t.disagree { println!("  DISAGREE {d}") }
    let mut l = t.listing.clone(); l.sort(); for x in &l { println!("{x}") }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (ok, val) = validate();
    print!("{val}");
    if !ok { std::process::exit(1) }
    match a.get(1).map(String::as_str) {
        Some("validate") => {}
        Some("enum") => {
            let nmax: usize = a[2].parse().unwrap();
            let lv = enumerate(nmax);
            let mut out = String::new();
            for n in 1..=nmax {
                let cur: Vec<&Vec<Cl>> = lv[n].iter().filter(|c| is_curve(c)).collect();
                let traced = cur.iter().filter(|c| boundary(c).is_some()).count();
                println!("n = {n}: free polyominoes {}, curves (no hole, no pinch) {}, of which boundary traced as one cycle {}", lv[n].len(), cur.len(), traced);
                for c in cur { out.push_str(&cells_str(c)); out.push('\n'); }
            }
            std::fs::write(&a[3], out).expect("write cells");
        }
        Some("check") => { let th: usize = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(4); check_dump(&a[2], th) }
        _ => println!("usage: refcheck validate | enum NMAX CELLSFILE | check DUMPFILE THREADS"),
    }
}
