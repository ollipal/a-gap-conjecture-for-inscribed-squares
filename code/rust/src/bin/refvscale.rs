// refvscale: referee's independent exact recheck of the note moonshot-variable-scale.md
// (Theorem B "boxes", Proposition 4.1 on common21b, and a parity census that tries to break
// the box theorem).  Written from the definitions; the author's programs vscheck / vspar were
// not used.  Exact rational arithmetic (BigRational) throughout; every decimal printed is
// marked "display" and is never used in a decision.  What cannot be decided is printed as
// UNDECIDED; nothing is guessed.
//
// The only project code used is doorways::exact::{parse_poly, inscribed_squares, Q, Pt}
// (the project's certified exact square list); all geometric tests below are this file's own.
//
// usage: refvscale <dir with the .poly files>      (code/results/barriers)
use doorways::exact::{inscribed_squares, parse_poly, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

fn qi(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}
fn sub(a: &Pt, b: &Pt) -> Pt {
    (&a.0 - &b.0, &a.1 - &b.1)
}
fn dot(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.0 + &a.1 * &b.1
}
fn cross(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.1 - &a.1 * &b.0
}
fn n2(a: &Pt) -> Q {
    dot(a, a)
}
fn d2(a: &Pt, b: &Pt) -> Q {
    n2(&sub(a, b))
}
fn disp(x: &Q) -> f64 {
    doorways::exact::f(x)
}
fn sg(x: &Q) -> i32 {
    if x.is_positive() {
        1
    } else if x.is_negative() {
        -1
    } else {
        0
    }
}

// ---------------------------------------------------------------- primitives (own code)

/// squared distance from p to the closed segment ab
fn ptseg2(p: &Pt, a: &Pt, b: &Pt) -> Q {
    let e = sub(b, a);
    let w = sub(p, a);
    let l = n2(&e);
    if l.is_zero() {
        return n2(&w);
    }
    let u = dot(&w, &e);
    if !u.is_positive() {
        n2(&w)
    } else if u >= l {
        d2(p, b)
    } else {
        let c = cross(&w, &e);
        &c * &c / l
    }
}
/// closed segments ab and cd have a common point
fn seg_meet(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let o1 = sg(&cross(&sub(b, a), &sub(c, a)));
    let o2 = sg(&cross(&sub(b, a), &sub(d, a)));
    let o3 = sg(&cross(&sub(d, c), &sub(a, c)));
    let o4 = sg(&cross(&sub(d, c), &sub(b, c)));
    if o1 * o2 < 0 && o3 * o4 < 0 {
        return true;
    }
    let zero = Q::zero();
    (o1 == 0 && ptseg2(c, a, b) == zero)
        || (o2 == 0 && ptseg2(d, a, b) == zero)
        || (o3 == 0 && ptseg2(a, c, d) == zero)
        || (o4 == 0 && ptseg2(b, c, d) == zero)
}
/// squared distance of two closed segments
fn segseg2(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> Q {
    if seg_meet(a, b, c, d) {
        return Q::zero();
    }
    let mut m = ptseg2(a, c, d);
    for x in [ptseg2(b, c, d), ptseg2(c, a, b), ptseg2(d, a, b)] {
        if x < m {
            m = x;
        }
    }
    m
}
fn simple(v: &[Pt]) -> bool {
    let n = v.len();
    for i in 0..n {
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) {
                continue;
            }
            if seg_meet(&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]) {
                return false;
            }
        }
    }
    // neighbouring sides must meet only in the common vertex
    for i in 0..n {
        let (a, b, c) = (&v[i], &v[(i + 1) % n], &v[(i + 2) % n]);
        if a == b {
            return false;
        }
        if cross(&sub(b, a), &sub(c, b)).is_zero() && dot(&sub(b, a), &sub(c, b)).is_negative() {
            return false;
        }
    }
    true
}
fn area2(v: &[Pt]) -> Q {
    let n = v.len();
    (0..n).fold(Q::zero(), |s, i| s + cross(&v[i], &v[(i + 1) % n]))
}
/// strictly inside (ray to the right, half-open rule); None if p is on the boundary
fn inside(v: &[Pt], p: &Pt) -> Option<bool> {
    let n = v.len();
    let mut odd = false;
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        if ptseg2(p, a, b).is_zero() {
            return None;
        }
        if (a.1 > p.1) != (b.1 > p.1) {
            // x of the side at height p.y, compared with p.x without division
            let s = (&p.1 - &a.1) * (&b.0 - &a.0) - (&p.0 - &a.0) * (&b.1 - &a.1);
            let den = &b.1 - &a.1;
            if sg(&s) * sg(&den) > 0 {
                odd = !odd;
            }
        }
    }
    Some(odd)
}
/// convex hull (monotone chain), counter-clockwise, no collinear points
fn hull(pts: &[Pt]) -> Vec<Pt> {
    let mut p: Vec<Pt> = pts.to_vec();
    p.sort();
    p.dedup();
    if p.len() < 3 {
        return p;
    }
    let mut h: Vec<Pt> = Vec::new();
    for pass in 0..2 {
        let start = h.len();
        let it: Box<dyn Iterator<Item = &Pt>> = if pass == 0 { Box::new(p.iter()) } else { Box::new(p.iter().rev()) };
        for x in it {
            while h.len() >= start + 2 && !cross(&sub(&h[h.len() - 1], &h[h.len() - 2]), &sub(x, &h[h.len() - 1])).is_positive() {
                h.pop();
            }
            h.push(x.clone());
        }
        h.pop();
    }
    h
}
/// squared width of a finite point set = squared width of its hull:
/// the least, over hull sides, of the largest squared distance to the line of the side
fn width2(pts: &[Pt]) -> Q {
    let h = hull(pts);
    if h.len() < 3 {
        return Q::zero();
    }
    let m = h.len();
    let mut best: Option<Q> = None;
    for i in 0..m {
        let e = sub(&h[(i + 1) % m], &h[i]);
        let mut mx = Q::zero();
        for z in &h {
            let c = cross(&e, &sub(z, &h[i]));
            let c2 = &c * &c;
            if c2 > mx {
                mx = c2;
            }
        }
        let w = mx / n2(&e);
        if best.as_ref().map_or(true, |b| w < *b) {
            best = Some(w);
        }
    }
    best.unwrap()
}
/// g(s) = a s^2 + b s + c > 0 for all s in [0,1]  (exact; any sign of a)
fn pos01(a: &Q, b: &Q, c: &Q) -> bool {
    let g1 = a + b + c;
    if !c.is_positive() || !g1.is_positive() {
        return false;
    }
    if !a.is_positive() {
        return true; // concave or linear: the minimum is at an end
    }
    // convex: stationary point s* = -b/(2a); inside (0,1) iff -2a < b < 0
    let two_a = a + a;
    if b.is_negative() && *b > -two_a.clone() {
        // g(s*) = c - b^2/(4a) > 0
        (qi(4, 1) * a * c - b * b).is_positive()
    } else {
        true
    }
}
/// coefficients (a, b, c) of |A + s (B - A) - z|^2
fn quad(a: &Pt, b: &Pt, z: &Pt) -> (Q, Q, Q) {
    let e = sub(b, a);
    let w = sub(a, z);
    (n2(&e), qi(2, 1) * dot(&e, &w), n2(&w))
}
/// the vectors lie in an open half-plane through 0 (a linear function is strictly increasing
/// along a path with these steps)
fn pointed(es: &[Pt]) -> bool {
    for a in es {
        for b in es {
            let cab = cross(a, b);
            if cab.is_negative() {
                continue;
            }
            if cab.is_zero() && !dot(a, b).is_positive() {
                continue;
            }
            let ok = es.iter().all(|k| {
                let c1 = cross(a, k);
                let c2 = cross(k, b);
                if cab.is_zero() {
                    c1.is_zero() && dot(a, k).is_positive()
                } else {
                    !c1.is_negative() && !c2.is_negative()
                }
            });
            if ok {
                return true;
            }
        }
    }
    false
}

/// the four functionals of a polygonal arc given by its break points (first = p, last = q):
/// (d^2, F^2, E^2, w^2).  Maxima of convex functions over a polygonal arc are at break points.
fn arc_data(pts: &[Pt]) -> (Q, Q, Q, Q) {
    let (p, q) = (&pts[0], &pts[pts.len() - 1]);
    let m = ((&p.0 + &q.0) / qi(2, 1), (&p.1 + &q.1) / qi(2, 1));
    let f2 = pts.iter().map(|z| d2(z, &m)).max().unwrap();
    let ep = pts.iter().map(|z| d2(z, p)).max().unwrap();
    let eq = pts.iter().map(|z| d2(z, q)).max().unwrap();
    (d2(p, q), f2, if ep < eq { ep } else { eq }, width2(pts))
}
/// fat: w > d and E > sqrt2 d and F > (sqrt5/2) d   (definition of Phi in the note, 2.2)
fn fat(pts: &[Pt]) -> bool {
    let (dd, f2, e2, w2) = arc_data(pts);
    w2 > dd && e2 > qi(2, 1) * &dd && qi(4, 1) * f2 > qi(5, 1) * dd
}

// ---------------------------------------------------------------- a polygon with its frontier certificates

struct Poly {
    v: Vec<Pt>,
    n: usize,
    /// ca[i][off]: the family "p = v_i fixed, q on side i+off (closed), forward arc from p to q"
    /// is certified not fat for every q != p.  off in 0..=n-2.
    ca: Vec<Vec<bool>>,
    /// cb[j][off]: the family "q = v_j fixed, p on side j-1-off (closed), forward arc from p to q"
    /// is certified not fat for every p != q.  off in 0..=n-2.
    cb: Vec<Vec<bool>>,
}
impl Poly {
    fn new(v: Vec<Pt>) -> Poly {
        let n = v.len();
        let mut p = Poly { v, n, ca: vec![], cb: vec![] };
        p.ca = (0..n).map(|i| (0..n - 1).map(|off| p.cert(i, off, true)).collect()).collect();
        p.cb = (0..n).map(|j| (0..n - 1).map(|off| p.cert(j, off, false)).collect()).collect();
        p
    }
    fn edge(&self, k: usize) -> Pt {
        sub(&self.v[(k + 1) % self.n], &self.v[k % self.n])
    }
    /// Certificate that a whole frontier family is not fat.  Sufficient tests only:
    ///  (seg)  the arc is a segment (w = 0);
    ///  (mono) the sides of the arc lie in an open half-plane of directions, so the arc lies
    ///         between two parallel lines through p and q and w <= d  (jt:width(4));
    ///  (E-m)  max over the arc of |z - M|^2 < 2 |P - M|^2 for every position of the moving end M;
    ///  (E-f)  max over the arc of |z - P|^2 < 2 |P - M|^2 for every position.
    /// In (E-m), (E-f) the maximum over the arc is attained at a break point, and each
    /// inequality is a quadratic in the position s in [0,1], decided exactly by pos01.
    fn cert(&self, fix: usize, off: usize, forward: bool) -> bool {
        let n = self.n;
        let p = &self.v[fix];
        // moving side and the break points strictly between the fixed end and the moving side
        let (side, between): (usize, Vec<usize>) = if forward {
            ((fix + off) % n, (1..=off).map(|t| (fix + t) % n).collect())
        } else {
            ((fix + n - 1 - off) % n, (1..=off).map(|t| (fix + n - t) % n).collect())
        };
        if off == 0 {
            return true; // (seg): the arc is a part of one side
        }
        let es: Vec<Pt> = if forward { (0..=off).map(|t| self.edge(fix + t)).collect() } else { (0..=off).map(|t| self.edge(fix + n - 1 - t)).collect() };
        if pointed(&es) {
            return true; // (mono)
        }
        let (a, b) = (&self.v[side], &self.v[(side + 1) % n]);
        let (pa, pb, pc) = quad(a, b, p); // |M - P|^2
        if !pos01(&pa, &pb, &pc) {
            return false; // the moving end can reach the fixed end: not handled, UNDECIDED
        }
        let two = qi(2, 1);
        // (E-m)
        let em = between.iter().all(|&k| {
            let (za, zb, zc) = quad(a, b, &self.v[k]);
            pos01(&(&two * &pa - za), &(&two * &pb - zb), &(&two * &pc - zc))
        });
        if em {
            return true;
        }
        // (E-f)
        between.iter().all(|&k| {
            let c = d2(&self.v[k], p);
            pos01(&(&two * &pa), &(&two * &pb), &(&two * &pc - c))
        })
    }
    /// break points of the forward arc from the point (e1,u1) to the point (e2,u2), ends included
    fn arc(&self, a: &(usize, Q), b: &(usize, Q)) -> Vec<Pt> {
        let n = self.n;
        let mut m = (b.0 + n - a.0) % n;
        if m == 0 && a.1 > b.1 {
            m = n;
        }
        let mut pts = vec![self.at(a)];
        for t in 1..=m {
            pts.push(self.v[(a.0 + t) % n].clone());
        }
        pts.push(self.at(b));
        pts
    }
    fn at(&self, a: &(usize, Q)) -> Pt {
        let (p, q) = (&self.v[a.0], &self.v[(a.0 + 1) % self.n]);
        (&p.0 + &a.1 * (&q.0 - &p.0), &p.1 + &a.1 * (&q.1 - &p.1))
    }
}

/// a box of whole sides, in the note's notation: H runs from vertex h0 forward over len sides;
/// I^L = the first a sides, I^R = the sides from b to len (0 < a <= b < len), or I^L = I^R = H (equal).
#[derive(Clone, Copy, Debug)]
struct BoxS {
    h0: usize,
    a: usize,
    b: usize,
    len: usize,
    equal: bool,
}
impl BoxS {
    /// (B2): the whole frontier is certified not fat
    fn frontier_ok(&self, p: &Poly) -> bool {
        let n = p.n;
        let (h0, a, b, l) = (self.h0, self.a, self.b, self.len);
        if self.equal {
            // p = first point, q on any side of H; q = last point, p on any side of H
            (0..l).all(|off| p.ca[h0][off]) && (0..l).all(|off| p.cb[(h0 + l) % n][off])
        } else {
            // p = v_h0 or v_{h0+a}, q on the sides b..len-1; q = v_{h0+b} or v_{h0+len}, p on the sides 0..a-1
            (b..l).all(|k| p.ca[h0][k] && p.ca[(h0 + a) % n][k - a]) && (0..a).all(|k| p.cb[(h0 + b) % n][b - 1 - k] && p.cb[(h0 + l) % n][l - 1 - k])
        }
    }
    /// position of a curve point relative to h0, in [0, n)
    fn rel(&self, n: usize, x: &(usize, Q)) -> Q {
        Q::from_integer(BigInt::from(((x.0 + n - self.h0) % n) as i64)) + &x.1
    }
    /// 1 = the oriented pair (x, y) is in Om; 2 = on its frontier (closure minus Om); 0 = neither
    fn class(&self, n: usize, x: &(usize, Q), y: &(usize, Q)) -> u8 {
        let (rx, ry) = (self.rel(n, x), self.rel(n, y));
        let q = |k: usize| Q::from_integer(BigInt::from(k as i64));
        let (lo1, hi1, lo2, hi2) = if self.equal { (q(0), q(self.len), q(0), q(self.len)) } else { (q(0), q(self.a), q(self.b), q(self.len)) };
        if !(rx < ry) {
            return 0;
        }
        if rx > lo1 && rx < hi1 && ry > lo2 && ry < hi2 {
            1
        } else if rx >= lo1 && rx <= hi1 && ry >= lo2 && ry <= hi2 {
            2
        } else {
            0
        }
    }
}

/// a cyclic square: its corners as curve points in the positive order along the polygon
struct CSq {
    idx: usize,
    side2: Q,
    pos: Vec<(usize, Q)>,
    at_vertex: bool,
}
/// exact list of squares -> cyclic squares; returns (cyclic squares, number of non-cyclic squares, families)
fn cyclic_squares(p: &Poly) -> (Vec<CSq>, usize, usize, usize) {
    let n = p.n;
    let sq = inscribed_squares(&p.v);
    let mut out = vec![];
    let mut noncyc = 0;
    for (idx, s) in sq.squares.iter().enumerate() {
        let mut pos: Vec<(usize, Q)> = vec![];
        let mut at_vertex = false;
        for j in 0..4 {
            let e = s.edges[j];
            let (a, b) = (&p.v[e], &p.v[(e + 1) % n]);
            let ab = sub(b, a);
            let w = sub(&s.corners[j], a);
            assert!(cross(&ab, &w).is_zero(), "corner not on the line of its side");
            let u = dot(&w, &ab) / n2(&ab);
            assert!(!u.is_negative() && u <= Q::one(), "corner not on its side");
            if u.is_zero() || u.is_one() {
                at_vertex = true;
            }
            if u.is_one() {
                pos.push(((e + 1) % n, Q::zero()));
            } else {
                pos.push((e, u));
            }
        }
        // the four sides must be equal and the angle right (independent check of the list)
        for j in 0..4 {
            let e1 = sub(&s.corners[(j + 1) % 4], &s.corners[j]);
            let e2 = sub(&s.corners[(j + 2) % 4], &s.corners[(j + 1) % 4]);
            assert!(n2(&e1) == s.side2 && dot(&e1, &e2).is_zero(), "not a square");
        }
        let desc = |q: &Vec<(usize, Q)>| (0..4).filter(|&j| !(q[j] < q[(j + 1) % 4])).count();
        let rev: Vec<(usize, Q)> = pos.iter().rev().cloned().collect();
        let ord = if desc(&pos) == 1 {
            Some(pos.clone())
        } else if desc(&rev) == 1 {
            Some(rev)
        } else {
            None
        };
        match ord {
            Some(o) => out.push(CSq { idx, side2: s.side2.clone(), pos: o, at_vertex }),
            None => noncyc += 1,
        }
    }
    (out, noncyc, sq.squares.len(), sq.families.len())
}

fn load(dir: &str, name: &str) -> Option<Poly> {
    let text = std::fs::read_to_string(format!("{dir}/{name}.poly")).ok()?;
    let mut v = parse_poly(text.lines().next()?).ok()?;
    if area2(&v).is_negative() {
        v.reverse();
    }
    Some(Poly::new(v))
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| "results/barriers".to_string());
    let mut ok = true;
    let mut chk = |name: &str, got: bool| {
        println!("validation: {}: {}", name, if got { "PASS" } else { "FAIL" });
        ok &= got;
    };
    let pt = |x: (i64, i64), y: (i64, i64)| -> Pt { (qi(x.0, x.1), qi(y.0, y.1)) };
    let ip = |x: i64, y: i64| -> Pt { (qi(x, 1), qi(y, 1)) };

    // ------------------------------------------------------------ validation (answers known by hand)
    println!("refvscale: referee's exact recheck of moonshot-variable-scale.md; validation first");
    chk("ptseg2 (3,4) to (0,0)-(10,0) = 16", ptseg2(&ip(3, 4), &ip(0, 0), &ip(10, 0)) == qi(16, 1));
    chk("ptseg2 (-3,4) to (0,0)-(10,0) = 25 (end point)", ptseg2(&ip(-3, 4), &ip(0, 0), &ip(10, 0)) == qi(25, 1));
    chk("ptseg2 (1,1) to (0,0)-(4,3) = 1/25 (oblique)", ptseg2(&ip(1, 1), &ip(0, 0), &ip(4, 3)) == qi(1, 25));
    chk("segseg2 opposite sides of the unit square = 1", segseg2(&ip(0, 0), &ip(1, 0), &ip(1, 1), &ip(0, 1)) == qi(1, 1));
    chk("segseg2 (0,0)-(1,0) and (3,4)-(3,9) = 20", segseg2(&ip(0, 0), &ip(1, 0), &ip(3, 4), &ip(3, 9)) == qi(20, 1));
    chk("NEGATIVE segseg2 of crossing segments = 0", segseg2(&ip(0, 0), &ip(2, 2), &ip(0, 2), &ip(2, 0)).is_zero());
    chk("NEGATIVE segseg2 of touching segments (T) = 0", segseg2(&ip(0, 0), &ip(2, 0), &ip(1, 0), &ip(1, 5)).is_zero());
    chk("width^2 of the 3-4-5 triangle = 144/25", width2(&[ip(0, 0), ip(4, 0), ip(4, 3)]) == qi(144, 25));
    chk("width^2 of the 2x2 square with an interior point = 4", width2(&[ip(0, 0), ip(2, 0), ip(2, 2), ip(0, 2), ip(1, 1)]) == qi(4, 1));
    chk("NEGATIVE width^2 of collinear points = 0", width2(&[ip(0, 0), ip(1, 1), ip(5, 5)]).is_zero());
    chk("pos01 (4,-4,2) > 0", pos01(&qi(4, 1), &qi(-4, 1), &qi(2, 1)));
    chk("NEGATIVE pos01 (4,-4,1) has the zero 1/2", !pos01(&qi(4, 1), &qi(-4, 1), &qi(1, 1)));
    chk("NEGATIVE pos01 (1,-3,1): g(1) = -1", !pos01(&qi(1, 1), &qi(-3, 1), &qi(1, 1)));
    chk("pos01 concave (-1,1,1/10) > 0", pos01(&qi(-1, 1), &qi(1, 1), &qi(1, 10)));
    chk("NEGATIVE pos01 concave (-1,0,1): g(1) = 0", !pos01(&qi(-1, 1), &qi(0, 1), &qi(1, 1)));
    chk("pos01 (1,1,1): stationary point outside", pos01(&qi(1, 1), &qi(1, 1), &qi(1, 1)));
    chk("pointed: steps (1,0),(0,1) (quarter turn)", pointed(&[ip(1, 0), ip(0, 1)]));
    chk("NEGATIVE pointed: steps (1,0),(0,1),(-1,0) (half turn)", !pointed(&[ip(1, 0), ip(0, 1), ip(-1, 0)]));
    chk("NEGATIVE pointed: steps (1,0),(-2,0)", !pointed(&[ip(1, 0), ip(-2, 0)]));
    // three sides of the unit square: d = 1, F^2 = 5/4, E^2 = 2, w^2 = 1: the boundary case, NOT fat
    let u3 = [ip(0, 1), ip(0, 0), ip(1, 0), ip(1, 1)];
    let (dd, f2, e2, w2) = arc_data(&u3);
    chk("three sides of the unit square: d^2 = 1, F^2 = 5/4, E^2 = 2, w^2 = 1", dd == qi(1, 1) && f2 == qi(5, 4) && e2 == qi(2, 1) && w2 == qi(1, 1));
    chk("NEGATIVE three sides of a square are not fat (equality in all three)", !fat(&u3));
    // special trapezoid of convex type a = 13, b = 3, H = 12 (distances 13,13,13,3, diagonals^2 = a^2 + ab = 208)
    let tz = [pt((-3, 2), (0, 1)), pt((-13, 2), (12, 1)), pt((13, 2), (12, 1)), pt((3, 2), (0, 1))];
    chk(
        "special trapezoid (13,13,13,3): sides and diagonals (e^2 = 208)",
        d2(&tz[0], &tz[1]) == qi(169, 1) && d2(&tz[1], &tz[2]) == qi(169, 1) && d2(&tz[2], &tz[3]) == qi(169, 1) && d2(&tz[0], &tz[3]) == qi(9, 1) && d2(&tz[0], &tz[2]) == qi(208, 1) && d2(&tz[1], &tz[3]) == qi(208, 1),
    );
    chk("the arc x1 x2 x3 x4 of that trapezoid IS fat (jt:trap)", fat(&tz));
    // a closed polygon through the trapezoid: the frontier family p = x1, q on the side x3 x4 contains
    // the fat pair (x1, x4); the certificate must refuse it.
    let tp = Poly::new(vec![tz[0].clone(), tz[3].clone(), tz[2].clone(), tz[1].clone()]); // ccw: x1, x4, x3, x2
    // forward from x4 (vertex 1) over sides 1,2,3 to x1: fixed q = x1 = v_0, p on side 1 (x4 x3): arc p..x3..x2..x1
    chk("NEGATIVE frontier certificate refuses the family that ends in the fat trapezoid arc", !tp.cb[0][2]);
    chk("frontier certificate accepts a two-side family (monotone)", tp.ca[1][1]);
    chk("simple: the trapezoid polygon", simple(&tp.v));
    chk("NEGATIVE simple: bow-tie 0,0;1,1;1,0;0,1", !simple(&[ip(0, 0), ip(1, 1), ip(1, 0), ip(0, 1)]));
    chk("inside: (1,1) in the 2x2 square", inside(&[ip(0, 0), ip(2, 0), ip(2, 2), ip(0, 2)], &ip(1, 1)) == Some(true));
    chk("NEGATIVE inside: (3,1) outside the 2x2 square", inside(&[ip(0, 0), ip(2, 0), ip(2, 2), ip(0, 2)], &ip(3, 1)) == Some(false));
    chk("NEGATIVE inside: (2,1) on the boundary is reported as undecided", inside(&[ip(0, 0), ip(2, 0), ip(2, 2), ip(0, 2)], &ip(2, 1)).is_none());
    // squares of a triangle: 3, all cyclic (a convex curve)
    let t3 = Poly::new(parse_poly("0,0;14,0;5,12").unwrap());
    let (c3, nc3, all3, fam3) = cyclic_squares(&t3);
    chk("triangle 13-14-15: 3 squares, all cyclic, no family", all3 == 3 && c3.len() == 3 && nc3 == 0 && fam3 == 0);
    // box classification on the triangle: H = sides 0,1 from vertex 0, equal box
    let bx = BoxS { h0: 0, a: 0, b: 0, len: 2, equal: true };
    chk(
        "box classes: inside, frontier, outside, wrong order",
        bx.class(3, &(0, qi(1, 2)), &(1, qi(1, 2))) == 1 && bx.class(3, &(0, qi(0, 1)), &(1, qi(1, 2))) == 2 && bx.class(3, &(0, qi(1, 2)), &(2, qi(1, 2))) == 0 && bx.class(3, &(1, qi(1, 2)), &(0, qi(1, 2))) == 0,
    );
    if !ok {
        println!("VALIDATION FAILED; no result is reported");
        return;
    }
    println!("validation: all PASS");

    // ------------------------------------------------------------ A. common21b: data
    println!();
    println!("== A. common21b: the polygon and the quoted data");
    let Some(p) = load(&dir, "common21b") else {
        println!("UNDECIDED: cannot read {dir}/common21b.poly");
        return;
    };
    let (v, n) = (&p.v, p.n);
    let a_ok = n == 21 && simple(v) && area2(v).is_positive();
    println!("A1 n = {n}, simple (exact, own test): {}, positively oriented as stored: {}", simple(v), area2(v).is_positive());
    let door = d2(&v[5], &v[10]);
    println!("A2 |v5 v10|^2 = {} (the note: 40009/250000): {}", door, door == qi(40009, 250000));
    let (csq, noncyc, nsq, nfam) = cyclic_squares(&p);
    let s2max = csq.iter().map(|s| s.side2.clone()).max().unwrap();
    let s2ref = "3480690298185805256297/8783945709097395380".parse::<Q>().unwrap();
    println!("A3 exact square list: {nsq} squares, {nfam} sliding families; cyclic {}, not cyclic {noncyc}; corners at a vertex: {}", csq.len(), csq.iter().filter(|s| s.at_vertex).count());
    println!("A4 S^2 = {} (= the value in common21b.barrier.txt: {}); S = {:.6} (display)", s2max, s2max == s2ref, disp(&s2max).sqrt());
    if !a_ok || nfam != 0 {
        println!("UNDECIDED: the polygon is not as expected; stop");
        return;
    }

    // ------------------------------------------------------------ B. hypotheses of Theorem B
    println!();
    println!("== B. Theorem B for common21b: tau = 39/10, one box I^L = v4..v7 (sides 4,5,6), I^R = v8..v11 (sides 8,9,10)");
    let tau2 = qi(1521, 100);
    let bx = BoxS { h0: 4, a: 3, b: 4, len: 7, equal: false };
    // the point c: the referee uses c = (10,10) (a rational point; no incentre is needed for Theorem B)
    let c = ip(10, 10);
    let rc2 = (0..n).map(|i| ptseg2(&c, &v[i], &v[(i + 1) % n])).min().unwrap();
    let c_in = inside(v, &c) == Some(true);
    let b0a = qi(5, 1) * &tau2 < qi(4, 1) * &rc2;
    let b0b = qi(2, 1) * &tau2 < rc2;
    println!("B0 c = (10,10): inside (exact): {c_in}; r_c^2 = dist(c, J)^2 = {} ({:.6} display)", rc2, disp(&rc2));
    println!("B0 tau < (2/sqrt5) r_c, i.e. 5 tau^2 < 4 r_c^2: {b0a};  sqrt2 tau < r_c (so min(sqrt2 tau, r_c) = sqrt2 tau): {b0b}");
    // the author's version uses an incentre c0: it needs rho > 71/10 + 1/9; rho >= r_c
    let need = qi(71, 10) + qi(1, 9);
    let ymin = v.iter().map(|z| z.1.clone()).min().unwrap();
    let b0c = rc2 > &need * &need && ymin == qi(-71, 10);
    println!("B0 (the author's choice c = c0) min y over J = {} and rho^2 >= r_c^2 > (71/10 + 1/9)^2: {b0c}; so every incentre has y > 1/9", ymin);
    let ymax_h = (4..=11).map(|k| v[k].1.clone()).max().unwrap();
    let b1 = ymax_h < c.1 && ymax_h == qi(1, 9);
    println!("B1 H = v4..v11 lies in y <= {} (= 1/9), c has y = 10: H is an h_c-set: {b1}", ymax_h);
    // (B2)
    let mut b2 = true;
    for (fixname, fix, sides, fwd) in [("p = v4", 4usize, [8usize, 9, 10], true), ("p = v7", 7, [8, 9, 10], true), ("q = v8", 8, [4, 5, 6], false), ("q = v11", 11, [4, 5, 6], false)] {
        for s in sides {
            let got = if fwd { p.ca[fix][s - fix] } else { p.cb[fix][fix - 1 - s] };
            // independent of the certificate: the definition of "fat" at 257 rational positions of the moving end
            let mut samples_fat = 0;
            let mut least: Option<Q> = None; // least of 2 d^2 - E^2 over the samples (display)
            for k in 0..=256 {
                let u = qi(k, 256);
                let (x, y) = if fwd { ((fix, Q::zero()), if k == 256 { ((s + 1) % n, Q::zero()) } else { (s, u) }) } else { (if k == 256 { ((s + 1) % n, Q::zero()) } else { (s, u) }, (fix, Q::zero())) };
                if x == y {
                    continue;
                }
                let pts = p.arc(&x, &y);
                if fat(&pts) {
                    samples_fat += 1;
                }
                let (dd, _, e2, _) = arc_data(&pts);
                let m = qi(2, 1) * dd - e2;
                if least.as_ref().map_or(true, |l| m < *l) {
                    least = Some(m);
                }
            }
            println!(
                "B2 frontier {fixname}, {} on side {s}: certificate (whole family, exact): {}; 257 exact samples: {} fat; least 2 d^2 - E^2 on the samples {:.4} (display)",
                if fwd { "q" } else { "p" },
                if got { "NOT FAT" } else { "UNDECIDED" },
                samples_fat,
                disp(&least.unwrap())
            );
            b2 &= got && samples_fat == 0;
        }
    }
    println!("B2 all 12 frontier families certified not fat: {b2}   (BoxS::frontier_ok: {})", bx.frontier_ok(&p));
    // (B3)
    let stretch = |i: usize, j: usize| -> bool {
        // the sides i, i+1, ..., j (forward) are a monotone stretch
        let m = (j + n - i) % n;
        pointed(&(0..=m).map(|t| p.edge(i + t)).collect::<Vec<_>>())
    };
    let mut b3 = true;
    let mut listed = vec![];
    for (label, t2) in [("1/2", qi(1, 4)), ("39/10", tau2.clone())] {
        println!("B3 pairs of sides without a common vertex at distance < {label} (exact):");
        let mut cnt = 0;
        for i in 0..n {
            for j in i + 1..n {
                if j == i + 1 || (i == 0 && j == n - 1) {
                    continue;
                }
                let dd = segseg2(&v[i], &v[i + 1], &v[j], &v[(j + 1) % n]);
                if dd >= t2 {
                    continue;
                }
                cnt += 1;
                if label != "39/10" {
                    println!("   ({i},{j}) distance {:.6} (display)", disp(&dd).sqrt());
                    continue;
                }
                let how = if stretch(i, j) {
                    "arc along the sides i..j is monotone in a direction: width <= |p - q| < tau".to_string()
                } else if stretch(j, i) {
                    "arc along the sides j..i is monotone in a direction: width <= |p - q| < tau".to_string()
                } else if (4..=6).contains(&i) && (8..=10).contains(&j) {
                    // box pair unless an end point of I^L or I^R is involved: those must be at distance >= tau
                    let mut okp = true;
                    for k in [4usize, 7] {
                        // p = v_k on side i (only if v_k is an end of side i), q on side j
                        if k == i || k == i + 1 {
                            okp &= ptseg2(&v[k], &v[j], &v[j + 1]) >= tau2;
                        }
                    }
                    for k in [8usize, 11] {
                        if k == j || k == j + 1 {
                            okp &= ptseg2(&v[k], &v[i], &v[i + 1]) >= tau2;
                        }
                    }
                    if okp {
                        "every pair closer than tau is a pair of the open box (the end points of I^L, I^R on these sides are at distance >= tau from the other side)".to_string()
                    } else {
                        b3 = false;
                        "FAILS: a frontier pair closer than tau exists and no confined arc is certified".to_string()
                    }
                } else {
                    b3 = false;
                    "FAILS: not covered".to_string()
                };
                listed.push((i, j));
                println!("   ({i},{j}) distance {:.6} (display): {how}", disp(&dd).sqrt());
            }
        }
        println!("   total {cnt}");
    }
    let author = vec![(4, 6), (4, 9), (4, 10), (5, 9), (5, 10), (6, 9), (6, 10), (8, 10), (17, 19), (17, 20), (18, 20)];
    println!("B3 the list at 39/10 equals the author's list of 11 pairs: {}", listed == author);
    println!("B3 (pairs on one side: width 0; on two sides with a common vertex: width <= |p - q|, jt:width(4)) holds: {b3}");
    let hyp = c_in && b0a && b1 && b2 && b3;
    println!("B  RESULT: hypotheses (B1), (B2), (B3) of Theorem B at tau = 39/10 with c = (10,10): {}", if hyp { "ALL VERIFIED (exact)" } else { "NOT verified" });

    // ------------------------------------------------------------ C. the 15 squares against W = W_a u Om
    println!();
    println!("== C. the exact squares of common21b against W = W_a(39/10) u Om   (a test of the theorem, not a proof)");
    let (mut n_in, mut n_bd, mut n_out) = (0, 0, 0);
    let mut least_out: Option<Q> = None;
    for s in &csq {
        let mut flags = vec![];
        for i in 0..4 {
            let (x, y) = (&s.pos[i], &s.pos[(i + 3) % 4]); // T_i: from p_i forward to p_{i-1}
            let pts = p.arc(x, y);
            let (_, f2, e2, w2) = arc_data(&pts);
            let conf = qi(4, 1) * &f2 < qi(5, 1) * &tau2 || e2 < qi(2, 1) * &tau2 || w2 < tau2;
            let weak = qi(4, 1) * &f2 <= qi(5, 1) * &tau2 || e2 <= qi(2, 1) * &tau2 || w2 <= tau2;
            let cl = bx.class(n, x, y);
            flags.push((conf, weak && !conf, cl == 1, cl == 2));
        }
        let inw = flags.iter().any(|f| f.0 || f.2);
        let onb = !inw && flags.iter().any(|f| f.1 || f.3);
        let how: Vec<String> = flags.iter().enumerate().filter(|(_, f)| f.0 || f.1 || f.2 || f.3).map(|(i, f)| format!("marking {}: W_a {} dW_a {} Om {} dOm {}", i + 1, f.0, f.1, f.2, f.3)).collect();
        if inw {
            n_in += 1;
        } else if onb {
            n_bd += 1;
        } else {
            n_out += 1;
            if least_out.as_ref().map_or(true, |l| s.side2 < *l) {
                least_out = Some(s.side2.clone());
            }
        }
        println!(
            "C  square {:2}: side {:.6} (display), sides of the polygon {:?}, corner at a vertex {}: {}{}",
            s.idx,
            disp(&s.side2).sqrt(),
            s.pos.iter().map(|x| x.0).collect::<Vec<_>>(),
            s.at_vertex,
            if inw { "a marking IN W" } else if onb { "a marking ON dW" } else { "no marking in W" },
            if how.is_empty() { String::new() } else { format!(" [{}]", how.join("; ")) }
        );
    }
    let lo = least_out.unwrap();
    println!("C  RESULT: cyclic squares {}; with a marking in W: {n_in} (even: {}); on the boundary only: {n_bd}; with no marking in W: {n_out} (odd: {})", csq.len(), n_in % 2 == 0, n_out % 2 == 1);
    println!("C  least side^2 among the squares with no marking in W: {} ; >= (39/10)^2: {} ; side {:.6} (display)", lo, lo >= tau2, disp(&lo).sqrt());

    // ------------------------------------------------------------ D. attack: parity census over all boxes of whole sides
    println!();
    println!("== D. attack on the box theorem: for every box of whole sides whose frontier is certified not fat,");
    println!("   the region W = Om alone satisfies (S1), (S2), (c) of el:PW, so by el:PWodd the number of cyclic squares");
    println!("   with a marking in Om must be EVEN when the polygon is in general position and no marking is on the frontier.");
    println!("   An odd count would refute el:PW, or Theorem B, or the square list.  (General position is quoted from summary.txt.)");
    for name in ["common21b", "common21", "spike_dumbbell", "m4pos12", "P100", "H100", "doorway_rec_push_fwd_s3_round6", "gon41", "arm_family_G100", "best_gap_40"] {
        let Some(pp) = load(&dir, name) else {
            println!("D  {name}: UNDECIDED (file not read)");
            continue;
        };
        let nn = pp.n;
        if nn < 5 || !simple(&pp.v) {
            println!("D  {name}: skipped (n < 5 or not simple)");
            continue;
        }
        let (cs, nc, all, fam) = cyclic_squares(&pp);
        if fam != 0 {
            println!("D  {name}: skipped (sliding families: the list of squares is not complete)");
            continue;
        }
        let (mut boxes, mut cert, mut with_sq, mut odd, mut onfr) = (0u64, 0u64, 0u64, 0u64, 0u64);
        let mut hist = [0u64; 8];
        let mut odd_list = vec![];
        let mut ex: Option<(BoxS, usize)> = None;
        for h0 in 0..nn {
            for len in 1..nn {
                // H = len sides from vertex h0; it misses at least one side
                let mut cands = vec![BoxS { h0, a: 0, b: 0, len, equal: true }];
                for a in 1..len {
                    for b in a..len {
                        cands.push(BoxS { h0, a, b, len, equal: false });
                    }
                }
                for bxs in cands {
                    boxes += 1;
                    if !bxs.frontier_ok(&pp) {
                        continue;
                    }
                    cert += 1;
                    let mut cnt = 0usize;
                    let mut fr = false;
                    for s in &cs {
                        let mut ins = false;
                        for i in 0..4 {
                            match bxs.class(nn, &s.pos[i], &s.pos[(i + 3) % 4]) {
                                1 => ins = true,
                                2 => fr = true,
                                _ => {}
                            }
                        }
                        if ins {
                            cnt += 1;
                        }
                    }
                    if fr {
                        onfr += 1;
                        continue;
                    }
                    hist[cnt.min(7)] += 1;
                    if cnt > 0 {
                        with_sq += 1;
                        if ex.map_or(true, |e| cnt > e.1) {
                            ex = Some((bxs, cnt));
                        }
                    }
                    if cnt % 2 == 1 {
                        odd += 1;
                        if odd_list.len() < 5 {
                            odd_list.push(bxs);
                        }
                    }
                }
            }
        }
        println!(
            "D  {name}: n = {nn}, squares {all} (cyclic {}, not cyclic {nc}); boxes {boxes}, frontier certified not fat {cert}, of these with a marking on the frontier {onfr} (skipped); squares inside: 0 in {}, 1 in {}, 2 in {}, 3 in {}, 4 in {}, more in {}; boxes with a square inside {with_sq}; ODD COUNTS: {odd}{}{}",
            cs.len(),
            hist[0],
            hist[1],
            hist[2],
            hist[3],
            hist[4],
            hist[5] + hist[6] + hist[7],
            if odd > 0 { format!("  <-- {:?}", odd_list) } else { String::new() },
            ex.map_or(String::new(), |e| format!("; example with most squares: {:?} ({} squares)", e.0, e.1))
        );
    }
    println!();
    println!("refvscale: done");
}
