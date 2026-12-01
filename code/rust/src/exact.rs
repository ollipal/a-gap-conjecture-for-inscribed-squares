//! Exact rational geometry of a polygon: inscribed squares, doorways, area shares, inradius.
//!
//! No floating-point number decides anything here.  Floats appear in two places only, and
//! both are guesses that are then checked exactly: where to look for a deep point, and in
//! which order to visit the squares of a covering.
//!
//! # Definitions
//! `P` is a simple polygon, `d(x)` the distance from `x` to its boundary, `rho = max d`.
//! A *chord* is a segment `ab` inside `P` with `a`, `b` on the boundary; its *level* is
//! `r = |ab| / 2`.  Every point of the chord has `d <= r`, so the set `{d > r}` cannot cross
//! it.  The chord is a *split* if it is a saddle of `d` (no boundary point inside the disc on
//! `ab`, i.e. `d(midpoint)^2 = r^2`) and both pieces it cuts `P` into contain a point with
//! `d > r`.
//!
//! * `r*` = the lowest level of a split, `rho` if there is none (the trapped-ball radius).
//! * the *share* of a split = area of its smaller piece / area of `P`.
//! * `Y_A(theta)` = the lowest level of a split with share at least `theta`, `rho` if none.
//!
//! # Candidates
//! The lowest split of any kind is a locally shortest chord, so its ends are two reflex
//! vertices, or a reflex vertex and its foot in the interior of an edge.  All such chords are
//! enumerated.  Chords that are not saddles repeat a separation that a lower chord already
//! makes; [`analyse`] counts how many of them lie below the lowest split and separate two
//! deep places (it must be zero for `r*` to be right, and the program says so if it is not).
//!
//! # What is proved, and how
//! * `r^2`, the shares and the areas are rational numbers.
//! * "the chord lies inside `P`", "`P` is simple", "the chord is a saddle": exact sign tests.
//! * "this piece has a point deeper than `r`": a rational witness `x` with `d(x)^2 > r^2`.
//! * "this piece has no point deeper than `(1 + eps) r`": a covering by squares whose centre
//!   `c` satisfies `d(c) + half diagonal <= (1 + eps) r`; `d` is 1-Lipschitz.  Square roots are
//!   replaced by rational upper and lower bounds.
//! * A chord with neither proof on some piece is reported as undecided, never dropped.  That
//!   happens only when a piece's deepest point exceeds `r` by less than the factor `eps`.
//! * `rho` is enclosed in `[lo, lo (1 + eps)]` by branch and bound.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeSet, BinaryHeap};

/// An exact rational number.
pub type Q = BigRational;
/// An exact point.
pub type Pt = (Q, Q);

fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

/// Parses `12`, `-3.25`, `7/3`.
pub fn parse_q(s: &str) -> Result<Q, String> {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') {
        let (a, b) = (parse_q(a)?, parse_q(b)?);
        if b.is_zero() {
            return Err(format!("zero denominator in {s}"));
        }
        return Ok(a / b);
    }
    let (neg, body) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (int, frac) = body.split_once('.').unwrap_or((body, ""));
    if int.is_empty() && frac.is_empty() || !int.chars().chain(frac.chars()).all(|c| c.is_ascii_digit()) {
        return Err(format!("not a number: {s}"));
    }
    let digits: BigInt = format!("{int}{frac}").parse().map_err(|_| format!("not a number: {s}"))?;
    let den = num_traits::pow(BigInt::from(10), frac.len());
    let v = Q::new(digits, den);
    Ok(if neg { -v } else { v })
}

/// Parses `x,y;x,y;...` (an optional leading `POLY` is ignored).
pub fn parse_poly(text: &str) -> Result<Vec<Pt>, String> {
    let text = text.trim();
    let text = text.strip_prefix("POLY").unwrap_or(text);
    let mut out = Vec::new();
    for pair in text.split(';').filter(|p| !p.trim().is_empty()) {
        let (x, y) = pair.split_once(',').ok_or_else(|| format!("expected x,y in {pair}"))?;
        out.push((parse_q(x)?, parse_q(y)?));
    }
    if out.len() < 3 {
        return Err("a polygon needs at least three vertices".into());
    }
    Ok(out)
}

/// Decimal rendering of a rational, for printing only.
pub fn f(x: &Q) -> f64 {
    x.to_f64().unwrap_or(f64::NAN)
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

/// Rational lower bound for `sqrt(x)`, relative error below `10^-14`.
pub fn sqrt_down(x: &Q) -> Q {
    if !x.is_positive() {
        return Q::zero();
    }
    let s = num_traits::pow(BigInt::from(10), 14);
    let n = x.numer() * x.denom() * &s * &s;
    Q::new(n.sqrt(), x.denom() * &s)
}

/// Rational upper bound for `sqrt(x)`.
pub fn sqrt_up(x: &Q) -> Q {
    if !x.is_positive() {
        return Q::zero();
    }
    let s = num_traits::pow(BigInt::from(10), 14);
    let n = x.numer() * x.denom() * &s * &s;
    Q::new(n.sqrt() + BigInt::one(), x.denom() * &s)
}

/// A rational number above `sqrt(2)`.
fn sqrt2_up() -> Q {
    Q::new(BigInt::from(14_142_136), BigInt::from(10_000_000))
}

/// Exact squared distance from `p` to the segment `ab`.
pub fn seg_d2(p: &Pt, a: &Pt, b: &Pt) -> Q {
    let d = sub(b, a);
    let mut t = dot(&sub(p, a), &d) / dot(&d, &d);
    if t.is_negative() {
        t = Q::zero();
    } else if t > Q::one() {
        t = Q::one();
    }
    let e = (&a.0 + &t * &d.0 - &p.0, &a.1 + &t * &d.1 - &p.1);
    dot(&e, &e)
}

/// Exact squared distance from `p` to the boundary of `v`.
pub fn bd2(v: &[Pt], p: &Pt) -> Q {
    let n = v.len();
    (0..n).map(|i| seg_d2(p, &v[i], &v[(i + 1) % n])).min().unwrap_or_else(Q::zero)
}

/// Exact: `p` is strictly inside `v` (false on the boundary).
pub fn inside(v: &[Pt], p: &Pt) -> bool {
    let n = v.len();
    let mut odd = false;
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        if (a.1 > p.1) != (b.1 > p.1) {
            let x = &a.0 + (&p.1 - &a.1) * (&b.0 - &a.0) / (&b.1 - &a.1);
            if p.0 < x {
                odd = !odd;
            }
        }
    }
    odd && bd2(v, p).is_positive()
}

/// Twice the signed area.
pub fn area2(v: &[Pt]) -> Q {
    let n = v.len();
    (0..n).fold(Q::zero(), |s, i| s + cross(&v[i], &v[(i + 1) % n]))
}

/// Proper crossing or touching of the closed segments `ab`, `cd`.
pub fn segments_cross(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let d1 = cross(&sub(d, c), &sub(a, c));
    let d2 = cross(&sub(d, c), &sub(b, c));
    let d3 = cross(&sub(b, a), &sub(c, a));
    let d4 = cross(&sub(b, a), &sub(d, a));
    if !d1.is_zero() && !d2.is_zero() && !d3.is_zero() && !d4.is_zero() && d1.is_positive() != d2.is_positive() && d3.is_positive() != d4.is_positive() {
        return true;
    }
    let on = |p: &Pt, s: &Pt, t: &Pt, dd: &Q| {
        dd.is_zero()
            && (&s.0).min(&t.0) <= &p.0
            && &p.0 <= (&s.0).max(&t.0)
            && (&s.1).min(&t.1) <= &p.1
            && &p.1 <= (&s.1).max(&t.1)
    };
    on(a, c, d, &d1) || on(b, c, d, &d2) || on(c, a, b, &d3) || on(d, a, b, &d4)
}

/// Exact: the polygon neither touches nor crosses itself.
pub fn is_simple(v: &[Pt]) -> bool {
    let n = v.len();
    for i in 0..n {
        for j in i + 1..n {
            if (j + 1) % n == i || (i + 1) % n == j {
                continue;
            }
            if segments_cross(&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]) {
                return false;
            }
        }
    }
    true
}

// ------------------------------------------------------------------ inscribed squares

/// One inscribed square.
#[derive(Clone, Debug)]
pub struct Square {
    /// Side squared (rational).
    pub side2: Q,
    /// The four corners, counter-clockwise.
    pub corners: [Pt; 4],
    /// The edge each corner lies on.
    pub edges: [usize; 4],
}

/// Result of the square enumeration.
#[derive(Clone, Debug, Default)]
pub struct Squares {
    /// All inscribed squares, largest first.
    pub squares: Vec<Square>,
    /// Edge quadruples whose equations leave a continuous family of genuine squares.
    /// Must be empty for the list to be complete.
    pub families: Vec<[usize; 4]>,
}

fn rank(rows: &[Vec<Q>]) -> usize {
    let mut m: Vec<Vec<Q>> = rows.to_vec();
    let cols = m.first().map_or(0, Vec::len);
    let mut rk = 0;
    for col in 0..cols {
        let Some(piv) = (rk..m.len()).find(|&r| !m[r][col].is_zero()) else { continue };
        m.swap(rk, piv);
        for r in 0..m.len() {
            if r != rk && !m[r][col].is_zero() {
                let fac = &m[r][col] / &m[rk][col];
                let pivot_row = m[rk].clone();
                for (x, y) in m[r].iter_mut().zip(&pivot_row) {
                    *x = &*x - &fac * y;
                }
            }
        }
        rk += 1;
    }
    rk
}

/// Every inscribed square of the polygon, exactly.
///
/// A square with corners `p, p + v, p + v + Rv, p + Rv` (`R` the quarter turn) has each corner
/// on some edge.  For a fixed choice of four edges, "corner j is on the line of edge e_j" is
/// one linear equation in `(p, v)`; the 4 x 4 system is solved by Cramer's rule over the
/// integers (the vertices are first scaled to integers), and the solution is kept if every
/// corner lies on its closed edge and `v != 0`.  Singular systems are classified with exact
/// ranks: no solution, only point-sized squares, or a genuine family (reported).
pub fn inscribed_squares(v: &[Pt]) -> Squares {
    let n = v.len();
    // scale to integers
    let mut den = BigInt::one();
    for p in v {
        den = num_integer::lcm(den, p.0.denom().clone());
        den = num_integer::lcm(den, p.1.denom().clone());
    }
    let iv: Vec<(BigInt, BigInt)> = v.iter().map(|p| ((&p.0 * Q::from_integer(den.clone())).to_integer(), (&p.1 * Q::from_integer(den.clone())).to_integer())).collect();
    // line of edge i: N . X = c
    let lines: Vec<(BigInt, BigInt, BigInt)> = (0..n)
        .map(|i| {
            let (a, b) = (&iv[i], &iv[(i + 1) % n]);
            let (nx, ny) = (&b.1 - &a.1, &a.0 - &b.0);
            let c = &nx * &a.0 + &ny * &a.1;
            (nx, ny, c)
        })
        .collect();
    let lohi: Vec<[BigInt; 4]> = (0..n)
        .map(|i| {
            let (a, b) = (&iv[i], &iv[(i + 1) % n]);
            [(&a.0).min(&b.0).clone(), (&a.0).max(&b.0).clone(), (&a.1).min(&b.1).clone(), (&a.1).max(&b.1).clone()]
        })
        .collect();
    // The first edge index e0 is the smallest of the four; the values of e0 are independent
    // of each other and are shared out among threads.  The result does not depend on the
    // number of threads: the squares are merged into one ordered set.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get()).min(n.max(1));
    let parts: Vec<(Vec<Square>, Vec<[usize; 4]>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                sc.spawn(|| {
                    let (mut sq, mut fam) = (Vec::new(), Vec::new());
                    loop {
                        let e0 = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if e0 >= n {
                            break;
                        }
                        squares_with_first_edge(e0, n, &lines, &lohi, &den, &mut sq, &mut fam);
                    }
                    (sq, fam)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    let mut seen: BTreeSet<Vec<Pt>> = BTreeSet::new();
    let mut out = Squares::default();
    let mut all: Vec<Square> = parts.iter().flat_map(|p| p.0.iter().cloned()).collect();
    all.sort_by(|x, y| y.side2.cmp(&x.side2).then_with(|| x.edges.cmp(&y.edges)));
    for s in all {
        let mut key = s.corners.to_vec();
        key.sort();
        if seen.insert(key) {
            out.squares.push(s);
        }
    }
    out.families = parts.into_iter().flat_map(|p| p.1).collect();
    out.families.sort();
    out
}

/// The squares whose first corner lies on edge `e0` and whose other corners lie on edges with
/// index at least `e0` (every inscribed square has such a labelling).
fn squares_with_first_edge(e0: usize, n: usize, lines: &[(BigInt, BigInt, BigInt)], lohi: &[[BigInt; 4]], den: &BigInt, out: &mut Vec<Square>, families: &mut Vec<[usize; 4]>) {
    let row = |e: usize, j: usize| -> [BigInt; 5] {
        let (nx, ny, c) = &lines[e];
        let (z3, z4) = match j {
            0 => (BigInt::zero(), BigInt::zero()),
            1 => (nx.clone(), ny.clone()),
            2 => (nx + ny, ny - nx),
            _ => (ny.clone(), -nx),
        };
        [nx.clone(), ny.clone(), z3, z4, c.clone()]
    };
    // 2 x 2 minors of two rows, for every pair of the five columns
    const PAIRS: [(usize, usize); 10] = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];
    let minors = |r0: &[BigInt; 5], r1: &[BigInt; 5]| -> Vec<BigInt> { PAIRS.iter().map(|&(a, b)| &r0[a] * &r1[b] - &r0[b] * &r1[a]).collect() };
    let pair_index = |a: usize, b: usize| PAIRS.iter().position(|&p| p == (a, b)).unwrap_or(0);
    // determinant of the 4 x 4 matrix made of the columns `cols` (ascending), by Laplace
    // expansion along the first two rows
    let det4 = |top: &[BigInt], bot: &[BigInt], cols: [usize; 4]| -> BigInt {
        let mut s = BigInt::zero();
        for i in 0..4 {
            for j in i + 1..4 {
                let rest: Vec<usize> = (0..4).filter(|&k| k != i && k != j).collect();
                let term = &top[pair_index(cols[i], cols[j])] * &bot[pair_index(cols[rest[0]], cols[rest[1]])];
                if (i + j) % 2 == 1 {
                    s += term;
                } else {
                    s -= term;
                }
            }
        }
        s
    };
    let rows3: Vec<[BigInt; 5]> = (0..n).map(|e| row(e, 3)).collect();
    let r0 = row(e0, 0);
    for e1 in e0..n {
        let r1 = row(e1, 1);
        let top = minors(&r0, &r1);
        for e2 in e0..n {
            let r2 = row(e2, 2);
            for e3 in e0..n {
                let r3 = &rows3[e3];
                let bot = minors(&r2, r3);
                let es = [e0, e1, e2, e3];
                let d = det4(&top, &bot, [0, 1, 2, 3]);
                if d.is_zero() {
                    // singular: none, point-sized family, or a genuine family
                    let rows: Vec<Vec<Q>> = [&r0, &r1, &r2, r3].iter().map(|r| r.iter().map(|x| Q::from_integer(x.clone())).collect()).collect();
                    let coef: Vec<Vec<Q>> = rows.iter().map(|r| r[..4].to_vec()).collect();
                    if rank(&coef) != rank(&rows) {
                        continue; // inconsistent
                    }
                    let mut forced = rows.clone();
                    forced.push(vec![q(0), q(0), q(1), q(0), q(0)]);
                    forced.push(vec![q(0), q(0), q(0), q(1), q(0)]);
                    if rank(&forced) != rank(&rows) {
                        families.push(es);
                    }
                    continue;
                }
                // Cramer: x_k = det(columns with k replaced by the right side) / d.
                // Moving column 4 into position k costs (3 - k) transpositions.
                let num = |k: usize| -> BigInt {
                    let mut cols: Vec<usize> = (0..4).filter(|&c| c != k).collect();
                    cols.push(4);
                    let val = det4(&top, &bot, [cols[0], cols[1], cols[2], cols[3]]);
                    if (3 - k) % 2 == 1 { -val } else { val }
                };
                // corner 0 first: most candidates fail here, and it needs only two numerators
                let (mut px, mut py, mut dd) = (num(0), num(1), d);
                let neg = dd.is_negative();
                if neg {
                    px = -px;
                    py = -py;
                    dd = -dd;
                }
                let l = &lohi[e0];
                if !(&l[0] * &dd <= px && px <= &l[1] * &dd && &l[2] * &dd <= py && py <= &l[3] * &dd) {
                    continue;
                }
                let (mut a, mut b) = (num(2), num(3));
                if neg {
                    a = -a;
                    b = -b;
                }
                if a.is_zero() && b.is_zero() {
                    continue;
                }
                let cs = [(px.clone(), py.clone()), (&px + &a, &py + &b), (&px + &a - &b, &py + &b + &a), (&px - &b, &py + &a)];
                let ok = es.iter().zip(&cs).all(|(&e, c)| {
                    let l = &lohi[e];
                    &l[0] * &dd <= c.0 && c.0 <= &l[1] * &dd && &l[2] * &dd <= c.1 && c.1 <= &l[3] * &dd
                });
                if !ok {
                    continue;
                }
                let scale = &dd * den;
                let corners: Vec<Pt> = cs.iter().map(|c| (Q::new(c.0.clone(), scale.clone()), Q::new(c.1.clone(), scale.clone()))).collect();
                let side2 = Q::new(&a * &a + &b * &b, &scale * &scale);
                out.push(Square { side2, corners: [corners[0].clone(), corners[1].clone(), corners[2].clone(), corners[3].clone()], edges: es });
            }
        }
    }
}

// ------------------------------------------------------------------ floating-point guesses

fn fl(v: &[Pt]) -> Vec<(f64, f64)> {
    v.iter().map(|p| (f(&p.0), f(&p.1))).collect()
}

fn f_bd(v: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = v.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (v[i], v[(i + 1) % n]);
        let (dx, dy) = (bx - ax, by - ay);
        let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
    }
    best
}

fn f_inside(v: &[(f64, f64)], p: (f64, f64)) -> bool {
    let n = v.len();
    let mut odd = false;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (v[i], v[(i + 1) % n]);
        if (ay > p.1) != (by > p.1) && p.0 < ax + (p.1 - ay) * (bx - ax) / (by - ay) {
            odd = !odd;
        }
    }
    odd
}

/// A guess (floats only) for the deepest point of the piece `a`, depth measured in `v`.
fn guess_deepest(v: &[(f64, f64)], a: &[(f64, f64)], grid: usize) -> Option<(f64, f64)> {
    let (mut x0, mut y0, mut x1, mut y1) = (f64::INFINITY, f64::INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY);
    for p in a {
        x0 = x0.min(p.0);
        y0 = y0.min(p.1);
        x1 = x1.max(p.0);
        y1 = y1.max(p.1);
    }
    let (w, h) = (x1 - x0, y1 - y0);
    let (mut best, mut at) = (-1.0, None);
    for i in 0..grid {
        for j in 0..grid {
            let p = (x0 + (i as f64 + 0.5) * w / grid as f64, y0 + (j as f64 + 0.5) * h / grid as f64);
            if f_inside(a, p) {
                let d = f_bd(v, p);
                if d > best {
                    best = d;
                    at = Some(p);
                }
            }
        }
    }
    let mut at = at?;
    let mut step = w.max(h) / grid as f64;
    while step > 1e-10 * w.max(h) {
        let mut moved = false;
        for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)] {
            let p = (at.0 + dx * step, at.1 + dy * step);
            if f_inside(a, p) {
                let d = f_bd(v, p);
                if d > best {
                    best = d;
                    at = p;
                    moved = true;
                }
            }
        }
        if !moved {
            step /= 2.0;
        }
    }
    Some(at)
}

fn round_to(x: f64, digits: u32) -> Q {
    let s = 10f64.powi(digits as i32);
    Q::new(BigInt::from((x * s).round() as i128), num_traits::pow(BigInt::from(10), digits as usize))
}

// ------------------------------------------------------------------ the two proofs

/// A rational point strictly inside the piece `a` with `d(x)^2 > r2` (depth measured in `v`).
/// Found with floats, CHECKED exactly.
pub fn witness(v: &[Pt], a: &[Pt], r2: &Q, vf: &[(f64, f64)]) -> Option<Pt> {
    witness_depth(v, a, r2, vf).map(|x| x.0)
}

/// As [`witness`], also returning the exact squared depth of the point found.
pub fn witness_depth(v: &[Pt], a: &[Pt], r2: &Q, vf: &[(f64, f64)]) -> Option<(Pt, Q)> {
    let g = guess_deepest(vf, &fl(a), 36)?;
    let big = vf.iter().fold(1.0f64, |m, p| m.max(p.0.abs()).max(p.1.abs()));
    for digits in [6u32, 9, 12] {
        if big * 10f64.powi(digits as i32) > 1e30 {
            break;
        }
        let p = (round_to(g.0, digits), round_to(g.1, digits));
        if inside(a, &p) {
            let d2 = bd2(v, &p);
            if &d2 > r2 {
                return Some((p, d2));
            }
        }
    }
    None
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key(u64, usize);

fn key(x: f64) -> u64 {
    x.max(0.0).to_bits()
}

/// `Some(true)` if it is PROVED that every point of the piece `a` has
/// `d <= (1 + eps) sqrt(r2)`; `None` if the covering did not finish (nothing is claimed).
pub fn covered(v: &[Pt], a: &[Pt], r2: &Q, eps: &Q, max_cells: usize) -> Option<bool> {
    let r_lo = sqrt_down(r2);
    let bar = &r_lo * (Q::one() + eps);
    let hmin = &r_lo * eps / q(64);
    let vf = fl(v);
    let (cx, cy, h) = bbox_cell(a);
    let mut cells: Vec<(Q, Q, Q)> = vec![(cx, cy, h)];
    let mut heap = BinaryHeap::new();
    heap.push(Key(0, 0));
    let mut count = 0;
    let s2 = sqrt2_up();
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return None;
        }
        let (cx, cy, h) = cells[idx].clone();
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        if !inside(a, &c) && bd2(a, &c) > &diag * &diag {
            continue; // the square does not meet the piece
        }
        if sqrt_up(&bd2(v, &c)) + &diag <= bar {
            continue; // proved on this square
        }
        if h < hmin {
            return None; // too close to call
        }
        let half = &h / q(2);
        for sx in [-1, 1] {
            for sy in [-1, 1] {
                let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                let g = f_bd(&vf, (f(&nc.0), f(&nc.1)));
                cells.push((nc.0, nc.1, half.clone()));
                heap.push(Key(key(g), cells.len() - 1));
            }
        }
    }
    Some(true)
}

fn bbox_cell(a: &[Pt]) -> (Q, Q, Q) {
    let x0 = a.iter().map(|p| &p.0).min().cloned().unwrap_or_else(Q::zero);
    let x1 = a.iter().map(|p| &p.0).max().cloned().unwrap_or_else(Q::zero);
    let y0 = a.iter().map(|p| &p.1).min().cloned().unwrap_or_else(Q::zero);
    let y1 = a.iter().map(|p| &p.1).max().cloned().unwrap_or_else(Q::zero);
    let h = (&x1 - &x0).max(&y1 - &y0) / q(2);
    ((&x0 + &x1) / q(2), (&y0 + &y1) / q(2), h)
}

/// `lo2` with a point of depth `sqrt(lo2)` strictly inside `v`, and a PROOF (covering) that no
/// point of `v` is deeper than `(1 + eps) sqrt(lo2)`.  Branch and bound: the best exact
/// witness found so far is the bar each remaining square is tested against.
pub fn enclose_rho(v: &[Pt], eps: &Q, max_cells: usize) -> Result<Q, String> {
    let vf = fl(v);
    let mut best2 = Q::zero();
    if let Some(g) = guess_deepest(&vf, &vf, 60) {
        let p = (round_to(g.0, 9), round_to(g.1, 9));
        if inside(v, &p) {
            best2 = bd2(v, &p);
        }
    }
    let (cx, cy, h) = bbox_cell(v);
    let mut cells: Vec<(Q, Q, Q)> = vec![(cx, cy, h)];
    let mut heap = BinaryHeap::new();
    heap.push(Key(0, 0));
    let mut count = 0;
    let s2 = sqrt2_up();
    let one_eps = Q::one() + eps;
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return Err("could not enclose the inradius; raise eps".into());
        }
        let (cx, cy, h) = cells[idx].clone();
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        let g2 = bd2(v, &c);
        let isin = inside(v, &c);
        if !isin && g2 > &diag * &diag {
            continue;
        }
        if isin && g2 > best2 {
            best2 = g2.clone();
        }
        if sqrt_up(&g2) + &diag <= sqrt_down(&best2) * &one_eps {
            continue;
        }
        let half = &h / q(2);
        for sx in [-1, 1] {
            for sy in [-1, 1] {
                let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                let g = f_bd(&vf, (f(&nc.0), f(&nc.1)));
                cells.push((nc.0, nc.1, half.clone()));
                heap.push(Key(key(g), cells.len() - 1));
            }
        }
    }
    Ok(best2)
}

// ------------------------------------------------------------------ chords and splits

/// A candidate chord.
#[derive(Clone, Debug)]
pub struct Chord {
    /// Level squared, `|ab|^2 / 4`.
    pub r2: Q,
    /// First end (a reflex vertex).
    pub a: Pt,
    /// Second end (a reflex vertex, or a foot on an edge).
    pub b: Pt,
    /// The two pieces the chord cuts the polygon into.
    pub pieces: [Vec<Pt>; 2],
    /// Area of the smaller piece / area of the polygon.
    pub share: Q,
    /// Proved: each piece holds a point of depth at least `sqrt(depth2)` (set for splits only).
    pub depth2: Q,
}

/// All candidate chords lying inside the polygon, lowest level first.
pub fn chords(v: &[Pt]) -> Vec<Chord> {
    let n = v.len();
    let total = area2(v);
    let positive = total.is_positive();
    let reflex: Vec<usize> = (0..n)
        .filter(|&i| {
            let (a, b, c) = (&v[(i + n - 1) % n], &v[i], &v[(i + 1) % n]);
            let t = cross(&sub(b, a), &sub(c, b));
            if positive { t.is_negative() } else { t.is_positive() }
        })
        .collect();
    let ok = |a: &Pt, b: &Pt, skip: &[usize]| -> bool {
        for e in 0..n {
            if skip.contains(&e) {
                continue;
            }
            if segments_cross(a, b, &v[e], &v[(e + 1) % n]) {
                return false;
            }
        }
        inside(v, &((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)))
    };
    let mut out = Vec::new();
    let mut push = |a: Pt, b: Pt, one: Vec<Pt>, two: Vec<Pt>| {
        let d = sub(&a, &b);
        let (a1, a2) = (area2(&one).abs(), area2(&two).abs());
        let share = (&a1).min(&a2) / total.abs();
        out.push(Chord { r2: dot(&d, &d) / q(4), a, b, pieces: [one, two], share, depth2: Q::zero() });
    };
    for &i in &reflex {
        for &j in &reflex {
            if j <= i || j == (i + 1) % n || j == (i + n - 1) % n {
                continue;
            }
            if !ok(&v[i], &v[j], &[i, (i + n - 1) % n, j, (j + n - 1) % n]) {
                continue;
            }
            let one = v[i..=j].to_vec();
            let two: Vec<Pt> = v[j..].iter().chain(&v[..=i]).cloned().collect();
            push(v[i].clone(), v[j].clone(), one, two);
        }
        for e in 0..n {
            if e == i || e == (i + n - 1) % n {
                continue;
            }
            let (c, d) = (&v[e], &v[(e + 1) % n]);
            let dd = sub(d, c);
            let t = dot(&sub(&v[i], c), &dd) / dot(&dd, &dd);
            if !(t.is_positive() && t < Q::one()) {
                continue;
            }
            let b = (&c.0 + &t * &dd.0, &c.1 + &t * &dd.1);
            if !ok(&v[i], &b, &[i, (i + n - 1) % n, e]) {
                continue;
            }
            let walk: Vec<Pt> = (0..n).map(|k| v[(i + k) % n].clone()).collect();
            let cut = (e + n - i) % n;
            let mut one = walk[..=cut].to_vec();
            one.push(b.clone());
            let mut two = vec![b.clone()];
            two.extend_from_slice(&walk[cut + 1..]);
            two.push(walk[0].clone());
            push(v[i].clone(), b, one, two);
        }
    }
    out.sort_by(|x, y| x.r2.cmp(&y.r2));
    out
}

/// Everything [`analyse`] establishes about a polygon.
#[derive(Clone, Debug)]
pub struct Analysis {
    /// Area (exact).
    pub area: Q,
    /// `rho >= rho_lo`.
    pub rho_lo: Q,
    /// `rho <= rho_hi`.
    pub rho_hi: Q,
    /// The splits (both pieces proved deeper than the level), lowest first.
    pub splits: Vec<Chord>,
    /// Saddle chords with neither proof on some piece.
    pub undecided: Vec<Chord>,
    /// Number of saddle chords proved not to split.
    pub non_splits: usize,
    /// Number of chords that are not saddles.
    pub filtered: usize,
    /// Non-saddle chords below the lowest split that separate two deep places (must be 0).
    pub filtered_lower: usize,
}

/// Splits, shares and inradius of a simple polygon.
pub fn analyse(v: &[Pt], eps: &Q) -> Result<Analysis, String> {
    let vf = fl(v);
    let lo2 = enclose_rho(v, eps, 2_000_000)?;
    let (rho_lo, rho_hi) = (sqrt_down(&lo2), sqrt_up(&lo2) * (Q::one() + eps));
    let top2 = &rho_hi * &rho_hi;
    let (mut splits, mut undecided, mut non, mut filtered) = (Vec::new(), Vec::new(), 0, Vec::new());
    for mut c in chords(v) {
        if c.r2 > top2 {
            non += 1; // nothing in the polygon is deeper than rho
            continue;
        }
        let mid = ((&c.a.0 + &c.b.0) / q(2), (&c.a.1 + &c.b.1) / q(2));
        if bd2(v, &mid) != c.r2 {
            filtered.push(c);
            continue;
        }
        let mut state = 2; // 2 split, 1 undecided, 0 no
        let mut depth2: Option<Q> = None;
        for piece in &c.pieces {
            if let Some((_, d2)) = witness_depth(v, piece, &c.r2, &vf) {
                depth2 = Some(depth2.map_or(d2.clone(), |x| x.min(d2)));
                continue;
            }
            if covered(v, piece, &c.r2, eps, 400_000) == Some(true) {
                state = 0;
                break;
            }
            state = 1;
        }
        if state == 2 {
            c.depth2 = depth2.unwrap_or_else(Q::zero);
        }
        match state {
            2 => splits.push(c),
            1 => undecided.push(c),
            _ => non += 1,
        }
    }
    let floor2 = splits.first().map_or(top2, |s| s.r2.clone());
    let lower = filtered.iter().filter(|c| c.r2 < floor2 && c.pieces.iter().all(|p| witness(v, p, &c.r2, &vf).is_some())).count();
    Ok(Analysis { area: area2(v).abs() / q(2), rho_lo, rho_hi, splits, undecided, non_splits: non, filtered: filtered.len(), filtered_lower: lower })
}

/// `(lower bound, upper bound, is a split level)` for `Y_A(theta)`; `theta = 0` gives `r*`.
pub fn yard_area(res: &Analysis, theta: &Q) -> (Q, Q, bool) {
    for s in &res.splits {
        if &s.share >= theta {
            let lo = res.undecided.iter().filter(|u| u.r2 < s.r2 && &u.share >= theta).map(|u| sqrt_down(&u.r2)).min().unwrap_or_else(|| sqrt_down(&s.r2));
            return (lo, sqrt_up(&s.r2), true);
        }
    }
    let lo = res.undecided.iter().filter(|u| &u.share >= theta).map(|u| sqrt_down(&u.r2)).min().unwrap_or_else(|| res.rho_lo.clone());
    (lo, res.rho_hi.clone(), false)
}

// ------------------------------------------------------------------ bounded turning

/// A proved LOWER bound for the bounded-turning constant `K` (three-point form; see
/// `fp::turning` for the definition), as `K^2`, with the pair of boundary points attaining it.
///
/// `a` runs over the vertices and `sub - 1` evenly spaced interior points of every edge, `b`
/// over the foot of `a` on every other edge and over all vertices.  For each pair the largest
/// squared distance from `a` over each of the two arcs is computed exactly (it is attained at
/// a vertex of the arc or at `b`).  The true supremum over all pairs may be larger.
pub fn turning_lower(v: &[Pt], sub: usize) -> (Q, Pt, Pt) {
    let n = v.len();
    let d2 = |a: &Pt, b: &Pt| {
        let e = sub_pt(a, b);
        dot(&e, &e)
    };
    let mut best = (Q::one(), v[0].clone(), v[1 % n].clone());
    for i in 0..n {
        for k in 0..sub {
            let t = Q::new(BigInt::from(k as i64), BigInt::from(sub as i64));
            let e = sub_pt(&v[(i + 1) % n], &v[i]);
            let a = (&v[i].0 + &t * &e.0, &v[i].1 + &t * &e.1);
            let dist: Vec<Q> = v.iter().map(|p| d2(p, &a)).collect();
            let mut fwd = vec![Q::zero(); n + 1];
            let mut bwd = vec![Q::zero(); n + 1];
            for m in 1..=n {
                fwd[m] = fwd[m - 1].clone().max(dist[(i + m) % n].clone());
                bwd[m] = bwd[m - 1].clone().max(dist[(i + n + 1 - m) % n].clone());
            }
            for ed in 0..n {
                let (c, d) = (&v[ed], &v[(ed + 1) % n]);
                let dd = sub_pt(d, c);
                let off = (ed + n - i) % n;
                let mut cands = vec![c.clone()];
                if off != 0 {
                    let tt = dot(&sub_pt(&a, c), &dd) / dot(&dd, &dd);
                    if tt.is_positive() && tt < Q::one() {
                        cands.push((&c.0 + &tt * &dd.0, &c.1 + &tt * &dd.1));
                    }
                } else if k > 0 {
                    continue;
                }
                for b in cands {
                    let ab = d2(&a, &b);
                    if ab.is_zero() {
                        continue;
                    }
                    let (f, g) = if off == 0 { (Q::zero(), bwd[n].clone()) } else { (fwd[off].clone(), bwd[n - off].clone()) };
                    let r = f.max(ab.clone()).min(g.max(ab.clone())) / &ab;
                    if r > best.0 {
                        best = (r, a.clone(), b);
                    }
                }
            }
        }
    }
    best
}

/// Squared diameter (largest squared distance between two vertices), exact.
pub fn diameter2(v: &[Pt]) -> Q {
    let mut d = Q::zero();
    for i in 0..v.len() {
        for j in i + 1..v.len() {
            let e = sub_pt(&v[i], &v[j]);
            d = d.max(dot(&e, &e));
        }
    }
    d
}

fn sub_pt(a: &Pt, b: &Pt) -> Pt {
    sub(a, b)
}

/// An enclosure of the bounded-turning constant: `K^2 >= lo2` (attained at a pair of boundary
/// points) and `K <= hi`, both PROVED.  `hi <= sqrt(lo2) (1 + eps)` up to rounding of the
/// square roots.
///
/// How.  Write `a` on edge `i`, `b` on edge `j`.
/// * Same edge: the arc between them is straight, so the ratio is exactly 1.
/// * Neighbouring edges meeting at `w` with angle `theta`: the arc through `w` gives
///   `ratio <= max(1, |w - a| / |a - b|) <= 1 / sin(theta)` if `theta < 90 degrees`, else 1;
///   that value is attained, and `sin^2(theta)` is rational.
/// * Other pairs of edges: branch and bound over the square of parameters.  On a cell with
///   centres `a_c`, `b_c` and half-lengths `da`, `db`, every `|v - a|` is at most
///   `|v - a_c| + da` and `|a - b|` at most `|a_c - b_c| + da + db`, while `|a - b|` is at
///   least the exact distance between the two sub-segments.  A cell is discarded when its
///   bound is at most `(1 + eps)` times the best ratio found so far (the ratio is evaluated
///   exactly at every cell centre); otherwise it is split.
pub fn turning_enclose(v: &[Pt], eps: &Q, max_cells: usize) -> Result<(Q, Q), String> {
    let n = v.len();
    let d2 = |a: &Pt, b: &Pt| {
        let e = sub(a, b);
        dot(&e, &e)
    };
    let (mut best2, _, _) = turning_lower(v, 8);
    // neighbouring edges
    for i in 0..n {
        let (p, w, r) = (&v[i], &v[(i + 1) % n], &v[(i + 2) % n]);
        let (u, t) = (sub(p, w), sub(r, w));
        if dot(&u, &t).is_positive() {
            let c = cross(&u, &t);
            let val = dot(&u, &u) * dot(&t, &t) / (&c * &c); // 1 / sin^2
            if val > best2 {
                best2 = val;
            }
        }
    }
    let one_eps = Q::one() + eps;
    let vf = fl(v);
    // cells: (i, s0, s1, j, t0, t1)
    let mut cells: Vec<(usize, Q, Q, usize, Q, Q)> = Vec::new();
    let mut heap = BinaryHeap::new();
    for i in 0..n {
        for j in 0..n {
            if j == i || j == (i + 1) % n || i == (j + 1) % n {
                continue;
            }
            cells.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one()));
            heap.push(Key(u64::MAX, cells.len() - 1));
        }
    }
    let point = |e: usize, t: &Q| -> Pt {
        let dd = sub(&v[(e + 1) % n], &v[e]);
        (&v[e].0 + t * &dd.0, &v[e].1 + t * &dd.1)
    };
    let mut count = 0usize;
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return Err("turning_enclose: too many cells; raise eps".into());
        }
        let (i, s0, s1, j, t0, t1) = cells[idx].clone();
        let (a0, a1, b0, b1) = (point(i, &s0), point(i, &s1), point(j, &t0), point(j, &t1));
        let ac = ((&a0.0 + &a1.0) / q(2), (&a0.1 + &a1.1) / q(2));
        let bc = ((&b0.0 + &b1.0) / q(2), (&b0.1 + &b1.1) / q(2));
        // arcs: forward from a reaches v[i+1..=j] then b; backward reaches v[i], v[i-1], .., v[j+1] then b
        let (mut f2, mut g2) = (Q::zero(), Q::zero());
        let mut k = (i + 1) % n;
        loop {
            f2 = f2.max(d2(&v[k], &ac));
            if k == j {
                break;
            }
            k = (k + 1) % n;
        }
        let mut k = i;
        loop {
            g2 = g2.max(d2(&v[k], &ac));
            if k == (j + 1) % n {
                break;
            }
            k = (k + n - 1) % n;
        }
        let ab2 = d2(&ac, &bc);
        // exact value at the centre
        let centre = f2.clone().max(ab2.clone()).min(g2.clone().max(ab2.clone())) / &ab2;
        if centre > best2 {
            best2 = centre;
        }
        // upper bound on the cell
        let da = sqrt_up(&d2(&a0, &a1)) / q(2);
        let db = sqrt_up(&d2(&b0, &b1)) / q(2);
        // For each arc the ratio is max(1, M(a) / |a - b|) with M(a) the largest distance from a
        // to a vertex of the arc: the term |a - b| itself contributes exactly 1.  So on the cell
        // ratio <= max(1, (M(a_c) + da) / dlow), with no contribution from db in the numerator.
        let dmin2 = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        let dlow = sqrt_down(&dmin2);
        let bar = sqrt_down(&best2) * &one_eps;
        let fu = sqrt_up(&f2) + &da;
        let gu = sqrt_up(&g2) + &da;
        if !dlow.is_zero() && (fu.clone().min(gu.clone()) / &dlow).max(Q::one()) <= bar {
            continue;
        }
        // split the longer side
        let (sm, tm) = ((&s0 + &s1) / q(2), (&t0 + &t1) / q(2));
        let kids = if da >= db {
            [(i, s0.clone(), sm.clone(), j, t0.clone(), t1.clone()), (i, sm, s1, j, t0, t1)]
        } else {
            [(i, s0.clone(), s1.clone(), j, t0.clone(), tm.clone()), (i, s0, s1, j, tm, t1)]
        };
        for c in kids {
            // order by a floating guess of the ratio at the child's centre (largest first)
            let pa = {
                let m = f(&((&c.1 + &c.2) / q(2)));
                let (p0, p1) = (vf[c.0], vf[(c.0 + 1) % n]);
                (p0.0 + m * (p1.0 - p0.0), p0.1 + m * (p1.1 - p0.1))
            };
            let pb = {
                let m = f(&((&c.4 + &c.5) / q(2)));
                let (p0, p1) = (vf[c.3], vf[(c.3 + 1) % n]);
                (p0.0 + m * (p1.0 - p0.0), p0.1 + m * (p1.1 - p0.1))
            };
            let guess = 1.0 / ((pa.0 - pb.0).hypot(pa.1 - pb.1) + 1e-300);
            cells.push(c);
            heap.push(Key(key(guess), cells.len() - 1));
        }
    }
    let hi = sqrt_up(&best2) * &one_eps;
    Ok((best2, hi))
}
