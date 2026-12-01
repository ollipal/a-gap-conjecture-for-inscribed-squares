//! cert15: cert59 without the part specific to the 59-gon; prints every labelling (used for results/reconnect/cand_c1, cand_c3).
//!
//! Everything printed here is decided in exact rational arithmetic (BigRational); f64 is used
//! only to format numbers and to propose a first witness point, which is then checked exactly.
//!
//!   cert59 "<x,y;x,y;...>"            full report
//!
//! What it does:
//!  1. polygon: simple (exact), orientation.
//!  2. squares: exact enumeration (doorways::exact), families, corners strictly inside sides,
//!     the 4x4 linear system of each square nonsingular (isolated square).
//!  3. inradius: lower bound = exact depth of a rational point; the set
//!     I = { x inside P : dist(x, P) >= rho_lo } is enclosed by a subdivision: a cell with centre c
//!     and half-diagonal d is discarded when sqrt_up(dist(c,P)^2) + d < rho_lo (distance to the
//!     boundary is 1-Lipschitz) or when it lies outside P.  The kept cells give a box containing
//!     every incentre, and rho_hi = max over kept cells of dist(c) + d.
//!  4. for both directions (the polygon as given, and reversed): every cyclic square, its four
//!     labellings in the convention of ztrace.rs (first corner, loop arc forward through the other
//!     three), exact squared thresholds, small / not small against [rho_lo, rho_hi], and the
//!     winding number about the incentre box of "loop arc from x1 to x4, then the chord back"
//!     (the box is shown not to meet that closed path, so the number is the same for every
//!     incentre).

use doorways::exact::{self, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}
fn fq(x: &Q) -> f64 {
    exact::f(x)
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
fn d2(a: &Pt, b: &Pt) -> Q {
    let d = sub(a, b);
    dot(&d, &d)
}
/// orientation of c relative to the directed line a -> b: sign of cross(b-a, c-a)
fn orient(a: &Pt, b: &Pt, c: &Pt) -> i32 {
    let v = cross(&sub(b, a), &sub(c, a));
    if v.is_positive() {
        1
    } else if v.is_negative() {
        -1
    } else {
        0
    }
}
fn on_segment(a: &Pt, b: &Pt, p: &Pt) -> bool {
    if orient(a, b, p) != 0 {
        return false;
    }
    let t = dot(&sub(p, a), &sub(b, a));
    !t.is_negative() && t <= d2(a, b)
}
/// closed segments ab and cd have a common point (exact)
fn seg_meet(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let o1 = orient(a, b, c);
    let o2 = orient(a, b, d);
    let o3 = orient(c, d, a);
    let o4 = orient(c, d, b);
    if o1 * o2 < 0 && o3 * o4 < 0 {
        return true;
    }
    on_segment(a, b, c) || on_segment(a, b, d) || on_segment(c, d, a) || on_segment(c, d, b)
}

#[derive(Clone)]
struct Rect {
    x0: Q,
    x1: Q,
    y0: Q,
    y1: Q,
}
impl Rect {
    fn corners(&self) -> [Pt; 4] {
        [
            (self.x0.clone(), self.y0.clone()),
            (self.x1.clone(), self.y0.clone()),
            (self.x1.clone(), self.y1.clone()),
            (self.x0.clone(), self.y1.clone()),
        ]
    }
    fn centre(&self) -> Pt {
        ((&self.x0 + &self.x1) / q(2), (&self.y0 + &self.y1) / q(2))
    }
    fn contains(&self, p: &Pt) -> bool {
        p.0 >= self.x0 && p.0 <= self.x1 && p.1 >= self.y0 && p.1 <= self.y1
    }
    /// closed segment ab meets the closed rectangle (exact)
    fn meets_seg(&self, a: &Pt, b: &Pt) -> bool {
        if self.contains(a) || self.contains(b) {
            return true;
        }
        let c = self.corners();
        (0..4).any(|i| seg_meet(a, b, &c[i], &c[(i + 1) % 4]))
    }
}

/// winding number of the closed polygonal path about p; None if p is on the path
fn winding(path: &[Pt], p: &Pt) -> Option<i32> {
    let m = path.len();
    let mut wn = 0;
    for i in 0..m {
        let a = &path[i];
        let b = &path[(i + 1) % m];
        if a == b {
            continue;
        }
        if on_segment(a, b, p) {
            return None;
        }
        if a.1 <= p.1 {
            if b.1 > p.1 && orient(a, b, p) > 0 {
                wn += 1;
            }
        } else if b.1 <= p.1 && orient(a, b, p) < 0 {
            wn -= 1;
        }
    }
    Some(wn)
}
/// winding number about every point of the rectangle, if the rectangle misses the path
fn winding_rect(path: &[Pt], r: &Rect) -> Option<i32> {
    let m = path.len();
    for i in 0..m {
        let a = &path[i];
        let b = &path[(i + 1) % m];
        if r.meets_seg(a, b) {
            return None;
        }
    }
    winding(path, &r.centre())
}

fn param_on_side(v: &[Pt], side: usize, p: &Pt) -> Q {
    let n = v.len();
    let a = &v[side];
    let b = &v[(side + 1) % n];
    dot(&sub(p, a), &sub(b, a)) / d2(a, b)
}

struct Lab {
    sq: usize,
    lab: usize,
    corner: [usize; 4], // indices into the square's corners, in order x1..x4
    thr2: Q,
    path: Vec<Pt>, // x1, vertices of the loop arc, x4 (closed by the chord x4 -> x1)
}

/// labellings of the cyclic squares, in ztrace's convention
fn labellings(v: &[Pt], sqs: &exact::Squares) -> (Vec<Lab>, usize, Vec<String>) {
    let n = v.len();
    let mut labs = Vec::new();
    let mut ncyc = 0;
    let mut notes = Vec::new();
    for (si, s) in sqs.squares.iter().enumerate() {
        let par: Vec<Q> = (0..4).map(|j| param_on_side(v, s.edges[j], &s.corners[j])).collect();
        if par.iter().any(|p| p.is_zero() || p.is_one()) {
            notes.push(format!("square {si} has a corner at a vertex"));
            continue;
        }
        if par.iter().any(|p| p.is_negative() || *p > Q::one()) {
            notes.push(format!("square {si}: corner outside its side (enumerator error)"));
            continue;
        }
        let mut idx = [0usize, 1, 2, 3];
        idx.sort_by(|&a, &b| (s.edges[a], par[a].clone()).cmp(&(s.edges[b], par[b].clone())));
        let opp = (idx[0] + 2) % 4 == idx[2] && (idx[1] + 2) % 4 == idx[3];
        if !opp {
            continue;
        }
        ncyc += 1;
        for lab in 0..4 {
            let o = [idx[lab], idx[(lab + 1) % 4], idx[(lab + 2) % 4], idx[(lab + 3) % 4]];
            let (c1, s1) = (s.edges[o[0]], &par[o[0]]);
            let (c4, s4) = (s.edges[o[3]], &par[o[3]]);
            let x1 = s.corners[o[0]].clone();
            let x4 = s.corners[o[3]].clone();
            let cnt = if c4 == c1 {
                if s4 > s1 {
                    0
                } else {
                    n
                }
            } else {
                (c4 + n - c1) % n
            };
            let mut path = vec![x1.clone()];
            let mut m = d2(&x1, &x4);
            for i in 1..=cnt {
                let w = &v[(c1 + i) % n];
                let d = d2(&x1, w);
                if d > m {
                    m = d;
                }
                path.push(w.clone());
            }
            path.push(x4);
            labs.push(Lab { sq: si, lab, corner: o, thr2: m, path });
        }
    }
    (labs, ncyc, notes)
}

/// determinant of the 4x4 system "corner j on the line of edge e_j" in (p, v)
fn square_det(v: &[Pt], edges: &[usize; 4]) -> Q {
    let n = v.len();
    // corners: p, p+v, p+v+Rv, p+Rv with R(vx,vy) = (-vy, vx)
    // coefficient of (px,py,vx,vy) in corner j: x = px + a*vx + b*(-vy), y = py + a*vy + b*vx
    let ab = [(0, 0), (1, 0), (1, 1), (0, 1)];
    let mut m: Vec<Vec<Q>> = Vec::new();
    for j in 0..4 {
        let a = &v[edges[j]];
        let b = &v[(edges[j] + 1) % n];
        let nx = &b.1 - &a.1;
        let ny = &a.0 - &b.0;
        let (ca, cb) = (q(ab[j].0), q(ab[j].1));
        // n . corner = nx*(px + ca*vx - cb*vy) + ny*(py + ca*vy + cb*vx)
        m.push(vec![nx.clone(), ny.clone(), &nx * &ca + &ny * &cb, &ny * &ca - &nx * &cb]);
    }
    det(m)
}
fn det(mut m: Vec<Vec<Q>>) -> Q {
    let n = m.len();
    let mut d = Q::one();
    for c in 0..n {
        let Some(p) = (c..n).find(|&r| !m[r][c].is_zero()) else { return Q::zero() };
        if p != c {
            m.swap(p, c);
            d = -d;
        }
        d = &d * &m[c][c];
        for r in c + 1..n {
            if !m[r][c].is_zero() {
                let f = &m[r][c] / &m[c][c];
                let row = m[c].clone();
                for k in c..n {
                    let t = &f * &row[k];
                    m[r][k] = &m[r][k] - &t;
                }
            }
        }
    }
    d
}

/// key identifying a square independently of indexing
fn sq_key(s: &exact::Square) -> String {
    let mut c: Vec<(i64, i64)> = s.corners.iter().map(|p| ((fq(&p.0) * 1000.0).round() as i64, (fq(&p.1) * 1000.0).round() as i64)).collect();
    c.sort();
    format!("{:?}", c)
}

/// Validation, printed before every report: the routines of this program on cases known by hand.
fn validation(prog: &str) {
    use doorways::selfcheck::{poly, rat, Checks, TRI345, UNIT};
    let mut c = Checks::new(prog);
    c.library();
    let show = |w: Option<i32>| w.map_or("undecided".to_string(), |x| x.to_string());
    let unit = poly(UNIT);
    let mut rev = unit.clone();
    rev.reverse();
    c.eq("winding number of the unit square, counterclockwise, about (1/2, 1/2)", "1".to_string(), show(winding(&unit, &(rat(1, 2), rat(1, 2)))));
    c.eq("winding number of the unit square, clockwise, about (1/2, 1/2)", "-1".to_string(), show(winding(&rev, &(rat(1, 2), rat(1, 2)))));
    c.eq("winding number of the unit square about the outside point (2, 2)", "0".to_string(), show(winding(&unit, &(rat(2, 1), rat(2, 1)))));
    c.eq("NEGATIVE winding number of the unit square about (1, 1/2), a point ON the path: must be undecided", "undecided".to_string(), show(winding(&unit, &(rat(1, 1), rat(1, 2)))));
    let inner = Rect { x0: rat(1, 4), x1: rat(3, 4), y0: rat(1, 4), y1: rat(3, 4) };
    let across = Rect { x0: rat(1, 2), x1: rat(3, 2), y0: rat(1, 4), y1: rat(3, 4) };
    c.eq("winding number of the unit square about every point of the box [1/4, 3/4]^2 (inside)", "1".to_string(), show(winding_rect(&unit, &inner)));
    c.eq("NEGATIVE winding number about the box [1/2, 3/2] x [1/4, 3/4], which meets the side x = 1: must be undecided", "undecided".to_string(), show(winding_rect(&unit, &across)));
    let m = |rows: [[i64; 4]; 4]| -> Vec<Vec<Q>> { rows.iter().map(|r| r.iter().map(|x| q(*x)).collect()).collect() };
    c.eq("determinant of [[2,0,0,0],[0,3,0,0],[0,0,1,1],[0,0,1,2]] (= 2 * 3 * (2 - 1))", q(6), det(m([[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 1, 1], [0, 0, 1, 2]])));
    c.eq("determinant of a matrix with two equal rows", q(0), det(m([[1, 2, 3, 4], [5, 6, 7, 8], [1, 2, 3, 4], [0, 1, 0, 1]])));
    // the square on the hypotenuse of the 3-4-5 triangle (sides 0, 1, 1, 2) is isolated; the
    // squares of the unit square on its four sides form a sliding family
    let iso = !square_det(&poly(TRI345), &[0, 1, 1, 2]).is_zero();
    c.eq("system of the square on sides 0,1,1,2 of the triangle 3-4-5 (one isolated square, side 60/37)", "nonsingular", if iso { "nonsingular" } else { "singular" });
    let sing = square_det(&unit, &[0, 1, 2, 3]).is_zero();
    c.eq("NEGATIVE system of the squares on sides 0,1,2,3 of the unit square (a sliding family): must be singular", "singular", if sing { "singular" } else { "nonsingular" });
    // rational intervals (used by `top`): [1, 2] * [-1, 3] = [-2, 6], [1, 2] - [-1, 3] = [-2, 3]
    let (x, y) = (IQ::new(q(1), q(2)), IQ::new(q(-1), q(3)));
    let (p, d) = (x.mul(&y), x.sub(&y));
    c.eq("interval product [1, 2] * [-1, 3] and difference [1, 2] - [-1, 3]", "[-2, 6] [-2, 3]".to_string(), format!("[{}, {}] [{}, {}]", p.lo, p.hi, d.lo, d.hi));
    c.finish();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 11 && args[1] == "top" {
        validation("cert15 top");
        top_main(&args);
        return;
    }
    if args.len() < 2 {
        eprintln!("usage: cert15 \"x,y;x,y;...\"");
        std::process::exit(2);
    }
    validation("cert15");
    let v = exact::parse_poly(&args[1]).expect("polygon");
    let n = v.len();
    println!("# cert15: exact check (cert59 with every labelling printed) (rational arithmetic throughout; decimals below are formatting only)");
    println!("vertices {n}   simple {}   twice signed area {:.3} ({})", exact::is_simple(&v), fq(&exact::area2(&v)), if exact::area2(&v).is_positive() { "counterclockwise as given" } else { "clockwise as given" });

    // ---- squares
    let sqs = exact::inscribed_squares(&v);
    println!("inscribed squares {}   sliding families {}", sqs.squares.len(), sqs.families.len());
    let mut bad_gp = 0;
    let mut min_par = Q::one();
    for (si, s) in sqs.squares.iter().enumerate() {
        for j in 0..4 {
            let p = param_on_side(&v, s.edges[j], &s.corners[j]);
            let m = if p < Q::one() - &p { p.clone() } else { Q::one() - &p };
            if !m.is_positive() {
                println!("  NOT GENERAL POSITION: square {si} corner {j} at a vertex or outside its side");
                bad_gp += 1;
            }
            if m < min_par {
                min_par = m;
            }
        }
        if square_det(&v, &s.edges).is_zero() {
            println!("  NOT GENERAL POSITION: square {si} comes from a singular system");
            bad_gp += 1;
        }
    }
    println!("squares: all corners strictly inside their sides and all 4x4 systems nonsingular: {}   (smallest distance of a corner parameter from 0 or 1: {:.3e})", bad_gp == 0, fq(&min_par));

    // ---- inradius and the set of deep points
    let bbox = {
        let x0 = v.iter().map(|p| p.0.clone()).min().unwrap();
        let x1 = v.iter().map(|p| p.0.clone()).max().unwrap();
        let y0 = v.iter().map(|p| p.1.clone()).min().unwrap();
        let y1 = v.iter().map(|p| p.1.clone()).max().unwrap();
        (x0.floor(), x1.ceil(), y0.floor(), y1.ceil())
    };
    // first witness: coarse exact grid search
    let mut best2 = Q::zero();
    let mut bestp = v[0].clone();
    {
        let steps = 60;
        for i in 0..=steps {
            for j in 0..=steps {
                let p = (&bbox.0 + (&bbox.1 - &bbox.0) * q(i) / q(steps), &bbox.2 + (&bbox.3 - &bbox.2) * q(j) / q(steps));
                if exact::inside(&v, &p) {
                    let d = exact::bd2(&v, &p);
                    if d > best2 {
                        best2 = d;
                        bestp = p;
                    }
                }
            }
        }
    }
    let s2up = Q::new(BigInt::from(14_142_136), BigInt::from(10_000_000));
    let hmin = Q::new(BigInt::from(1), BigInt::from(1024));
    // cells: (cx, cy, h) with h the half-width
    let side = {
        let a = &bbox.1 - &bbox.0;
        let b = &bbox.3 - &bbox.2;
        if a > b {
            a
        } else {
            b
        }
    };
    let mut kept: Vec<(Q, Q, Q, Q)> = Vec::new(); // cx, cy, h, upper bound of depth on the cell
    let mut ncells = 0usize;
    // best-first subdivision: cells with the deepest centre first, so the witness improves early;
    // a cell is discarded against the CURRENT lower bound (which only grows), kept cells are
    // re-filtered against the final one below.
    {
        let mut cells: Vec<(Q, Q, Q)> = vec![((&bbox.0 + &bbox.1) / q(2), (&bbox.2 + &bbox.3) / q(2), &side / q(2))];
        let mut heap: std::collections::BinaryHeap<(u64, usize)> = std::collections::BinaryHeap::new();
        heap.push((0, 0));
        let mut rho_cur = exact::sqrt_down(&best2);
        while let Some((_, idx)) = heap.pop() {
            ncells += 1;
            let (cx, cy, h) = cells[idx].clone();
            let c = (cx.clone(), cy.clone());
            let diag = &h * &s2up;
            let g2 = exact::bd2(&v, &c);
            let isin = exact::inside(&v, &c);
            if !isin && g2 > &diag * &diag {
                continue; // the cell lies outside P
            }
            if isin && g2 > best2 {
                best2 = g2.clone();
                bestp = c.clone();
                rho_cur = exact::sqrt_down(&best2);
            }
            let ub = exact::sqrt_up(&g2) + &diag;
            if ub < rho_cur {
                continue; // no point of the cell inside P has depth >= the current lower bound
            }
            if h <= hmin {
                kept.push((cx, cy, h, ub));
                continue;
            }
            let half = &h / q(2);
            for sx in [-1, 1] {
                for sy in [-1, 1] {
                    let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                    let key = if exact::inside(&v, &nc) { fq(&exact::bd2(&v, &nc)).max(0.0).to_bits() } else { 0 };
                    cells.push((nc.0, nc.1, half.clone()));
                    heap.push((key, cells.len() - 1));
                }
            }
        }
    }
    let rho_lo = {
        // the certifying pass used sqrt_down(best2 at its start); best2 can only have grown, so
        // recompute the bound that was actually used: it is <= the final one. Use the final exact
        // depth as rho_lo for reporting, and re-filter the kept cells against it.
        exact::sqrt_down(&best2)
    };
    kept.retain(|k| k.3 >= rho_lo);
    let rho_hi = kept.iter().map(|k| k.3.clone()).max().unwrap();
    let rect = Rect {
        x0: kept.iter().map(|k| &k.0 - &k.2).min().unwrap(),
        x1: kept.iter().map(|k| &k.0 + &k.2).max().unwrap(),
        y0: kept.iter().map(|k| &k.1 - &k.2).min().unwrap(),
        y1: kept.iter().map(|k| &k.1 + &k.2).max().unwrap(),
    };
    println!("witness point ({:.9}, {:.9}) inside P with exact depth^2 = {} / {}", fq(&bestp.0), fq(&bestp.1), best2.numer(), best2.denom());
    println!("inradius rho in [{:.9}, {:.9}]   (lower: exact depth of the witness; upper: covering, {} cells examined)", fq(&rho_lo), fq(&rho_hi), ncells);
    println!("every point of depth >= rho_lo (so every incentre) lies in the box x in [{:.6}, {:.6}], y in [{:.6}, {:.6}]  ({} cells of half-width {:.6} kept; box {:.6} x {:.6})", fq(&rect.x0), fq(&rect.x1), fq(&rect.y0), fq(&rect.y1), kept.len(), fq(&hmin), fq(&(&rect.x1 - &rect.x0)), fq(&(&rect.y1 - &rect.y0)));
    let rlo2 = &rho_lo * &rho_lo;
    let rhi2 = &rho_hi * &rho_hi;

    // ---- squares that contain the box
    let mut round = 0;
    for s in &sqs.squares {
        let path: Vec<Pt> = s.corners.to_vec();
        if let Some(w) = winding_rect(&path, &rect) {
            if w != 0 {
                round += 1;
            }
        } else {
            println!("  note: a square of side {:.6} has a side meeting the incentre box", fq(&s.side2).sqrt());
        }
    }
    println!("inscribed squares whose region contains the whole incentre box: {round}");

    // ---- both directions
    let key_of: Vec<String> = sqs.squares.iter().map(sq_key).collect();
    for dir in ["fwd", "rev"] {
        let mut w = v.clone();
        if dir == "rev" {
            w.reverse();
        }
        let sw = exact::inscribed_squares(&w);
        let (labs, ncyc, notes) = labellings(&w, &sw);
        for s in &notes {
            println!("  NOT GENERAL POSITION [{dir}]: {s}");
        }
        // map to the indices of the enumeration on the polygon as given
        let orig = |si: usize| -> usize { key_of.iter().position(|k| *k == sq_key(&sw.squares[si])).unwrap_or(usize::MAX) };
        let mut small_n = 0;
        let mut undec = 0;
        let mut large_sq = 0;
        println!("\n## direction {dir}: cyclic squares {ncyc}, labellings {}", labs.len());
        let mut per_sq: std::collections::BTreeMap<usize, Vec<usize>> = Default::default();
        for (i, l) in labs.iter().enumerate() {
            per_sq.entry(l.sq).or_default().push(i);
        }
        for (si, ls) in &per_sq {
            let mut any_small = false;
            let mut any_undec = false;
            for &i in ls {
                if labs[i].thr2 < rlo2 {
                    any_small = true;
                } else if labs[i].thr2 < rhi2 {
                    any_undec = true;
                }
            }
            if !any_small && !any_undec {
                large_sq += 1;
            }
            let o = orig(*si);
            let interesting = true;
            for &i in ls {
                let l = &labs[i];
                let small = l.thr2 < rlo2;
                if small {
                    small_n += 1;
                }
                if !small && l.thr2 < rhi2 {
                    undec += 1;
                }
                let x1 = l.path[0].clone();
                let x4 = l.path[l.path.len() - 1].clone();
                let _ = (&x1, &x4);
                if interesting {
                    let wn = winding_rect(&l.path, &rect);
                    let s = &sw.squares[l.sq];
                    println!(
                        "  sq{o} (index {} in this direction) lab{}  side {:.6} = {:.4} rho  threshold {:.6} = {:.6} rho_lo  {}  W about the incentre box: {}   x1 = ({:.6}, {:.6})  x4 = ({:.6}, {:.6})",
                        l.sq,
                        l.lab,
                        fq(&s.side2).sqrt(),
                        fq(&s.side2).sqrt() / fq(&rho_lo),
                        fq(&l.thr2).sqrt(),
                        fq(&l.thr2).sqrt() / fq(&rho_lo),
                        if small { "SMALL (threshold < rho_lo, exact)" } else if l.thr2 < rhi2 { "UNDECIDED (threshold in [rho_lo, rho_hi))" } else { "not small (threshold >= rho_hi, exact)" },
                        match wn {
                            Some(k) => format!("{k}"),
                            None => "box meets the path".to_string(),
                        },
                        fq(&x1.0),
                        fq(&x1.1),
                        fq(&x4.0),
                        fq(&x4.1)
                    );
                }
            }
        }
        println!("  [{dir}] rho-small labellings (exact): {small_n}   undecided: {undec}   cyclic squares with no small labelling (rho-large, exact): {large_sq} of {ncyc}");
    }

}

// ------------------------------------------------------------------------------------------
// `top`: rigorous closure of an arc at the top.
//
// On the cell (c1, c2, c3, c1) with x4 = x1 - t L1 on the same side as x1 (t = s1 - s4 > 0 in
// side-parameter units), the special-trapezoid equations are
//   E1 = |x1x2|^2 - |x2x3|^2 = 0,  E2 = |x2x3|^2 - |x3x4|^2 = 0,  E3 = |x1x3|^2 - |x2x4|^2 = 0,
// and E1 + E2 + E3 = -2 t G with G = L1.(x2 + x3 - 2 x1) + t |L1|^2.  So for t != 0 the system is
// equivalent to H = (E1, E2, G) = 0, which is polynomial in (s1, s2, s3, t) and regular through
// t = 0 (where it says: x1 x2 x3 is an equilateral triangle and the side of x1 is orthogonal to
// the median from x1).  A Krawczyk test with RATIONAL interval arithmetic (no rounding at all)
// over a box B in (s1, s2, s3) and the whole parameter interval t in [0, T] proves: for every t in
// [0, T] there is exactly one zero of H(., t) in B.  Hence the set of special trapezoids in
// B x (0, T] is one connected curve S, a graph over t, and it runs to t -> 0.
#[derive(Clone, Debug)]
struct IQ {
    lo: Q,
    hi: Q,
}
impl IQ {
    fn pt(x: &Q) -> IQ {
        IQ { lo: x.clone(), hi: x.clone() }
    }
    fn new(a: Q, b: Q) -> IQ {
        IQ { lo: a, hi: b }
    }
    fn add(&self, o: &IQ) -> IQ {
        IQ { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi }
    }
    fn sub(&self, o: &IQ) -> IQ {
        IQ { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo }
    }
    fn mul(&self, o: &IQ) -> IQ {
        let p = [&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi];
        IQ { lo: p.iter().min().unwrap().clone(), hi: p.iter().max().unwrap().clone() }
    }
    fn scale(&self, c: &Q) -> IQ {
        self.mul(&IQ::pt(c))
    }
}
type P2 = [IQ; 2];
fn p_sub(a: &P2, b: &P2) -> P2 {
    [a[0].sub(&b[0]), a[1].sub(&b[1])]
}
fn p_dot(a: &P2, b: &P2) -> IQ {
    a[0].mul(&b[0]).add(&a[1].mul(&b[1]))
}
fn qf(x: f64) -> Q {
    Q::from_float(x).expect("finite")
}

struct TopSys {
    a: [Pt; 3], // first vertex of the sides of x1, x2, x3
    l: [Pt; 3], // side vectors
}
impl TopSys {
    fn pts(&self, s: &[IQ; 3], t: &IQ) -> [P2; 4] {
        let x = |i: usize| -> P2 { [IQ::pt(&self.a[i].0).add(&s[i].scale(&self.l[i].0)), IQ::pt(&self.a[i].1).add(&s[i].scale(&self.l[i].1))] };
        let x1 = x(0);
        let x4 = [x1[0].sub(&t.scale(&self.l[0].0)), x1[1].sub(&t.scale(&self.l[0].1))];
        [x1, x(1), x(2), x4]
    }
    fn lv(&self, i: usize) -> P2 {
        [IQ::pt(&self.l[i].0), IQ::pt(&self.l[i].1)]
    }
    fn h(&self, s: &[IQ; 3], t: &IQ) -> [IQ; 3] {
        let p = self.pts(s, t);
        let d12 = p_sub(&p[0], &p[1]);
        let d23 = p_sub(&p[1], &p[2]);
        let d34 = p_sub(&p[2], &p[3]);
        let e1 = p_dot(&d12, &d12).sub(&p_dot(&d23, &d23));
        let e2 = p_dot(&d23, &d23).sub(&p_dot(&d34, &d34));
        let two = q(2);
        let m = [p[1][0].add(&p[2][0]).sub(&p[0][0].scale(&two)), p[1][1].add(&p[2][1]).sub(&p[0][1].scale(&two))];
        let l1 = self.lv(0);
        let g = p_dot(&l1, &m).add(&t.mul(&p_dot(&l1, &l1)));
        [e1, e2, g]
    }
    fn jac(&self, s: &[IQ; 3], t: &IQ) -> [[IQ; 3]; 3] {
        let p = self.pts(s, t);
        let (l1, l2, l3) = (self.lv(0), self.lv(1), self.lv(2));
        let d12 = p_sub(&p[0], &p[1]);
        let d23 = p_sub(&p[1], &p[2]);
        let d34 = p_sub(&p[2], &p[3]);
        let two = q(2);
        let z = IQ::pt(&q(0));
        let e1 = [p_dot(&d12, &l1).scale(&two), z.sub(&p_dot(&d12, &l2).scale(&two)).sub(&p_dot(&d23, &l2).scale(&two)), p_dot(&d23, &l3).scale(&two)];
        let e2 = [p_dot(&d34, &l1).scale(&two), p_dot(&d23, &l2).scale(&two), z.sub(&p_dot(&d23, &l3).scale(&two)).sub(&p_dot(&d34, &l3).scale(&two))];
        let g = [z.sub(&p_dot(&l1, &l1).scale(&two)), p_dot(&l1, &l2), p_dot(&l1, &l3)];
        [e1, e2, g]
    }
}
fn f3(x: &IQ) -> f64 {
    (fq(&x.lo) + fq(&x.hi)) / 2.0
}
fn inv3f(m: [[f64; 3]; 3]) -> Option<[[f64; 3]; 3]> {
    let d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    if d == 0.0 || !d.is_finite() {
        return None;
    }
    let c = |a: usize, b: usize| -> f64 {
        let (r0, r1) = ((a + 1) % 3, (a + 2) % 3);
        let (c0, c1) = ((b + 1) % 3, (b + 2) % 3);
        m[r0][c0] * m[r1][c1] - m[r0][c1] * m[r1][c0]
    };
    let mut o = [[0.0; 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            o[b][a] = c(a, b) / d;
        }
    }
    Some(o)
}

fn top_main(args: &[String]) {
    // cert15 top "<poly>" fwd|rev c1 c2 c3 s1 s2 s3 s4
    let mut v = exact::parse_poly(&args[2]).expect("polygon");
    if args[3] == "rev" {
        v.reverse();
    }
    let n = v.len();
    let c: Vec<usize> = (4..7).map(|i| args[i].parse().unwrap()).collect();
    let sm: Vec<f64> = (7..11).map(|i| args[i].parse().unwrap()).collect();
    println!("# cert15 top: closure of an arc at the top, rational interval arithmetic (no rounding)");
    println!("direction {}   cell ({}, {}, {}, {})   tracer's last enclosure midpoints s = ({}, {}, {}, {})", args[3], c[0], c[1], c[2], c[0], sm[0], sm[1], sm[2], sm[3]);
    let side = |i: usize| -> (Pt, Pt) { (v[i].clone(), sub(&v[(i + 1) % n], &v[i])) };
    let sys = TopSys { a: [side(c[0]).0, side(c[1]).0, side(c[2]).0], l: [side(c[0]).1, side(c[1]).1, side(c[2]).1] };
    // order of the sides along the polygon from c1
    let off = |x: usize| (x + n - c[0]) % n;
    let order_ok = off(c[1]) > 0 && off(c[2]) > off(c[1]);
    println!("sides met in the order c1 < c2 < c3 going forward from the side of x1 (so x1, x2, x3, x4 are in cyclic order when s4 < s1): {order_ok}");
    let tstar = sm[0] - sm[3];
    let tt = 2.0e-4f64;
    let t_iv = IQ::new(q(0), qf(tt));
    // Newton (f64) for the centre at t = T/2 and for the triangle at t = 0
    let newton = |t: f64, s0: [f64; 3]| -> [f64; 3] {
        let mut s = s0;
        for _ in 0..50 {
            let si = [IQ::pt(&qf(s[0])), IQ::pt(&qf(s[1])), IQ::pt(&qf(s[2]))];
            let ti = IQ::pt(&qf(t));
            let h = sys.h(&si, &ti);
            let j = sys.jac(&si, &ti);
            let jf = [[f3(&j[0][0]), f3(&j[0][1]), f3(&j[0][2])], [f3(&j[1][0]), f3(&j[1][1]), f3(&j[1][2])], [f3(&j[2][0]), f3(&j[2][1]), f3(&j[2][2])]];
            let Some(y) = inv3f(jf) else { break };
            let hf = [f3(&h[0]), f3(&h[1]), f3(&h[2])];
            let mut mx = 0.0f64;
            for a in 0..3 {
                let d = y[a][0] * hf[0] + y[a][1] * hf[1] + y[a][2] * hf[2];
                s[a] -= d;
                mx = mx.max(d.abs());
            }
            if mx < 1e-15 {
                break;
            }
        }
        s
    };
    let cen = newton(tt / 2.0, [sm[0], sm[1], sm[2]]);
    let tri = newton(0.0, cen);
    let cq = [qf(cen[0]), qf(cen[1]), qf(cen[2])];
    // preconditioner: f64 inverse of the Jacobian at the centre
    let ci = [IQ::pt(&cq[0]), IQ::pt(&cq[1]), IQ::pt(&cq[2])];
    let jc = sys.jac(&ci, &IQ::pt(&qf(tt / 2.0)));
    let jf = [[f3(&jc[0][0]), f3(&jc[0][1]), f3(&jc[0][2])], [f3(&jc[1][0]), f3(&jc[1][1]), f3(&jc[1][2])], [f3(&jc[2][0]), f3(&jc[2][1]), f3(&jc[2][2])]];
    let y = inv3f(jf).expect("singular Jacobian at the centre");
    let yq: Vec<Vec<Q>> = y.iter().map(|r| r.iter().map(|x| qf(*x)).collect()).collect();
    let mut done = false;
    for rad in [1e-2f64, 3e-3, 1e-3, 3e-4, 1e-4] {
        let rq = qf(rad);
        let b: [IQ; 3] = [0, 1, 2].map(|i| IQ::new(&cq[i] - &rq, &cq[i] + &rq));
        let hc = sys.h(&ci, &t_iv);
        let jb = sys.jac(&b, &t_iv);
        // K = c - Y H(c, T) + (I - Y J(B, T)) (B - c)
        let mut ok = true;
        let mut kbox: Vec<IQ> = Vec::new();
        for a in 0..3 {
            let mut k = IQ::pt(&cq[a]);
            for j in 0..3 {
                k = k.sub(&hc[j].scale(&yq[a][j]));
            }
            for j in 0..3 {
                // (I - Y J)[a][j]
                let mut m = IQ::pt(&if a == j { q(1) } else { q(0) });
                for i in 0..3 {
                    m = m.sub(&jb[i][j].scale(&yq[a][i]));
                }
                k = k.add(&m.mul(&IQ::new(-rq.clone(), rq.clone())));
            }
            if !(k.lo > b[a].lo && k.hi < b[a].hi) {
                ok = false;
            }
            kbox.push(k);
        }
        if !ok {
            println!("radius {rad:e}: Krawczyk test not conclusive");
            continue;
        }
        println!("KRAWCZYK PASSED (rational intervals): for every t in [0, {tt:e}] the system H(., t) = 0 has exactly one zero in the box |s_i - c_i| <= {rad:e}, c = ({:.12}, {:.12}, {:.12})", cen[0], cen[1], cen[2]);
        println!("  the zeros lie in the smaller box s1 in [{:.12}, {:.12}], s2 in [{:.12}, {:.12}], s3 in [{:.12}, {:.12}]", fq(&kbox[0].lo), fq(&kbox[0].hi), fq(&kbox[1].lo), fq(&kbox[1].hi), fq(&kbox[2].lo), fq(&kbox[2].hi));
        // box inside the cell
        let inside = (0..3).all(|i| b[i].lo.is_positive() && b[i].hi < Q::one()) && (&b[0].lo - &t_iv.hi).is_positive();
        println!("  box strictly inside the sides (0 < s_i < 1, and s4 = s1 - t > 0): {inside}");
        // a > b and convex type on the whole box
        let p = sys.pts(&b, &t_iv);
        let d12 = p_sub(&p[0], &p[1]);
        let a2 = p_dot(&d12, &d12);
        let l1 = sys.lv(0);
        let b2 = t_iv.mul(&t_iv).mul(&p_dot(&l1, &l1));
        println!("  on the whole box: a^2 >= {:.6} (a >= {:.6}), b^2 <= {:.6e} (b <= {:.6}): a > b: {}", fq(&a2.lo), fq(&a2.lo).sqrt(), fq(&b2.hi), fq(&b2.hi).sqrt(), a2.lo > b2.hi);
        let d32 = p_sub(&p[2], &p[1]);
        let d23sq = p_dot(&d32, &d32);
        let tv = p_dot(&d12, &d32).scale(&q(2)).sub(&d23sq);
        println!("  type: the quantity 2 (x1-x2).(x3-x2) - |x2x3|^2 vanishes exactly when b = 0 (theta = 2 pi/3), so it has one sign on the branch for t > 0 (b = t |L1| > 0 there); the tracer certified the convex type at its last enclosure, which is on the branch. (Its enclosure over the whole closed box, which contains t = 0, is [{:.3e}, {:.3e}].)", fq(&tv.lo), fq(&tv.hi));
        // the tracer's point: enclosure of half-width <= 1e-7 about a Newton point (ztrace.rs, end enclosure radii 1e-11, 1e-9, 1e-7); printed with 9 decimals
        let margin = 1e-5;
        let in_box = (0..3).all(|i| (sm[i] - cen[i]).abs() + margin < rad);
        let t_ok = tstar - 2.0 * margin > 0.0 && tstar + 2.0 * margin < tt;
        println!("  tracer's last enclosure: |s_i* - c_i| = ({:.3e}, {:.3e}, {:.3e}), t* = s1* - s4* = {:.6e}; with a margin of {margin:e} it lies in the box and 0 < t* < T: {}", (sm[0] - cen[0]).abs(), (sm[1] - cen[1]).abs(), (sm[2] - cen[2]).abs(), tstar, in_box && t_ok);
        // the triangle at t = 0
        let xt: Vec<(f64, f64)> = (0..3).map(|i| (fq(&sys.a[i].0) + tri[i] * fq(&sys.l[i].0), fq(&sys.a[i].1) + tri[i] * fq(&sys.l[i].1))).collect();
        let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
        println!("  limit at t = 0 (decimals; its existence and uniqueness in the box are certified above): inscribed equilateral triangle with corners ({:.6}, {:.6}), ({:.6}, {:.6}), ({:.6}, {:.6}) on sides {}, {}, {}; sides {:.6}, {:.6}, {:.6}", xt[0].0, xt[0].1, xt[1].0, xt[1].1, xt[2].0, xt[2].1, c[0], c[1], c[2], dd(xt[0], xt[1]), dd(xt[1], xt[2]), dd(xt[2], xt[0]));
        println!("VERDICT: {}", if inside && a2.lo > b2.hi && in_box && t_ok && order_ok { "the tracer's arc enters the certified branch, which runs to t = 0: the arc ends at the top (an inscribed equilateral triangle)" } else { "NOT ESTABLISHED" });
        done = true;
        break;
    }
    if !done {
        println!("VERDICT: NOT ESTABLISHED (no radius passed)");
    }
}
