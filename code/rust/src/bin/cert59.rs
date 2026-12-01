//! cert59: independent exact check of the "bad arc" 59-gon (results/badarc/best_badarc_59.poly).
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
//!  5. the two labellings named in the claim, the distance of the incentre box from the base
//!     of the end labelling, and the same winding numbers about a second, explicit rational point
//!     on the other side of that base.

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
    c.finish();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: cert59 \"x,y;x,y;...\"");
        std::process::exit(2);
    }
    validation("cert59");
    let v = exact::parse_poly(&args[1]).expect("polygon");
    let n = v.len();
    println!("# cert59: exact check (rational arithmetic throughout; decimals below are formatting only)");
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
    let mut claim_start: Option<(Vec<Pt>, Pt, Pt)> = None;
    let mut claim_end: Option<(Vec<Pt>, Pt, Pt)> = None;
    let mut end2: Option<(Vec<Pt>, Pt, Pt)> = None;
    let mut all_paths: Vec<(String, usize, usize, Vec<Pt>, bool)> = Vec::new(); // dir, sq(orig index), lab, path, small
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
            let interesting = any_small || any_undec || o == 19 || o == 40;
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
                all_paths.push((dir.to_string(), o, l.lab, l.path.clone(), small));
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
                if dir == "rev" && o == 71 && l.lab == 0 {
                    claim_start = Some((l.path.clone(), x1.clone(), x4.clone()));
                }
                if dir == "rev" && o == 19 && l.lab == 1 {
                    claim_end = Some((l.path.clone(), x1.clone(), x4.clone()));
                }
                if dir == "rev" && o == 40 && l.lab == 0 {
                    end2 = Some((l.path.clone(), x1, x4));
                }
            }
        }
        println!("  [{dir}] rho-small labellings (exact): {small_n}   undecided: {undec}   cyclic squares with no small labelling (rho-large, exact): {large_sq} of {ncyc}");
    }

    // ---- the claim
    println!("\n## the claimed arc (reversed direction): start sq71 lab0, end sq19 lab1");
    let (Some((ps, _, _)), Some((pe, x1, x4))) = (claim_start, claim_end) else {
        println!("labellings not found under these indices");
        return;
    };
    println!("W at the start labelling about every incentre: {:?}", winding_rect(&ps, &rect));
    println!("W at the end labelling about every incentre:   {:?}", winding_rect(&pe, &rect));
    // distance of the box from the base line x4 x1
    let dvec = sub(&x1, &x4);
    let len2 = dot(&dvec, &dvec);
    let cs: Vec<Q> = rect.corners().iter().map(|c| cross(&dvec, &sub(c, &x4))).collect();
    let all_pos = cs.iter().all(|c| c.is_positive());
    let all_neg = cs.iter().all(|c| c.is_negative());
    let mind2 = cs.iter().map(|c| c * c / &len2).min().unwrap();
    let maxd2 = cs.iter().map(|c| c * c / &len2).max().unwrap();
    let t = dot(&sub(&rect.centre(), &x4), &dvec) / &len2;
    println!(
        "end base: x4 = ({:.6}, {:.6}), x1 = ({:.6}, {:.6}), length {:.6} = {:.4} rho_lo",
        fq(&x4.0),
        fq(&x4.1),
        fq(&x1.0),
        fq(&x1.1),
        fq(&len2).sqrt(),
        fq(&len2).sqrt() / fq(&rho_lo)
    );
    println!(
        "incentre box is strictly on one side of the line of the base: {}   distance of the box from the line in [{:.6}, {:.6}] = [{:.6}, {:.6}] rho_lo   foot of the box centre at parameter {:.4} of the base",
        all_pos || all_neg,
        fq(&exact::sqrt_down(&mind2)),
        fq(&exact::sqrt_up(&maxd2)),
        fq(&exact::sqrt_down(&mind2)) / fq(&rho_lo),
        fq(&exact::sqrt_up(&maxd2)) / fq(&rho_lo),
        fq(&t)
    );
    if let Some((p2, _, _)) = &end2 {
        println!("for comparison, the other arc from a small labelling that leaves the small set ends at sq40 lab0: W about every incentre there: {:?}", winding_rect(p2, &rect));
    }

    // ---- a second point, on the other side of the base
    // move the box centre across the base line by (distance + 3)
    let c0 = rect.centre();
    let dist = fq(&exact::sqrt_up(&maxd2));
    let len = fq(&len2).sqrt();
    let sgn = if all_pos { 1.0 } else { -1.0 };
    // unit normal pointing to the side of c0: sgn * (-dy, dx)/len
    let nx = sgn * (-fq(&dvec.1)) / len;
    let ny = sgn * fq(&dvec.0) / len;
    let shift = dist + 3.0;
    let cp: Pt = (
        &c0.0 - Q::new(BigInt::from((nx * shift * 1e6).round() as i64), BigInt::from(1_000_000)),
        &c0.1 - Q::new(BigInt::from((ny * shift * 1e6).round() as i64), BigInt::from(1_000_000)),
    );
    let cpd2 = exact::bd2(&v, &cp);
    let side_cp = cross(&dvec, &sub(&cp, &x4));
    println!(
        "\n## a second point c' = ({:.6}, {:.6}): inside P: {}; exact depth {:.6} = {:.6} rho_lo; on the other side of the base line than the incentres: {}",
        fq(&cp.0),
        fq(&cp.1),
        exact::inside(&v, &cp),
        fq(&exact::sqrt_down(&cpd2)),
        fq(&exact::sqrt_down(&cpd2)) / fq(&rho_lo),
        (side_cp.is_positive() && all_neg) || (side_cp.is_negative() && all_pos)
    );
    println!("W about c' at the start labelling: {:?}   at the end labelling: {:?}", winding(&ps, &cp), winding(&pe, &cp));
    if let Some((p2, _, _)) = &end2 {
        println!("W about c' at sq40 lab0 (reversed): {:?}", winding(p2, &cp));
    }
    // c' against every small labelling (reversed direction) and the other labellings of those squares
    let mut ok_marked = true;
    let mut smalls = 0;
    let small_sqs: Vec<usize> = all_paths.iter().filter(|a| a.0 == "rev" && a.4).map(|a| a.1).collect();
    for a in all_paths.iter().filter(|a| a.0 == "rev" && small_sqs.contains(&a.1)) {
        let wc = winding(&a.3, &cp);
        let w0 = winding_rect(&a.3, &rect);
        if a.4 {
            smalls += 1;
        }
        let want = if a.4 { 0 } else { 1 };
        let par = |w: Option<i32>| w.map(|k| k.rem_euclid(2));
        if par(wc) != Some(want) || par(w0) != Some(want) {
            ok_marked = false;
            println!("  sq{} lab{} (small: {}): W about the incentres {:?}, about c' {:?}", a.1, a.2, a.4, w0, wc);
        }
    }
    println!("reversed direction: {smalls} small labellings; W is even at each of them and odd at the other three labellings of their squares, both about every incentre and about c': {ok_marked}");
}
