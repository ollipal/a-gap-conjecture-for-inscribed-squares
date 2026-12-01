//! doorcont: two convex rooms glued along a door, and the inscribed squares of the union.
//!
//! The door is the segment d = [(0,0),(w,0)].  Room B is a convex polygon in y >= 0 whose side
//! on the x-axis is [-lb, w+rb]; room A is a convex polygon in y <= 0 whose side on the x-axis
//! is [-la, w+ra]; at each end of the door at most one of the two rooms extends, so that
//! A ∩ B = d and J = boundary of A ∪ B is a simple polygon.
//!
//! All inscribed squares (of J, of A, of B) are enumerated EXACTLY (doorways::exact).  Inradii
//! and the gap g are floating point and are used only for sorting samples into classes and for
//! the ratio S/g, which is therefore a floating-point number.
//!
//! Usage:
//!   doorcont scan <samples> <seed> [threads] [kind]   random pairs of rooms; rows on stdout
//!   doorcont one "<A poly>" "<B poly>"              (rooms given as above, A below, B above)
//!   doorcont loop "<room>" "<other room>" [steps]  the right isosceles triangles inscribed in
//!                                                   the first room (floating point) and where
//!                                                   their fourth corner goes
//!   doorcont hub <samples> <seed> [threads] [P]     three convex rooms round a triangular hub
//!                                                   (P = 1: walls at the door ends at >= 90 degrees)

use doorways::exact::{self, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{Signed, Zero};
use std::io::Write;

type P = (i64, i64);

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

fn cross(o: P, a: P, b: P) -> i128 {
    (a.0 - o.0) as i128 * (b.1 - o.1) as i128 - (a.1 - o.1) as i128 * (b.0 - o.0) as i128
}

/// Strict convex hull, counter-clockwise, starting at the lowest-leftmost point.
fn hull(mut pts: Vec<P>) -> Vec<P> {
    pts.sort();
    pts.dedup();
    if pts.len() < 3 {
        return pts;
    }
    let mut lo: Vec<P> = Vec::new();
    for &p in &pts {
        while lo.len() >= 2 && cross(lo[lo.len() - 2], lo[lo.len() - 1], p) <= 0 {
            lo.pop();
        }
        lo.push(p);
    }
    let mut up: Vec<P> = Vec::new();
    for &p in pts.iter().rev() {
        while up.len() >= 2 && cross(up[up.len() - 2], up[up.len() - 1], p) <= 0 {
            up.pop();
        }
        up.push(p);
    }
    lo.pop();
    up.pop();
    lo.extend(up);
    lo
}

/// A convex room above the axis with base [-l, w+r] x {0}: returns the hull counter-clockwise
/// starting at the left end of the base, i.e. [L, R, top chain from right to left].
/// kind 0: random points in a box; kind 1: points near a circle through the base ends.
fn room(rng: &mut Rng, w: i64, l: i64, r: i64, kind: u32) -> Option<Vec<P>> {
    let (bl, br) = (-l, w + r);
    let base = (br - bl) as f64;
    let mut pts = vec![(bl, 0), (br, 0)];
    let k = rng.range(3, 9);
    if kind == 3 {
        let depth = w as f64 * (0.6 + 8.0 * rng.unit() * rng.unit());
        let wide = w as f64 * (0.1 + 5.0 * rng.unit() * rng.unit());
        pts.push(((bl as f64 - wide * (0.05 + 0.95 * rng.unit())).round() as i64, (depth * (0.1 + 0.8 * rng.unit())).round().max(1.0) as i64));
        pts.push(((br as f64 + wide * (0.05 + 0.95 * rng.unit())).round() as i64, (depth * (0.1 + 0.8 * rng.unit())).round().max(1.0) as i64));
        for _ in 0..k - 2 {
            let x = bl as f64 - wide + (base + 2.0 * wide) * rng.unit();
            let y = 1.0 + (depth - 1.0) * rng.unit();
            pts.push((x.round() as i64, y.round().max(1.0) as i64));
        }
    } else if kind == 0 {
        let sy = (w as f64 * (0.6 + 9.0 * rng.unit() * rng.unit())).max(4.0);
        let sx = w as f64 * (0.2 + 6.0 * rng.unit() * rng.unit());
        for _ in 0..k {
            let x = bl as f64 - sx + (base + 2.0 * sx) * rng.unit();
            let y = 1.0 + (sy - 1.0) * rng.unit();
            pts.push((x.round() as i64, y.round().max(1.0) as i64));
        }
    } else {
        // circle of radius rad through neither base end in general: centre above the base
        let rad = base * (0.6 + 5.0 * rng.unit() * rng.unit());
        let cy = (rad * rad - base * base / 4.0).max(0.0).sqrt() * if rng.unit() < 0.7 { 1.0 } else { -1.0 };
        let cx = (bl + br) as f64 / 2.0;
        for _ in 0..k {
            let t = std::f64::consts::TAU * rng.unit();
            let (x, y) = (cx + rad * t.cos(), cy + rad * t.sin());
            if y >= 1.0 {
                pts.push((x.round() as i64, y.round() as i64));
            }
        }
    }
    let h0 = hull(pts);
    if h0.len() < 3 || h0.len() > 10 {
        return None;
    }
    // the base must be a side: rotate the hull so that it starts (bl,0), (br,0)
    let i0 = h0.iter().position(|&q| q == (bl, 0))?;
    let h: Vec<P> = (0..h0.len()).map(|k| h0[(i0 + k) % h0.len()]).collect();
    if h[1] != (br, 0) {
        return None;
    }
    if kind == 3 {
        // condition (P) at both base ends: the walls lean outwards (or are vertical)
        if h[h.len() - 1].0 > bl || h[2].0 < br {
            return None;
        }
    }
    if h[2..].iter().any(|p| p.1 <= 0) {
        return None;
    }
    Some(h)
}

fn flip(h: &[P]) -> Vec<P> {
    // mirror in the x-axis and restore counter-clockwise order: [R, L, bottom chain left to right]
    let mut out: Vec<P> = h.iter().map(|p| (p.0, -p.1)).collect();
    out.reverse(); // now clockwise order reversed -> counter-clockwise, ends with (bl,0) first? fix below
    // h = [L, R, t1 (right) .. tk (left)]; mirrored and reversed: [tk' .. t1', R, L]
    // rotate so that it reads [R, L, tk' .. t1']
    let n = out.len();
    let mut r = vec![out[n - 2], out[n - 1]];
    r.extend_from_slice(&out[..n - 2]);
    r
}

/// The union polygon J, counter-clockwise: [R_B, top chain of B right to left, L_B, (L_A),
/// bottom chain of A left to right, (R_A)].
fn union(a: &[P], b: &[P]) -> Vec<P> {
    // b = [L_B, R_B, top...]; a = [R_A, L_A, bottom...]
    let (lb, rb) = (b[0], b[1]);
    let (ra, la) = (a[0], a[1]);
    let mut v = vec![rb];
    v.extend_from_slice(&b[2..]);
    v.push(lb);
    if la != lb {
        v.push(la);
    }
    v.extend_from_slice(&a[2..]);
    if ra != rb {
        v.push(ra);
    }
    // drop a vertex that is collinear with its neighbours (cannot happen at the door ends by
    // construction, but harmless)
    v
}

fn poly_string(v: &[P]) -> String {
    v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";")
}
fn to_pts(v: &[P]) -> Vec<Pt> {
    exact::parse_poly(&poly_string(v)).unwrap()
}
fn to_f(v: &[P]) -> Vec<DVec2> {
    v.iter().map(|p| DVec2::new(p.0 as f64, p.1 as f64)).collect()
}

fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let l2 = d.length_squared();
    let t = if l2 == 0.0 { 0.0 } else { ((p - a).dot(d) / l2).clamp(0.0, 1.0) };
    (p - (a + d * t)).length()
}
fn bdist(v: &[DVec2], p: DVec2) -> f64 {
    let n = v.len();
    (0..n).map(|i| seg_dist(p, v[i], v[(i + 1) % n])).fold(f64::INFINITY, f64::min)
}
fn inside(v: &[DVec2], p: DVec2) -> bool {
    let n = v.len();
    let mut c = false;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) {
            c = !c;
        }
    }
    c
}
/// Inradius (floating point): grid, then pattern search from the best grid points.
fn inradius(v: &[DVec2], g: usize) -> f64 {
    let (mut lo, mut hi) = (v[0], v[0]);
    for p in v {
        lo = lo.min(*p);
        hi = hi.max(*p);
    }
    let mut cand: Vec<(f64, DVec2)> = Vec::new();
    for i in 0..=g {
        for j in 0..=g {
            let p = lo + (hi - lo) * DVec2::new(i as f64 / g as f64, j as f64 / g as f64);
            if inside(v, p) {
                cand.push((bdist(v, p), p));
            }
        }
    }
    cand.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let step0 = (hi - lo).max_element() / g as f64;
    let mut best = 0.0f64;
    for &(_, p0) in cand.iter().take(12) {
        let (mut p, mut d, mut st) = (p0, bdist(v, p0), step0);
        while st > 1e-11 * (1.0 + step0 * g as f64) {
            let mut moved = false;
            for k in 0..16 {
                let ang = k as f64 * std::f64::consts::TAU / 16.0;
                let q = p + DVec2::new(ang.cos(), ang.sin()) * st;
                if inside(v, q) {
                    let dq = bdist(v, q);
                    if dq > d {
                        p = q;
                        d = dq;
                        moved = true;
                    }
                }
            }
            if !moved {
                st *= 0.5;
            }
        }
        best = best.max(d);
    }
    best
}

/// Which room a corner of J belongs to: bit 1 = A (below), bit 2 = B (above).
fn side_of(c: &Pt, w: i64, la: i64, lb: i64, ra: i64, rb: i64) -> u8 {
    let zero = Q::zero();
    let wq = exact::parse_q(&w.to_string()).unwrap();
    if c.1 > zero {
        return 2;
    }
    if c.1 < zero {
        return 1;
    }
    if c.0 < zero {
        return if lb > 0 { 2 } else { 1 };
    }
    if c.0 > wq {
        return if rb > 0 { 2 } else { 1 };
    }
    if c.0.is_zero() || c.0 == wq {
        return 3;
    }
    0 // in the open door: not a point of J
}
fn in_open_door(c: &Pt, w: i64) -> bool {
    let wq = exact::parse_q(&w.to_string()).unwrap();
    c.1.is_zero() && c.0.is_positive() && c.0 < wq
}

struct Row {
    seed: u64,
    w: i64,
    n: usize,
    pinch: bool,
    obtuse: bool,
    rho_a: f64,
    rho_b: f64,
    rho: f64,
    g: f64,
    s: f64,
    nsq: usize,
    mixed: usize,
    m_max: f64,
    m_min: f64,
    pure_a: usize,
    pure_b: usize,
    a_all: usize,
    a_door: usize,
    b_all: usize,
    b_door: usize,
    pat: String,
    /// distance from the door line of the extreme points of the rooms (see `extreme_depth`)
    d_a: i64,
    d_b: i64,
    /// dist(O_A, Gamma_B) and dist(O_B, Gamma_A): the outer arc of one room against the walls of the other
    eta_a: f64,
    eta_b: f64,
    /// smallest inscribed square of J, and the smallest pure square divided by sqrt2 * rho of its room
    s_min: f64,
    pure_ratio: f64,
    poly: String,
    pa: String,
    pb: String,
}

fn min_angle_ok(h: &[P]) -> bool {
    // every interior angle >= 90 degrees: at each vertex the two sides make a non-positive
    // dot product when directed away from the vertex
    let n = h.len();
    (0..n).all(|i| {
        let (p, a, b) = (h[i], h[(i + n - 1) % n], h[(i + 1) % n]);
        (a.0 - p.0) as i128 * (b.0 - p.0) as i128 + (a.1 - p.1) as i128 * (b.1 - p.1) as i128 <= 0
    })
}

/// For a room given by its vertices: among the leftmost vertices the one farthest from the
/// x-axis, among the rightmost vertices the one farthest from the x-axis; the smaller of the two
/// distances from the axis.  (The arcs of the room from the door ends to these two points are
/// monotone; the arc between them stays at least this far from the axis, by convexity.)
fn extreme_depth(h: &[P]) -> i64 {
    let xmin = h.iter().map(|p| p.0).min().unwrap();
    let xmax = h.iter().map(|p| p.0).max().unwrap();
    let dl = h.iter().filter(|p| p.0 == xmin).map(|p| p.1.abs()).max().unwrap();
    let dr = h.iter().filter(|p| p.0 == xmax).map(|p| p.1.abs()).max().unwrap();
    dl.min(dr)
}

/// The walls of a room as a polyline from the left door end p = (0,0) to the right door end
/// q = (w,0), and the indices (in that polyline) of its two extreme points.
/// `h` is [first base end, second base end, chain from the second back to the first].
fn walls(h: &[P], w: i64) -> (Vec<P>, usize, usize) {
    // chain from the left base end to the right base end
    let (e0, e1) = (h[0], h[1]);
    let mut seq: Vec<P> = Vec::new();
    if e0.0 < e1.0 {
        // h = [L, R, chain from R back to L]: reverse the chain
        seq.push(e0);
        seq.extend(h[2..].iter().rev());
        seq.push(e1);
    } else {
        // h = [R, L, chain from L to R]
        seq.push(e1);
        seq.extend_from_slice(&h[2..]);
        seq.push(e0);
    }
    let xmin = seq.iter().map(|p| p.0).min().unwrap();
    let xmax = seq.iter().map(|p| p.0).max().unwrap();
    let mut poly: Vec<P> = Vec::new();
    if seq[0] != (0, 0) {
        poly.push((0, 0));
    }
    let off = poly.len();
    poly.extend_from_slice(&seq);
    if *seq.last().unwrap() != (w, 0) {
        poly.push((w, 0));
    }
    let im = (0..seq.len()).filter(|&k| seq[k].0 == xmin).max_by_key(|&k| seq[k].1.abs()).unwrap() + off;
    let ip = (0..seq.len()).filter(|&k| seq[k].0 == xmax).max_by_key(|&k| seq[k].1.abs()).unwrap() + off;
    (poly, im.min(ip), im.max(ip))
}

fn evaluate(seed: u64, w: i64, la: i64, lb: i64, ra: i64, rb: i64, a: &[P], b: &[P]) -> Option<Row> {
    let j = union(a, b);
    let jp = to_pts(&j);
    if !exact::is_simple(&jp) {
        eprintln!("REJECT not simple {}", poly_string(&j));
        return None;
    }
    let sq = exact::inscribed_squares(&jp);
    let sa = exact::inscribed_squares(&to_pts(a));
    let sb = exact::inscribed_squares(&to_pts(b));
    if !sq.families.is_empty() || !sa.families.is_empty() || !sb.families.is_empty() {
        eprintln!("REJECT family {} {} {}", sq.families.len(), sa.families.len(), sb.families.len());
        return None;
    }
    let rho_a = inradius(&to_f(a), 60);
    let rho_b = inradius(&to_f(b), 60);
    let mut pure_ratio = f64::INFINITY;
    let (mut mixed, mut pure_a, mut pure_b) = (0, 0, 0);
    let (mut m_max, mut m_min) = (0.0f64, f64::INFINITY);
    let mut pats: Vec<String> = Vec::new();
    for s in &sq.squares {
        let side = exact::f(&s.side2).sqrt();
        let k: Vec<u8> = s.corners.iter().map(|c| side_of(c, w, la, lb, ra, rb)).collect();
        let na = k.iter().filter(|&&x| x == 1).count();
        let nb = k.iter().filter(|&&x| x == 2).count();
        if na > 0 && nb > 0 {
            mixed += 1;
            m_max = m_max.max(side);
            m_min = m_min.min(side);
            pats.push(format!("{}+{}:{:.4}", na, nb, side / w as f64));
        } else if nb == 0 {
            pure_a += 1;
            pure_ratio = pure_ratio.min(side / (std::f64::consts::SQRT_2 * rho_a));
        } else {
            pure_b += 1;
            pure_ratio = pure_ratio.min(side / (std::f64::consts::SQRT_2 * rho_b));
        }
    }
    let a_door = sa.squares.iter().filter(|s| s.corners.iter().any(|c| in_open_door(c, w))).count();
    let b_door = sb.squares.iter().filter(|s| s.corners.iter().any(|c| in_open_door(c, w))).count();
    // the door is a pinch: every wall at a door end makes an angle >= 90 degrees with the door
    // b = [L_B, R_B, top chain right to left]: wall at R_B goes to b[2], wall at L_B comes from last
    let mut pinch = true;
    if lb == 0 {
        pinch &= b[b.len() - 1].0 <= 0;
    }
    if rb == 0 {
        pinch &= b[2].0 >= w;
    }
    // a = [R_A, L_A, bottom chain left to right]
    if la == 0 {
        pinch &= a[2].0 <= 0;
    }
    if ra == 0 {
        pinch &= a[a.len() - 1].0 >= w;
    }
    let obtuse = min_angle_ok(a) && min_angle_ok(b);
    let jf = to_f(&j);
    let rho = inradius(&jf, 90);
    let g = fp::neck_width_r(&jf, rho, 24).0;
    let s = sq.squares.first().map_or(0.0, |s| exact::f(&s.side2).sqrt());
    let s_min = sq.squares.last().map_or(0.0, |s| exact::f(&s.side2).sqrt());
    let (ga, ia0, ia1) = walls(a, w);
    let (gb, ib0, ib1) = walls(b, w);
    let eta_a = chain_dist(&to_f(&ga[ia0..=ia1]), &to_f(&gb));
    let eta_b = chain_dist(&to_f(&gb[ib0..=ib1]), &to_f(&ga));
    Some(Row {
        seed,
        w,
        n: j.len(),
        pinch,
        obtuse,
        rho_a,
        rho_b,
        rho,
        g,
        s,
        nsq: sq.squares.len(),
        mixed,
        m_max,
        m_min,
        pure_a,
        pure_b,
        a_all: sa.squares.len(),
        a_door,
        b_all: sb.squares.len(),
        b_door,
        pat: pats.join(" "),
        d_a: extreme_depth(a),
        d_b: extreme_depth(b),
        eta_a,
        eta_b,
        s_min,
        pure_ratio,
        poly: poly_string(&j),
        pa: poly_string(a),
        pb: poly_string(b),
    })
}

fn sample(seed: u64, kind_sel: u32) -> Option<Row> {
    let mut rng = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) ^ 0xD00D);
    let w = rng.range(40, 400);
    // at each end: 0 nobody extends, 1 B extends, 2 A extends
    let ext = |rng: &mut Rng| -> i64 { (w as f64 * (0.1 + 4.0 * rng.unit() * rng.unit())).round().max(1.0) as i64 };
    let (mut la, mut lb, mut ra, mut rb) = (0, 0, 0, 0);
    match rng.range(0, 3) {
        1 => lb = ext(&mut rng),
        2 => la = ext(&mut rng),
        _ => {}
    }
    match rng.range(0, 3) {
        1 => rb = ext(&mut rng),
        2 => ra = ext(&mut rng),
        _ => {}
    }
    let kind_a = if kind_sel != 2 { kind_sel } else { rng.range(0, 1) as u32 };
    let kind_b = if kind_sel != 2 { kind_sel } else { rng.range(0, 1) as u32 };
    let mut b = None;
    let mut a0 = None;
    for _ in 0..40 {
        if b.is_none() {
            b = room(&mut rng, w, lb, rb, kind_b);
        }
        if a0.is_none() {
            a0 = room(&mut rng, w, la, ra, kind_a);
        }
    }
    let (b, a0) = (b?, a0?);
    let a = flip(&a0);
    evaluate(seed, w, la, lb, ra, rb, &a, &b)
}

fn print_row(r: &Row) {
    let w = r.w as f64;
    // the lemma: every mixed square has side >= min(w, dA, dB)/sqrt2; the theorem: S >= bound
    let m = (r.w.min(r.d_a).min(r.d_b)) as f64;
    let me = (r.w as f64).min(r.eta_a).min(r.eta_b);
    let lemma = if r.mixed > 0 && m > 0.0 { r.m_min / m } else { f64::INFINITY };
    let lemma_eta = if r.mixed > 0 && me > 0.0 { r.m_min / me } else { f64::INFINITY };
    let bound = (std::f64::consts::SQRT_2 * r.rho_a.min(r.rho_b)).min(me / std::f64::consts::SQRT_2);
    // the theorem bounds EVERY inscribed square: smallest square / bound
    let thm = if bound > 0.0 { r.s_min / bound } else { f64::INFINITY };
    let parity_ok = r.nsq % 2 == 1
        && r.a_all % 2 == 1
        && r.b_all % 2 == 1
        && r.pure_a == r.a_all - r.a_door
        && r.pure_b == r.b_all - r.b_door;
    println!(
        "ROW\t{}\t{}\t{}\t{}\t{}\t{:.4}\t{:.4}\t{:.4}\t{:.4}\t{:.5}\t{:.5}\t{}\t{}\t{:.5}\t{:.5}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.4}\t{:.4}\t{:.5}\t{:.4}\t{:.4}\t{:.5}\t{:.5}\t{:.5}\t{}\t{}\t{}",
        r.seed,
        r.w,
        r.n,
        r.pinch as u8,
        r.obtuse as u8,
        r.rho_a / w,
        r.rho_b / w,
        r.rho / w,
        r.g / w,
        r.s / w,
        r.s / r.g,
        r.nsq,
        r.mixed,
        r.m_max / w,
        if r.mixed > 0 { r.m_min / w } else { 0.0 },
        r.pure_a,
        r.pure_b,
        r.a_all,
        r.a_door,
        r.b_all,
        r.b_door,
        r.d_a as f64 / w,
        r.d_b as f64 / w,
        lemma,
        r.eta_a / w,
        r.eta_b / w,
        lemma_eta,
        r.pure_ratio,
        thm,
        parity_ok as u8,
        r.pat,
        r.poly
    );
}


// ---------------------------------------------------------------- three rooms round a hub

fn dot(o: P, a: P, b: P) -> i128 {
    (a.0 - o.0) as i128 * (b.0 - o.0) as i128 + (a.1 - o.1) as i128 * (b.1 - o.1) as i128
}

/// A convex room on the outer side of the hub side v0 -> v1 (the hub is counter-clockwise, so
/// the room is to the right of v0 -> v1).  Returns the chain [v0, c1, ..., ck, v1] that runs
/// round the room, or None.  With `obtuse` the two walls at v0 and v1 make an angle of at
/// least 90 degrees with the door (condition (P)).
fn hub_room(rng: &mut Rng, v0: P, v1: P, obtuse: bool) -> Option<Vec<P>> {
    let u = ((v1.0 - v0.0) as f64, (v1.1 - v0.1) as f64);
    let n = (u.1, -u.0); // outward
    let at = |s: f64, t: f64| -> P {
        ((v0.0 as f64 + s * u.0 + t * n.0).round() as i64, (v0.1 as f64 + s * u.1 + t * n.1).round() as i64)
    };
    let depth = 0.5 + 6.0 * rng.unit() * rng.unit();
    let wide = 0.1 + 3.0 * rng.unit() * rng.unit();
    let mut pts = vec![v0, v1];
    if obtuse {
        pts.push(at(-wide * (0.1 + 0.9 * rng.unit()), depth * (0.1 + 0.8 * rng.unit())));
        pts.push(at(1.0 + wide * (0.1 + 0.9 * rng.unit()), depth * (0.1 + 0.8 * rng.unit())));
    }
    for _ in 0..rng.range(2, 7) {
        pts.push(at(-wide + (1.0 + 2.0 * wide) * rng.unit(), 0.02 + depth * rng.unit()));
    }
    // all points strictly on the outer side
    if pts[2..].iter().any(|&q| cross(v0, v1, q) >= 0) {
        return None;
    }
    let h = hull(pts);
    let m = h.len();
    if !(4..=9).contains(&m) {
        return None;
    }
    let i0 = h.iter().position(|&q| q == v0)?;
    if h[(i0 + m - 1) % m] != v1 {
        return None;
    }
    let chain: Vec<P> = (0..m).map(|k| h[(i0 + k) % m]).collect(); // v0, c1.., ck, v1
    if obtuse {
        // wall at v0: (c1 - v0).(v1 - v0) <= 0; wall at v1: (ck - v1).(v0 - v1) <= 0
        if dot(v0, chain[1], v1) > 0 || dot(v1, chain[m - 2], v0) > 0 {
            return None;
        }
    }
    Some(chain)
}

fn seg_seg(a: DVec2, b: DVec2, c: DVec2, d: DVec2) -> f64 {
    seg_dist(a, c, d).min(seg_dist(b, c, d)).min(seg_dist(c, a, b)).min(seg_dist(d, a, b))
}
fn chain_dist(x: &[DVec2], y: &[DVec2]) -> f64 {
    let mut best = f64::INFINITY;
    for i in 0..x.len().max(2) - 1 {
        for j in 0..y.len() - 1 {
            let (a, b) = (x[i], x[(i + 1).min(x.len() - 1)]);
            best = best.min(seg_seg(a, b, y[j], y[j + 1]));
        }
    }
    best
}

fn hub_sample(seed: u64, obtuse: bool) -> Option<String> {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9) ^ 0xABCD_EF01);
    // hub triangle, counter-clockwise
    let v = loop {
        let a: P = (0, 0);
        let b: P = (rng.range(60, 400), rng.range(-150, 150));
        let c: P = (rng.range(-200, 400), rng.range(60, 400));
        if cross(a, b, c) <= 0 {
            continue;
        }
        let ang_ok = |o: P, x: P, y: P| {
            let (d, cr) = (dot(o, x, y) as f64, cross(o, x, y) as f64);
            cr.atan2(d).abs().to_degrees() >= 25.0
        };
        if ang_ok(a, b, c) && ang_ok(b, c, a) && ang_ok(c, a, b) {
            break [a, b, c];
        }
    };
    let mut chains: Vec<Vec<P>> = Vec::new();
    for i in 0..3 {
        let mut ch = None;
        for _ in 0..60 {
            ch = hub_room(&mut rng, v[i], v[(i + 1) % 3], obtuse);
            if ch.is_some() {
                break;
            }
        }
        chains.push(ch?);
    }
    // J: v0, chain0 interior, v1, chain1 interior, v2, chain2 interior
    let mut j: Vec<P> = Vec::new();
    let mut room_of_edge: Vec<usize> = Vec::new();
    for (i, ch) in chains.iter().enumerate() {
        for q in &ch[..ch.len() - 1] {
            j.push(*q);
            room_of_edge.push(i);
        }
    }
    let jp = to_pts(&j);
    if !exact::is_simple(&jp) {
        return None;
    }
    let sq = exact::inscribed_squares(&jp);
    if !sq.families.is_empty() {
        return None;
    }
    // rooms: closed polygons, door squares
    let mut door = [0usize; 3];
    let mut all = [0usize; 3];
    let mut rho = [0.0f64; 3];
    for i in 0..3 {
        let rp = to_pts(&chains[i]);
        let s = exact::inscribed_squares(&rp);
        if !s.families.is_empty() {
            return None;
        }
        all[i] = s.squares.len();
        let (a, b) = (&rp[0], &rp[rp.len() - 1]);
        let ux = &b.0 - &a.0;
        let uy = &b.1 - &a.1;
        let l2 = &ux * &ux + &uy * &uy;
        door[i] = s
            .squares
            .iter()
            .filter(|q| {
                q.corners.iter().any(|c| {
                    let (px, py) = (&c.0 - &a.0, &c.1 - &a.1);
                    let cr = &ux * &py - &uy * &px;
                    let d = &ux * &px + &uy * &py;
                    cr.is_zero() && d.is_positive() && d < l2
                })
            })
            .count();
        rho[i] = inradius(&to_f(&chains[i]), 60);
    }
    // outer arcs and delta
    let jf = to_f(&j);
    let mut delta = f64::INFINITY;
    for i in 0..3 {
        let ch = &chains[i];
        let (v0, v1) = (ch[0], ch[ch.len() - 1]);
        let xs: Vec<i128> = ch.iter().map(|&q| dot(v0, q, v1)).collect();
        let hs: Vec<i128> = ch.iter().map(|&q| -cross(v0, v1, q)).collect();
        let (xmin, xmax) = (*xs.iter().min().unwrap(), *xs.iter().max().unwrap());
        let e0 = (0..ch.len()).filter(|&k| xs[k] == xmin).max_by_key(|&k| hs[k]).unwrap();
        let e1 = (0..ch.len()).filter(|&k| xs[k] == xmax).max_by_key(|&k| hs[k]).unwrap();
        let outer: Vec<DVec2> = to_f(&ch[e0.min(e1)..=e0.max(e1)]);
        for k in 0..3 {
            if k != i {
                delta = delta.min(chain_dist(&outer, &to_f(&chains[k])));
            }
        }
    }
    let wmin = (0..3)
        .map(|i| ((v[i].0 - v[(i + 1) % 3].0) as f64).hypot((v[i].1 - v[(i + 1) % 3].1) as f64))
        .fold(f64::INFINITY, f64::min);
    let n = j.len();
    let (mut nonpure, mut pure) = (0usize, 0usize);
    let mut np_min = f64::INFINITY;
    for s in &sq.squares {
        let rooms: Vec<usize> = s.edges.iter().map(|&e| room_of_edge[e % n]).collect();
        if rooms.iter().all(|&r| r == rooms[0]) {
            pure += 1;
        } else {
            nonpure += 1;
            np_min = np_min.min(exact::f(&s.side2).sqrt());
        }
    }
    let s_max = sq.squares.first().map_or(0.0, |s| exact::f(&s.side2).sqrt());
    let lam = wmin.min(delta);
    let rho_min = rho.iter().cloned().fold(f64::INFINITY, f64::min);
    let bound = (std::f64::consts::SQRT_2 * rho_min).min(lam / std::f64::consts::SQRT_2);
    let lemma = if nonpure > 0 && lam > 0.0 { np_min / lam } else { f64::INFINITY };
    let par = sq.squares.len() % 2 == 1
        && all.iter().all(|a| a % 2 == 1)
        && pure == (0..3).map(|i| all[i] - door[i]).sum::<usize>();
    Some(format!(
        "HUB\t{}\t{}\t{}\t{:.4}\t{:.4}\t{:.5}\t{}\t{}\t{}\t{:?}\t{:?}\t{:.5}\t{:.5}\t{}\t{}",
        seed,
        n,
        obtuse as u8,
        rho_min / wmin,
        delta / wmin,
        s_max / wmin,
        sq.squares.len(),
        pure,
        nonpure,
        all,
        door,
        lemma,
        if bound > 0.0 { sq.squares.last().map_or(0.0, |s| exact::f(&s.side2).sqrt()) / bound } else { f64::INFINITY },
        par as u8,
        poly_string(&j)
    ))
}

// ---------------------------------------------------------------- the loop of triangles

/// Boundary point of a convex polygon hit by the ray from an interior point c in direction d.
fn ray_hit(v: &[DVec2], c: DVec2, d: DVec2) -> DVec2 {
    let n = v.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        let e = b - a;
        let den = d.perp_dot(e);
        if den.abs() < 1e-300 {
            continue;
        }
        let t = (a - c).perp_dot(e) / den;
        let u = (a - c).perp_dot(d) / den;
        if t > 1e-12 && (-1e-12..=1.0 + 1e-12).contains(&u) {
            best = best.min(t);
        }
    }
    c + d * best
}

/// The inscribed positive homothet of the right isosceles triangle with apex direction phi
/// (apex u2, the other two vertices u1 = u2 + a R(-45°)·(-e) ...), found by a three-point
/// fixed scheme: the triangle is u2 = c + s*f2, u1 = c + s*f1, u3 = c + s*f3 with fixed shape
/// vectors f_i; solve for (c, s) with all three on the boundary of the convex polygon, by
/// bisection on the two-parameter monotone structure (floating point).
fn inscribed_triangle(v: &[DVec2], phi: f64) -> Option<[DVec2; 3]> {
    // shape: apex at origin, legs along directions phi+135° and phi-135° (so that the fourth
    // corner of the square is in direction phi+180° ... we use: u1 = u2 + a e1, u3 = u2 + a e3,
    // e1 = dir(phi + 45°), e3 = dir(phi - 45°); the fourth corner is u2 + a (e1 + e3), in
    // direction phi from the apex.
    let e1 = DVec2::new((phi + std::f64::consts::FRAC_PI_4).cos(), (phi + std::f64::consts::FRAC_PI_4).sin());
    let e3 = DVec2::new((phi - std::f64::consts::FRAC_PI_4).cos(), (phi - std::f64::consts::FRAC_PI_4).sin());
    // parametrise the apex u2 by boundary position; for each apex the two legs hit the boundary
    // at distances l1, l3 (0 if the leg points outwards); look for l1 = l3 > 0.
    let n = v.len();
    let per = 4000usize;
    let leg = |p: DVec2, e: DVec2| -> f64 {
        let q = p + e * 1e-9;
        if !inside(v, q) {
            return 0.0;
        }
        (ray_hit(v, q, e) - p).length()
    };
    let mut prev: Option<(f64, DVec2)> = None;
    let mut out: Option<[DVec2; 3]> = None;
    let mut best_a = 0.0;
    for i in 0..n {
        for k in 0..=per {
            let p = v[i] + (v[(i + 1) % n] - v[i]) * (k as f64 / per as f64);
            let (l1, l3) = (leg(p, e1), leg(p, e3));
            let h = l1 - l3;
            if l1 > 0.0 && l3 > 0.0 {
                if let Some((h0, p0)) = prev {
                    if h0 * h <= 0.0 && k > 0 {
                        // bisect on the edge between p0 and p
                        let (mut a, mut b, mut ha) = (p0, p, h0);
                        for _ in 0..60 {
                            let m = (a + b) * 0.5;
                            let hm = leg(m, e1) - leg(m, e3);
                            if ha * hm <= 0.0 {
                                b = m;
                            } else {
                                a = m;
                                ha = hm;
                            }
                        }
                        let m = (a + b) * 0.5;
                        let l = 0.5 * (leg(m, e1) + leg(m, e3));
                        if l > best_a {
                            best_a = l;
                            out = Some([m + e1 * l, m, m + e3 * l]);
                        }
                    }
                }
                prev = Some((h, p));
            } else {
                prev = None;
            }
        }
        prev = None;
    }
    out
}

fn parse_i(s: &str) -> Vec<P> {
    s.split(';')
        .filter(|t| !t.trim().is_empty())
        .map(|t| {
            let (x, y) = t.split_once(',').unwrap();
            (x.trim().parse().unwrap(), y.trim().parse().unwrap())
        })
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("scan") => {
            let samples: u64 = args[2].parse().unwrap();
            let seed0: u64 = args[3].parse().unwrap();
            let threads: u64 = args.get(4).map_or(4, |s| s.parse().unwrap());
            let kind: u32 = args.get(5).map_or(2, |s| s.parse().unwrap());
            println!("# seed w n pinch obtuse rhoA/w rhoB/w rho/w g/w S/w S/g squares mixed Mmax/w Mmin/w pureA pureB sqA sqA_door sqB sqB_door dA/w dB/w Mmin/min(w,dA,dB) etaA/w etaB/w Mmin/min(w,etaA,etaB) minpure/(sqrt2*rho_room) Smin/bound parity_ok patterns poly   [bound = min(sqrt2 rhoA, sqrt2 rhoB, min(w,etaA,etaB)/sqrt2)]");
            std::thread::scope(|sc| {
                for t in 0..threads {
                    sc.spawn(move || {
                        let mut s = seed0 + t;
                        while s < seed0 + samples {
                            if let Some(r) = sample(s, kind) {
                                let _l = std::io::stdout().lock();
                                print_row(&r);
                                let _ = std::io::stdout().flush();
                            }
                            s += threads;
                        }
                    });
                }
            });
        }
        Some("hub") => {
            let samples: u64 = args[2].parse().unwrap();
            let seed0: u64 = args[3].parse().unwrap();
            let threads: u64 = args.get(4).map_or(4, |s| s.parse().unwrap());
            let obtuse = args.get(5).map_or(true, |s| s != "0");
            println!("# seed n P rho_min/w delta/w S/w squares pure nonpure sq_rooms door_sq_rooms min_nonpure/min(w,delta) Smin/bound parity_ok poly   (w = shortest door)");
            std::thread::scope(|sc| {
                for t in 0..threads {
                    sc.spawn(move || {
                        let mut s = seed0 + t;
                        while s < seed0 + samples {
                            if let Some(r) = hub_sample(s, obtuse) {
                                let _l = std::io::stdout().lock();
                                println!("{r}");
                                let _ = std::io::stdout().flush();
                            }
                            s += threads;
                        }
                    });
                }
            });
        }
        Some("one") => {
            let a = parse_i(&args[2]);
            let b = parse_i(&args[3]);
            // a = [R_A, L_A, bottom...], b = [L_B, R_B, top...]; door = overlap of the two bases
            let (lb, rb, ra, la) = (b[0].0, b[1].0, a[0].0, a[1].0);
            let (x0, x1) = (lb.max(la), rb.min(ra));
            assert!(x0 == 0, "put the left end of the door at the origin");
            let w = x1;
            match evaluate(0, w, -la.min(0), -lb.min(0), (ra - w).max(0), (rb - w).max(0), &a, &b) {
                Some(r) => {
                    print_row(&r);
                    println!("A: {}", r.pa);
                    println!("B: {}", r.pb);
                }
                None => println!("not simple, or a sliding family of squares"),
            }
        }
        Some("loop") => {
            // first polygon: the room that carries the triangles; second: the other room.
            // Both have a side on the x-axis; the door is the overlap of the two sides.
            let a = parse_i(&args[2]);
            let b = parse_i(&args[3]);
            let steps: usize = args.get(4).map_or(720, |s| s.parse().unwrap());
            let (af, bf) = (to_f(&a), to_f(&b));
            let span = |h: &[P]| -> (i64, i64) {
                let xs: Vec<i64> = h.iter().filter(|p| p.1 == 0).map(|p| p.0).collect();
                (*xs.iter().min().unwrap(), *xs.iter().max().unwrap())
            };
            let ((a0, a1), (b0, b1)) = (span(&a), span(&b));
            let (d0, d1) = (a0.max(b0) as f64, a1.min(b1) as f64);
            let w = d1 - d0;
            println!("# door from x = {d0} to x = {d1}; w = {w}");
            println!("# phi(deg) leg/w v.x v.y where(v) vertex_in_open_door   [right isosceles triangle u1,u2,u3 inscribed in the first room, apex u2, fourth corner v = u1+u3-u2 in direction phi from u2; floating point; of several solutions the largest]");
            for k in 0..steps {
                let phi = std::f64::consts::TAU * k as f64 / steps as f64;
                if let Some([u1, u2, u3]) = inscribed_triangle(&af, phi) {
                    let v = u1 + u3 - u2;
                    let leg = (u1 - u2).length();
                    let tol = 1e-7 * w;
                    let indoor = |p: DVec2| p.y.abs() < tol && p.x > d0 + tol && p.x < d1 - tol;
                    let wh = if inside(&bf, v) {
                        "other"
                    } else if inside(&af, v) {
                        "own"
                    } else {
                        "out"
                    };
                    let dv = if indoor(u1) {
                        "u1"
                    } else if indoor(u2) {
                        "u2"
                    } else if indoor(u3) {
                        "u3"
                    } else {
                        "-"
                    };
                    println!("{:.2}\t{:.5}\t{:.3}\t{:.3}\t{}\t{}", phi.to_degrees(), leg / w, v.x, v.y, wh, dv);
                } else {
                    println!("{:.2}\tnone", phi.to_degrees());
                }
            }
        }
        _ => eprintln!("usage: doorcont scan <samples> <seed> [threads] [kind] | one \"<A>\" \"<B>\" | loop \"<A>\" \"<B>\" [steps]"),
    }
}
