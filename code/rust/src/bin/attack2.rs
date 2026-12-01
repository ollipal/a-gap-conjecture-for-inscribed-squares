//! Designed attacks on the gap conjecture, second campaign: generators only.
//!
//! Prints one line per polygon:  family <TAB> parameters <TAB> x,y;x,y;...   (integer corners)
//! The polygons are then evaluated by other programs (gapattack eval, exact, gapx); nothing here
//! is a proof.  Aim of every family: a polygon ALL of whose inscribed squares are local.
//!
//!   attack2            all families
//!   attack2 NAME       only families whose name starts with NAME
use std::f64::consts::PI;

type P = (f64, f64);

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 }
    fn sym(&mut self) -> f64 { 2.0 * self.f() - 1.0 }
}

fn pol(r: f64, t: f64) -> P { (r * t.cos(), r * t.sin()) }
fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn mul(a: P, k: f64) -> P { (a.0 * k, a.1 * k) }
fn len(a: P) -> f64 { a.0.hypot(a.1) }
fn unit(a: P) -> P { let l = len(a); (a.0 / l, a.1 / l) }

struct Out { only: Option<String>, count: usize }
impl Out {
    /// emit with a relative jitter `j` (fraction of `scale`) to break symmetry; coordinates rounded to integers
    fn emit(&mut self, fam: &str, par: &str, v: &[P], jit: f64, seed: u64) {
        if let Some(o) = &self.only { if !fam.starts_with(o.as_str()) { return } }
        let mut r = Rng(0x9E3779B97F4A7C15 ^ (seed.wrapping_mul(0x2545F4914F6CDD1D) + 1));
        let mut s = String::new();
        let mut last: Option<(i64, i64)> = None;
        let mut first: Option<(i64, i64)> = None;
        for p in v {
            let q = ((p.0 + jit * r.sym()).round() as i64, (p.1 + jit * r.sym()).round() as i64);
            if Some(q) == last { continue }
            if first.is_none() { first = Some(q) }
            if !s.is_empty() { s.push(';') }
            s.push_str(&format!("{},{}", q.0, q.1));
            last = Some(q);
        }
        if last == first { return }
        println!("{fam}\t{par}\t{s}");
        self.count += 1;
    }
}

// ------------------------------------------------------------------ data: the hub families

const HUB16: [(f64, f64, f64, f64); 16] = [
    (-8., 0., -4., 15.), (0., 0., 15., 15.), (0., 0., -128., -21.), (-6., 0., 39., -2.), (-6., -6., 6., 16.), (0., -6., 39., 13.),
    (0., 0., 12., -95.), (0., 0., 41., -12.), (0., -7., 55., 4.), (6., -8., 49., -3.), (6., 0., 38., 14.), (0., 0., 71., 11.),
    (0., 0., -10., 101.), (0., 6., 25., 6.), (-7., 6., -3., -10.), (-8., 3., 5., -3.),
];
const ROOMS13: [(f64, f64, f64, f64); 13] = [
    (-8., 0., 0., 3.), (0., 0., -3., -3.), (-6., 0., 3., -1.), (-6., -6., -2., 1.), (0., -6., 4., -2.), (0., 0., 3., -16.),
    (0., -7., 7., -1.), (6., -8., 8., 2.), (6., 0., 5., 1.), (0., 0., 9., 0.), (0., 0., 0., 9.), (0., 6., 4., 1.), (-7., 6., -8., 1.),
];
// rooms as lists of corner indices: lower-left, lower-right, upper-left
const H_ROOMS: [&[usize]; 3] = [&[3, 4, 5], &[8, 9, 10], &[13, 14, 15, 0]];
const P_ROOMS: [&[usize]; 3] = [&[2, 3, 4], &[6, 7, 8], &[11, 12, 0]];
/// Devigili's arm family G(m): H(m) with the upper-left room drawn out (as in his data files)
fn g_arm(m: f64, small: f64, arm: f64) -> Vec<P> {
    let s = small * m;
    let a = arm * m;
    vec![(-110. * a, 15.), (-15., 8.), (-128., -21.), (-6. * s + 39., -2.), (-6. * s + 6., -6. * s + 16.), (39., -6. * s + 13.), (12., -95.), (41., -12.),
         (55., -7. * s + 4.), (6. * s + 49., -8. * s - 3.), (6. * s + 38., 14.), (71., 11.), (-10., 101.), (25., 6. * m + 6.), (-126. * a, 5.718 * m), (-252. * a, 5.212 * m)]
}
fn fam(data: &[(f64, f64, f64, f64)], rooms: &[&[usize]; 3], m: f64, k: [f64; 3]) -> Vec<P> {
    data.iter().enumerate().map(|(i, d)| {
        let mut kk = 1.0;
        for (r, idx) in rooms.iter().enumerate() { if idx.contains(&i) { kk = k[r] } }
        (kk * m * d.0 + d.2, kk * m * d.1 + d.3)
    }).collect()
}

// ------------------------------------------------------------------ generic pieces

/// regular-ish N-gon of radius r, counterclockwise, first corner at angle a0
fn ngon(n: usize, r: f64, a0: f64) -> Vec<P> { (0..n).map(|i| pol(r, a0 + 2.0 * PI * i as f64 / n as f64)).collect() }

/// a rectangular pocket (neck of width w and length t, room bw x bh) on the edge a -> b of a
/// counterclockwise polygon; returns the points to insert between a and b
fn pocket(a: P, b: P, w: f64, t: f64, bw: f64, bh: f64, at: f64) -> Vec<P> {
    let u = unit(sub(b, a));
    let n = (u.1, -u.0);
    let mid = add(a, mul(sub(b, a), at));
    let p1 = sub(mid, mul(u, w / 2.0));
    let p2 = add(mid, mul(u, w / 2.0));
    let e = (bw - w) / 2.0;
    vec![p1, add(p1, mul(n, t)), add(sub(p1, mul(u, e)), mul(n, t)), add(sub(p1, mul(u, e)), mul(n, t + bh)),
         add(add(p2, mul(u, e)), mul(n, t + bh)), add(add(p2, mul(u, e)), mul(n, t)), add(p2, mul(n, t)), p2]
}
/// a small three-room hub ("cross pocket") on the edge a -> b: neck w x t, hub w x w, three rooms b x b behind necks w x e
fn cross_pocket(a: P, bq: P, w: f64, t: f64, e: f64, b: f64, at: f64) -> Vec<P> {
    let u = unit(sub(bq, a));
    let n = (u.1, -u.0);
    let mid = add(a, mul(sub(bq, a), at));
    // local frame: x along -u (so that the path runs like the hand computation), y along n
    let f = |x: f64, y: f64| add(mid, add(mul(u, -x), mul(n, y)));
    let yc = t + w / 2.0;
    vec![f(w / 2., 0.), f(w / 2., t), f(w / 2. + e, t), f(w / 2. + e, yc - b / 2.), f(w / 2. + e + b, yc - b / 2.), f(w / 2. + e + b, yc + b / 2.),
         f(w / 2. + e, yc + b / 2.), f(w / 2. + e, t + w), f(w / 2., t + w), f(w / 2., t + w + e), f(b / 2., t + w + e), f(b / 2., t + w + e + b),
         f(-b / 2., t + w + e + b), f(-b / 2., t + w + e), f(-w / 2., t + w + e), f(-w / 2., t + w), f(-w / 2. - e, t + w), f(-w / 2. - e, yc + b / 2.),
         f(-w / 2. - e - b, yc + b / 2.), f(-w / 2. - e - b, yc - b / 2.), f(-w / 2. - e, yc - b / 2.), f(-w / 2. - e, t), f(-w / 2., t), f(-w / 2., 0.)]
}
/// polygon with insertions after given edges
fn with_inserts(base: &[P], ins: &[(usize, Vec<P>)]) -> Vec<P> {
    let mut v = Vec::new();
    for i in 0..base.len() {
        v.push(base[i]);
        for (e, pts) in ins { if *e == i { v.extend(pts.iter().cloned()) } }
    }
    v
}
/// "pinwheel" hub: k rooms (sectors) around a hub of radius h; thin exterior slits of half-angle d
/// with their tips at radius h; room j has radius rad[j]; cap = radius factor of the mid-point of its outer wall
fn pinwheel(th: &[f64], h: f64, rad: &[f64], d: f64, cap: f64) -> Vec<P> {
    let k = th.len();
    let mut v = Vec::new();
    for j in 0..k {
        let (t0, mut t1) = (th[j], th[(j + 1) % k]);
        if t1 <= t0 { t1 += 2.0 * PI }
        v.push(pol(h, t0));
        v.push(pol(rad[j], t0 + d));
        if (cap - 1.0).abs() > 1e-9 { v.push(pol(rad[j] * cap, (t0 + t1) / 2.0)) }
        v.push(pol(rad[j], t1 - d));
    }
    v
}
/// a band around a centre line with half-widths hw[i] at its points (mitred), pointed or blunt ends
fn band(c: &[P], hw: &[f64], pointed: bool) -> Vec<P> {
    let n = c.len();
    let mut left = Vec::new();
    let mut right = Vec::new();
    for i in 0..n {
        let d = if i == 0 { sub(c[1], c[0]) } else if i == n - 1 { sub(c[n - 1], c[n - 2]) } else { add(unit(sub(c[i + 1], c[i])), unit(sub(c[i], c[i - 1]))) };
        let u = unit(d);
        let nrm = (-u.1, u.0);
        if pointed && (i == 0 || i == n - 1) { left.push(c[i]); continue }
        left.push(add(c[i], mul(nrm, hw[i])));
        right.push(sub(c[i], mul(nrm, hw[i])));
    }
    right.reverse();
    // counterclockwise: right side forward, then left side backward
    let mut v: Vec<P> = right.into_iter().rev().collect();
    left.reverse();
    v.extend(left);
    v
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(|a| a.as_str()) == Some("perturb") {
        // attack2 perturb "x,y;..." COUNT AMPLITUDE SEED : random perturbations of one polygon (all corners, or one corner)
        let v: Vec<P> = args[2].split(';').map(|p| { let mut c = p.split(','); (c.next().unwrap().parse().unwrap(), c.next().unwrap().parse().unwrap()) }).collect();
        let (count, amp, seed): (u64, f64, u64) = (args[3].parse().unwrap(), args[4].parse().unwrap(), args[5].parse().unwrap());
        let mut o = Out { only: None, count: 0 };
        for i in 0..count {
            let mut r = Rng(seed * 1_000_003 + i * 7919 + 13);
            let mut w = v.clone();
            if i % 2 == 0 { let j = (r.f() * w.len() as f64) as usize % w.len(); w[j] = (w[j].0 + amp * 3.0 * r.sym(), w[j].1 + amp * 3.0 * r.sym()); o.emit("perturb", &format!("{seed}.{i}"), &w, 0.0, 1) }
            else { o.emit("perturb", &format!("{seed}.{i}"), &w, amp, seed * 977 + i) }
        }
        return;
    }
    let only = std::env::args().nth(1);
    let mut o = Out { only, count: 0 };
    let m = 200.0;

    // ---------------- 1. hubs
    // F01-F03: H(m) with unequal rooms
    for r in 0..3 { for &k in &[0.25, 0.5, 0.75, 1.25, 1.5, 2.0, 3.0, 5.0, 8.0] {
        let mut kk = [1.0; 3]; kk[r] = k;
        o.emit("F01_H_one_room_scaled", &format!("room={r} k={k}"), &fam(&HUB16, &H_ROOMS, m, kk), 0.0, 1);
    } }
    for r in 0..3 { for &k in &[0.25, 0.5, 1.5, 2.0, 3.0, 5.0] {
        let mut kk = [k; 3]; kk[r] = 1.0;
        o.emit("F02_H_two_rooms_scaled", &format!("fixed={r} k={k}"), &fam(&HUB16, &H_ROOMS, m, kk), 0.0, 1);
    } }
    for perm in [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1]] { for &q in &[1.15, 1.3, 1.6, 2.0, 3.0] {
        let mut kk = [1.0; 3];
        for (e, &r) in perm.iter().enumerate() { kk[r] = f64::powi(q, e as i32) }
        o.emit("F03_H_rooms_geometric", &format!("perm={perm:?} q={q}"), &fam(&HUB16, &H_ROOMS, m, kk), 0.0, 1);
    } }
    // F04-F05: the 13-gon family P(m)
    for r in 0..3 { for &k in &[0.25, 0.5, 0.75, 1.5, 2.0, 3.0, 5.0] {
        let mut kk = [1.0; 3]; kk[r] = k;
        o.emit("F04_P_one_room_scaled", &format!("room={r} k={k}"), &fam(&ROOMS13, &P_ROOMS, 60.0, kk), 0.0, 1);
    } }
    for perm in [[0, 1, 2], [1, 2, 0], [2, 0, 1]] { for &q in &[1.2, 1.5, 2.0, 3.0] {
        let mut kk = [1.0; 3];
        for (e, &r) in perm.iter().enumerate() { kk[r] = f64::powi(q, e as i32) }
        o.emit("F05_P_rooms_geometric", &format!("perm={perm:?} q={q}"), &fam(&ROOMS13, &P_ROOMS, 60.0, kk), 0.0, 1);
    } }
    // F06: H(m) with rooms replaced by thin wedges from the doorway (far corners -> one apex)
    for mask in 1..8u32 { for &t in &[0.5, 1.0, 2.0, 5.0] {
        let base = fam(&HUB16, &H_ROOMS, m, [1.0; 3]);
        let mut v = Vec::new();
        for (i, p) in base.iter().enumerate() {
            let mut keep = true;
            let mut apex = None;
            for (r, idx) in H_ROOMS.iter().enumerate() {
                if mask >> r & 1 == 1 && idx.contains(&i) {
                    keep = false;
                    let mid = idx[idx.len() / 2];
                    if i == mid { apex = Some(mul(base[mid], t)) }
                }
            }
            if keep { v.push(*p) } else if let Some(a) = apex { v.push(a) }
        }
        o.emit("F06_H_rooms_as_wedges", &format!("mask={mask} t={t}"), &v, 0.0, 1);
    } }
    // F07: Devigili's arm family and its variants (small rooms scaled, arm scaled)
    for &mm in &[100.0, 300.0, 1000.0, 3000.0] { for &s in &[0.1, 0.25, 0.5, 1.0, 2.0] { for &a in &[0.3, 1.0, 3.0] {
        o.emit("F07_arm_family_G", &format!("m={mm} small={s} arm={a}"), &g_arm(mm, s, a), 0.0, 1);
    } } }
    // F08: H(m) with an L-shaped room (a notch at the far corner)
    for (r, c) in [(0usize, 4usize), (1, 9), (2, 14)] { for &s in &[0.15, 0.3, 0.5, 0.7, 0.85] {
        let base = fam(&HUB16, &H_ROOMS, m, [1.0; 3]);
        let (pv, nx) = (base[c - 1], base[(c + 1) % 16]);
        let a = add(base[c], mul(sub(pv, base[c]), s));
        let cc = add(base[c], mul(sub(nx, base[c]), s));
        let b = sub(add(a, cc), base[c]);
        let mut v = Vec::new();
        for (i, p) in base.iter().enumerate() { if i == c { v.extend([a, b, cc]) } else { v.push(*p) } }
        o.emit("F08_H_L_shaped_room", &format!("room={r} s={s}"), &v, 0.0, 1);
    } }
    // F09-F13: pinwheel hubs
    for &k in &[3usize, 4, 5, 6] { for &h in &[20.0, 60.0, 150.0] { for &d in &[0.01, 0.05, 0.15] { for &cap in &[0.85, 1.0, 1.25] {
        let th: Vec<f64> = (0..k).map(|j| 0.3 + 2.0 * PI * j as f64 / k as f64).collect();
        o.emit(&format!("F{:02}_pinwheel_{k}_rooms", 9 + k - 3), &format!("h={h} d={d} cap={cap}"), &pinwheel(&th, h, &vec![1000.0; k], d, cap), 6.0, (k * 7) as u64);
    } } } }
    for &k in &[3usize, 4, 5] { for &q in &[0.3, 0.6, 1.5, 2.5, 5.0] { for &h in &[30.0, 100.0] {
        let th: Vec<f64> = (0..k).map(|j| 0.3 + 2.0 * PI * j as f64 / k as f64).collect();
        let mut rad = vec![1000.0; k]; rad[0] = 1000.0 * q;
        o.emit("F13_pinwheel_unequal", &format!("k={k} q={q} h={h}"), &pinwheel(&th, h, &rad, 0.04, 1.0), 6.0, 5);
        let rad2: Vec<f64> = (0..k).map(|j| 1000.0 * f64::powi(q, j as i32).min(40.0)).collect();
        o.emit("F13_pinwheel_unequal", &format!("k={k} geometric q={q} h={h}"), &pinwheel(&th, h, &rad2, 0.04, 1.0), 6.0, 6);
    } } }
    // F14: pinwheel with one thin room drawn out into a long wedge (irregular angles)
    for &al in &[0.05, 0.15, 0.4] { for &lng in &[3.0, 10.0, 40.0] { for &h in &[30.0, 100.0] {
        let th = vec![0.2, 0.2 + al, 0.2 + al + (2.0 * PI - al) / 2.0];
        o.emit("F14_pinwheel_long_wedge", &format!("angle={al} length={lng} h={h}"), &pinwheel(&th, h, &[1000.0 * lng, 1000.0, 1000.0], 0.03_f64.min(al / 4.0), 1.0), 4.0, 3);
    } } }
    // F15: a big chamber with a small three-room hub in a pocket (all rooms smaller than rho)
    for &w in &[8.0, 20.0, 40.0] { for &b in &[50.0, 90.0, 130.0] { for &np in &[1usize, 2, 3] {
        let base = ngon(9, 1000.0, 0.17);
        let ins: Vec<(usize, Vec<P>)> = (0..np).map(|i| { let e = i * 3; (e, cross_pocket(base[e], base[(e + 1) % 9], w, b * 0.7, b * 0.6, b, 0.5)) }).collect();
        o.emit("F15_chamber_with_pocket_hubs", &format!("w={w} b={b} hubs={np}"), &with_inserts(&base, &ins), w * 0.08, 11);
    } } }
    // F16: two pinwheel-like hubs in a chain: a dumbbell whose two ends are three-room pockets on a corridor
    for &w in &[20.0, 60.0] { for &b in &[150.0, 400.0] { for &l in &[300.0, 1500.0] {
        let cor: Vec<P> = vec![(-l, -w * 2.0), (l, -w * 2.2), (l, w * 2.0), (-l, w * 2.1)];
        let ins = vec![(1usize, cross_pocket(cor[1], cor[2], w, w, b * 0.6, b, 0.5)), (3usize, cross_pocket(cor[3], cor[0], w, w, b * 0.6, b, 0.5))];
        o.emit("F16_two_hubs_on_a_corridor", &format!("w={w} b={b} l={l}"), &with_inserts(&cor, &ins), w * 0.08, 13);
    } } }

    // ---------------- 2. chambers that carry no square of their own size
    // F17: tapered band (quadrilateral with non-parallel long sides)
    for &asp in &[4.0, 10.0, 30.0, 100.0] { for &tp in &[0.5, 0.8, 0.95, 0.99] {
        let l = 1000.0 * asp;
        o.emit("F17_tapered_band", &format!("aspect={asp} taper={tp}"), &[(0., -500.), (l, -500. * tp), (l, 480. * tp), (0., 510.)], 0.0, 1);
    } }
    // F18: kite / thin rhombus / thin triangle
    for &asp in &[3.0, 8.0, 25.0] { for &pos in &[0.1, 0.3, 0.5] {
        let l = 1000.0 * asp;
        o.emit("F18_kite_and_triangle", &format!("kite aspect={asp} widest_at={pos}"), &[(0., 0.), (l * pos, -500.), (l, 30.), (l * pos + 40., 520.)], 0.0, 1);
    } }
    for &ang in &[5.0f64, 15.0, 30.0, 60.0, 100.0] { for &sk in &[0.0, 0.3] {
        let h = 1000.0 / (ang.to_radians() / 2.0).tan();
        o.emit("F18_kite_and_triangle", &format!("triangle apex={ang} skew={sk}"), &[(0., 0.), (h, -1000.), (h * (1.0 + sk), 1000.)], 0.0, 1);
    } }
    // F19: tapered band with pockets (smaller than rho) as end caps
    for &asp in &[6.0, 20.0] { for &tp in &[0.7, 0.95] { for &bw in &[150.0, 350.0] {
        let l = 1000.0 * asp;
        let q = vec![(0., -500.), (l, -500. * tp), (l, 480. * tp), (0., 510.)];
        let ins = vec![(1usize, pocket(q[1], q[2], 40., 60., bw, bw, 0.5)), (3usize, pocket(q[3], q[0], 40., 60., bw, bw, 0.5))];
        o.emit("F19_tapered_band_pocket_caps", &format!("aspect={asp} taper={tp} pocket={bw}"), &with_inserts(&q, &ins), 3.0, 17);
    } } }
    // F20: zigzag band with tapering width
    for &segs in &[2usize, 3, 4, 6] { for &turn in &[30.0f64, 60.0, 100.0] { for &tp in &[0.4, 0.8] { for &pointed in &[false, true] {
        let mut c = vec![(0.0, 0.0)];
        let mut dir: f64 = 0.0;
        for i in 0..segs { dir += if i % 2 == 0 { turn.to_radians() / 2.0 } else { -turn.to_radians() / 2.0 } * if i == 0 { 1.0 } else { 2.0 }; let p = *c.last().unwrap(); c.push(add(p, pol(3000.0, dir))) }
        let hw: Vec<f64> = (0..c.len()).map(|i| 500.0 * (1.0 - (1.0 - tp) * i as f64 / segs as f64)).collect();
        o.emit("F20_zigzag_band", &format!("segments={segs} turn={turn} taper={tp} pointed={pointed}"), &band(&c, &hw, pointed), 5.0, 19);
    } } } }
    // F21: spiral band
    for &turns in &[0.75, 1.25, 2.0] { for &tp in &[0.3, 0.7, 1.0] { for &pointed in &[false, true] {
        let n = (turns * 10.0) as usize + 1;
        let c: Vec<P> = (0..n).map(|i| { let t = 2.0 * PI * turns * i as f64 / (n - 1) as f64; pol(1500.0 + 1300.0 * t / (2.0 * PI), t) }).collect();
        let hw: Vec<f64> = (0..n).map(|i| 500.0 * (tp + (1.0 - tp) * i as f64 / (n - 1) as f64)).collect();
        o.emit("F21_spiral_band", &format!("turns={turns} taper={tp} pointed={pointed}"), &band(&c, &hw, pointed), 5.0, 23);
    } } }
    // F22: a ring that almost closes (C shape), tapered
    for &span in &[270.0f64, 320.0, 345.0, 356.0] { for &tp in &[0.5, 0.9, 1.0] { for &rr in &[1500.0, 4000.0] {
        let n = 14;
        let c: Vec<P> = (0..n).map(|i| pol(rr, span.to_radians() * i as f64 / (n - 1) as f64)).collect();
        let hw: Vec<f64> = (0..n).map(|i| 500.0 * (tp + (1.0 - tp) * i as f64 / (n - 1) as f64)).collect();
        o.emit("F22_open_ring", &format!("span={span} taper={tp} radius={rr}"), &band(&c, &hw, false), 5.0, 29);
    } } }
    // F23: keyhole: a round chamber with a long thin tapered corridor ending in a point
    for &l in &[2.0, 6.0, 20.0] { for &bw in &[100.0, 300.0, 700.0] {
        let base = ngon(10, 1000.0, 0.1);
        let (a, b) = (base[0], base[1]);
        let mid = mul(add(a, b), 0.5);
        let u = unit(sub(b, a));
        let nrm = (u.1, -u.0);
        let ins = vec![(0usize, vec![sub(mid, mul(u, bw / 2.0)), add(mid, mul(nrm, 1000.0 * l)), add(mid, mul(u, bw / 2.0))])];
        o.emit("F23_keyhole_spike", &format!("length={l} base={bw}"), &with_inserts(&base, &ins), 4.0, 31);
    } }

    // ---------------- 3. rho large compared with what lies behind every narrow place
    // F24: rosette of pockets
    for &np in &[2usize, 4, 6, 12] { for &w in &[15.0, 60.0, 150.0] { for &bw in &[200.0, 450.0] {
        let base = ngon(12, 1000.0, 0.05);
        let ins: Vec<(usize, Vec<P>)> = (0..np).map(|i| { let e = i * 12 / np; (e, pocket(base[e], base[(e + 1) % 12], w, w, bw, bw * 0.8, 0.5)) }).collect();
        o.emit("F24_rosette_of_pockets", &format!("pockets={np} mouth={w} room={bw}"), &with_inserts(&base, &ins), w * 0.07, 37);
    } } }
    // F25: comb with tapered teeth shorter than rho
    for &nt in &[2usize, 4, 7] { for &ht in &[0.3, 0.6, 0.9] { for &tw in &[0.3, 0.8] {
        let (wb, hb) = (4000.0, 2000.0);
        let mut v = vec![(0., 0.), (wb, 0.), (wb, hb)];
        let pitch = wb / nt as f64;
        for i in (0..nt).rev() {
            let x0 = pitch * i as f64;
            v.push((x0 + pitch * (0.5 + tw / 2.0), hb));
            v.push((x0 + pitch * 0.5 + 20.0, hb + ht * hb / 2.0));
            v.push((x0 + pitch * (0.5 - tw / 2.0), hb));
        }
        v.push((0., hb));
        o.emit("F25_comb_tapered_teeth", &format!("teeth={nt} height={ht} width={tw}"), &v, 6.0, 41);
    } } }
    // F26: stars with many thin points shorter than rho
    for &np in &[5usize, 8, 13] { for &ln in &[0.2, 0.5, 0.9, 1.5] { for &th in &[0.2, 0.6] {
        let mut v = Vec::new();
        for i in 0..np {
            let t = 2.0 * PI * i as f64 / np as f64;
            let dt = PI / np as f64 * th;
            v.push(pol(1000.0, t - dt)); v.push(pol(1000.0 * (1.0 + ln), t)); v.push(pol(1000.0, t + dt));
        }
        o.emit("F26_star_thin_points", &format!("points={np} length={ln} width={th}"), &v, 5.0, 43);
    } } }
    // F27: disc with deep exterior slits; F28: with exterior wedges
    for &ns in &[1usize, 2, 3, 5] { for &dp in &[0.3f64, 0.6, 0.9, 1.2] { for &ep in &[0.01f64, 0.05] {
        let nn = 12;
        let mut v = Vec::new();
        for i in 0..nn {
            let t = 0.07 + 2.0 * PI * i as f64 / nn as f64;
            v.push(pol(1000.0, t));
            if i % (nn / ns.min(nn)) == 0 && i / (nn / ns) < ns {
                let tm = t + PI / nn as f64;
                v.push(pol(990.0, tm - ep)); v.push(pol(1000.0 * (1.0 - dp).max(-0.4), tm)); v.push(pol(990.0, tm + ep));
            }
        }
        o.emit("F27_disc_exterior_slits", &format!("slits={ns} depth={dp} halfwidth={ep}"), &v, 3.0, 47);
    } } }
    for &ns in &[1usize, 2, 3, 4] { for &dp in &[0.4f64, 0.8, 1.1] { for &ep in &[0.15f64, 0.35] {
        let nn = 12;
        let mut v = Vec::new();
        for i in 0..nn {
            let t = 0.07 + 2.0 * PI * i as f64 / nn as f64;
            v.push(pol(1000.0, t));
            if i % (nn / ns) == 0 && i / (nn / ns) < ns {
                let tm = t + PI / nn as f64;
                v.push(pol(990.0, tm - ep.min(PI / nn as f64 * 0.9))); v.push(pol(1000.0 * (1.0 - dp), tm)); v.push(pol(990.0, tm + ep.min(PI / nn as f64 * 0.9)));
            }
        }
        o.emit("F28_disc_exterior_wedges", &format!("wedges={ns} depth={dp} halfwidth={ep}"), &v, 3.0, 53);
    } } }

    // ---------------- 4. large T with g close to rho
    // F29: sawtooth disc (many short acute teeth)
    for &nt in &[9usize, 15, 22] { for &dp in &[0.05, 0.15, 0.3] { for &skew in &[0.0, 0.8] {
        let mut v = Vec::new();
        for i in 0..nt {
            let t = 2.0 * PI * i as f64 / nt as f64;
            v.push(pol(1000.0, t));
            v.push(pol(1000.0 * (1.0 - dp), t + (0.5 + skew * 0.45) * 2.0 * PI / nt as f64));
        }
        o.emit("F29_sawtooth_disc", &format!("teeth={nt} depth={dp} skew={skew}"), &v, 3.0, 59);
    } } }
    // F30: lens (two cusps) and teardrop (one cusp), polygonal
    for &thk in &[0.1, 0.3, 0.6, 0.9] { for &na in &[6usize, 10] {
        // lens between two circular arcs through (-1000,0) and (1000,0) with sagittas thk*1000 and 0.8*thk*1000
        let arc = |sag: f64, sign: f64| -> Vec<P> {
            let r = (1.0e6 + sag * sag) / (2.0 * sag);
            let half = (1000.0 / r).asin();
            (1..na).map(|i| { let a = -half + 2.0 * half * i as f64 / na as f64; (r * a.sin(), sign * (r * a.cos() - (r - sag))) }).collect()
        };
        let mut v = vec![(-1000.0, 0.0)];
        v.extend(arc(thk * 1000.0, -1.0));
        v.push((1000.0, 0.0));
        let mut up = arc(thk * 800.0, 1.0); up.reverse();
        v.extend(up);
        o.emit("F30_lens_and_teardrop", &format!("lens thickness={thk} arcpoints={na}"), &v, 2.0, 61);
        // teardrop: a disc with one cusp
        let mut t = vec![(2500.0 * (0.5 + thk), 0.0)];
        for i in 0..=na { let a = PI / 2.0 - thk * 0.6 + (PI + 2.0 * thk * 0.6) * i as f64 / na as f64; t.push(pol(1000.0, a)) }
        o.emit("F30_lens_and_teardrop", &format!("teardrop reach={thk} arcpoints={na}"), &t, 2.0, 67);
    } }
    // F31: crescent
    for &c in &[300.0f64, 600.0, 900.0] { for &r2 in &[700.0f64, 950.0, 1200.0] {
        // outer circle radius 1000 at 0, inner circle radius r2 at (c,0); crescent = outer minus inner, where they intersect
        let x: f64 = (1.0e6 - r2 * r2 + c * c) / (2.0 * c);
        if x.abs() >= 1000.0 { continue }
        let y = (1.0e6 - x * x).sqrt();
        let a0 = y.atan2(x);
        let b0 = y.atan2(x - c);
        let n = 9;
        let mut v = Vec::new();
        for i in 0..=n { v.push(pol(1000.0, a0 + (2.0 * PI - 2.0 * a0) * i as f64 / n as f64)) }
        for i in 1..n { let b = -b0 + 2.0 * PI + (2.0 * b0 - 2.0 * PI) * i as f64 / n as f64; v.push(add((c, 0.0), pol(r2, b))) }
        o.emit("F31_crescent", &format!("offset={c} inner_radius={r2}"), &v, 2.0, 71);
    } }

    // ---------------- 5/6. generic shapes and controls
    // F32: random convex polygons (control)
    for seed in 0..12u64 {
        let mut r = Rng(seed * 77 + 5);
        let n = 5 + (r.f() * 8.0) as usize;
        let (ax, ay) = (1000.0 * (1.0 + 2.0 * r.f()), 1000.0);
        let mut ts: Vec<f64> = (0..n).map(|_| r.f() * 2.0 * PI).collect();
        ts.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let v: Vec<P> = ts.iter().map(|t| (ax * t.cos(), ay * t.sin())).collect();
        o.emit("F32_random_convex", &format!("seed={seed} n={n}"), &v, 0.0, seed);
    }
    // F33: orthogonal shapes L, T, U, plus (jittered)
    for &aw in &[0.15, 0.4, 0.7] { for shape in ["L", "T", "U", "plus"] {
        let (s, a) = (3000.0, 3000.0 * aw);
        let v: Vec<P> = match shape {
            "L" => vec![(0., 0.), (s, 0.), (s, a), (a, a), (a, s), (0., s)],
            "T" => vec![(0., s - a), (0., s), (s, s), (s, s - a), ((s + a) / 2., s - a), ((s + a) / 2., 0.), ((s - a) / 2., 0.), ((s - a) / 2., s - a)],
            "U" => vec![(0., 0.), (s, 0.), (s, s), (s - a, s), (s - a, a), (a, a), (a, s), (0., s)],
            _ => { let (p, q) = ((s - a) / 2., (s + a) / 2.); vec![(p, 0.), (q, 0.), (q, p), (s, p), (s, q), (q, q), (q, s), (p, s), (p, q), (0., q), (0., p), (p, p)] }
        };
        o.emit("F33_orthogonal_shapes", &format!("{shape} arm={aw}"), &v, 25.0, 73);
    } }
    // F34: dumbbells: two rooms and a corridor, the corridor shorter or longer than rho
    for &cw in &[30.0, 120.0, 400.0] { for &cl in &[100.0, 600.0, 3000.0] { for &r2 in &[0.3, 1.0] {
        let (a, b) = (1000.0, 1000.0 * r2);
        let v = vec![(0., -a), (2. * a, -a), (2. * a, -cw / 2.), (2. * a + cl, -cw / 2.), (2. * a + cl, -b), (2. * a + cl + 2. * b, -b), (2. * a + cl + 2. * b, b),
                     (2. * a + cl, b), (2. * a + cl, cw / 2.), (2. * a, cw / 2.), (2. * a, a), (0., a)];
        o.emit("F34_dumbbell", &format!("corridor_width={cw} corridor_length={cl} second_room={r2}"), &v, 12.0, 79);
    } } }
    // F35: chamber with a doorway into a second chamber that lies entirely within rho of the doorway, in a chain
    for &nch in &[2usize, 3, 4] { for &q in &[0.25, 0.45] { for &w in &[40.0, 150.0] {
        // squares side s_i = 2000 q^i stacked to the right, joined by doorways of width w
        let mut top = Vec::new();
        let mut bot = Vec::new();
        let mut x = 0.0;
        for i in 0..nch {
            let s = 2000.0 * f64::powi(q, i as i32);
            if i > 0 { bot.push((x, -w / 2.0)); top.push((x, w / 2.0)) }
            bot.push((x, -s / 2.0)); bot.push((x + s, -s / 2.0));
            top.push((x, s / 2.0)); top.push((x + s, s / 2.0));
            if i + 1 < nch { bot.push((x + s, -w / 2.0)); top.push((x + s, w / 2.0)) }
            x += s + w * 0.5;
        }
        top.reverse();
        bot.extend(top);
        o.emit("F35_shrinking_chain_of_rooms", &format!("rooms={nch} ratio={q} doorway={w}"), &bot, w * 0.1, 83);
    } } }
    // F36: generic perturbations of the hub polygons (symmetry breaking at several amplitudes)
    for seed in 0..10u64 { for &amp in &[2.0, 8.0, 30.0] {
        o.emit("F36_H_perturbed", &format!("seed={seed} amplitude={amp}"), &fam(&HUB16, &H_ROOMS, m, [1.0; 3]), amp, 100 + seed);
        o.emit("F36_H_perturbed", &format!("P(60) seed={seed} amplitude={amp}"), &fam(&ROOMS13, &P_ROOMS, 60.0, [1.0; 3]), amp / 4.0, 200 + seed);
    } }
    // F37: hub polygon H(m) whose three rooms each carry a pocket smaller than rho (two scales)
    for &bw in &[100.0, 300.0, 600.0] { for &w in &[15.0, 50.0] { for &which in &[1usize, 3, 7] {
        let base = fam(&HUB16, &H_ROOMS, m, [1.0; 3]);
        let mut ins = Vec::new();
        for (r, e) in [(0usize, 3usize), (1, 9), (2, 14)] { if which >> r & 1 == 1 {
            // the base polygon is clockwise or counterclockwise? put the pocket on the outside by trying the normal that points away from the centroid
            let (a, b) = (base[e], base[(e + 1) % 16]);
            let mut pk = pocket(a, b, w, w, bw, bw, 0.5);
            let cen = (0.0, 0.0);
            let out = pk[3];
            if len(sub(out, cen)) < len(sub(mul(add(a, b), 0.5), cen)) { pk = pocket(b, a, w, w, bw, bw, 0.5); pk.reverse(); }
            ins.push((e, pk));
        } }
        o.emit("F37_H_rooms_with_pockets", &format!("room={bw} mouth={w} which={which}"), &with_inserts(&base, &ins), w * 0.06, 89);
    } } }
    // F38: a five- and six-room hub in the style of H: pinwheel with rooms as quadrilaterals of alternating size
    for &k in &[5usize, 6, 8] { for &q in &[0.5, 0.8] { for &h in &[25.0, 80.0] {
        let th: Vec<f64> = (0..k).map(|j| 0.3 + 2.0 * PI * j as f64 / k as f64).collect();
        let rad: Vec<f64> = (0..k).map(|j| if j % 2 == 0 { 1000.0 } else { 1000.0 * q }).collect();
        o.emit("F38_pinwheel_alternating", &format!("k={k} q={q} h={h}"), &pinwheel(&th, h, &rad, 0.04, 1.1), 6.0, 97);
    } } }

    // ================= second round: follow what the first round suggested =================
    let g41: Vec<P> = vec![(8.50980, -1.46938), (17.50578, -4.15102), (30.14433, 1.62049), (21.60787, 13.04218), (10.90712, 16.29304), (4.34384, 11.49195), (4.26725, 14.83646), (8.68381, 16.95639), (3.99769, 33.21899), (-5.47674, 27.85155), (-14.99523, 26.43299), (-12.83556, 15.80427), (-10.87052, 11.92781), (-9.44023, 9.02339), (-8.63546, 7.31787), (-12.84931, 7.84865), (-24.08392, 11.24852), (-27.97967, 12.36273), (-29.76979, 12.47094), (-30.92180, 12.77894), (-34.35730, 9.71021), (-43.83102, 1.11929), (-43.79446, -34.70510), (-30.68218, -46.79998), (-29.24585, -47.83334), (-24.95172, -32.77765), (-22.22941, -35.44760), (-23.67729, -33.10388), (-22.78585, -29.46111), (-20.60900, -26.21328), (-13.21284, -19.94353), (-4.44525, -5.64760), (-3.09586, -11.72856), (7.10007, -28.35341), (11.28592, -17.42782), (10.89595, -17.78260), (10.38400, -18.21328), (13.95228, -13.90419), (11.61743, -9.24252), (13.77032, -11.19226), (13.16608, -10.22501)];
    let g41s: Vec<P> = g41.iter().map(|p| mul(*p, 1000.0)).collect();
    let c41 = (-55.0, 2920.0);
    // radial distortion about a centre: |p - c| -> |p - c|^q (normalised at radius r0)
    let radial = |v: &[P], c: P, r0: f64, q: f64| -> Vec<P> { v.iter().map(|p| { let d = sub(*p, c); let l = len(d); if l < 1e-9 { *p } else { add(c, mul(d, (l / r0).powf(q - 1.0))) } }).collect() };
    // F39: pinwheel hubs with WIDE exterior wedges between the rooms (so that slits do not set the gap)
    for &k in &[3usize, 4, 5, 6] { for &h in &[10.0, 30.0, 80.0, 200.0, 400.0] { for &d in &[0.2, 0.3, 0.4, 0.5, 0.6, 0.75] { for &cap in &[0.8, 1.0, 1.2, 1.6] {
        let th: Vec<f64> = (0..k).map(|j| 0.3 + 2.0 * PI * j as f64 / k as f64).collect();
        if d >= PI / k as f64 * 0.95 { continue }
        o.emit("F39_pinwheel_wide_wedges", &format!("k={k} h={h} d={d} cap={cap}"), &pinwheel(&th, h, &vec![1000.0; k], d, cap), 6.0, (k * 11) as u64);
    } } } }
    // F40: the 41-gon of the searches, deformed: rooms shrunk towards / pushed away from the hub, affine stretches
    for &q in &[0.3, 0.5, 0.7, 0.85, 0.95, 1.05, 1.2, 1.5, 2.0, 3.0] { for &r0 in &[7000.0, 10000.0, 14000.0, 20000.0, 40000.0] {
        o.emit("F40_41gon_radial", &format!("q={q} r0={r0}"), &radial(&g41s, c41, r0, q), 0.0, 1);
    } }
    for &sx in &[0.4, 0.6, 0.8, 0.9, 1.1, 1.25, 1.6, 2.5] { for &rot in &[0.0f64, 0.4, 0.8, 1.2] {
        let v: Vec<P> = g41s.iter().map(|p| { let (c, s) = (rot.cos(), rot.sin()); let (x, y) = (c * p.0 + s * p.1, -s * p.0 + c * p.1); let x = x * sx; (c * x - s * y, s * x + c * y) }).collect();
        o.emit("F40_41gon_affine", &format!("stretch={sx} direction={rot}"), &v, 0.0, 1);
    } }
    for seed in 0..60u64 { for &amp in &[5.0, 20.0, 80.0, 300.0] {
        o.emit("F40_41gon_perturbed", &format!("seed={seed} amplitude={amp}"), &g41s, amp, 300 + seed);
    } }
    // F41: the same radial distortion for H(200) and P(60)
    for &q in &[0.3, 0.5, 0.7, 0.85, 1.15, 1.5, 2.0, 3.0] { for &r0 in &[40.0, 100.0, 400.0, 1200.0] {
        o.emit("F41_hub_radial", &format!("H q={q} r0={r0}"), &radial(&fam(&HUB16, &H_ROOMS, m, [1.0; 3]), (30.0, 0.0), r0, q), 0.0, 1);
        o.emit("F41_hub_radial", &format!("P q={q} r0={r0}"), &radial(&fam(&ROOMS13, &P_ROOMS, 60.0, [1.0; 3]), (2.0, -2.0), r0 / 4.0, q), 0.0, 1);
    } }
    // F42: random hubs: k rooms of random angular width, radius and cap, random wedge widths
    for seed in 0..600u64 {
        let mut r = Rng(seed * 2654435761 + 99);
        let k = 3 + (r.f() * 4.0) as usize;
        let mut th: Vec<f64> = Vec::new();
        let mut t = r.f();
        let ws: Vec<f64> = (0..k).map(|_| 0.4 + r.f()).collect();
        let tot: f64 = ws.iter().sum();
        for w in &ws { th.push(t); t += 2.0 * PI * w / tot }
        let h = 20.0 * (1.0 + 20.0 * r.f() * r.f());
        let rad: Vec<f64> = (0..k).map(|_| 1000.0 * (0.3 + 2.0 * r.f() * r.f() + 0.3 * r.f())).collect();
        let d = 0.02 + 0.5 * r.f() * r.f();
        let minw = ws.iter().cloned().fold(f64::INFINITY, f64::min) * 2.0 * PI / tot;
        if d > minw * 0.4 { continue }
        let cap = 0.8 + 0.8 * r.f();
        o.emit("F42_random_hubs", &format!("seed={seed} k={k}"), &pinwheel(&th, h, &rad, d, cap), 5.0, seed);
    }
    // F43: random blobs with random pockets and exterior slits
    for seed in 0..400u64 {
        let mut r = Rng(seed * 40503 + 7);
        let n = 8 + (r.f() * 6.0) as usize;
        let base: Vec<P> = (0..n).map(|i| pol(1000.0 * (0.75 + 0.5 * r.f()), 2.0 * PI * (i as f64 + 0.3 * r.sym()) / n as f64)).collect();
        let np = (r.f() * 4.0) as usize;
        let mut ins = Vec::new();
        let mut used = vec![false; n];
        for _ in 0..np {
            let e = (r.f() * n as f64) as usize % n;
            if used[e] { continue }
            used[e] = true;
            let el = len(sub(base[(e + 1) % n], base[e]));
            let w = el * (0.03 + 0.2 * r.f());
            let bw = (el * (0.3 + 0.6 * r.f())).max(w * 1.5);
            if r.f() < 0.7 { ins.push((e, pocket(base[e], base[(e + 1) % n], w, w * (0.5 + r.f()), bw, bw * (0.5 + r.f()), 0.5))) }
            else { let mid = mul(add(base[e], base[(e + 1) % n]), 0.5); let u = unit(sub(base[(e + 1) % n], base[e])); let inw = (-u.1, u.0);
                   ins.push((e, vec![sub(mid, mul(u, w / 2.0)), add(mid, mul(inw, 300.0 + 900.0 * r.f())), add(mid, mul(u, w / 2.0))])) }
        }
        o.emit("F43_random_blobs_pockets_slits", &format!("seed={seed} n={n} features={np}"), &with_inserts(&base, &ins), 4.0, seed);
    }
    // F44: hubs some of whose rooms are long tapered arms (narrowing away from the hub)
    for &k in &[3usize, 4] { for &h in &[20.0, 60.0, 150.0] { for &arms in &[1usize, 2, 3] { for &lng in &[4.0, 15.0, 60.0] { for &sh in &[300.0, 1000.0] {
        if arms > k { continue }
        let th: Vec<f64> = (0..k).map(|j| 0.3 + 2.0 * PI * j as f64 / k as f64).collect();
        let mut v = Vec::new();
        for j in 0..k {
            let (t0, t1) = (th[j], th[j] + 2.0 * PI / k as f64);
            v.push(pol(h, t0));
            if j < arms { v.push(pol(sh, t0 + 0.25)); v.push(pol(sh * lng, (t0 + t1) / 2.0 + 0.02)); v.push(pol(sh, t1 - 0.25)); }
            else { v.push(pol(1000.0, t0 + 0.08)); v.push(pol(1000.0, t1 - 0.08)); }
        }
        o.emit("F44_hub_with_tapered_arms", &format!("k={k} h={h} arms={arms} length={lng} shoulder={sh}"), &v, 4.0, 7);
    } } } } }
    // F45: dense scans of the simplest shapes that came lowest in the first round
    for nt in 5..40usize { for &dp in &[0.02, 0.04, 0.07, 0.1, 0.15, 0.2, 0.3, 0.45] { for &skew in &[-0.9, -0.5, 0.0, 0.5, 0.9] {
        let mut v = Vec::new();
        for i in 0..nt { let t = 2.0 * PI * i as f64 / nt as f64; v.push(pol(1000.0, t)); v.push(pol(1000.0 * (1.0 - dp), t + (0.5 + skew * 0.45) * 2.0 * PI / nt as f64)); }
        o.emit("F45_sawtooth_dense", &format!("teeth={nt} depth={dp} skew={skew}"), &v, 2.0, (nt * 3) as u64);
    } } }
    for np in 3..14usize { for &ln in &[0.05, 0.1, 0.2, 0.35, 0.5, 0.7, 0.95, 1.3, 2.0] { for &th in &[0.1, 0.3, 0.5, 0.7, 0.9] {
        let mut v = Vec::new();
        for i in 0..np { let t = 2.0 * PI * i as f64 / np as f64; let dt = PI / np as f64 * th; v.push(pol(1000.0, t - dt)); v.push(pol(1000.0 * (1.0 + ln), t)); v.push(pol(1000.0, t + dt)); }
        o.emit("F46_star_dense", &format!("points={np} length={ln} width={th}"), &v, 3.0, (np * 5) as u64);
    } } }
    // F47: big chamber with one small hub pocket, dense
    for &w in &[5.0, 8.0, 15.0, 30.0, 60.0] { for &b in &[25.0, 40.0, 80.0, 120.0, 180.0, 240.0] { for &nn in &[4usize, 6, 9] { for &at in &[0.4, 0.5] {
        if b < 1.6 * w { continue }
        let base = ngon(nn, 1000.0, 0.17);
        let ins = vec![(0usize, cross_pocket(base[0], base[1], w, b * 0.7, b * 0.6, b, at))];
        if len(sub(base[1], base[0])) < 4.6 * b + 3.0 * w { continue }
        o.emit("F47_chamber_one_pocket_hub_dense", &format!("w={w} b={b} sides={nn} at={at}"), &with_inserts(&base, &ins), w * 0.08, 11);
    } } } }
    // F48: lens, dense
    for i in 1..30 { for &na in &[4usize, 7, 12] { for &asym in &[1.0, 0.7, 0.4, 0.1] {
        let thk = 0.04 * i as f64;
        let arc = |sag: f64, sign: f64| -> Vec<P> { let r = (1.0e6 + sag * sag) / (2.0 * sag); let half = (1000.0 / r).asin(); (1..na).map(|i| { let a = -half + 2.0 * half * i as f64 / na as f64; (r * a.sin(), sign * (r * a.cos() - (r - sag))) }).collect() };
        if thk > 0.98 { continue }
        let mut v = vec![(-1000.0, 0.0)]; v.extend(arc(thk * 1000.0, -1.0)); v.push((1000.0, 0.0));
        let mut up = arc(thk * 1000.0 * asym, 1.0); up.reverse(); v.extend(up);
        o.emit("F48_lens_dense", &format!("thickness={thk:.2} arcpoints={na} asymmetry={asym}"), &v, 2.0, 61);
    } } }
    // F49: orthogonal T, L, plus: dense in arm width and arm length
    for i in 1..20 { for j in 1..8 { for shape in ["L", "T", "plus"] {
        let (aw, al) = (0.05 * i as f64, 0.25 * j as f64);
        let (s, a) = (3000.0, 3000.0 * aw);
        let ll = 3000.0 * al;
        let v: Vec<P> = match shape {
            "L" => vec![(0., 0.), (ll, 0.), (ll, a), (a, a), (a, s), (0., s)],
            "T" => vec![(0., ll - a), (0., ll), (s, ll), (s, ll - a), ((s + a) / 2., ll - a), ((s + a) / 2., 0.), ((s - a) / 2., 0.), ((s - a) / 2., ll - a)],
            _ => { let (p, q) = ((s - a) / 2., (s + a) / 2.); let e = ll.min(p); vec![(p, p - e), (q, p - e), (q, p), (q + e, p), (q + e, q), (q, q), (q, q + e), (p, q + e), (p, q), (p - e, q), (p - e, p), (p, p)] }
        };
        if shape == "T" && ll - a < 100.0 { continue }
        o.emit("F49_orthogonal_dense", &format!("{shape} arm={aw:.2} length={al:.2}"), &v, 20.0, 73);
    } } }
    // F50: H(m) one room scaled, dense in k and in m
    for &mm in &[60.0, 135.0, 200.0, 500.0, 2000.0] { for r in 0..3 { for i in 1..40 {
        let k = 0.1 * i as f64;
        let mut kk = [1.0; 3]; kk[r] = k;
        o.emit("F50_H_one_room_dense", &format!("m={mm} room={r} k={k:.1}"), &fam(&HUB16, &H_ROOMS, mm, kk), 0.0, 1);
    } } }
    eprintln!("{} polygons", o.count);
}
