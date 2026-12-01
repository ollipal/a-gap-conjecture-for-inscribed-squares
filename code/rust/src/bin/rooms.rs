//! Direct construction: a three-room hub with rooms in ratio 1 : lambda : lambda.
//!
//!   rooms <m> <lambda> <A|B|C> <seconds> <chains> <seed> [lmin=80] [fmin=1.0]
//!
//! Start: the three-room 13-gon P(m) (corner = m * (x, y) + (dx, dy)), with the far corners of
//! the two rooms other than the named one multiplied by lambda.  The hub (the four corners
//! with x = y = 0 in the table) is never moved.  The nine far corners are then re-tuned to
//! MAXIMISE the clearance from squares of side >= lmin (`doorways::fp::clearance`): positive
//! means the polygon has no such square.  Constraints: simple; each room keeps its area
//! within 3 %; every edge and every separation at least fmin.
//!
//! With HUB=1 the four hub corners may also move, by at most 1 per step and staying within
//! distance 20 of where they started.
//!
//! Floating point throughout: this program only PROPOSES polygons.  Check the POLY line it
//! prints with `exact`.
use doorways::fp;
use glam::DVec2;
use std::time::Instant;

const SPEC13: [(f64, f64, f64, f64); 13] = [
    (-8.0, 0.0, 0.0, 3.0), (0.0, 0.0, -3.0, -3.0), (-6.0, 0.0, 3.0, -1.0), (-6.0, -6.0, -2.0, 1.0),
    (0.0, -6.0, 4.0, -2.0), (0.0, 0.0, 3.0, -16.0), (0.0, -7.0, 7.0, -1.0), (6.0, -8.0, 8.0, 2.0),
    (6.0, 0.0, 5.0, 1.0), (0.0, 0.0, 9.0, 0.0), (0.0, 0.0, 0.0, 9.0), (0.0, 6.0, 4.0, 1.0), (-7.0, 6.0, -8.0, 1.0),
];
const ROOMS: [[usize; 3]; 3] = [[2, 3, 4], [6, 7, 8], [11, 12, 0]];
const HUB: [usize; 4] = [1, 5, 9, 10];

fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
}

fn seg_dist(p: DVec2, a: DVec2, b: DVec2) -> f64 {
    let d = b - a;
    let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
    p.distance(a + d * t)
}

fn is_simple(v: &[DVec2]) -> bool {
    let n = v.len();
    let o = |a: DVec2, b: DVec2, c: DVec2| cross(b - a, c - a);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        for j in i + 1..n {
            if j == i + 1 || (i == 0 && j == n - 1) {
                continue;
            }
            let (c, d) = (v[j], v[(j + 1) % n]);
            if (o(a, b, c) > 0.0) != (o(a, b, d) > 0.0) && (o(c, d, a) > 0.0) != (o(c, d, b) > 0.0) {
                return false;
            }
        }
    }
    true
}

/// Smallest edge length or distance between non-adjacent edges.
fn feature(v: &[DVec2]) -> f64 {
    let n = v.len();
    let mut m = f64::INFINITY;
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        m = m.min(a.distance(b));
        for j in i + 2..n {
            if i == 0 && j == n - 1 {
                continue;
            }
            let (c, d) = (v[j], v[(j + 1) % n]);
            m = m.min(seg_dist(a, c, d)).min(seg_dist(b, c, d)).min(seg_dist(c, a, b)).min(seg_dist(d, a, b));
        }
    }
    m
}

/// Area of a room: the polygon origin, far corner, far corner, far corner.
fn room_area(v: &[DVec2], room: &[usize; 3]) -> f64 {
    let p = [DVec2::ZERO, v[room[0]], v[room[1]], v[room[2]]];
    (0..4).map(|i| cross(p[i], p[(i + 1) % 4])).sum::<f64>().abs() / 2.0
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678_9ABC_DEF1);
        for _ in 0..12 {
            r.f();
        }
        r
    }
    fn f(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn sym(&mut self) -> f64 {
        self.f() * 2.0 - 1.0
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.f() * n as f64) as usize).min(n - 1)
    }
}

fn enc(v: &[DVec2]) -> String {
    v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";")
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 6 {
        eprintln!("usage: rooms <m> <lambda> <A|B|C> <seconds> <chains> <seed> [lmin=80] [fmin=1.0]");
        std::process::exit(2);
    }
    let m: f64 = a[0].parse().expect("m");
    let lam: f64 = a[1].parse().expect("lambda");
    let big = match a[2].as_str() {
        "A" => 0,
        "B" => 1,
        _ => 2,
    };
    let secs: f64 = a[3].parse().expect("seconds");
    let chains: usize = a[4].parse().expect("chains");
    let seed: u64 = a[5].parse().expect("seed");
    let lmin: f64 = a.get(6).map_or(80.0, |s| s.parse().expect("lmin"));
    let fmin: f64 = a.get(7).map_or(1.0, |s| s.parse().expect("fmin"));
    let hub_free = std::env::var("HUB").is_ok();

    let scale_of = |i: usize| -> f64 { ROOMS.iter().position(|r| r.contains(&i)).map_or(1.0, |r| if r == big { 1.0 } else { lam }) };
    let start: Vec<DVec2> = SPEC13.iter().enumerate().map(|(i, &(x, y, dx, dy))| DVec2::new(m * scale_of(i) * x + dx, m * scale_of(i) * y + dy)).collect();
    let areas0: Vec<f64> = ROOMS.iter().map(|r| room_area(&start, r)).collect();
    let admissible = |v: &[DVec2]| -> bool {
        is_simple(v) && feature(v) >= fmin && ROOMS.iter().zip(&areas0).all(|(r, a0)| (room_area(v, r) / a0 - 1.0).abs() <= 0.03)
    };
    let f0 = fp::clearance(&start, lmin);
    let s0 = fp::squares(&start).first().map_or(0.0, |s| s.side);
    println!(
        "START m {m} lambda {lam} big room {} lmin {lmin}: admissible {} feature {:.3} clearance {:.4} largest square {:.4}",
        a[2],
        admissible(&start),
        feature(&start),
        f0,
        s0
    );
    let movable: Vec<usize> = if hub_free { (0..13).collect() } else { ROOMS.iter().flatten().copied().collect() };
    let begin = Instant::now();
    let mut res: Vec<(f64, Vec<DVec2>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..chains)
            .map(|ch| {
                let (start, movable, admissible) = (&start, &movable, &admissible);
                sc.spawn(move || {
                    let mut r = Rng::new(seed * 1000 + ch as u64);
                    let mut cur = start.clone();
                    let mut cv = f0;
                    let mut best = (cv, cur.clone());
                    loop {
                        let el = begin.elapsed().as_secs_f64();
                        if el > secs {
                            break;
                        }
                        let tau = 0.1 * (0.01f64).powf(el / secs);
                        let i = movable[r.below(movable.len())];
                        let mut t = cur.clone();
                        if HUB.contains(&i) {
                            t[i] += DVec2::new(r.sym(), r.sym()) * (0.001f64).powf(r.f());
                            if t[i].distance(start[i]) > 20.0 {
                                continue;
                            }
                        } else {
                            let size = 6.0 * m * scale_of(i);
                            t[i] += DVec2::new(r.sym(), r.sym()) * size * 0.3 * (1e-5f64).powf(r.f());
                        }
                        if !admissible(&t) {
                            continue;
                        }
                        let nv = fp::clearance(&t, lmin);
                        if nv >= cv || r.f() < ((nv - cv) / (tau * cv.abs().max(0.5))).exp() {
                            cur = t;
                            cv = nv;
                            if cv > best.0 {
                                best = (cv, cur.clone());
                            }
                        }
                    }
                    best
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().expect("chain")).collect()
    });
    res.sort_by(|x, y| y.0.partial_cmp(&x.0).expect("order"));
    let (bf, bv) = &res[0];
    let sq = fp::squares(bv);
    let total: f64 = (0..13).map(|i| cross(bv[i], bv[(i + 1) % 13])).sum::<f64>().abs() / 2.0;
    println!(
        "RESULT m {m} lambda {lam} big {} : clearance {:.5} ({}) largest square {:.4} squares {} room shares {:?} chain clearances {:?}",
        a[2],
        bf,
        if *bf > 0.0 { "NO LARGE SQUARE" } else { "large square remains" },
        sq.first().map_or(0.0, |s| s.side),
        sq.len(),
        ROOMS.iter().map(|r| (room_area(bv, r) / total * 1e4).round() / 1e4).collect::<Vec<_>>(),
        res.iter().map(|x| (x.0 * 1e3).round() / 1e3).collect::<Vec<_>>()
    );
    println!("POLY {}", enc(bv));
}
