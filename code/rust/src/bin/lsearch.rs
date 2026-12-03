//! lsearch: attack on the polygon bound (L) S >= min(lambda_0, rho) of open-case-joint.md.
//! Minimises S / min(lambda_0, rho) by random vertex moves.
//! Qualification is EXACT: simple, complete list of inscribed squares (no sliding family);
//! S^2 and lambda_0^2 exact.  The objective uses a float rho (proposal only); the best polygon
//! is written out and must be certified by `jointtest` (exact rho enclosure, three-state verdict).
//! Usage: lsearch SEED.poly SECONDS OUT.poly RNGSEED [STEP]

use doorways::exact::*;
use num_rational::BigRational;
use num_traits::Zero;

fn sub(a: &Pt, b: &Pt) -> Pt {
    (&a.0 - &b.0, &a.1 - &b.1)
}

fn lambda0_2(v: &[Pt]) -> Option<Q> {
    let n = v.len();
    let mut best: Option<Q> = None;
    for i in 0..n {
        for j in i + 1..n {
            if j == i + 1 || (j + 1) % n == i {
                continue;
            }
            let (a, b, c, d) = (&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]);
            let x = if segments_cross(a, b, c, d) {
                Q::zero()
            } else {
                [seg_d2(a, c, d), seg_d2(b, c, d), seg_d2(c, a, b), seg_d2(d, a, b)].into_iter().min().unwrap()
            };
            if best.as_ref().map_or(true, |b| &x < b) {
                best = Some(x);
            }
        }
    }
    best
}

fn fbd(vf: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = vf.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        let (dx, dy) = (bx - ax, by - ay);
        let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
    }
    best
}
fn finside(vf: &[(f64, f64)], p: (f64, f64)) -> bool {
    let n = vf.len();
    let mut odd = false;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (vf[i], vf[(i + 1) % n]);
        if (ay > p.1) != (by > p.1) && p.0 < ax + (p.1 - ay) * (bx - ax) / (by - ay) {
            odd = !odd;
        }
    }
    odd
}
/// Float inradius estimate (proposal only).
fn frho(vf: &[(f64, f64)]) -> f64 {
    let (mut x0, mut y0, mut x1, mut y1) = (f64::MAX, f64::MAX, f64::MIN, f64::MIN);
    for p in vf {
        x0 = x0.min(p.0);
        y0 = y0.min(p.1);
        x1 = x1.max(p.0);
        y1 = y1.max(p.1);
    }
    let g = 40;
    let mut cands = vec![];
    for i in 0..g {
        for j in 0..g {
            let p = (x0 + (i as f64 + 0.5) * (x1 - x0) / g as f64, y0 + (j as f64 + 0.5) * (y1 - y0) / g as f64);
            if finside(vf, p) {
                cands.push((fbd(vf, p), p));
            }
        }
    }
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut best = 0.0f64;
    for &(_, p0) in cands.iter().take(4) {
        let (mut p, mut val) = (p0, fbd(vf, p0));
        let mut step = (x1 - x0).max(y1 - y0) / g as f64;
        while step > 1e-9 * (x1 - x0).max(y1 - y0) {
            let mut moved = false;
            for k in 0..12 {
                let a = k as f64 * std::f64::consts::PI / 6.0;
                let q = (p.0 + step * a.cos(), p.1 + step * a.sin());
                if finside(vf, q) {
                    let w = fbd(vf, q);
                    if w > val {
                        val = w;
                        p = q;
                        moved = true;
                    }
                }
            }
            if !moved {
                step *= 0.5;
            }
        }
        best = best.max(val);
    }
    best
}

/// (ratio, S, lambda0, rho) in floats, or None if not qualified (exact tests).
fn score(v: &[Pt]) -> Option<(f64, f64, f64, f64)> {
    if !is_simple(v) {
        return None;
    }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() {
        return None;
    }
    let s2 = sq.squares.iter().map(|s| s.side2.clone()).max()?;
    let lam = lambda0_2(v).map_or(f64::INFINITY, |l| f(&l).sqrt());
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let r = frho(&vf);
    let s = f(&s2).sqrt();
    Some((s / lam.min(r), s, lam, r))
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn gauss(&mut self) -> f64 {
        let (a, b) = (self.next().max(1e-300), self.next());
        (-2.0 * a.ln()).sqrt() * (2.0 * std::f64::consts::PI * b).cos()
    }
}

fn round_q(x: f64, scale: f64) -> Q {
    let r = (x * scale).round();
    BigRational::from_float(r).unwrap() / BigRational::from_float(scale).unwrap()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    // validation: exact qualification on known answers, with a negative case
    let tri = parse_poly("0,0;4,0;1,3").unwrap();
    let (r, s, l, _) = score(&tri).expect("triangle qualifies");
    assert!((s - 12.0 * 10f64.sqrt() / 22.0).abs() < 1e-12 && l.is_infinite(), "validation: triangle (0,0),(4,0),(1,3): S = a h/(a+h) on the side sqrt10 = 12 sqrt10/22, lambda0 = inf");
    let l2 = parse_poly("0,0;3,0;3,1/2;1/2,1/2;1/2,3;0,3").unwrap();
    assert!(lambda0_2(&l2).unwrap() == Q::new(1.into(), 4.into()), "validation: thin L lambda0 = 1/2");
    let bow = parse_poly("0,0;2,2;2,0;0,2").unwrap();
    assert!(score(&bow).is_none(), "validation NEGATIVE: bow-tie must be rejected");
    let sq = parse_poly("0,0;4,0;4,1;0,1").unwrap();
    assert!(score(&sq).is_none(), "validation NEGATIVE: the 4x1 rectangle has a sliding family, must be rejected");
    println!("VALIDATE ok: triangle S = 12 sqrt10/22, thin L lambda0, bow-tie rejected (not simple), rectangle rejected (family)");
    if a.len() < 5 {
        return;
    }
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let first = text.lines().find(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).unwrap();
    let mut v = parse_poly(first.rsplit('|').next().unwrap()).unwrap();
    let secs: f64 = a[2].parse().unwrap();
    let mut rng = Rng(a[4].parse::<u64>().unwrap() * 2654435761 + 1);
    let step0: f64 = a.get(5).map_or(0.05, |s| s.parse().unwrap());
    let Some(mut cur) = score(&v) else {
        println!("seed does not qualify");
        return;
    };
    println!("seed {} n={} ratio={:.6} S={:.6} lam={:.6} rho={:.6} (float)", a[1], v.len(), cur.0, cur.1, cur.2, cur.3);
    let t0 = std::time::Instant::now();
    let mut it = 0u64;
    let mut temp_step = step0;
    while t0.elapsed().as_secs_f64() < secs {
        it += 1;
        let n = v.len();
        let rho = cur.3;
        let scale = 1e6 / rho.max(1e-12);
        let mut w = v.clone();
        let k = 1 + (rng.next() * 2.0) as usize;
        for _ in 0..k {
            let i = (rng.next() * n as f64) as usize % n;
            let st = temp_step * rho * rng.next();
            w[i] = (round_q(f(&w[i].0) + st * rng.gauss(), scale), round_q(f(&w[i].1) + st * rng.gauss(), scale));
        }
        if let Some(sc) = score(&w) {
            if sc.0 < cur.0 {
                cur = sc;
                v = w;
                println!("it {it} t={:.0}s ratio={:.6} S={:.6} lam={:.6} rho={:.6} (float)", t0.elapsed().as_secs_f64(), cur.0, cur.1, cur.2, cur.3);
            }
        }
        if it % 2000 == 0 {
            temp_step = step0 * (0.1 + rng.next());
        }
    }
    let s: Vec<String> = v.iter().map(|p| format!("{},{}", p.0, p.1)).collect();
    std::fs::write(&a[3], s.join(";") + "\n").unwrap();
    println!("final ratio={:.6} S={:.6} lam={:.6} rho={:.6} (float, uncertified) iterations {it} -> {}", cur.0, cur.1, cur.2, cur.3, a[3]);
}
