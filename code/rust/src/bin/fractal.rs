//! Koch-type polygons: level-by-level approximations of fractal quasicircles.
//!
//!   fractal <base> <levels> <height> <jitter> <seed>
//!
//! base: `tri` (a scalene triangle), `quad` (an irregular quadrilateral) or `poly:x,y;...`.
//! Each level replaces every edge p0 p1 by four: p0, p0 + t1 d, apex, p0 + t2 d, p1, with
//! t1 = 1/3 + jitter u1, t2 = 2/3 + jitter u2, and the apex at the midpoint of the two inner
//! points pushed outwards by height (1 + 3 jitter u3) |d|; u1, u2, u3 are in [-1, 1] and
//! drawn afresh for every edge.  height = 0.2887 and jitter = 0 is the Koch snowflake.
//! Prints one line per level: `level <k>|x,y;...` with six decimals (the decimals ARE the
//! polygon: the exact checker reads them as rationals).  Stops if a level is not simple.
use glam::DVec2;

struct Rng(u64);
impl Rng {
    fn sym(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) as f64 / (1u64 << 53) as f64) * 2.0 - 1.0
    }
}

fn cross(a: DVec2, b: DVec2) -> f64 {
    a.x * b.y - a.y * b.x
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

fn round6(p: DVec2) -> DVec2 {
    DVec2::new((p.x * 1e6).round() / 1e6, (p.y * 1e6).round() / 1e6)
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 5 {
        eprintln!("usage: fractal <tri|quad|poly:x,y;...> <levels> <height> <jitter> <seed>");
        std::process::exit(2);
    }
    let mut v: Vec<DVec2> = match a[0].as_str() {
        "tri" => vec![DVec2::new(0.0, 0.0), DVec2::new(10.0, 0.3), DVec2::new(4.1, 8.4)],
        "quad" => vec![DVec2::new(0.0, 0.0), DVec2::new(9.0, -0.7), DVec2::new(11.2, 6.1), DVec2::new(1.3, 7.9)],
        s => s
            .trim_start_matches("poly:")
            .split(';')
            .filter(|t| !t.trim().is_empty())
            .map(|t| {
                let mut it = t.split(',').map(|x| x.trim().parse::<f64>().expect("number"));
                DVec2::new(it.next().expect("x"), it.next().expect("y"))
            })
            .collect(),
    };
    let levels: usize = a[1].parse().expect("levels");
    let height: f64 = a[2].parse().expect("height");
    let jitter: f64 = a[3].parse().expect("jitter");
    let mut r = Rng(a[4].parse::<u64>().expect("seed").wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    for _ in 0..16 {
        r.sym();
    }
    let area: f64 = (0..v.len()).map(|i| cross(v[i], v[(i + 1) % v.len()])).sum();
    if area < 0.0 {
        v.reverse(); // counter-clockwise, so that the outward normal is to the right of each edge
    }
    let enc = |v: &[DVec2]| v.iter().map(|p| format!("{:.6},{:.6}", p.x, p.y)).collect::<Vec<_>>().join(";");
    v = v.into_iter().map(round6).collect();
    println!("level 0|{}", enc(&v));
    for k in 1..=levels {
        let n = v.len();
        let mut w = Vec::with_capacity(4 * n);
        for i in 0..n {
            let (p0, p1) = (v[i], v[(i + 1) % n]);
            let d = p1 - p0;
            let out = DVec2::new(d.y, -d.x); // outward for a counter-clockwise polygon, length |d|
            let t1 = 1.0 / 3.0 + jitter * r.sym();
            let t2 = 2.0 / 3.0 + jitter * r.sym();
            let h = height * (1.0 + 3.0 * jitter * r.sym());
            w.push(p0);
            w.push(round6(p0 + d * t1));
            w.push(round6(p0 + d * ((t1 + t2) / 2.0) + out * h));
            w.push(round6(p0 + d * t2));
        }
        if !is_simple(&w) {
            eprintln!("level {k} is not simple; stopping");
            break;
        }
        v = w;
        println!("level {k}|{}", enc(&v));
    }
}
