// horngen: PROPOSES a polygonal two-armed logarithmic spiral corridor ("horn") in floating point
// and rounds the vertices to rationals with small denominators.  Nothing here is a result: the
// output is only a polygon; every property is decided by exact programs afterwards.
//   horngen M G TURNS R0 EPS [DENX DENY]
// arm A: a_k = R0 G^(k/M) e^(2 pi i k/M), k = 0..N, N = round(M TURNS)
// arm B: b_k = sqrt(G) e^(i EPS) a_k        (the next wall outwards on the same rays, turned by EPS)
// polygon, positively oriented: b_0 .. b_N, a_N .. a_0.
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let m: f64 = a[1].parse().unwrap();
    let g: f64 = a[2].parse().unwrap();
    let turns: f64 = a[3].parse().unwrap();
    let r0: f64 = a[4].parse().unwrap();
    let eps: f64 = a[5].parse().unwrap();
    let dx: i64 = a.get(6).map_or(97, |s| s.parse().unwrap());
    let dy: i64 = a.get(7).map_or(89, |s| s.parse().unwrap());
    let n = (m * turns).round() as i64;
    let pt = |k: i64, fac: f64, rot: f64| {
        let r = r0 * g.powf(k as f64 / m) * fac;
        let th = 2.0 * std::f64::consts::PI * (k as f64) / m + rot;
        (r * th.cos(), r * th.sin())
    };
    let mut v = vec![];
    for k in 0..=n { v.push(pt(k, g.sqrt(), eps)); }
    for k in (0..=n).rev() { v.push(pt(k, 1.0, 0.0)); }
    let fmt = |x: f64, d: i64| { let nn = (x * d as f64).round() as i64; let gg = gcd(nn.abs(), d); if d / gg == 1 { format!("{}", nn / gg) } else { format!("{}/{}", nn / gg, d / gg) } };
    let s: Vec<String> = v.iter().map(|&(x, y)| format!("{},{}", fmt(x, dx), fmt(y, dy))).collect();
    println!("{}", s.join(";"));
}
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.max(1) } else { gcd(b, a % b) } }
