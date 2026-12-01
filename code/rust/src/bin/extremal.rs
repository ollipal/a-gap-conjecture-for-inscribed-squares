//! Anatomy of a polygon at its gap pair (floating point; a reading aid, proves nothing).
//!
//!   extremal "x,y;x,y;..." RHO
//!
//! Prints the pair (a, b) realising the gap g = g_RHO, the edges they lie on, the reach of both
//! arcs from a and where it is attained, the angles of the segment ab with the two walls, the
//! local geometry (neighbouring corners and their interior turning), and every inscribed square
//! with the edges of its corners and their distances to a and b.
use doorways::fp;
use glam::DVec2;

fn parse(s: &str) -> Vec<DVec2> {
    s.split(';').filter(|p| !p.trim().is_empty()).map(|p| { let mut c = p.split(','); DVec2::new(c.next().unwrap().trim().parse().unwrap(), c.next().unwrap().trim().parse().unwrap()) }).collect()
}
fn edge_of(v: &[DVec2], p: DVec2) -> (usize, f64) {
    let n = v.len();
    let mut best = (0, f64::INFINITY, 0.0);
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        let d = b - a;
        let t = ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0);
        let dist = (a + d * t - p).length();
        if dist < best.1 { best = (i, dist, t) }
    }
    (best.0, best.2)
}
fn ang(u: DVec2, w: DVec2) -> f64 { (u.dot(w) / (u.length() * w.length())).clamp(-1.0, 1.0).acos().to_degrees() }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let v = parse(&args[1]);
    let rho: f64 = args[2].parse().unwrap();
    let n = v.len();
    let (g, a, b) = fp::neck_width_r(&v, rho, 3000);
    let (ea, ta) = edge_of(&v, a);
    let (eb, tb) = edge_of(&v, b);
    println!("n {n}  rho {rho:.6}  g {g:.6}  g/rho {:.5}", g / rho);
    println!("a = ({:.5},{:.5}) on edge {ea} at t = {ta:.4}   b = ({:.5},{:.5}) on edge {eb} at t = {tb:.4}", a.x, a.y, b.x, b.y);
    // forward arc from a: vertices ea+1 .. eb, then b ; backward arc: vertices ea, ea-1, .., eb+1, then b
    let mut fwd = ((b - a).length(), usize::MAX);
    let mut k = (ea + 1) % n;
    let mut cnt = 0;
    loop { if ea == eb && tb > ta { break } let d = (v[k] - a).length(); if d > fwd.0 { fwd = (d, k) } cnt += 1; if k == eb { break } k = (k + 1) % n; if cnt > n { break } }
    let mut bwd = ((b - a).length(), usize::MAX);
    let mut k = ea;
    let mut cnt = 0;
    loop { if ea == eb && tb < ta { break } let d = (v[k] - a).length(); if d > bwd.0 { bwd = (d, k) } cnt += 1; if k == (eb + 1) % n { break } k = (k + n - 1) % n; if cnt > n { break } }
    let show = |x: (f64, usize)| if x.1 == usize::MAX { format!("{:.6} (attained at b)", x.0) } else { format!("{:.6} = {:.5} rho, attained at corner {} ({:.4},{:.4})", x.0, x.0 / rho, x.1, v[x.1].x, v[x.1].y) };
    println!("forward arc a -> b : max distance from a {}", show(fwd));
    println!("backward arc a -> b: max distance from a {}", show(bwd));
    let (da, db) = (v[(ea + 1) % n] - v[ea], v[(eb + 1) % n] - v[eb]);
    println!("angle(ab, wall of a) {:.3} deg   angle(ab, wall of b) {:.3} deg   angle between the two walls {:.3} deg", ang(b - a, da), ang(b - a, db), ang(da, db));
    println!("wall of a: corner {ea} ({:.4},{:.4}) -> corner {} ({:.4},{:.4}), length {:.4}", v[ea].x, v[ea].y, (ea + 1) % n, v[(ea + 1) % n].x, v[(ea + 1) % n].y, da.length());
    println!("wall of b: corner {eb} ({:.4},{:.4}) -> corner {} ({:.4},{:.4}), length {:.4}", v[eb].x, v[eb].y, (eb + 1) % n, v[(eb + 1) % n].x, v[(eb + 1) % n].y, db.length());
    // signed turning at every corner (positive = left turn; for a counterclockwise polygon reflex corners are negative)
    let area: f64 = (0..n).map(|i| v[i].x * v[(i + 1) % n].y - v[(i + 1) % n].x * v[i].y).sum::<f64>() / 2.0;
    println!("orientation {}", if area > 0.0 { "counterclockwise" } else { "clockwise" });
    let sq = fp::squares(&v);
    println!("inscribed squares {}", sq.len());
    for s in &sq {
        let da_min = s.c.iter().map(|c| (*c - a).length()).fold(f64::INFINITY, f64::min);
        let db_min = s.c.iter().map(|c| (*c - b).length()).fold(f64::INFINITY, f64::min);
        println!("  side {:.6} = {:.5} g  edges {:?}  nearest corner to a {:.4}, to b {:.4}  corners {}", s.side, s.side / g, s.e, da_min, db_min, s.c.iter().map(|c| format!("({:.3},{:.3})", c.x, c.y)).collect::<Vec<_>>().join(" "));
    }
    // the hub of the largest square: the polygon corner nearest to each of its corners, the
    // distances between consecutive ones ("doorway widths"), and whether each such pair qualifies
    // for the gap (both arcs between them leave the disc of radius rho about the first)
    if let Some(top) = sq.first() {
        let near: Vec<usize> = top.c.iter().map(|c| (0..n).min_by(|&i, &j| (v[i] - *c).length().partial_cmp(&(v[j] - *c).length()).unwrap()).unwrap()).collect();
        println!("largest square: nearest polygon corner to each of its corners: {:?}, at distances {:?}", near, top.c.iter().zip(&near).map(|(c, &i)| format!("{:.4}", (v[i] - *c).length())).collect::<Vec<_>>());
        for k in 0..4 {
            let (i, j) = (near[k], near[(k + 1) % 4]);
            if i == j { continue }
            let w = (v[i] - v[j]).length();
            // arc i -> j forward and backward: max distance from v[i]
            let mut f = 0.0f64; let mut m = i; while m != j { m = (m + 1) % n; f = f.max((v[m] - v[i]).length()); }
            let mut bk = 0.0f64; let mut m = i; while m != j { m = (m + n - 1) % n; bk = bk.max((v[m] - v[i]).length()); }
            let turn = |q: usize| { let (pp, c, qq) = (v[(q + n - 1) % n], v[q], v[(q + 1) % n]); let (u, x) = (c - pp, qq - c); (u.x * x.y - u.y * x.x).atan2(u.dot(x)).to_degrees() };
            println!("  hub corners {i} (turn {:.1}) and {j} (turn {:.1}): distance {:.5} = {:.5} S;  reach forward {:.3} rho, backward {:.3} rho  => {}", turn(i), turn(j), w, w / top.side, f / rho, bk / rho, if f >= rho && bk >= rho { "QUALIFIES, so g <= this distance" } else { "does not qualify" });
        }
    }
    println!("corners (index: x, y, interior angle on the left side in degrees):");
    for i in 0..n {
        let (p, c, q) = (v[(i + n - 1) % n], v[i], v[(i + 1) % n]);
        let (u, w) = (c - p, q - c);
        let turn = (u.x * w.y - u.y * w.x).atan2(u.dot(w)).to_degrees();
        println!("  {i:2}: ({:10.4},{:10.4})  turn {:8.2}  |a-c| {:.4}  |b-c| {:.4}", c.x, c.y, turn, (c - a).length(), (c - b).length());
    }
}
