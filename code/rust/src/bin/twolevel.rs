//! Two-level hub design (attempt at a counterexample to S >= min(sqrt2 rho, G)).
//!
//! Generates designed polygons and lists their inscribed squares EXACTLY
//! (exact::inscribed_squares: complete list unless a sliding family is reported).
//! rho: exact::enclose_rho (proved enclosure).  G (= g_mid) here is only a FLOATING POINT
//! proposal (copy of midattack::propose, mode M), labelled "unconfirmed"; certification of
//! G is done by `midattack eval` on the polygon files written by this program.
//!
//!   twolevel validate
//!   twolevel base                       task 1: P(30), P(100), H(30), H(100), H(1000)
//!   twolevel door BASE OUT              task 2: one-door families, writes OUT (name|poly)
//!   twolevel list FILE                  squares of every polygon of FILE (name|poly)
//!   twolevel two OUT                    task 3: second-level hub designs
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, area2, Pt, Q, Squares};
use num_traits::{Signed, Zero, One};
use std::io::Write;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn qr(x: f64, den: i64) -> Q { Q::new(((x * den as f64).round() as i64).into(), den.into()) }
fn show(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

fn family(file: &str, m: i64) -> Vec<Pt> {
    let body = std::fs::read_to_string(file).expect("data file");
    body.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| {
        let c: Vec<i64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        (q(m * c[0] + c[2]), q(m * c[1] + c[3]))
    }).collect()
}
fn pm(m: i64) -> Vec<Pt> { family("data/rooms13.txt", m) }
fn hm(m: i64) -> Vec<Pt> { family("data/hub16.txt", m) }

// ---------------------------------------------------------------- G proposal (FLOAT, copy of midattack::propose mode M)
fn propose_gmid(v: &[Pt], r: f64, per_edge: usize) -> Option<f64> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let reach = |i: usize, s: f64, j: usize, t: f64| -> (f64, f64) {
        let (a, b) = (pt(i, s), pt(j, t));
        let d = dd(a, b);
        let c = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
        let (mut fw, mut bw) = (d / 2.0, d / 2.0);
        let mut k = (i + 1) % n; loop { fw = fw.max(dd(vf[k], c)); if k == j { break } k = (k + 1) % n; }
        let mut k = i; loop { bw = bw.max(dd(vf[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
        (d, fw.min(bw))
    };
    let mut best: Option<(f64, usize, f64, usize, f64)> = None;
    for i in 0..n { for j in 0..n { if i == j { continue }
        for ks in 0..=per_edge { for kt in 0..=per_edge {
            let (s, t) = (ks as f64 / per_edge as f64, kt as f64 / per_edge as f64);
            let (d, re) = reach(i, s, j, t);
            if d == 0.0 || best.map_or(false, |x| d >= x.0) { continue }
            if re >= r { best = Some((d, i, s, j, t)); }
        }}
    }}
    let (mut bd, i, mut s, j, mut t) = best?;
    let mut h = 2.0 / per_edge as f64;
    while h > 1e-13 {
        let mut moved = false;
        for a in -8i32..=8 { for b in -8i32..=8 {
            let (s2, t2) = (s + a as f64 * h / 8.0, t + b as f64 * h / 8.0);
            if !(0.0..=1.0).contains(&s2) || !(0.0..=1.0).contains(&t2) { continue }
            let (d, re) = reach(i, s2, j, t2);
            if re >= r && d > 0.0 && d < bd { bd = d; s = s2; t = t2; moved = true; }
        }}
        if !moved { h /= 4.0; }
    }
    Some(bd)
}

struct Report { sq: Squares, rho: f64, gm: f64 }

fn analyse(v: &[Pt]) -> Result<Report, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    let sq = inscribed_squares(v);
    let rho = f(&enclose_rho(v, &Q::new(1.into(), 10000.into()), 40_000_000)?).sqrt();
    let gm = propose_gmid(v, rho * 1.0001, 32).unwrap_or(f64::NAN);
    Ok(Report { sq, rho, gm })
}

fn describe(name: &str, v: &[Pt], full: bool) -> String {
    match analyse(v) {
        Err(e) => format!("{name}: {e}\n"),
        Ok(r) => {
            let s = r.sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
            let mut o = format!("{name}: n {}  squares {} (exact count){}  S {:.6} (exact, printed to 6 places)  rho~{:.4} (proved to 1e-4 rel.)  G~{:.6} (float, unconfirmed)  S/G~{:.4} (float, unconfirmed)\n",
                v.len(), r.sq.squares.len(), if r.sq.families.is_empty() { String::new() } else { format!(" FAMILIES {:?} (S lower bound only)", r.sq.families) }, s, r.rho, r.gm, s / r.gm);
            if full { for sq in &r.sq.squares {
                o += &format!("    side {:.6}  edges {:?}  corners {}\n", f(&sq.side2).sqrt(), sq.edges,
                    sq.corners.iter().map(|c| format!("({:.3},{:.3})", f(&c.0), f(&c.1))).collect::<Vec<_>>().join(" "));
            } }
            o
        }
    }
}

// ---------------------------------------------------------------- doors
/// Inserts after vertex e a door centred at parameter t of edge e (width w), leading into a room
/// given in local coordinates (s along the edge, h outward), listed from the A-jamb side to the
/// B-jamb side.  Exact: the jambs lie exactly on the edge.  `lunit` approximates |edge| rationally.
fn add_door(v: &[Pt], e: usize, t: &Q, w: &Q, room: &[(f64, f64)]) -> Vec<Pt> {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let (dx, dy) = (&r.0 - &p.0, &r.1 - &p.1);
    let len = (f(&dx).powi(2) + f(&dy).powi(2)).sqrt();
    let lq = qr(len, 1000);
    let (ux, uy) = (&dx / &lq, &dy / &lq);
    let orient = if area2(v).is_positive() { 1 } else { -1 };
    // outward normal: right of the direction for a counter-clockwise polygon
    let (nx, ny) = if orient > 0 { (uy.clone(), -ux.clone()) } else { (-uy.clone(), ux.clone()) };
    let c = (&p.0 + t * &dx, &p.1 + t * &dy);
    let half = w / q(2);
    let mut out: Vec<Pt> = v[..=e].to_vec();
    out.push((&c.0 - &half * &ux, &c.1 - &half * &uy));
    for &(s, h) in room {
        let (sq, hq) = (qr(s, 1000), qr(h, 1000));
        out.push((&c.0 + &sq * &ux + &hq * &nx, &c.1 + &sq * &uy + &hq * &ny));
    }
    out.push((&c.0 + &half * &ux, &c.1 + &half * &uy));
    out.extend_from_slice(&v[e + 1..]);
    out
}

/// Room shapes, size parameter M (width ~ M, depth ~ M), door half width a, neck k.
fn room(shape: &str, a: f64, m: f64) -> Vec<(f64, f64)> {
    let k = a * 0.7; // short neck
    match shape {
        // triangle behind the neck
        "tri" => vec![(-a * 1.03, k), (-0.5 * m, k + 0.07 * m), (0.11 * m, k + 0.93 * m), (0.47 * m, k + 0.05 * m), (a * 0.98, k * 1.02)],
        // quadrilateral, no parallel sides
        "quad" => vec![(-a * 1.03, k), (-0.48 * m, k + 0.06 * m), (-0.41 * m, k + 0.97 * m), (0.53 * m, k + 0.83 * m), (0.45 * m, k + 0.02 * m), (a * 0.98, k * 1.02)],
        // far wall strongly tilted
        "tilt" => vec![(-a * 1.03, k), (-0.52 * m, k + 0.04 * m), (-0.44 * m, k + 1.21 * m), (0.49 * m, k + 0.47 * m), (0.43 * m, k + 0.03 * m), (a * 0.98, k * 1.02)],
        _ => panic!("shape"),
    }
}

fn hub_square_corners(v: &[Pt]) -> Vec<(usize, Q)> {
    // edges and parameters of the four corners of the largest square
    let sq = inscribed_squares(v);
    let s = &sq.squares[0];
    (0..4).map(|k| {
        let e = s.edges[k]; let n = v.len();
        let (p, r) = (&v[e], &v[(e + 1) % n]);
        let t = if (&r.0 - &p.0).is_zero() { (&s.corners[k].1 - &p.1) / (&r.1 - &p.1) } else { (&s.corners[k].0 - &p.0) / (&r.0 - &p.0) };
        (e, t)
    }).collect()
}

fn door_cmd(base: &str, out: &str) {
    let (v, gname) = match base { "P100" => (pm(100), "P100"), "H1000" => (hm(1000), "H1000"), "H100" => (hm(100), "H100"), _ => panic!("base") };
    let g0 = { let r = analyse(&v).unwrap(); r.gm };
    println!("# base {gname}: G~{g0:.6} (float, unconfirmed; certified enclosures in summary)");
    print!("{}", describe(gname, &v, true));
    let corners = hub_square_corners(&v);
    let mut file = std::fs::File::create(out).unwrap();
    let mut best: (f64, String) = (f64::INFINITY, String::new());
    for (ci, (e, t)) in corners.iter().enumerate() {
        for shape in ["tri", "quad", "tilt"] {
            for wf in [4.0, 8.0, 20.0] {
                let w = g0 / wf;
                let wq = qr(w, 100000);
                for mf in [0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0] {
                    let m = mf * g0;
                    let w2 = if mf == 0.0 { v.clone() } else { add_door(&v, *e, t, &wq, &room(shape, w / 2.0, m)) };
                    let name = format!("{gname}_c{ci}e{e}_{shape}_w{wf}_M{mf}");
                    if mf > 0.0 && !is_simple(&w2) { println!("{name}: NOT SIMPLE"); continue }
                    let sq = inscribed_squares(&w2);
                    let s = sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
                    let top: Vec<String> = sq.squares.iter().take(4).map(|s| format!("{:.4}{:?}", f(&s.side2).sqrt(), s.edges)).collect();
                    println!("{name}: n {} squares {} fam {} S {s:.6} S/G0~{:.4}  top {}", w2.len(), sq.squares.len(), sq.families.len(), s / g0, top.join(" "));
                    if sq.families.is_empty() && s < best.0 && mf > 0.0 { best = (s, name.clone()); }
                    if mf > 0.0 { writeln!(file, "{name}|{}", show(&w2)).unwrap(); }
                }
            }
        }
    }
    println!("# smallest S over the one-door families: {:.6} ({}), S/G0~{:.4} (G0 float; S exact)", best.0, best.1, best.0 / g0);
}

/// Multiple doors at several corners at once: all four corners, same shape.
fn doors_multi(base: &str, out: &str) {
    let v = match base { "P100" => pm(100), "H1000" => hm(1000), _ => panic!() };
    let g0 = analyse(&v).unwrap().gm;
    let corners = hub_square_corners(&v);
    let mut file = std::fs::File::create(out).unwrap();
    let subsets: Vec<Vec<usize>> = vec![vec![0, 1], vec![0, 2], vec![1, 3], vec![0, 1, 2, 3]];
    for sub in subsets { for shape in ["quad", "tilt"] { for wf in [4.0, 8.0] { for mf in [1.0, 2.0, 5.0, 10.0] {
        let w = g0 / wf; let wq = qr(w, 100000); let m = mf * g0;
        // insert in decreasing edge order so indices stay valid
        let mut cs: Vec<(usize, Q)> = sub.iter().map(|&i| corners[i].clone()).collect();
        cs.sort_by(|a, b| b.0.cmp(&a.0));
        let mut w2 = v.clone();
        for (e, t) in &cs { w2 = add_door(&w2, *e, t, &wq, &room(shape, w / 2.0, m)); }
        let name = format!("{base}_multi{:?}_{shape}_w{wf}_M{mf}", sub).replace([' ', ',', '[', ']'], "");
        if !is_simple(&w2) { println!("{name}: NOT SIMPLE"); continue }
        let sq = inscribed_squares(&w2);
        let s = sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
        let top: Vec<String> = sq.squares.iter().take(5).map(|s| format!("{:.4}{:?}", f(&s.side2).sqrt(), s.edges)).collect();
        println!("{name}: n {} squares {} fam {} S {s:.6} S/G0~{:.4} top {}", w2.len(), sq.squares.len(), sq.families.len(), s / g0, top.join(" "));
        writeln!(file, "{name}|{}", show(&w2)).unwrap();
    }}}}
}

// ---------------------------------------------------------------- second-level hub
/// Similarity image of a polygon: x -> s R(theta) x + c (rationalised to 1/1000).
fn place(v: &[Pt], s: f64, th: f64, c: (f64, f64)) -> Vec<(f64, f64)> {
    v.iter().map(|p| { let (x, y) = (f(&p.0), f(&p.1)); (c.0 + s * (th.cos() * x - th.sin() * y), c.1 + s * (th.sin() * x + th.cos() * y)) }).collect()
}

/// Replace a doorway of the small copy by the opening: the copy (CCW) is cut open between its
/// vertices i0 and i1 (i0 < i1, the room between them is removed), and the remaining chain from
/// i1 round to i0 is spliced into the big polygon's edge e in place of the segment between the
/// two points where the chain meets... Simpler and exact: the chain's end points are moved onto
/// edge e (projected), so the splice is exact.
fn splice(v: &[Pt], e: usize, chain: &[(f64, f64)]) -> Vec<Pt> {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let (dx, dy) = (&r.0 - &p.0, &r.1 - &p.1);
    let proj = |x: (f64, f64)| -> Pt {
        let (fx, fy) = (f(&dx), f(&dy));
        let t = ((x.0 - f(&p.0)) * fx + (x.1 - f(&p.1)) * fy) / (fx * fx + fy * fy);
        let tq = qr(t, 1_000_000);
        (&p.0 + &tq * &dx, &p.1 + &tq * &dy)
    };
    let mut out: Vec<Pt> = v[..=e].to_vec();
    out.push(proj(chain[0]));
    for &x in &chain[1..chain.len() - 1] { out.push((qr(x.0, 1000), qr(x.1, 1000))); }
    out.push(proj(chain[chain.len() - 1]));
    out.extend_from_slice(&v[e + 1..]);
    out
}

fn two_cmd(out: &str) {
    // Level 1: P(100) / H(1000).  Level 2: a copy of P(m') whose N room (vertices 10..12 + 0) is
    // removed; its doorway (between vertex 10 (0,9) and vertex 0) opens onto the level-1 hub
    // wall at the corner of the hub square.  Its SW and SE rooms (size ~6 m' scaled) stick out.
    let mut file = std::fs::File::create(out).unwrap();
    for (bname, v) in [("P100", pm(100)), ("H1000", hm(1000))] {
        let g0 = analyse(&v).unwrap().gm;
        let corners = hub_square_corners(&v);
        let n = v.len();
        for (ci, (e, t)) in corners.iter().enumerate() {
            let (p, r) = (&v[*e], &v[(e + 1) % n]);
            let (dx, dy) = (f(&r.0) - f(&p.0), f(&r.1) - f(&p.1));
            let elen = (dx * dx + dy * dy).sqrt();
            let c = (f(&p.0) + f(t) * dx, f(&p.1) + f(t) * dy);
            let orient = if area2(&v).is_positive() { 1.0 } else { -1.0 };
            let (nx, ny) = (orient * dy / elen, -orient * dx / elen); // outward
            for mp in [2i64, 4, 8] {
                let small = pm(mp);
                // chain of the small copy: vertices 1..=10 (hub + SW + SE rooms), its N doorway is
                // between vertex 10 (9,0)->(0,9)?  we open between vertex 10 and vertex 0 by
                // dropping vertices 11, 12, 0 and joining 10 and 1 to the big edge.
                let chain_src: Vec<Pt> = small[1..=10].to_vec();
                // direction: N of the copy (0,1) must point INTO the big polygon (-outward)
                for sc in [0.02, 0.05, 0.1] {
                    let scale = sc * g0; // copy's unit; its rooms are ~6 mp * scale
                    let th = (-ny).atan2(-nx) - std::f64::consts::FRAC_PI_2;
                    // place copy so that its hub origin sits at distance ~9*scale outside the wall
                    let cpos = (c.0 + nx * 9.0 * scale, c.1 + ny * 9.0 * scale);
                    let mut ch = place(&chain_src, scale, th, cpos);
                    // the chain must start and end at the wall: orientation of the splice must follow edge e
                    let along = |x: (f64, f64)| (x.0 - c.0) * dx + (x.1 - c.1) * dy;
                    if along(ch[0]) > along(ch[ch.len() - 1]) { ch.reverse(); }
                    let w2 = splice(&v, *e, &ch);
                    let name = format!("{bname}_two_c{ci}e{e}_P{mp}_s{sc}");
                    if !is_simple(&w2) { println!("{name}: NOT SIMPLE"); continue }
                    let sq = inscribed_squares(&w2);
                    let s = sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
                    let top: Vec<String> = sq.squares.iter().take(5).map(|s| format!("{:.4}{:?}", f(&s.side2).sqrt(), s.edges)).collect();
                    println!("{name}: n {} squares {} fam {} S {s:.6} S/G0~{:.4} top {}", w2.len(), sq.squares.len(), sq.families.len(), s / g0, top.join(" "));
                    writeln!(file, "{name}|{}", show(&w2)).unwrap();
                }
            }
        }
    }
}


// ---------------------------------------------------------------- corridor along the locus of a free corner
/// FLOAT (proposal only): for square `s` and free corner k, the direction in which corner k moves
/// when the other three stay on their lines, oriented outward across edge e_k, and the rate
/// lambda = d(side) / d|corner k displacement|.  Also the room the other three corners have
/// (largest displacement of corner k before another corner leaves its edge).
fn locus(v: &[Pt], s: &doorways::exact::Square, k: usize) -> ((f64, f64), f64, f64) {
    let n = v.len();
    let c: Vec<(f64, f64)> = s.corners.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let (p, vv) = (c[0], (c[1].0 - c[0].0, c[1].1 - c[0].1));
    let a = |j: usize, x: (f64, f64)| -> (f64, f64) { let r = (-x.1, x.0); match j { 0 => (0.0, 0.0), 1 => x, 2 => (x.0 + r.0, x.1 + r.1), _ => r } };
    let _ = p;
    let rows: Vec<[f64; 4]> = (0..4).filter(|&j| j != k).map(|j| {
        let e = s.edges[j]; let (a0, a1) = (&v[e], &v[(e + 1) % n]);
        let d = (f(&a1.0) - f(&a0.0), f(&a1.1) - f(&a0.1)); let nn = (-d.1, d.0);
        // n . (p + A_j v): coefficient of vx = n . A_j e1, of vy = n . A_j e2
        let (ex, ey) = (a(j, (1.0, 0.0)), a(j, (0.0, 1.0)));
        [nn.0, nn.1, nn.0 * ex.0 + nn.1 * ex.1, nn.0 * ey.0 + nn.1 * ey.1]
    }).collect();
    let det3 = |m: [[f64; 3]; 3]| m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let mut x = [0.0; 4];
    for col in 0..4 { let cols: Vec<usize> = (0..4).filter(|&c| c != col).collect();
        let m = [[rows[0][cols[0]], rows[0][cols[1]], rows[0][cols[2]]], [rows[1][cols[0]], rows[1][cols[1]], rows[1][cols[2]]], [rows[2][cols[0]], rows[2][cols[1]], rows[2][cols[2]]]];
        x[col] = if col % 2 == 0 { det3(m) } else { -det3(m) }; }
    let (dp, dv) = ((x[0], x[1]), (x[2], x[3]));
    let dq = |j: usize| { let t = a(j, dv); (dp.0 + t.0, dp.1 + t.1) };
    let mut d = dq(k);
    let e = s.edges[k]; let (a0, a1) = (&v[e], &v[(e + 1) % n]);
    let ed = (f(&a1.0) - f(&a0.0), f(&a1.1) - f(&a0.1));
    let orient = if area2(v).is_positive() { 1.0 } else { -1.0 };
    let nout = (orient * ed.1, -orient * ed.0);
    let mut sg = 1.0; if d.0 * nout.0 + d.1 * nout.1 < 0.0 { sg = -1.0; d = (-d.0, -d.1); }
    let dl = (d.0 * d.0 + d.1 * d.1).sqrt();
    let side = (vv.0 * vv.0 + vv.1 * vv.1).sqrt();
    let lam = sg * (vv.0 * dv.0 + vv.1 * dv.1) / side / dl;
    // how far can corner k move before another corner leaves its edge
    let mut reach = f64::INFINITY;
    for j in (0..4).filter(|&j| j != k) {
        let e = s.edges[j]; let (b0, b1) = (&v[e], &v[(e + 1) % n]);
        let (b0, b1) = ((f(&b0.0), f(&b0.1)), (f(&b1.0), f(&b1.1)));
        let m = dq(j); let m = (sg * m.0 / dl, sg * m.1 / dl);
        let el2 = (b1.0 - b0.0).powi(2) + (b1.1 - b0.1).powi(2);
        let t = ((c[j].0 - b0.0) * (b1.0 - b0.0) + (c[j].1 - b0.1) * (b1.1 - b0.1)) / el2;
        let rate = (m.0 * (b1.0 - b0.0) + m.1 * (b1.1 - b0.1)) / el2;
        if rate > 1e-15 { reach = reach.min((1.0 - t) / rate) } else if rate < -1e-15 { reach = reach.min(t / -rate) }
    }
    ((d.0 / dl, d.1 / dl), lam, reach)
}

/// Corridor of width w from the corner point c of edge e in direction u, length l (tapered tip).
fn add_corridor(v: &[Pt], e: usize, t: &Q, w: f64, u: (f64, f64), l: f64) -> Vec<Pt> {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let (dx, dy) = (&r.0 - &p.0, &r.1 - &p.1);
    let len = (f(&dx).powi(2) + f(&dy).powi(2)).sqrt();
    let lq = qr(len, 1000);
    let (ux, uy) = (&dx / &lq, &dy / &lq);
    let c = (&p.0 + t * &dx, &p.1 + t * &dy);
    let half = qr(w / 2.0, 1_000_000);
    let a = (&c.0 - &half * &ux, &c.1 - &half * &uy);
    let b = (&c.0 + &half * &ux, &c.1 + &half * &uy);
    let (af, bf) = ((f(&a.0), f(&a.1)), (f(&b.0), f(&b.1)));
    let pt = |x: f64, y: f64| (qr(x, 1_000_000), qr(y, 1_000_000));
    let mut out: Vec<Pt> = v[..=e].to_vec();
    out.push(a);
    out.push(pt(af.0 + l * u.0, af.1 + l * u.1));
    out.push(pt((af.0 + bf.0) / 2.0 + (l + 0.37 * w) * u.0, (af.1 + bf.1) / 2.0 + (l + 0.37 * w) * u.1));
    out.push(pt(bf.0 + 0.97 * l * u.0, bf.1 + 0.97 * l * u.1));
    out.push(b);
    out.extend_from_slice(&v[e + 1..]);
    out
}

fn corridor_cmd(base: &str, out: &str) {
    let v = match base { "P100" => pm(100), "H1000" => hm(1000), _ => panic!() };
    let g0 = analyse(&v).unwrap().gm;
    let sqs = inscribed_squares(&v);
    let mut file = std::fs::File::create(out).unwrap();
    let corners = hub_square_corners(&v);
    let s0 = &sqs.squares[0];
    println!("# {base}: largest square {:.6}, G~{g0:.6} (float, unconfirmed)", f(&s0.side2).sqrt());
    for k in 0..4 {
        let (u, lam, reach) = locus(&v, s0, k);
        println!("corner {k} on edge {}: outward locus direction ({:.4},{:.4}), d side / d|corner| = {lam:.4} (float), other corners stay on their edges for |corner move| < {reach:.3} (float)", s0.edges[k], u.0, u.1);
        let (e, t) = &corners[k];
        for wf in [4.0, 8.0] { for lf in [0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0] {
            let l = lf * g0;
            let w2 = add_corridor(&v, *e, t, g0 / wf, u, l);
            let name = format!("{base}_corr_c{k}e{e}_w{wf}_L{lf}");
            if !is_simple(&w2) { println!("{name}: NOT SIMPLE"); continue }
            let sq = inscribed_squares(&w2);
            let s = sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
            let top: Vec<String> = sq.squares.iter().take(5).map(|s| format!("{:.4}{:?}", f(&s.side2).sqrt(), s.edges)).collect();
            println!("{name}: n {} squares {} fam {} S {s:.6} S/G0~{:.4} top {}", w2.len(), sq.squares.len(), sq.families.len(), s / g0, top.join(" "));
            writeln!(file, "{name}|{}", show(&w2)).unwrap();
        }}
    }
}


/// Hair: thin slit (width w along the edge) from the corner point along direction u, length l.
fn add_hair(v: &[Pt], e: usize, t: &Q, w: f64, u: (f64, f64), l: f64) -> Vec<Pt> {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let (dx, dy) = (&r.0 - &p.0, &r.1 - &p.1);
    let len = (f(&dx).powi(2) + f(&dy).powi(2)).sqrt();
    let lq = qr(len, 1000);
    let (ux, uy) = (&dx / &lq, &dy / &lq);
    let c = (&p.0 + t * &dx, &p.1 + t * &dy);
    let half = Q::new((((w / 2.0) * 1e9).round() as i64).into(), 1_000_000_000i64.into());
    let a = (&c.0 - &half * &ux, &c.1 - &half * &uy);
    let b = (&c.0 + &half * &ux, &c.1 + &half * &uy);
    let (af, bf) = ((f(&a.0), f(&a.1)), (f(&b.0), f(&b.1)));
    let pt = |x: f64, y: f64| (Q::new(((x * 1e9).round() as i64).into(), 1_000_000_000i64.into()), Q::new(((y * 1e9).round() as i64).into(), 1_000_000_000i64.into()));
    let mut out: Vec<Pt> = v[..=e].to_vec();
    out.push(a);
    out.push(pt(af.0 + l * u.0, af.1 + l * u.1));
    out.push(pt(bf.0 + 0.97 * l * u.0, bf.1 + 0.97 * l * u.1));
    out.push(b);
    out.extend_from_slice(&v[e + 1..]);
    out
}

fn corner_param(v: &[Pt], s: &doorways::exact::Square, k: usize) -> (usize, Q) {
    let e = s.edges[k]; let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    let t = if (&r.0 - &p.0).is_zero() { (&s.corners[k].1 - &p.1) / (&r.1 - &p.1) } else { (&s.corners[k].0 - &p.0) / (&r.0 - &p.0) };
    (e, t)
}

/// Greedy design: repeatedly take the largest square; for each corner whose outward locus
/// SHRINKS the square, insert a hair along the locus, as long as the polygon stays simple
/// (exact) and the largest square (exact, complete list) decreases.  Hairs are thin (width
/// G0 * wfac along the edge).  Every accepted polygon: simple (exact), no sliding family (exact).
fn hairs_cmd(base: &str, out: &str, steps: usize, wfac: f64) {
    let mut v = match base { "P100" => pm(100), "H1000" => hm(1000), "P30" => pm(30), _ => panic!() };
    let g0 = analyse(&v).unwrap().gm;
    let mut file = std::fs::File::create(out).unwrap();
    let mut sq = inscribed_squares(&v);
    let mut s = f(&sq.squares[0].side2).sqrt();
    println!("# {base}: S0 {s:.6} (exact), G0~{g0:.6} (float, unconfirmed); hair width {} G0", wfac);
    for step in 0..steps {
        let top = sq.squares[0].clone();
        let mut best: Option<(f64, Vec<Pt>, String)> = None;
        for k in 0..4 {
            let (u, lam, reach) = locus(&v, &top, k);
            if lam >= -1e-9 { println!("  step {step} corner {k} edge {}: lambda {lam:.4} (float) not shrinking", top.edges[k]); continue }
            let (e, t) = corner_param(&v, &top, k);
            for lf in [0.05, 0.1, 0.2, 0.4, 0.8, 1.6, 3.2, 6.4, 12.8, 25.6] {
                let l = lf * g0;
                let w2 = add_hair(&v, e, &t, g0 * wfac, u, l);
                if !is_simple(&w2) { println!("  step {step} corner {k} L {lf}: NOT SIMPLE"); break }
                let sq2 = inscribed_squares(&w2);
                if !sq2.families.is_empty() { println!("  step {step} corner {k} L {lf}: family"); continue }
                let s2 = f(&sq2.squares[0].side2).sqrt();
                println!("  step {step} corner {k} edge {} lambda {lam:.4} reach {reach:.3}: L {lf} G0 -> S {s2:.6} edges {:?} ({} squares)", top.edges[k], sq2.squares[0].edges, sq2.squares.len());
                if s2 < s && best.as_ref().map_or(true, |b| s2 < b.0) { best = Some((s2, w2, format!("c{k}L{lf}"))); }
            }
        }
        match best {
            None => { println!("step {step}: no hair decreases S; stop"); break }
            Some((s2, w2, tag)) => {
                v = w2; sq = inscribed_squares(&v); s = s2;
                println!("STEP {step}: {tag}: n {} S {s:.6} (exact) S/G0~{:.4} (G0 float) squares {}", v.len(), s / g0, sq.squares.len());
                for x in sq.squares.iter().take(4) { println!("    side {:.6} edges {:?}", f(&x.side2).sqrt(), x.edges); }
                writeln!(file, "{base}_hair_s{step}|{}", show(&v)).unwrap();
                file.flush().ok();
            }
        }
    }
}


/// Variant of hairs: targets the corners of the top `tk` squares; accepts a hair if the sorted
/// list of the top 6 sides decreases lexicographically (exact comparison of side^2).
fn hairs2_cmd(base: &str, out: &str, steps: usize, wfac: f64, tk: usize) {
    let mut v = match base { "P100" => pm(100), "H1000" => hm(1000), _ => panic!() };
    let g0 = analyse(&v).unwrap().gm;
    let mut file = std::fs::File::create(out).unwrap();
    let key = |sq: &Squares| -> Vec<Q> { sq.squares.iter().take(6).map(|x| x.side2.clone()).collect() };
    let mut sq = inscribed_squares(&v);
    println!("# {base}: S0 {:.6} (exact), G0~{g0:.6} (float, unconfirmed); hair width {wfac} G0; targets top {tk}", f(&sq.squares[0].side2).sqrt());
    for step in 0..steps {
        let cur = key(&sq);
        let mut best: Option<(Vec<Q>, Vec<Pt>, String)> = None;
        for (si, top) in sq.squares.iter().take(tk).enumerate() { for k in 0..4 {
            let (u, lam, _reach) = locus(&v, top, k);
            if lam >= -1e-9 { continue }
            let (e, t) = corner_param(&v, top, k);
            for lf in [0.05, 0.2, 0.8, 3.2, 12.8] {
                let w2 = add_hair(&v, e, &t, g0 * wfac, u, lf * g0);
                if !is_simple(&w2) { break }
                let sq2 = inscribed_squares(&w2);
                if !sq2.families.is_empty() { continue }
                let k2 = key(&sq2);
                if k2 < cur && best.as_ref().map_or(true, |b| k2 < b.0) { best = Some((k2, w2, format!("sq{si}c{k}L{lf}"))); }
            }
        }}
        match best {
            None => { println!("step {step}: no hair decreases the top sides; stop"); break }
            Some((_, w2, tag)) => {
                v = w2; sq = inscribed_squares(&v);
                println!("STEP {step}: {tag}: n {} S {:.6} (exact) S/G0~{:.4} (G0 float) squares {}  top {}", v.len(), f(&sq.squares[0].side2).sqrt(), f(&sq.squares[0].side2).sqrt() / g0, sq.squares.len(),
                    sq.squares.iter().take(6).map(|x| format!("{:.4}{:?}", f(&x.side2).sqrt(), x.edges)).collect::<Vec<_>>().join(" "));
                writeln!(file, "{base}_hair2_s{step}|{}", show(&v)).unwrap(); file.flush().ok();
                std::io::stdout().flush().ok();
            }
        }
    }
}

fn validate() {
    use doorways::selfcheck::{poly, Checks, BOWTIE, UNIT};
    let mut c = Checks::new("twolevel");
    c.library();
    let p = pm(100);
    let sq = inscribed_squares(&p);
    c.case("P(100) (known: one square, side 31.469394, edges 1,5,8,10)", "1 square, 31.469394",
        &format!("{} squares, {:.6}", sq.squares.len(), sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0)),
        sq.squares.len() == 1 && sq.families.is_empty() && (f(&sq.squares[0].side2).sqrt() - 31.469394).abs() < 1e-6);
    let r = f(&enclose_rho(&p, &Q::new(1.into(), 100000.into()), 40_000_000).unwrap()).sqrt();
    c.case("P(100) rho (known [300.8816, 300.8846]): proved [lo, lo(1+1e-5)] meets it", "overlap", &format!("[{r:.5}, {:.5}]", r * 1.00001), r <= 300.8846 && r * 1.00001 >= 300.8816);
    let g = propose_gmid(&p, r * 1.00001, 64).unwrap_or(0.0);
    c.case("P(100) G float proposal (known certified [1.2423, 1.2435])", "inside (+-1e-3)", &format!("{g:.5}"), (1.2413..=1.2445).contains(&g));
    let h = hm(1000);
    let sq = inscribed_squares(&h);
    c.case("H(1000) (known: seven squares, largest 40.7165)", "7, 40.7165",
        &format!("{}, {:.4}", sq.squares.len(), f(&sq.squares[0].side2).sqrt()), sq.squares.len() == 7 && sq.families.is_empty() && (f(&sq.squares[0].side2).sqrt() - 40.7165).abs() < 1e-4);
    // door insertion keeps the jambs exactly on the edge
    let d = add_door(&p, 8, &Q::new(1.into(), 2.into()), &q(1), &room("quad", 0.5, 5.0));
    let on = |x: &Pt| { let (a, b) = (&p[8], &p[9]); ((&x.0 - &a.0) * (&b.1 - &a.1) - (&x.1 - &a.1) * (&b.0 - &a.0)).is_zero() };
    c.case("door jambs lie exactly on the edge", "true", &format!("{}", on(&d[9]) && on(&d[d.len() - 5])), on(&d[9]) && on(&d[d.len() - 5]));
    let u = inscribed_squares(&poly(UNIT));
    c.case("NEGATIVE unit square: a sliding family must be reported", "families > 0", &format!("{}", u.families.len()), !u.families.is_empty());
    c.case("NEGATIVE bow-tie refused by analyse", "NOT SIMPLE", &match analyse(&poly(BOWTIE)) { Err(e) => e, Ok(_) => "accepted".into() }, analyse(&poly(BOWTIE)).is_err());
    c.finish();
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    validate();
    match a.first().map(|s| s.as_str()) {
        Some("validate") => {}
        Some("base") => {
            for (nm, v) in [("P(30)", pm(30)), ("P(100)", pm(100)), ("H(30)", hm(30)), ("H(100)", hm(100)), ("H(1000)", hm(1000))] {
                print!("{}", describe(nm, &v, true));
                println!("    polygon {}", show(&v));
            }
        }
        Some("door") => door_cmd(&a[1], &a[2]),
        Some("multi") => doors_multi(&a[1], &a[2]),
        Some("two") => two_cmd(&a[1]),
        Some("hairs2") => hairs2_cmd(&a[1], &a[2], a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap()),
        Some("hairs") => hairs_cmd(&a[1], &a[2], a[3].parse().unwrap(), a[4].parse().unwrap()),
        Some("corridor") => corridor_cmd(&a[1], &a[2]),
        Some("list") => {
            let body = std::fs::read_to_string(&a[1]).unwrap();
            for l in body.lines().filter(|l| l.contains('|')) {
                let (n, p) = l.split_once('|').unwrap();
                print!("{}", describe(n, &parse_poly(p).unwrap(), true));
            }
        }
        _ => println!("usage: twolevel validate|base|door BASE OUT|multi BASE OUT|two OUT|list FILE"),
    }
}
