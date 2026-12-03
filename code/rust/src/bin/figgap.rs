//! The README figure: inradius rho, gap g and the largest inscribed square of one polygon.
//!
//!   figgap [OUT.svg]        (default ../papers/gap/figures/gap.svg)
//!   figgap --poly "x,y;x,y;..." [--out OUT.svg] [--no-grey] [--eps P/Q]
//!   (--eps: tolerance for rho and gapx, default 1/100000; coarser is faster)
//!
//! Without --poly the README polygon POLY is drawn (output unchanged).  For another polygon the
//! grey pair that does not count is built at the sharpest convex vertex (a' and b' on its two
//! edges, checked exactly as for POLY) and skipped with a note when the exact checks fail.
//!
//! Everything drawn is computed exactly or certified:
//!  * the squares: `exact::inscribed_squares` (complete list; must report no family);
//!  * rho: `exact::enclose_rho` (witness and covering); the drawn disc has a centre `c` with
//!    an exact depth d(c)^2 >= (rho_lo)^2 (1 - 10^-4), checked here, radius sqrt_down(d(c)^2);
//!  * g: the program `gapx` (built next to this one) is run on the polygon; it proves
//!    g in [g_lo, g_hi] and gives the realising pair a, b (printed to 6 decimals; drawn only).
//! A validation runs first and the program stops if it fails.
use doorways::exact::{bd2, enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, sqrt_down, witness_depth, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks, TRI345};
use num_traits::One;
use std::fmt::Write as _;

/// The polygon: a large room, a neck, a smaller second room.  No two sides parallel, no right angle.
const POLY: &str = "0,2;7,0;9,4;13,3;18,1;21,6;17,12;12,7;9,6;6,10;1,9";

fn validation() {
    let mut c = Checks::new("figgap");
    c.library();
    let t = poly(TRI345);
    let sq = inscribed_squares(&t);
    c.eq("right triangle 3-4-5: number of inscribed squares", 2usize, sq.squares.len());
    c.eq("right triangle 3-4-5: largest side^2 = 144/49", rat(144, 49), sq.squares[0].side2.clone());
    let lo2 = enclose_rho(&t, &rat(1, 100000), 10_000_000).expect("rho");
    let ok = lo2 <= rat(1, 1) && rat(1, 1) <= &lo2 * (Q::one() + rat(1, 100000)) * (Q::one() + rat(1, 100000));
    c.case("right triangle 3-4-5: rho = 1 enclosed", "1 in [lo, lo(1+eps)]", &format!("lo^2 = {:.9}", f(&lo2)), ok);
    c.finish();
}

fn num(s: &str) -> f64 { s.trim_matches(|c: char| c == '(' || c == ')' || c == ',').parse().expect("number") }

fn main() {
    validation();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut out, mut poly_s, mut no_grey, mut eps_s) = ("../papers/gap/figures/gap.svg".to_string(), POLY.to_string(), false, "1/100000".to_string());
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--poly" => { i += 1; poly_s = args[i].clone(); }
            "--out" => { i += 1; out = args[i].clone(); }
            "--no-grey" => no_grey = true,
            "--eps" => { i += 1; eps_s = args[i].clone(); }
            x => out = x.to_string(),
        }
        i += 1;
    }
    let is_default = poly_s == POLY;
    let v = parse_poly(&poly_s).expect("polygon");
    assert!(is_simple(&v), "polygon not simple");
    let n = v.len();
    // no two sides parallel, no right angle (exact)
    let e: Vec<(Q, Q)> = (0..n).map(|i| (&v[(i + 1) % n].0 - &v[i].0, &v[(i + 1) % n].1 - &v[i].1)).collect();
    for i in 0..n {
        for j in i + 1..n {
            assert!(&e[i].0 * &e[j].1 - &e[i].1 * &e[j].0 != Q::from_integer(0.into()), "sides {i} and {j} parallel");
        }
        let k = (i + 1) % n;
        assert!(&e[i].0 * &e[k].0 + &e[i].1 * &e[k].1 != Q::from_integer(0.into()), "right angle at vertex {k}");
    }
    println!("polygon {poly_s}: {n} vertices, simple, no two sides parallel, no right angle (exact)");

    let sq = inscribed_squares(&v);
    if is_default { assert!(sq.families.is_empty(), "one-parameter family of squares"); }
    if sq.families.is_empty() {
        println!("inscribed squares: {} (complete list, no family)", sq.squares.len());
    } else {
        println!("inscribed squares: {} isolated + {} one-parameter families (list INCOMPLETE: S below is a lower bound)", sq.squares.len(), sq.families.len());
    }
    let big = sq.squares.first().expect("a square").clone();
    let (s_lo, s_hi) = (sqrt_down(&big.side2), doorways::exact::sqrt_up(&big.side2));
    println!("largest square: side^2 = {}  S in [{:.9}, {:.9}]  corners {:?}", big.side2, f(&s_lo), f(&s_hi),
        big.corners.iter().map(|p| (f(&p.0), f(&p.1))).collect::<Vec<_>>());

    let eps: Q = eps_s.parse().expect("eps p/q");
    let lo2 = enclose_rho(&v, &eps, 40_000_000).expect("rho");
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = doorways::exact::sqrt_up(&lo2) * (Q::one() + &eps);
    println!("rho in [{:.9}, {:.9}] (PROVED)", f(&rho_lo), f(&rho_hi));
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let r2_want = &lo2 * (Q::one() - rat(1, 10000));
    let (cen, d2c) = match witness_depth(&v, &v, &r2_want, &vf) {
        Some(w) => w,
        None => {
            // floating point proposes a centre by nested grids (the depth is not smooth); checked exactly below
            let c = deep_centre_f(&vf);
            let p: Pt = (rat((c.0 * 1e9).round() as i64, 1_000_000_000), rat((c.1 * 1e9).round() as i64, 1_000_000_000));
            assert!(inside(&v, &p), "centre not inside");
            let d2 = bd2(&v, &p);
            assert!(d2 > r2_want, "no centre with depth^2 >= rho_lo^2 (1 - 1e-4) found");
            (p, d2)
        }
    };
    assert!(inside(&v, &cen) && bd2(&v, &cen) == d2c);
    let r_draw = sqrt_down(&d2c);
    println!("disc centre ({}, {}) exact depth^2 = {} (>= rho_lo^2 (1 - 1e-4), checked); drawn radius {:.9}", cen.0, cen.1, d2c, f(&r_draw));

    // g from gapx
    let exe = std::env::current_exe().unwrap().with_file_name("gapx");
    let o = std::process::Command::new(&exe).args([poly_s.as_str(), "--name", "figgap", "--eps", eps_s.as_str()]).output().expect("run gapx");
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    assert!(o.status.success(), "gapx failed:\n{text}");
    let gline = text.lines().find(|l| l.starts_with("g <=")).expect("g line").to_string();
    let row: Vec<&str> = text.lines().find(|l| l.starts_with("ROW")).expect("ROW").split('\t').collect();
    for l in text.lines().filter(|l| !l.starts_with("ROW")) { println!("  gapx| {l}"); }
    let (g_lo, g_hi) = (num(row[7]), num(row[8]));
    let w: Vec<&str> = gline.split_whitespace().collect();
    let ia = w.iter().position(|s| *s == "a").unwrap();
    let ib = w.iter().position(|s| *s == "b").unwrap();
    let a = (num(w[ia + 2]), num(w[ia + 3]));
    let b = (num(w[ib + 2]), num(w[ib + 3]));
    println!("g in [{g_lo:.9}, {g_hi:.9}] (PROVED by gapx); pair a = {a:?}, b = {b:?}");
    let s_ok = f(&s_lo) >= g_hi; // decimals from gapx are rounded to 1e-9; margin checked below
    assert!(f(&s_lo) > g_hi + 1e-6, "S >= g not clear");
    if is_default { assert!(g_hi + 1e-6 < f(&rho_lo), "g < rho not clear"); }
    if g_hi + 1e-6 < f(&rho_lo) {
        println!("S >= g: {s_ok} (S_lo - g_hi = {:.6}); g < rho (rho_lo - g_hi = {:.6})", f(&s_lo) - g_hi, f(&rho_lo) - g_hi);
    } else {
        println!("S >= g: {s_ok} (S_lo - g_hi = {:.6}); g < rho NOT established (rho_lo - g_hi = {:.6}, rho_hi - g_lo = {:.6}): g = rho is not excluded",
            f(&s_lo) - g_hi, f(&rho_lo) - g_hi, f(&rho_hi) - g_lo);
    }
    println!("CAPTION rho ≈ {:.3}, g ≈ {:.3}, S ≈ {:.3}", f(&rho_lo), (g_lo + g_hi) / 2.0, f(&s_lo));

    let d2 = |p: &Pt, q: &Pt| { let (dx, dy) = (&p.0 - &q.0, &p.1 - &q.1); &dx * &dx + &dy * &dy };
    let on_seg = |p: &Pt, s0: &Pt, s1: &Pt| {
        let cr = (&s1.0 - &s0.0) * (&p.1 - &s0.1) - (&s1.1 - &s0.1) * (&p.0 - &s0.0);
        let t = ((&p.0 - &s0.0) * (&s1.0 - &s0.0) + (&p.1 - &s0.1) * (&s1.1 - &s0.1)) / d2(s0, s1);
        cr == Q::from_integer(0.into()) && t > Q::from_integer(0.into()) && t < Q::one()
    };
    let grey: Option<(Pt, Pt, Pt)> = if no_grey {
        println!("pair that does not count: not drawn (--no-grey)");
        None
    } else if is_default {
        // a pair that does not count: a' on (18,1)-(21,6), b' on (21,6)-(17,12), near v = (21,6)
        let ap: Pt = (rat(207, 10), rat(11, 2)); // v - (1/10)(3,5)
        let bp: Pt = (rat(103, 5), rat(33, 5)); // v + (1/10)(-4,6)
        let vv: Pt = (rat(21, 1), rat(6, 1));
        assert!(on_seg(&ap, &(rat(18, 1), rat(1, 1)), &vv) && on_seg(&bp, &vv, &(rat(17, 1), rat(12, 1))), "a', b' not on the edges");
        let ab2 = d2(&ap, &bp);
        assert!(ab2 < rat(4, 1) && ab2 < lo2, "|a'b'| not < g, rho");
        // short arc a' -> v -> b': the distance from a' is convex along each edge, so its maximum is at v or b'
        let arc_max2 = d2(&ap, &vv).max(ab2.clone());
        let reach_ok = arc_max2 < lo2;
        assert!(reach_ok, "arc leaves the disc of radius rho_lo about a'");
        println!("pair that does not count: a' = ({}, {}), b' = ({}, {}); |a'b'|^2 = {} (|a'b'| in [{:.9}, {:.9}] < g = 2)",
            ap.0, ap.1, bp.0, bp.1, ab2, f(&sqrt_down(&ab2)), f(&doorways::exact::sqrt_up(&ab2)));
        println!("  short arc a' -> v=(21,6) -> b': |a'v|^2 = {}, |a'b'|^2 = {}; max = {} < rho_lo^2 = {:.9} (exact): {}",
            d2(&ap, &vv), ab2, arc_max2, f(&lo2), reach_ok);
        println!("  reach(a',b') <= sqrt({}) <= {:.9} < rho_lo = {:.9}: arc inside the closed disc of radius rho about a', pair NOT admissible",
            arc_max2, f(&doorways::exact::sqrt_up(&arc_max2)), f(&rho_lo));
    
    Some((ap, bp, vv))
    } else {
        grey_pair(&v, &vf, &lo2, &rho_lo, g_lo, &d2, &on_seg)
    };

    // ---------------------------------------------------------------- SVG
    let (minx, maxx) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.0), m.1.max(p.0)));
    let (miny, maxy) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
    let k = if is_default { 40.0 } else { 100.0 };
    let (pcx, pcy) = (vf.iter().map(|p| p.0).sum::<f64>() / n as f64, vf.iter().map(|p| p.1).sum::<f64>() / n as f64);
    let outw = |p: (f64, f64)| { let (dx, dy) = (p.0 - pcx, p.1 - pcy); let l = (dx * dx + dy * dy).sqrt().max(1e-12); (dx / l, dy / l) };
    let pad = 30.0;
    let rho_f = f(&rho_lo);
    // room for the dashed disc around a
    let gq = grey.as_ref().map(|(p, _, _)| (f(&p.0), f(&p.1)));
    let (gx, gy) = gq.unwrap_or(a);
    let (x0, x1) = (minx.min(a.0 - rho_f).min(gx - rho_f), maxx.max(a.0 + rho_f).max(gx + rho_f));
    let (y0, y1) = (miny.min(a.1 - rho_f).min(gy - rho_f), maxy.max(a.1 + rho_f).max(gy + rho_f));
    let y1 = if is_default { y1 } else { y1 + 0.3 };
    let legend_h = if is_default { 40.0 } else { 74.0 };
    let (wd, ht) = ((x1 - x0) * k + 2.0 * pad, (y1 - y0) * k + 2.0 * pad + legend_h);
    let tx = |x: f64| (x - x0) * k + pad;
    let ty = |y: f64| (y1 - y) * k + pad;
    let mut s = String::new();
    writeln!(s, r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {wd:.0} {ht:.0}" width="{wd:.0}" height="{ht:.0}" font-family="Helvetica, Arial, sans-serif">"##).unwrap();
    writeln!(s, r##"<rect width="100%" height="100%" fill="white"/>"##).unwrap();
    let pts: String = vf.iter().map(|p| format!("{:.2},{:.2} ", tx(p.0), ty(p.1))).collect();
    writeln!(s, r##"<polygon points="{pts}" fill="#f2f2f0" stroke="#333" stroke-width="2.5" stroke-linejoin="round"/>"##).unwrap();
    let sqp: String = big.corners.iter().map(|p| format!("{:.2},{:.2} ", tx(f(&p.0)), ty(f(&p.1)))).collect();
    writeln!(s, r##"<polygon points="{sqp}" fill="#2e9e4f" fill-opacity="0.22" stroke="#1f7a3a" stroke-width="1.4" stroke-opacity="0.7"/>"##).unwrap();
    for p in &big.corners { writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="4" fill="#1f7a3a"/>"##, tx(f(&p.0)), ty(f(&p.1))).unwrap(); }
    let (c0, c1) = (&big.corners[0], &big.corners[1]);
    let (sx, sy) = ((f(&c0.0) + f(&c1.0)) / 2.0, (f(&c0.1) + f(&c1.1)) / 2.0);
    let (qx, qy) = (big.corners.iter().map(|p| f(&p.0)).sum::<f64>() / 4.0, big.corners.iter().map(|p| f(&p.1)).sum::<f64>() / 4.0);
    let (lx, ly) = if is_default { (sx + (qx - sx) * 0.28, sy + (qy - sy) * 0.28) } else { (qx - 0.5, qy - 0.5) };
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="22" font-weight="bold" fill="#1f7a3a" text-anchor="middle" dominant-baseline="middle">S</text>"##, tx(lx), ty(ly)).unwrap();
    // incircle
    let (cx, cy, rr) = (f(&cen.0), f(&cen.1), f(&r_draw));
    writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="#2f6fd6" fill-opacity="0.10" stroke="#2f6fd6" stroke-width="2"/>"##, tx(cx), ty(cy), rr * k).unwrap();
    let ang: f64 = 2.4;
    let (ex, ey) = (cx + rr * ang.cos(), cy + rr * ang.sin());
    writeln!(s, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#2f6fd6" stroke-width="2"/><circle cx="{:.2}" cy="{:.2}" r="3.5" fill="#2f6fd6"/>"##, tx(cx), ty(cy), tx(ex), ty(ey), tx(cx), ty(cy)).unwrap();
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="22" font-style="italic" fill="#2f6fd6" text-anchor="middle" dominant-baseline="middle">ρ</text>"##, tx((cx + ex) / 2.0 + 0.45 * ang.sin()), ty((cy + ey) / 2.0 - 0.45 * ang.cos())).unwrap();
    // dashed disc of radius rho about a, and the gap pair
    writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#d62f2f" stroke-width="1.6" stroke-dasharray="7 5"/>"##, tx(a.0), ty(a.1), rho_f * k).unwrap();
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="15" font-style="italic" fill="#d62f2f" text-anchor="middle">disc of radius ρ about a</text>"##, tx(a.0), ty(a.1) - rho_f * k - 11.0).unwrap();
    // grey pair that does not count (drawn only; certified above)
    if let Some((ap, bp, vv)) = &grey {
    let (apf, bpf) = ((f(&ap.0), f(&ap.1)), (f(&bp.0), f(&bp.1)));
    writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#777" stroke-width="1.3" stroke-dasharray="4 4"/>"##, tx(apf.0), ty(apf.1), rho_f * k).unwrap();
    writeln!(s, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#555" stroke-width="3"/>"##, tx(apf.0), ty(apf.1), tx(bpf.0), ty(bpf.1)).unwrap();
    if !is_default {
        for (p, name) in [(apf, "a′"), (bpf, "b′")] {
            let o = outw(p);
            writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="3.5" fill="#555"/><text x="{:.2}" y="{:.2}" font-size="15" font-style="italic" fill="#555" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0), ty(p.1), tx(p.0 + 0.2 * o.0), ty(p.1 + 0.2 * o.1)).unwrap();
        }
        writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="15" fill="#555" text-anchor="middle">does not count</text>"##, tx(f(&ap.0)), ty(f(&ap.1) + rho_f) - 8.0).unwrap();
    } else {
    for (p, name, dx) in [(apf, "a′", 14.0), (bpf, "b′", -14.0)] {
        writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="3.5" fill="#555"/><text x="{:.2}" y="{:.2}" font-size="15" font-style="italic" fill="#555" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0), ty(p.1), tx(p.0) + dx, ty(p.1) + if dx > 0.0 { 8.0 } else { -8.0 }).unwrap();
    }
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="15" fill="#555">does not count</text>"##, tx(f(&vv.0)) + 16.0, ty(f(&vv.1)) + 5.0).unwrap();
    }
    }
    // the gap segment, on top
    let (mx, my) = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
    let (ux, uy) = ((b.0 - a.0), (b.1 - a.1));
    let ul = (ux * ux + uy * uy).sqrt();
    let (nx, ny) = (-uy / ul, ux / ul);
    writeln!(s, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#d62f2f" stroke-width="5" stroke-linecap="butt"/>"##, tx(a.0), ty(a.1), tx(b.0), ty(b.1)).unwrap();
    for p in [a, b] {
        let t = 0.2;
        writeln!(s, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#d62f2f" stroke-width="3"/>"##, tx(p.0 - t * nx), ty(p.1 - t * ny), tx(p.0 + t * nx), ty(p.1 + t * ny)).unwrap();
    }
    if !is_default {
        for (p, name) in [(a, "a"), (b, "b")] {
            let o = outw(p);
            writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="18" font-style="italic" fill="#d62f2f" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0 + 0.25 * o.0), ty(p.1 + 0.25 * o.1)).unwrap();
        }
        let o = outw((mx, my));
        writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="20" font-style="italic" font-weight="bold" fill="#d62f2f" text-anchor="start" dominant-baseline="middle" paint-order="stroke" stroke="white" stroke-width="4">g ≈ {:.3}</text>"##,
            tx(mx + 0.3 * o.0), ty(my + 0.3 * o.1), (g_lo + g_hi) / 2.0).unwrap();
    } else {
    for (p, name, dy) in [(a, "a", -0.45), (b, "b", 0.45)] {
        writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="18" font-style="italic" fill="#d62f2f" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0 - 0.35), ty(p.1 + dy)).unwrap();
    }
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="20" font-style="italic" font-weight="bold" fill="#d62f2f" text-anchor="end" dominant-baseline="middle" paint-order="stroke" stroke="white" stroke-width="4">{glab}</text>"##,
        tx(mx) - 12.0, ty(my), glab = if is_default { "g ≈ 2".to_string() } else { format!("g ≈ {:.3}", (g_lo + g_hi) / 2.0) }).unwrap();
    }
    // legend
    let mut ly0 = if is_default { ht - pad * 0.5 - 8.0 } else { ht - legend_h + 14.0 };
    let mut items = vec![("#2f6fd6", format!("largest disc, radius ρ ≈ {:.3}", rho_f)), ("#d62f2f", format!("gap g ≈ {:.3}", (g_lo + g_hi) / 2.0)), ("#1f7a3a", format!("largest square, side S ≈ {:.3}", f(&s_lo))), ("#777", "pair that does not count".to_string())];
    if grey.is_none() { items.pop(); }
    let mut lx0 = pad;
    for (col, txt) in items {
        writeln!(s, r##"<rect x="{lx0:.1}" y="{:.1}" width="14" height="14" fill="{col}"/><text x="{:.1}" y="{:.1}" font-size="15" fill="#333" dominant-baseline="middle">{txt}</text>"##, ly0 - 7.0, lx0 + 20.0, ly0).unwrap();
        lx0 += 20.0 + txt.chars().count() as f64 * 7.6 + 24.0;
        if !is_default && lx0 > wd * 0.45 && ly0 < ht - 30.0 { lx0 = pad; ly0 += 26.0; }
    }
    writeln!(s, "</svg>").unwrap();
    std::fs::write(&out, s).expect("write svg");
    println!("wrote {out}");
}

/// A pair that does not count at the sharpest convex vertex v: a' on the edge before v, b' on the
/// edge after, both at about 0.3 min(g, rho) from v.  Everything is checked exactly; None (with a
/// note) when a check fails.
#[allow(clippy::too_many_arguments)]
fn grey_pair(v: &[Pt], vf: &[(f64, f64)], lo2: &Q, rho_lo: &Q, g_lo: f64, d2: &dyn Fn(&Pt, &Pt) -> Q, on_seg: &dyn Fn(&Pt, &Pt, &Pt) -> bool) -> Option<(Pt, Pt, Pt)> {
    let n = v.len();
    let area2: f64 = (0..n).map(|i| vf[i].0 * vf[(i + 1) % n].1 - vf[(i + 1) % n].0 * vf[i].1).sum();
    // floating point proposes the vertex (smallest interior angle among convex vertices)
    let mut best: Option<(usize, f64)> = None;
    for k in 0..n {
        let (p, q, r) = (vf[(k + n - 1) % n], vf[k], vf[(k + 1) % n]);
        let (ux, uy, wx, wy) = (p.0 - q.0, p.1 - q.1, r.0 - q.0, r.1 - q.1);
        let cr = (q.0 - p.0) * (r.1 - q.1) - (q.1 - p.1) * (r.0 - q.0);
        if cr * area2 <= 0.0 { continue; }
        let ang = ((ux * wx + uy * wy) / ((ux * ux + uy * uy).sqrt() * (wx * wx + wy * wy).sqrt())).acos();
        if best.map_or(true, |b| ang < b.1) { best = Some((k, ang)); }
    }
    let Some((k, ang)) = best else { println!("pair that does not count: skipped (no convex vertex)"); return None; };
    let (p, vv, r) = (v[(k + n - 1) % n].clone(), v[k].clone(), v[(k + 1) % n].clone());
    let dist = 0.3 * g_lo.min(f(rho_lo));
    let frac = |e2: &Q| { let t = (dist / f(e2).sqrt() * 1000.0).floor().clamp(1.0, 999.0) as i64; rat(t, 1000) };
    let (ta, tb) = (frac(&d2(&p, &vv)), frac(&d2(&vv, &r)));
    let ap: Pt = (&vv.0 + &ta * (&p.0 - &vv.0), &vv.1 + &ta * (&p.1 - &vv.1));
    let bp: Pt = (&vv.0 + &tb * (&r.0 - &vv.0), &vv.1 + &tb * (&r.1 - &vv.1));
    // exact rational lower bound for g: g_lo rounded down to 1e-6 minus 1e-6
    let gq = rat((g_lo * 1e6).floor() as i64 - 1, 1_000_000);
    let ab2 = d2(&ap, &bp);
    let arc_max2 = d2(&ap, &vv).max(ab2.clone());
    let ok = on_seg(&ap, &p, &vv) && on_seg(&bp, &vv, &r) && ab2 < &gq * &gq && &ab2 < lo2 && &arc_max2 < lo2;
    if !ok { println!("pair that does not count: skipped (exact checks failed at vertex {k})"); return None; }
    println!("pair that does not count at the sharpest convex vertex {k} = ({}, {}) (interior angle {:.3} deg, floating point, chosen only):",
        vv.0, vv.1, ang.to_degrees());
    println!("  a' = ({}, {}), b' = ({}, {}); |a'b'|^2 = {} (|a'b'| in [{:.9}, {:.9}] < {} <= g_lo, exact)",
        ap.0, ap.1, bp.0, bp.1, ab2, f(&sqrt_down(&ab2)), f(&doorways::exact::sqrt_up(&ab2)), gq);
    println!("  short arc a' -> v -> b': |a'v|^2 = {}, max = {} < rho_lo^2 = {:.9} (exact): true", d2(&ap, &vv), arc_max2, f(lo2));
    println!("  reach(a',b') <= {:.9} < rho_lo = {:.9}: arc inside the closed disc of radius rho about a', pair NOT admissible",
        f(&doorways::exact::sqrt_up(&arc_max2)), f(rho_lo));
    Some((ap, bp, vv))
}

fn seg_d2(p: (f64, f64), a: (f64, f64), b: (f64, f64)) -> f64 {
    let (ux, uy) = (b.0 - a.0, b.1 - a.1);
    let t = (((p.0 - a.0) * ux + (p.1 - a.1) * uy) / (ux * ux + uy * uy)).clamp(0.0, 1.0);
    let (dx, dy) = (p.0 - a.0 - t * ux, p.1 - a.1 - t * uy);
    dx * dx + dy * dy
}

/// Floating-point proposal of a deepest point: nested 101 x 101 grids, each 1/10 the size of the last.
fn deep_centre_f(vf: &[(f64, f64)]) -> (f64, f64) {
    let n = vf.len();
    let depth = |p: (f64, f64)| {
        let mut ins = false;
        for i in 0..n {
            let (a, b) = (vf[i], vf[(i + 1) % n]);
            if (a.1 > p.1) != (b.1 > p.1) && p.0 < a.0 + (p.1 - a.1) * (b.0 - a.0) / (b.1 - a.1) { ins = !ins; }
        }
        if !ins { return -1.0; }
        (0..n).map(|i| seg_d2(p, vf[i], vf[(i + 1) % n])).fold(f64::MAX, f64::min)
    };
    let (minx, maxx) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.0), m.1.max(p.0)));
    let (miny, maxy) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
    let (mut c, mut h) = (((minx + maxx) / 2.0, (miny + maxy) / 2.0), (maxx - minx).max(maxy - miny) / 2.0);
    for _ in 0..8 {
        let mut best = (-2.0, c);
        for i in 0..=100 {
            for j in 0..=100 {
                let p = (c.0 + h * (i as f64 / 50.0 - 1.0), c.1 + h * (j as f64 / 50.0 - 1.0));
                let d = depth(p);
                if d > best.0 { best = (d, p); }
            }
        }
        c = best.1;
        h /= 10.0;
    }
    c
}
