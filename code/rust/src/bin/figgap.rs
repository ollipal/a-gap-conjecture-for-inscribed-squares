//! The README figure: inradius rho, gap g and the largest inscribed square of one polygon.
//!
//!   figgap [OUT.svg]        (default ../paper/src/figures/gap.svg)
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
    let out = std::env::args().nth(1).unwrap_or_else(|| "../paper/src/figures/gap.svg".into());
    let v = parse_poly(POLY).expect("polygon");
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
    println!("polygon {POLY}: {n} vertices, simple, no two sides parallel, no right angle (exact)");

    let sq = inscribed_squares(&v);
    assert!(sq.families.is_empty(), "one-parameter family of squares");
    println!("inscribed squares: {} (complete list, no family)", sq.squares.len());
    let big = sq.squares.first().expect("a square").clone();
    let (s_lo, s_hi) = (sqrt_down(&big.side2), doorways::exact::sqrt_up(&big.side2));
    println!("largest square: side^2 = {}  S in [{:.9}, {:.9}]  corners {:?}", big.side2, f(&s_lo), f(&s_hi),
        big.corners.iter().map(|p| (f(&p.0), f(&p.1))).collect::<Vec<_>>());

    let eps = rat(1, 100000);
    let lo2 = enclose_rho(&v, &eps, 40_000_000).expect("rho");
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = doorways::exact::sqrt_up(&lo2) * (Q::one() + &eps);
    println!("rho in [{:.9}, {:.9}] (PROVED)", f(&rho_lo), f(&rho_hi));
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let (cen, d2c) = witness_depth(&v, &v, &(&lo2 * (Q::one() - rat(1, 10000))), &vf).expect("centre");
    assert!(inside(&v, &cen) && bd2(&v, &cen) == d2c);
    let r_draw = sqrt_down(&d2c);
    println!("disc centre ({}, {}) exact depth^2 = {} (>= rho_lo^2 (1 - 1e-4), checked); drawn radius {:.9}", cen.0, cen.1, d2c, f(&r_draw));

    // g from gapx
    let exe = std::env::current_exe().unwrap().with_file_name("gapx");
    let o = std::process::Command::new(&exe).args([POLY, "--name", "figgap", "--eps", "1/100000"]).output().expect("run gapx");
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
    assert!(g_hi + 1e-6 < f(&rho_lo), "g < rho not clear");
    println!("S >= g: {s_ok} (S_lo - g_hi = {:.6}); g < rho (rho_lo - g_hi = {:.6})", f(&s_lo) - g_hi, f(&rho_lo) - g_hi);
    println!("CAPTION rho ≈ {:.3}, g ≈ {:.3}, S ≈ {:.3}", f(&rho_lo), (g_lo + g_hi) / 2.0, f(&s_lo));

    // a pair that does not count: a' on (18,1)-(21,6), b' on (21,6)-(17,12), near v = (21,6)
    let ap: Pt = (rat(207, 10), rat(11, 2)); // v - (1/10)(3,5)
    let bp: Pt = (rat(103, 5), rat(33, 5)); // v + (1/10)(-4,6)
    let vv: Pt = (rat(21, 1), rat(6, 1));
    let d2 = |p: &Pt, q: &Pt| { let (dx, dy) = (&p.0 - &q.0, &p.1 - &q.1); &dx * &dx + &dy * &dy };
    let on_seg = |p: &Pt, s0: &Pt, s1: &Pt| {
        let cr = (&s1.0 - &s0.0) * (&p.1 - &s0.1) - (&s1.1 - &s0.1) * (&p.0 - &s0.0);
        let t = ((&p.0 - &s0.0) * (&s1.0 - &s0.0) + (&p.1 - &s0.1) * (&s1.1 - &s0.1)) / d2(s0, s1);
        cr == Q::from_integer(0.into()) && t > Q::from_integer(0.into()) && t < Q::one()
    };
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

    // ---------------------------------------------------------------- SVG
    let (minx, maxx) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.0), m.1.max(p.0)));
    let (miny, maxy) = vf.iter().fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
    let k = 40.0;
    let pad = 30.0;
    let rho_f = f(&rho_lo);
    // room for the dashed disc around a
    let (x0, x1) = (minx.min(a.0 - rho_f), maxx.max(a.0 + rho_f).max(20.7 + rho_f));
    let (y0, y1) = (miny.min(a.1 - rho_f).min(5.5 - rho_f), maxy.max(a.1 + rho_f).max(5.5 + rho_f));
    let legend_h = 40.0;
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
    let (lx, ly) = (sx + (qx - sx) * 0.28, sy + (qy - sy) * 0.28);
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
    let (apf, bpf) = ((f(&ap.0), f(&ap.1)), (f(&bp.0), f(&bp.1)));
    writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="{:.2}" fill="none" stroke="#777" stroke-width="1.3" stroke-dasharray="4 4"/>"##, tx(apf.0), ty(apf.1), rho_f * k).unwrap();
    writeln!(s, r##"<line x1="{:.2}" y1="{:.2}" x2="{:.2}" y2="{:.2}" stroke="#555" stroke-width="3"/>"##, tx(apf.0), ty(apf.1), tx(bpf.0), ty(bpf.1)).unwrap();
    for (p, name, dx) in [(apf, "a′", 14.0), (bpf, "b′", -14.0)] {
        writeln!(s, r##"<circle cx="{:.2}" cy="{:.2}" r="3.5" fill="#555"/><text x="{:.2}" y="{:.2}" font-size="15" font-style="italic" fill="#555" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0), ty(p.1), tx(p.0) + dx, ty(p.1) + if dx > 0.0 { 8.0 } else { -8.0 }).unwrap();
    }
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="15" fill="#555">does not count</text>"##, tx(21.0) + 16.0, ty(6.0) + 5.0).unwrap();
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
    for (p, name, dy) in [(a, "a", -0.45), (b, "b", 0.45)] {
        writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="18" font-style="italic" fill="#d62f2f" text-anchor="middle" dominant-baseline="middle">{name}</text>"##, tx(p.0 - 0.35), ty(p.1 + dy)).unwrap();
    }
    writeln!(s, r##"<text x="{:.2}" y="{:.2}" font-size="20" font-style="italic" font-weight="bold" fill="#d62f2f" text-anchor="end" dominant-baseline="middle" paint-order="stroke" stroke="white" stroke-width="4">g ≈ 2</text>"##, tx(mx) - 12.0, ty(my)).unwrap();
    // legend
    let ly0 = ht - pad * 0.5 - 8.0;
    let items = [("#2f6fd6", format!("largest disc, radius ρ ≈ {:.3}", rho_f)), ("#d62f2f", format!("gap g ≈ {:.3}", (g_lo + g_hi) / 2.0)), ("#1f7a3a", format!("largest square, side S ≈ {:.3}", f(&s_lo))), ("#777", "pair that does not count".to_string())];
    let mut lx0 = pad;
    for (col, txt) in items {
        writeln!(s, r##"<rect x="{lx0:.1}" y="{:.1}" width="14" height="14" fill="{col}"/><text x="{:.1}" y="{:.1}" font-size="15" fill="#333" dominant-baseline="middle">{txt}</text>"##, ly0 - 7.0, lx0 + 20.0, ly0).unwrap();
        lx0 += 20.0 + txt.chars().count() as f64 * 7.6 + 24.0;
    }
    writeln!(s, "</svg>").unwrap();
    std::fs::write(&out, s).expect("write svg");
    println!("wrote {out}");
}
