//! Attack on "S >= c g_mid": designed polygon families, evaluated with PROVED enclosures.
//!
//!   reach_a(a, b) = min over the two arcs A from a to b of max_{x in A} |x - a|     (gapx.rs)
//!   reach_m(a, b) = min over the two arcs of max_{x in A} |x - m|, m = (a + b) / 2  (gapmid.rs)
//!   g     = inf { |a - b| : reach_a >= rho },   g_mid = inf { |a - b| : reach_m >= rho }.
//!
//! The two enclosures are copies of the branch and bounds of gapx.rs and gapmid.rs (same
//! closing rules FAR / SHORT, same exact upper-bound pair check), unified with a `Mode`.
//! S: exact::inscribed_squares (S exact only if no sliding family is reported; else lower bound).
//! rho: exact::enclose_rho.  Floating point only proposes pairs; every number in a ROW line is
//! a proved enclosure or exact.
//!
//!   midattack validate
//!   midattack gen FAMILY            prints name|polygon lines (rational)
//!   midattack eval FILE [threads]   one block + ROW line per polygon
//!   midattack scan FILE [threads]   FLOATING POINT, UNCONFIRMED proposals only (design aid)
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_poly, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn d2(a: &Pt, b: &Pt) -> Q { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt {
    let n = v.len();
    let (p, r) = (&v[e], &v[(e + 1) % n]);
    (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1))
}
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }

#[derive(Clone, Copy, PartialEq)]
enum Mode { A, M }

fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

/// reach^2 exactly (mode A: from a, endpoint term |a-b|^2; mode M: from m, endpoint term |a-b|^2/4).
fn reach2(v: &[Pt], mode: Mode, i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (point(v, i, s), point(v, j, t));
    let ab = d2(&a, &b);
    let (c, h) = match mode { Mode::A => (a.clone(), ab.clone()), Mode::M => (mid(&a, &b), &ab / q(4)) };
    if i == j { return h; }
    let (fw, bw) = arc_maxima(v, i, j, &c);
    fw.max(h.clone()).min(bw.max(h))
}

enum Outcome { Proved(u64), Better(usize, Q, usize, Q), Stuck(String) }

fn lower(v: &[Pt], mode: Mode, g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = q(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Outcome::Stuck(format!("more than {max_cells} cells")); }
        let (a0, a1, b0, b1) = (point(v, i, &s0), point(v, i, &s1), point(v, j, &t0), point(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= g_lo2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (point(v, i, &sm), point(v, j, &tm));
        let da2 = d2(&a0, &a1) / q(4);
        let db2 = d2(&b0, &b1) / q(4);
        let (da, db) = (sqrt_up(&da2), sqrt_up(&db2));
        let ab2 = d2(&ac, &bc);
        let (fw, bw, end_up, mv) = match mode {
            // |x - a| <= |x - a_c| + da; endpoint b: |b - a| <= |b_c - a_c| + da + db
            Mode::A => { let (fw, bw) = arc_maxima(v, i, j, &ac); (fw, bw, sqrt_up(&ab2) + &db, da.clone()) }
            // m moves by at most dm = (da + db)/2; |a - b|/2 <= |a_c - b_c|/2 + dm
            Mode::M => { let dm = (&da + &db) / &two; let (fw, bw) = arc_maxima(v, i, j, &mid(&ac, &bc)); (fw, bw, sqrt_up(&ab2) / &two + &dm, dm) }
        };
        if sqrt_up(&fw).max(end_up.clone()) + &mv < *rho_lo { continue }
        if sqrt_up(&bw).max(end_up) + &mv < *rho_lo { continue }
        if depth >= 70 {
            let h = if mode == Mode::A { ab2.clone() } else { &ab2 / q(4) };
            let r2 = fw.max(h.clone()).min(bw.max(h));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm); }
            return Outcome::Stuck(format!("cell ({i},{j}) undecided at depth {depth}: |a-b| ~ {:.9}, reach ~ {:.9}", f(&ab2).sqrt(), f(&r2).sqrt()));
        }
        if da2 >= db2 {
            stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1));
            stack.push((i, sm, s1, j, t0, t1, depth + 1));
        } else {
            stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1));
            stack.push((i, s0, s1, j, tm, t1, depth + 1));
        }
    }
    Outcome::Proved(cells)
}

/// FLOATING POINT proposal: grid + local refinement; returns exact dyadic parameters.
fn propose(v: &[Pt], mode: Mode, r: f64, per_edge: usize) -> Option<(f64, usize, Q, usize, Q)> {
    let n = v.len();
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let pt = |e: usize, t: f64| { let (p, r) = (vf[e], vf[(e + 1) % n]); (p.0 + t * (r.0 - p.0), p.1 + t * (r.1 - p.1)) };
    let dd = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
    let reach = |i: usize, s: f64, j: usize, t: f64| -> (f64, f64) {
        let (a, b) = (pt(i, s), pt(j, t));
        let d = dd(a, b);
        let (c, h) = match mode { Mode::A => (a, d), Mode::M => (((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0), d / 2.0) };
        let (mut fw, mut bw) = (h, h);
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
    let ex = |x: f64| Q::from_float(x).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one());
    Some((bd, i, ex(s), j, ex(t)))
}

struct Width { lo: Q, hi: Q, pair: (usize, Q, usize, Q) }

fn enclose(v: &[Pt], mode: Mode, rho_lo: &Q, rho_hi: &Q, eps: &Q) -> Result<Width, String> {
    let rho_hi2 = rho_hi * rho_hi;
    let mut got = None;
    for k in 0..6 {
        let r = f(rho_hi) * (1.0 + 1e-9 * 10f64.powi(k));
        if let Some((_, i, s, j, t)) = propose(v, mode, r, 64) {
            if reach2(v, mode, i, &s, j, &t) >= rho_hi2 && point(v, i, &s) != point(v, j, &t) { got = Some((i, s, j, t)); break }
        }
    }
    let (mut ei, mut s, mut ej, mut t) = got.ok_or("no certified upper-bound pair")?;
    let cap = match mode { Mode::A => rho_lo.clone(), Mode::M => q(2) * rho_lo };
    for _round in 0..400 {
        let g_hi2 = d2(&point(v, ei, &s), &point(v, ej, &t));
        let g_lo = ((Q::one() - eps) * sqrt_down(&g_hi2)).min((Q::one() - eps) * &cap);
        match lower(v, mode, &g_lo, rho_lo, &rho_hi2, &g_hi2, 300_000_000) {
            Outcome::Proved(_) => return Ok(Width { lo: g_lo, hi: sqrt_up(&g_hi2), pair: (ei, s, ej, t) }),
            Outcome::Better(i2, s2, j2, t2) => { ei = i2; s = s2; ej = j2; t = t2; }
            Outcome::Stuck(w) => return Err(format!("lower bound NOT proved: {w}")),
        }
    }
    Err("kept finding better pairs".into())
}

struct Row { name: String, n: usize, nsq: usize, fam: usize, s2: Q, rho: (Q, Q), g: Result<Width, String>, gm: Result<Width, String> }

fn eval(name: &str, v: &[Pt], eps: &Q, rho_eps: &Q) -> Result<Row, String> {
    if !is_simple(v) { return Err("NOT SIMPLE".into()); }
    let sq = inscribed_squares(v);
    let s2 = sq.squares.first().map(|s| s.side2.clone()).unwrap_or_else(Q::zero);
    let lo2 = enclose_rho(v, rho_eps, 80_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + rho_eps);
    let g = enclose(v, Mode::A, &rho_lo, &rho_hi, eps);
    let gm = enclose(v, Mode::M, &rho_lo, &rho_hi, eps);
    Ok(Row { name: name.into(), n: v.len(), nsq: sq.squares.len(), fam: sq.families.len(), s2, rho: (rho_lo, rho_hi), g, gm })
}

fn fmt_row(r: &Row, v: &[Pt]) -> String {
    let (sl, sh) = (sqrt_down(&r.s2), sqrt_up(&r.s2));
    let mut out = format!("{}: n {}  squares {}  families {}  S {:.9}{}\n", r.name, r.n, r.nsq, r.fam, f(&r.s2).sqrt(), if r.fam > 0 { " (LOWER BOUND ONLY: sliding families)" } else { " (list complete)" });
    out += &format!("  rho in [{:.9}, {:.9}] PROVED\n", f(&r.rho.0), f(&r.rho.1));
    let w = |x: &Result<Width, String>, nm: &str, mode: Mode| -> String { match x {
        Ok(w) => { let (i, s, j, t) = &w.pair; let (a, b) = (point(v, *i, s), point(v, *j, t));
            format!("  {nm} in [{:.9}, {:.9}] PROVED   pair a=({:.4},{:.4}) e{i}  b=({:.4},{:.4}) e{j}  reach {:.6}\n", f(&w.lo), f(&w.hi), f(&a.0), f(&a.1), f(&b.0), f(&b.1), f(&reach2(v, mode, *i, s, *j, t)).sqrt()) }
        Err(e) => format!("  {nm}: NOT PROVED ({e})\n") } };
    out += &w(&r.g, "g    ", Mode::A);
    out += &w(&r.gm, "g_mid", Mode::M);
    let col = |x: &Result<Width, String>| match x { Ok(w) => (format!("{:.9}\t{:.9}", f(&w.lo), f(&w.hi)), format!("{:.6}\t{:.6}", f(&(&sl / &w.hi)), if r.fam > 0 { "inf".to_string() } else { format!("{:.6}", f(&(&sh / &w.lo))) })), Err(_) => ("NA\tNA".into(), "NA\tNA".into()) };
    let (gc, gr) = col(&r.g);
    let (mc, mr) = col(&r.gm);
    let mid_lt_g = match (&r.g, &r.gm) { (Ok(a), Ok(b)) => if b.hi < a.lo { "gmid<g PROVED" } else if b.lo >= a.hi { "gmid>=g PROVED" } else { "order undecided" }, _ => "NA" };
    out += &format!("  S/g in [{gr}]   S/g_mid in [{mr}]   {mid_lt_g}\n").replace('\t', ", ");
    out += &format!("ROW\t{}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{:.9}\t{gc}\t{mc}\t{gr}\t{mr}\t{mid_lt_g}\n", r.name, r.n, r.nsq, r.fam, f(&r.s2).sqrt(), f(&r.rho.0), f(&r.rho.1));
    out
}

fn validate() {
    use doorways::selfcheck::{poly, rat, Checks, DUMBBELL, TRI345};
    let mut c = Checks::new("midattack");
    c.library();
    let (eps, re) = (rat(1, 1000), rat(1, 100000));
    let inside = |w: &Result<Width, String>, x: &Q| match w { Ok(w) => w.lo <= *x && *x <= w.hi && f(&(&w.hi - &w.lo)) < 0.004, Err(_) => false };
    let show = |w: &Result<Width, String>| match w { Ok(w) => format!("[{:.6}, {:.6}]", f(&w.lo), f(&w.hi)), Err(e) => format!("error {e}") };
    let cases: Vec<(&str, &str, Q, Option<Q>, Option<Q>)> = vec![
        ("triangle 3-4-5 (rho 1, g 3/5, g_mid 2/3)", TRI345, rat(1, 1), Some(rat(3, 5)), Some(rat(2, 3))),
        ("dumbbell (rho 2, g 1, g_mid 1)", DUMBBELL, rat(2, 1), Some(rat(1, 1)), Some(rat(1, 1))),
        ("square 2x2 (rho 1, g_mid 2)", "0,0;2,0;2,2;0,2", rat(1, 1), None, Some(rat(2, 1))),
    ];
    for (nm, txt, rho, g, gm) in cases {
        let v = poly(txt);
        match eval(nm, &v, &eps, &re) {
            Ok(r) => {
                let ok = r.rho.0 <= rho && rho <= r.rho.1 && g.as_ref().map_or(true, |g| inside(&r.g, g)) && gm.as_ref().map_or(true, |g| inside(&r.gm, g));
                c.case(nm, "rho, g, g_mid inside the enclosures (width < 0.004)", &format!("rho [{:.6},{:.6}] g {} g_mid {}", f(&r.rho.0), f(&r.rho.1), show(&r.g), show(&r.gm)), ok);
            }
            Err(e) => c.case(nm, "enclosures", &format!("error {e}"), false),
        }
    }
    let p100 = poly(P100);
    match eval("P(100)", &p100, &eps, &re) {
        Ok(r) => {
            let (g, gm) = (r.g.as_ref().ok(), r.gm.as_ref().ok());
            let ok = r.nsq == 1 && r.fam == 0 && (f(&r.s2).sqrt() - 31.469394).abs() < 1e-6
                && g.map_or(false, |w| f(&w.lo) >= 1.2311 - 1e-4 && f(&w.hi) <= 1.2435 + 1e-4)
                && gm.map_or(false, |w| f(&w.lo) >= 1.2423 - 1e-4 && f(&w.hi) <= 1.2435 + 1e-4);
            c.case("P(100) (gapx/gapmid/armtest: S 31.469394, g [1.2311,1.2435], g_mid [1.2423,1.2435])", "enclosures inside the known ones (+-1e-4)", &format!("{} squares S {:.6}, g {}, g_mid {}", r.nsq, f(&r.s2).sqrt(), show(&r.g), show(&r.gm)), ok);
        }
        Err(e) => c.case("P(100)", "values", &format!("error {e}"), false),
    }
    // exact reach checks: 2x2 square, a=(1,0), b=(1,2): from m=(1,1) reach^2 = 2; from a reach^2 = 5
    let sq = poly("0,0;2,0;2,2;0,2");
    c.eq("reach_m^2 of (1,0),(1,2) on the 2x2 square", rat(2, 1), reach2(&sq, Mode::M, 0, &rat(1, 2), 2, &rat(1, 2)));
    c.eq("reach_a^2 of (1,0),(1,2) on the 2x2 square", rat(5, 1), reach2(&sq, Mode::A, 0, &rat(1, 2), 2, &rat(1, 2)));
    print!("{}", c.finish());
}

const P100: &str = "-800,3;-3,-3;-597,-1;-602,-599;4,-602;3,-16;7,-701;608,-798;605,1;9,0;0,9;4,601;-708,601";

// ------------------------------------------------------------------ designs

/// Hub polygon P with separate sizes for its three lobes: SW (ms), SE (me), N (mn).  With
/// ms = me = mn = m this is paloviita_P(m) exactly.
fn hub(ms: &Q, me: &Q, mn: &Q) -> Vec<Pt> {
    let p = |x: Q, y: Q| (x, y);
    vec![
        p(-q(8) * mn, q(3)), p(q(-3), q(-3)), p(-q(6) * ms + q(3), q(-1)), p(-q(6) * ms - q(2), -q(6) * ms + q(1)), p(q(4), -q(6) * ms - q(2)),
        p(q(3), q(-16)), p(q(7), -q(7) * me - q(1)), p(q(6) * me + q(8), -q(8) * me + q(2)), p(q(6) * me + q(5), q(1)), p(q(9), q(0)),
        p(q(0), q(9)), p(q(4), q(6) * mn + q(1)), p(-q(7) * mn - q(8), q(6) * mn + q(1)),
    ]
}

fn show(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }

fn generate(which: &str) -> Result<(), String> {
    let qq = |n: i64, d: i64| Q::new(n.into(), d.into());
    match which {
        // lobes scaled: big lobe at m = M, the two others at m = M * k / 100
        "lobes" => for big in ["s", "e", "n"] { for k in [100, 80, 60, 50, 40, 35, 30, 25, 20] {
            let mb = q(100); let ms = &mb * qq(k, 100);
            let (a, b, c) = match big { "s" => (mb.clone(), ms.clone(), ms.clone()), "e" => (ms.clone(), mb.clone(), ms.clone()), _ => (ms.clone(), ms.clone(), mb.clone()) };
            println!("lobes_{big}_{k}|{}", show(&hub(&a, &b, &c)));
        }},
        // near-circle 64-gon of radius R = 1000 (rational points, rounded) with k inward slits of
        // length L/1000 * R and width 2 at the mouth, tip width 0
        "slit" => for k in [1usize, 2, 3, 4] { for l in [100i64, 300, 500, 600, 700] {
            let n = 64usize; let mut v = Vec::new();
            for i in 0..n { let t = std::f64::consts::TAU * (i as f64 + 0.5) / n as f64;
                v.push((q((1000.0 * t.cos()).round() as i64), q((1000.0 * t.sin()).round() as i64)));
                for j in 0..k { if i == (j * n / k + n / 8 + 1) % n {
                    let tt = std::f64::consts::TAU * (i as f64 + 1.0) / n as f64; let (c, sn) = (tt.cos(), tt.sin());
                    let r0 = 1000.0 * (std::f64::consts::PI / n as f64).cos();
                    let pt = |r: f64, off: f64| (q((r * c - off * sn).round() as i64), q((r * sn + off * c).round() as i64));
                    v.push(pt(r0, -1.0)); v.push(pt(r0 - l as f64, 0.0)); v.push(pt(r0, 1.0)); } } }
            println!("slit_k{k}_L{l}|{}", show(&v));
        }},
        _ => {
            // fine family "big:mb:num/den,..." handled by caller via arguments
            let parts: Vec<&str> = which.split(':').collect();
            if parts.len() == 3 {
                let mb: i64 = parts[1].parse().map_err(|_| "mb")?;
                for fr in parts[2].split(',') {
                    let k = doorways::exact::parse_q(fr)?;
                    let mbq = q(mb); let ms = &mbq * &k;
                    let (a, b, c) = match parts[0] { "s" => (mbq.clone(), ms.clone(), ms.clone()), "e" => (ms.clone(), mbq.clone(), ms.clone()), _ => (ms.clone(), ms.clone(), mbq.clone()) };
                    println!("lobes_{}_{mb}_{}|{}", parts[0], fr.replace('/', "o"), show(&hub(&a, &b, &c)));
                }
            } else { return Err(format!("unknown family {which}")); }
        }
    }
    Ok(())
}

fn read_lines(path: &str) -> Result<Vec<(String, Vec<Pt>)>, String> {
    let body = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    body.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).map(|l| {
        let (n, p) = l.split_once('|').ok_or("line without |")?; Ok((n.to_string(), parse_poly(p)?)) }).collect()
}

fn par<F: Fn(&str, &[Pt]) -> String + Sync>(items: &[(String, Vec<Pt>)], threads: usize, job: F) {
    let next = AtomicUsize::new(0);
    let outs: Mutex<Vec<Option<String>>> = Mutex::new(vec![None; items.len()]);
    std::thread::scope(|sc| { for _ in 0..threads { sc.spawn(|| loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= items.len() { break }
        let s = job(&items[k].0, &items[k].1);
        eprint!("{s}");
        outs.lock().unwrap()[k] = Some(s);
    }); } });
    for s in outs.into_inner().unwrap().into_iter().flatten() { print!("{s}"); }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let threads = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(16);
    match a.first().map(|s| s.as_str()) {
        Some("validate") => validate(),
        Some("gen") => if let Err(e) = generate(&a[1]) { println!("ERROR {e}"); std::process::exit(1) },
        Some("eval") => {
            validate();
            let items = read_lines(&a[1]).unwrap_or_else(|e| { println!("ERROR {e}"); std::process::exit(1) });
            let re = std::env::var("MIDATTACK_RHOEPS").ok().and_then(|x| doorways::exact::parse_q(&x).ok()).unwrap_or(Q::new(1.into(), 100000.into()));
            let eps = Q::new(1.into(), 1000.into());
            println!("eval: rho-eps {re}, eps {eps}");
            par(&items, threads, |nm, v| match eval(nm, v, &eps, &re) { Ok(r) => fmt_row(&r, v), Err(e) => format!("{nm}: ERROR {e}\nROW\t{nm}\tERROR {e}\n") });
        }
        Some("scan") => {
            println!("# FLOATING POINT, UNCONFIRMED: proposals only (rho float from enclose_rho with eps 1/1000)");
            let items = read_lines(&a[1]).unwrap_or_else(|e| { println!("ERROR {e}"); std::process::exit(1) });
            par(&items, threads, |nm, v| {
                if !is_simple(v) { return format!("{nm}\tNOT SIMPLE\n") }
                let sq = inscribed_squares(v);
                let s = sq.squares.first().map(|s| f(&s.side2).sqrt()).unwrap_or(0.0);
                let rho = match enclose_rho(v, &Q::new(1.into(), 1000.into()), 80_000_000) { Ok(x) => f(&x).sqrt(), Err(e) => return format!("{nm}\trho error {e}\n") };
                let g = propose(v, Mode::A, rho, 48).map(|x| x.0).unwrap_or(f64::NAN);
                let gm = propose(v, Mode::M, rho, 48).map(|x| x.0).unwrap_or(f64::NAN);
                format!("{nm}\tsq {} fam {}\tS {s:.4}\trho {rho:.4}\tg~ {g:.4}\tgmid~ {gm:.4}\tS/gmid~ {:.4}  (float, unconfirmed)\n", sq.squares.len(), sq.families.len(), s / gm)
            });
        }
        Some("descend") => descend(&a[1], threads, a.get(3).and_then(|x| x.parse().ok()).unwrap_or(600)),
        Some("search") => search(a[1].parse().unwrap_or(1), threads, a.get(3).and_then(|x| x.parse().ok()).unwrap_or(600)),
        _ => println!("usage: midattack validate | gen FAMILY | eval FILE [threads] | scan FILE [threads]"),
    }
}

// ------------------------------------------------------------------ randomized search (FLOATING POINT objective)
// Objective floating point (proposals only); qualifying constraints exact: simple (exact),
// rho from the exact enclosure, S exact with complete list (no sliding families).
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn int(&mut self, lo: i64, hi: i64) -> i64 { lo + (self.next() % ((hi - lo + 1) as u64)) as i64 } }

fn objective(v: &[Pt]) -> Option<(f64, f64, f64, f64, f64)> {
    if !is_simple(v) { return None }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() { return None }
    let s = f(&sq.squares.first()?.side2).sqrt();
    let rho = f(&enclose_rho(v, &Q::new(1.into(), 2000.into()), 3_000_000).ok()?).sqrt();
    let g = propose(v, Mode::A, rho * 1.001, 24)?.0;
    let gm = propose(v, Mode::M, rho * 1.001, 24)?.0;
    Some((s / gm, s, rho, g, gm))
}

fn search(seed: u64, threads: usize, secs: u64) {
    println!("# search: FLOATING POINT objective S/g_mid and g_mid/g, UNCONFIRMED; candidates must be certified with eval");
    let start = std::time::Instant::now();
    let best: Mutex<Vec<(f64, String)>> = Mutex::new(Vec::new());
    let bestb: Mutex<Vec<(f64, String)>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| { for th in 0..threads { let (best, bestb) = (&best, &bestb); sc.spawn(move || {
        let mut r = Rng(seed * 7919 + th as u64 * 104729 + 1);
        while start.elapsed().as_secs() < secs {
            let n = r.int(5, 11) as usize;
            let mut ang: Vec<f64> = (0..n).map(|_| r.int(0, 10000) as f64 / 10000.0 * std::f64::consts::TAU).collect();
            ang.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let mut v: Vec<Pt> = ang.iter().map(|t| { let rad = r.int(20, 100) as f64; (q((rad * t.cos()).round() as i64), q((rad * t.sin()).round() as i64)) }).collect();
            let Some(mut cur) = objective(&v) else { continue };
            let target_b = th % 2 == 1; // odd threads: minimise g_mid / g; even: minimise S / g_mid
            let key = |o: &(f64, f64, f64, f64, f64)| if target_b { o.4 / o.3 } else { o.0 };
            for _ in 0..300 {
                if start.elapsed().as_secs() >= secs { break }
                let mut w = v.clone();
                let k = r.int(0, w.len() as i64 - 1) as usize;
                let step = if r.int(0, 1) == 0 { 2 } else { 10 };
                match r.int(0, 9) {
                    0 if w.len() < 14 => { let k2 = (k + 1) % w.len(); let m = ((&w[k].0 + &w[k2].0) / q(2) + q(r.int(-step, step)), (&w[k].1 + &w[k2].1) / q(2) + q(r.int(-step, step))); w.insert(k + 1, m); }
                    1 if w.len() > 4 => { w.remove(k); }
                    _ => { w[k].0 += q(r.int(-step, step)); w[k].1 += q(r.int(-step, step)); }
                }
                if let Some(o) = objective(&w) { if key(&o) <= key(&cur) { cur = o; v = w; } }
            }
            let line = format!("{:.5}\tS {:.4} rho {:.4} g~ {:.4} gmid~ {:.4} S/gmid~ {:.4} gmid/g~ {:.4}\t{}", key(&cur), cur.1, cur.2, cur.3, cur.4, cur.0, cur.4 / cur.3, show(&v));
            let tgt = if target_b { bestb } else { best };
            let mut b = tgt.lock().unwrap(); b.push((key(&cur), line)); b.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); b.truncate(8);
        }
    }); } });
    println!("## min S/g_mid (float, unconfirmed)"); for (_, l) in best.into_inner().unwrap() { println!("{l}"); }
    println!("## min g_mid/g (float, unconfirmed)"); for (_, l) in bestb.into_inner().unwrap() { println!("{l}"); }
}

// ------------------------------------------------------------------ descent from given polygons (FLOATING POINT objective)
// constraints exact: simple, complete list of squares (no families), rho from the exact enclosure.
fn objective2(v: &[Pt]) -> Option<(f64, f64, f64, f64)> {
    if !is_simple(v) { return None }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() { return None }
    let s = f(&sq.squares.first()?.side2).sqrt();
    let rho = f(&enclose_rho(v, &Q::new(1.into(), 2000.into()), 3_000_000).ok()?).sqrt();
    let gm = propose(v, Mode::M, rho * 1.001, 32)?.0;
    Some((s / gm, s, rho, gm))
}

fn descend(path: &str, threads: usize, secs: u64) {
    println!("# descend: FLOATING POINT objective S/g_mid (proposal for g_mid), UNCONFIRMED");
    let items = read_lines(path).unwrap_or_else(|e| { println!("ERROR {e}"); std::process::exit(1) });
    let start = std::time::Instant::now();
    let res: Mutex<Vec<String>> = Mutex::new(Vec::new());
    std::thread::scope(|sc| { for th in 0..threads { let (items, res) = (&items, &res); sc.spawn(move || {
        let (name, v0) = &items[th % items.len()];
        let mut r = Rng(th as u64 * 2654435761 + 17);
        let Some(mut cur) = objective2(v0) else { res.lock().unwrap().push(format!("{name}\tstart fails constraints")); return };
        let first = cur;
        let mut v = v0.clone();
        let diam = v.iter().map(|p| f(&p.0).abs().max(f(&p.1).abs())).fold(0.0, f64::max);
        while start.elapsed().as_secs() < secs {
            let mut w = v.clone();
            let k = r.int(0, w.len() as i64 - 1) as usize;
            let scale = [1.0, diam / 300.0, diam / 30.0, diam / 6.0][r.int(0, 3) as usize].max(1.0) as i64;
            match r.int(0, 9) {
                0 => { // scale a contiguous run about the origin (shrink/grow a lobe)
                    let len = r.int(1, 5) as usize; let fac = Q::new(r.int(80, 120).into(), 100.into());
                    for j in 0..len { let i = (k + j) % w.len(); w[i] = (&w[i].0 * &fac, &w[i].1 * &fac); } }
                1 if w.len() < 24 => { let k2 = (k + 1) % w.len(); let m = ((&w[k].0 + &w[k2].0) / q(2) + q(r.int(-scale, scale)), (&w[k].1 + &w[k2].1) / q(2) + q(r.int(-scale, scale))); w.insert(k + 1, m); }
                2 if w.len() > 5 => { w.remove(k); }
                _ => { w[k].0 += q(r.int(-scale, scale)); w[k].1 += q(r.int(-scale, scale)); }
            }
            if let Some(o) = objective2(&w) { if o.0 <= cur.0 { cur = o; v = w; } }
        }
        let line = format!("{:.5}\t{name}_t{th}\tstart S/gmid~ {:.4}\tS {:.4} rho {:.4} gmid~ {:.4}  (float, unconfirmed)\t{}", cur.0, first.0, cur.1, cur.2, cur.3, show(&v));
        println!("{line}"); { use std::io::Write; std::io::stdout().flush().ok(); }
        res.lock().unwrap().push(line);
    }); } });
    println!("## sorted");
    let mut r = res.into_inner().unwrap(); r.sort(); for l in r { println!("{l}"); }
}
