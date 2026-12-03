//! refratio: proved enclosure of S / M, M = min(sqrt2 rho, g_mid), from certified enclosures.
//!
//! EXACT integer arithmetic (num-bigint) on the decimal numbers printed by the certifying
//! programs, with outward rounding:
//!   S is printed to nine decimals and is taken with an error of at most 1e-9;
//!   rho in [rho_lo, rho_hi], g_mid in [G_lo, G_hi]; 1.414213562 < sqrt2 < 1.414213563.
//!   lower end of S/M = (S - 1e-9) / min(1.414213563 rho_hi, G_hi), rounded down,
//!   upper end        = (S + 1e-9) / min(1.414213562 rho_lo, G_lo), rounded up
//!   (only the lower end when S is a lower bound: one-parameter families of squares).
//! Also: S/rho >= (S - 1e-9)/rho_hi, g_mid/rho in [G_lo/rho_hi, G_hi/rho_lo], S/g_mid enclosure.
//!
//! Usage (run from code/):
//!   refratio FILE...            read the ROW lines of gapmid and midattack result files
//!   refratio --rows FILE        lines "name exact(1/0) S rho_lo rho_hi G_lo G_hi"
//!   refratio --only a,b,c FILE...   only the rows with these names
//! gapmid ROW:    ROW name n squares S rho_lo rho_hi G_lo G_hi r_lo r_hi   (S is a lower bound
//!                only if the preceding "S/g_mid >=" line mentions families)
//! midattack ROW: ROW name n squares families S rho_lo rho_hi g_lo g_hi G_lo G_hi ...
//! A row whose enclosure of g_mid is missing (NA) is reported UNDECIDED.
//! Validation block first (known answers and negative cases); exit code 1 on a failed case.
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};

const R2LO: i64 = 1_414_213_562; // sqrt2 * 1e9 lies strictly between these
const R2HI: i64 = 1_414_213_563;

fn big(x: i64) -> BigInt { BigInt::from(x) }
fn e9() -> BigInt { big(1_000_000_000) }

/// decimal with at most nine places -> integer in units of 1e-9 (exact)
fn parse(s: &str) -> Result<BigInt, String> {
    let (neg, t) = match s.strip_prefix('-') { Some(t) => (true, t), None => (false, s) };
    let (i, f) = match t.split_once('.') { Some((i, f)) => (i, f), None => (t, "") };
    if f.len() > 9 { return Err(format!("more than nine decimals: {}", s)); }
    if i.is_empty() || !i.chars().all(|c| c.is_ascii_digit()) || !f.chars().all(|c| c.is_ascii_digit()) {
        return Err(format!("not a decimal number: {}", s));
    }
    let mut f9 = f.to_string();
    while f9.len() < 9 { f9.push('0'); }
    let v = i.parse::<BigInt>().unwrap() * e9() + f9.parse::<BigInt>().unwrap();
    Ok(if neg { -v } else { v })
}

/// floor and ceiling of num/den * 1e6 (den > 0)
fn floor6(num: &BigInt, den: &BigInt) -> BigInt { (num * big(1_000_000)).div_floor(den) }
fn ceil6(num: &BigInt, den: &BigInt) -> BigInt { -((-(num * big(1_000_000))).div_floor(den)) }
fn fmt6(x: &BigInt) -> String {
    let (q, r) = x.div_mod_floor(&big(1_000_000));
    format!("{}.{:06}", q, r)
}
/// outward rounding of a 6-decimal bound to 4 decimals
fn down4(x: &BigInt) -> String { let q = x.div_floor(&big(100)); format!("{}.{:04}", q.div_floor(&big(10000)), q.mod_floor(&big(10000))) }
fn up4(x: &BigInt) -> String { let q = -((-x).div_floor(&big(100))); format!("{}.{:04}", q.div_floor(&big(10000)), q.mod_floor(&big(10000))) }

#[derive(Debug)]
struct Out {
    lo: BigInt,         // S/M lower end, units 1e-6, rounded down
    hi: Option<BigInt>, // S/M upper end, rounded up (None: S is a lower bound only)
    term: &'static str, // which term of M is the minimum: sqrt2rho, gmid, either
    srho_lo: BigInt,    // S/rho lower end
    grho: (BigInt, BigInt),
    sg_lo: BigInt,
    sg_hi: Option<BigInt>,
}

/// all inputs in units of 1e-9
fn ratio(s: &BigInt, exact: bool, rl: &BigInt, rh: &BigInt, gl: &BigInt, gh: &BigInt) -> Result<Out, String> {
    if !(rl.is_positive() && gl.is_positive() && rl <= rh && gl <= gh) { return Err("bad enclosure: need 0 < lo <= hi".into()); }
    if s <= &big(1) { return Err("S must exceed 1e-9".into()); }
    let (slo, shi) = (s - big(1), s + big(1));
    // M in units of 1e-18
    let (r2h, r2l) = (big(R2HI) * rh, big(R2LO) * rl);
    let (gh18, gl18) = (gh * e9(), gl * e9());
    let m_hi = if r2h < gh18 { r2h.clone() } else { gh18.clone() };
    let m_lo = if r2l < gl18 { r2l.clone() } else { gl18.clone() };
    let lo = floor6(&(&slo * e9()), &m_hi);
    let hi = if exact { Some(ceil6(&(&shi * e9()), &m_lo)) } else { None };
    let term = if r2h <= gl18 { "sqrt2rho" } else if gh18 <= r2l { "gmid" } else { "either" };
    Ok(Out {
        lo, hi, term,
        srho_lo: floor6(&slo, rh),
        grho: (floor6(gl, rh), ceil6(gh, rl)),
        sg_lo: floor6(&slo, gh),
        sg_hi: if exact { Some(ceil6(&shi, gl)) } else { None },
    })
}

fn verdict(o: &Out) -> &'static str {
    let one = big(1_000_000);
    if o.lo >= one { "S>=M PROVED" } else if o.hi.as_ref().map_or(false, |h| h < &one) { "S<M PROVED" } else { "S>=M NOT DECIDED" }
}

fn line(name: &str, n: &str, sq: &str, o: &Out) -> String {
    let hi = |x: &Option<BigInt>| x.as_ref().map_or("-".to_string(), fmt6);
    let hi4 = |x: &Option<BigInt>| x.as_ref().map_or("-".to_string(), up4);
    format!("RATIO\t{}\t{}\t{}\t{}\tS/rho>={}\tG/rho [{}, {}]\tS/G [{}, {}]\tS/M [{}, {}]\tS/M(4) [{}, {}]\tmin={}\t{}",
        name, n, sq, if o.hi.is_some() { "exact" } else { "S_lower_bound" },
        fmt6(&o.srho_lo), fmt6(&o.grho.0), fmt6(&o.grho.1), fmt6(&o.sg_lo), hi(&o.sg_hi),
        fmt6(&o.lo), hi(&o.hi), down4(&o.lo), hi4(&o.hi), o.term, verdict(o))
}

fn validate() -> bool {
    let mut pass = 0;
    let mut total = 0;
    let mut check = |name: &str, ok: bool, got: String| {
        total += 1;
        if ok { pass += 1 }
        println!("validation: {}: got {}: {}", name, got, if ok { "PASS" } else { "FAIL" });
    };
    let p = |s: &str| parse(s).unwrap();
    // 1. the bounds on sqrt2
    let two = big(2) * e9() * e9();
    check("1.414213562^2 < 2 < 1.414213563^2", big(R2LO) * big(R2LO) < two && big(R2HI) * big(R2HI) > two, "compared exactly".into());
    // 2. 2 x 2 square: S = 2, rho = 1, g_mid = 2, M = sqrt2, S/M = sqrt2
    let o = ratio(&p("2"), true, &p("1"), &p("1"), &p("2"), &p("2")).unwrap();
    let h = o.hi.clone().unwrap();
    let t = big(2) * big(1_000_000) * big(1_000_000);
    check("2x2 square (S 2, rho 1, g_mid 2): expected sqrt2 = 1.4142135... inside, width <= 3e-6, min = sqrt2rho",
        &o.lo * &o.lo <= t && &h * &h >= t && &h - &o.lo <= big(3) && o.term == "sqrt2rho" && verdict(&o) == "S>=M PROVED",
        format!("[{}, {}] min={} {}", fmt6(&o.lo), fmt6(&h), o.term, verdict(&o)));
    // 3. 3-4-5 triangle: S = 12/7, rho = 1, g_mid = 2/3, M = 2/3, S/M = 18/7 = 2.571428...
    let o = ratio(&p("1.714285714"), true, &p("1"), &p("1"), &p("0.666666666"), &p("0.666666667")).unwrap();
    let h = o.hi.clone().unwrap();
    let e = big(18_000_000);
    check("3-4-5 triangle (S 12/7, rho 1, g_mid 2/3): expected 18/7 = 2.571428... inside, min = gmid",
        &o.lo * big(7) <= e && &h * big(7) >= e && o.term == "gmid" && &h - &o.lo <= big(10),
        format!("[{}, {}] min={} {}", fmt6(&o.lo), fmt6(&h), o.term, verdict(&o)));
    // 4. S/g_mid and g_mid/rho of the 3-4-5 triangle: 18/7 and 2/3
    check("3-4-5 triangle: S/g_mid contains 18/7, g_mid/rho contains 2/3",
        &o.sg_lo * big(7) <= e && o.sg_hi.as_ref().unwrap() * big(7) >= e && &o.grho.0 * big(3) <= big(2_000_000) && &o.grho.1 * big(3) >= big(2_000_000),
        format!("S/G [{}, {}], G/rho [{}, {}]", fmt6(&o.sg_lo), fmt6(o.sg_hi.as_ref().unwrap()), fmt6(&o.grho.0), fmt6(&o.grho.1)));
    // 5. NEGATIVE: S = 1, rho = 1, g_mid = 2: S/M = 1/sqrt2 < 1, must be reported S<M, never S>=M
    let o = ratio(&p("1"), true, &p("1"), &p("1"), &p("2"), &p("2")).unwrap();
    check("NEGATIVE S 1, rho 1, g_mid 2 (S/M = 1/sqrt2 = 0.7071067...): expected S<M PROVED",
        verdict(&o) == "S<M PROVED" && o.lo <= big(707_106) && o.hi.as_ref().unwrap() >= &big(707_107),
        format!("[{}, {}] {}", fmt6(&o.lo), fmt6(o.hi.as_ref().unwrap()), verdict(&o)));
    // 6. NEGATIVE: S lower bound only near 1 must not be decided from above
    let o = ratio(&p("1.414213562"), false, &p("1"), &p("1"), &p("2"), &p("2")).unwrap();
    check("NEGATIVE S >= 1.414213562 only (families), rho 1, g_mid 2: expected no upper end, S>=M NOT DECIDED",
        o.hi.is_none() && verdict(&o) == "S>=M NOT DECIDED", format!("lo {} hi {:?} {}", fmt6(&o.lo), o.hi, verdict(&o)));
    // 7. NEGATIVE: a reversed enclosure and a 10-decimal number must be refused
    let r1 = ratio(&p("2"), true, &p("1.1"), &p("1"), &p("2"), &p("2"));
    let r2 = parse("1.0000000001");
    check("NEGATIVE rho_lo > rho_hi and a number with ten decimals: expected both refused",
        r1.is_err() && r2.is_err(), format!("{:?} / {:?}", r1.err(), r2.err()));
    println!("validation: refratio: {} of {} cases PASS", pass, total);
    pass == total
}

fn main() {
    if !validate() {
        eprintln!("validation FAILED: no results computed");
        std::process::exit(1);
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut only: Option<Vec<String>> = None;
    let mut files = vec![];
    let mut rows_files = vec![];
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--only" => { only = Some(args[i + 1].split(',').map(String::from).collect()); i += 1 }
            "--rows" => { rows_files.push(args[i + 1].clone()); i += 1 }
            f => files.push(f.to_string()),
        }
        i += 1;
    }
    let keep = |n: &str| only.as_ref().map_or(true, |v| v.iter().any(|x| x == n));
    let mut bad = false;
    let mut emit = |name: &str, n: &str, sq: &str, exact: bool, v: [&str; 5]| {
        if !keep(name) { return; }
        if v[3] == "NA" || v[4] == "NA" || v[1] == "NA" {
            println!("RATIO\t{}\t{}\t{}\tUNDECIDED (no enclosure of rho or g_mid in the row)", name, n, sq);
            return;
        }
        let q: Result<Vec<BigInt>, String> = v.iter().map(|s| parse(s)).collect();
        match q.and_then(|q| ratio(&q[0], exact, &q[1], &q[2], &q[3], &q[4])) {
            Ok(o) => println!("{}", line(name, n, sq, &o)),
            Err(e) => { println!("RATIO\t{}\tERROR {}", name, e); bad = true }
        }
    };
    for f in &rows_files {
        let body = std::fs::read_to_string(f).unwrap_or_else(|e| { eprintln!("{}: {}", f, e); std::process::exit(2) });
        for l in body.lines() {
            let v: Vec<&str> = l.split_whitespace().collect();
            if v.len() != 7 || v[0].starts_with('#') { continue; }
            emit(v[0], "-", "-", v[1] == "1", [v[2], v[3], v[4], v[5], v[6]]);
        }
    }
    for f in &files {
        let body = std::fs::read_to_string(f).unwrap_or_else(|e| { eprintln!("{}: {}", f, e); std::process::exit(2) });
        let mut fam = false;
        for l in body.lines() {
            if l.starts_with("S/g_mid") { fam = l.contains("families"); continue; }
            let v: Vec<&str> = l.split('\t').collect();
            if v[0] != "ROW" { continue; }
            if v.len() == 11 {
                // gapmid
                emit(v[1], v[2], v[3], !fam, [v[4], v[5], v[6], v[7], v[8]]);
                fam = false;
            } else if v.len() >= 12 {
                // midattack
                let exact = v[4] == "0";
                emit(v[1], v[2], v[3], exact, [v[5], v[6], v[7], v[10], v[11]]);
            }
        }
    }
    if bad { std::process::exit(1) }
}
