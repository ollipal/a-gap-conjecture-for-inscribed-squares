//! rstar: the trapped-ball radius r* of the earlier note (conjecture.tex, "two conjectures"),
//! and the two conjectures of that note decided on the later polygons.
//!
//!   rstar                 validation, then the target polygons, then the table
//!   rstar --validate      validation only
//!   rstar --extra         also the other .poly files of results/gap, results/sqrt2n
//!
//! # Definitions (conjecture.tex)
//! `D_r = {x in D : d(x) >= r}`.  `r*(P)` = sup of the `r` in `(0, rho]` such that `D_s` is
//! connected for every `s <= r`.  Conjecture 1 (trapped ball): `S >= sqrt2 r*`.
//! Conjecture 3 (three-point constant, sharp form): `S >= sqrt2 rho / T`.
//! Remark 3 of the note: `S >= min(sqrt2 rho, 2 r*)` (held on 152 polygons, floating point).
//!
//! # What is proved here, and how (rational arithmetic only; three states)
//! * UPPER bound for r*.  A chord `ab` inside `P` of half-length `r`, with a rational point
//!   `x1` in one piece and `x2` in the other, `d(x_i)^2 > r^2` (exact).  Every point of the
//!   chord has `d <= r`, so for `r < s <= min d(x_i)` the set `D_s` has points on both sides
//!   and cannot cross the chord: `D_s` is not connected, hence `r* <= r`.  This needs no
//!   theory.  It is all that the verdict "S >= sqrt2 r* is TRUE" uses.
//! * LOWER bound for r*.  By the note ("r* is half the length of the shortest pinch. This is
//!   how r* is computed here") a disc is first trapped at a saddle chord: a chord from a
//!   reflex corner to a reflex corner or to its foot inside a side, with no boundary point
//!   closer to its midpoint than its ends.  All such chords are enumerated exactly
//!   (`exact::chords`); `r* >= min(rho_lo, lowest saddle chord)`.  This direction rests on
//!   that characterisation (critical points of the distance function); it is not re-proved
//!   by the program.  A verdict FALSE would need it; no verdict below is FALSE.
//! * If the lowest saddle chord has the two witnesses, both bounds agree and `r*^2` is a
//!   rational number.  Otherwise `r*` is reported as an interval, never guessed.
//! * `S`: complete exact enumeration (`exact::inscribed_squares`); complete only if no edge
//!   quadruple carries a sliding family.  `rho`: enclosed by witness and covering.
//! * `T >= T_lo`: an explicit pair of boundary points (`exact::turning_lower`), exact.
//! * Every comparison is between rational numbers.  Decimals are renderings, rounded in the
//!   stated direction by integer arithmetic.  Floating point only proposes witness points.
use doorways::exact::{bd2, chords, enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, parse_q, sqrt_down, sqrt_up, turning_lower, witness_depth, Pt, Q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::process::ExitCode;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");   // the directory code/

fn qi(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

/// Decimal rendering of a non-negative rational with `digits` decimals, rounded down or up
/// exactly (integer arithmetic).
fn dec(x: &Q, digits: usize, up: bool) -> String {
    let scale = num_traits::pow(BigInt::from(10), digits);
    let y = x * Q::from_integer(scale.clone());
    let mut n = y.floor().to_integer();
    if up && !y.is_integer() {
        n += BigInt::one();
    }
    let neg = n.is_negative();
    let n = n.abs();
    let (ip, fp) = (&n / &scale, &n % &scale);
    format!("{}{}.{:0>width$}", if neg { "-" } else { "" }, ip, fp.to_string(), width = digits)
}

/// `sqrt(x2)` rendered: rounded down, with `..` unless the printed decimal is the exact value.
fn dec_sqrt(x2: &Q, digits: usize) -> String {
    let lo = dec(&sqrt_down(x2), digits, false);
    let exact = parse_q(&lo).map_or(false, |p| &(&p * &p) == x2);
    if exact { lo } else { format!("{lo}..") }
}

fn interval(lo2: &Q, hi2: &Q, digits: usize) -> String {
    format!("[{}, {}]", dec(&sqrt_down(lo2), digits, false), dec(&sqrt_up(hi2), digits, true))
}

/// Three states of a proved comparison.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    True,
    False,
    Undecided,
}
impl Verdict {
    fn word(self) -> &'static str {
        match self {
            Verdict::True => "TRUE",
            Verdict::False => "FALSE",
            Verdict::Undecided => "UNDECIDED",
        }
    }
}

/// A chord with a proved deeper point on each side.
#[derive(Clone, Debug)]
struct Pinch {
    r2: Q,
    a: Pt,
    b: Pt,
    saddle: bool,
    wit: [(Pt, Q); 2],
}

/// Everything established about one polygon.
struct Study {
    n: usize,
    parallel_pairs: usize,
    rho_lo2: Q,
    rho_hi2: Q,
    /// Saddle chords with level^2 <= rho_hi^2.
    saddles: usize,
    /// Witnessed chords (saddle or not), lowest first.
    pinches: Vec<Pinch>,
    /// Lowest saddle chord level^2, if any below rho_hi.
    lowest_saddle2: Option<Q>,
    /// Saddle chords below the lowest witnessed chord that have no pair of witnesses.
    unwitnessed_below: usize,
    /// Witnessed non-saddle chords below the lowest saddle chord (theory says 0).
    nonsaddle_below: usize,
    /// r*^2 bounds.
    rs_lo2: Q,
    rs_hi2: Q,
    rs_is_pinch: bool,
    /// Squares.
    squares: usize,
    families: usize,
    s2: Option<Q>,
    /// T^2 lower bound and its pair.
    t_lo2: Option<(Q, Pt, Pt)>,
}

fn pt(p: &Pt) -> String {
    format!("({}, {})", p.0, p.1)
}

fn study(v: &[Pt], eps: &Q, with_squares: bool, with_t: bool) -> Result<Study, String> {
    if !is_simple(v) {
        return Err("NOT SIMPLE".into());
    }
    let n = v.len();
    // exactly parallel edge pairs (the edge-edge saddle of the characterisation is excluded
    // only when there are none; reported, not assumed)
    let mut parallel_pairs = 0;
    for i in 0..n {
        for j in i + 1..n {
            let (e1, e2) = ((&v[(i + 1) % n].0 - &v[i].0, &v[(i + 1) % n].1 - &v[i].1), (&v[(j + 1) % n].0 - &v[j].0, &v[(j + 1) % n].1 - &v[j].1));
            if (&e1.0 * &e2.1 - &e1.1 * &e2.0).is_zero() {
                parallel_pairs += 1;
            }
        }
    }
    let vf: Vec<(f64, f64)> = v.iter().map(|p| (f(&p.0), f(&p.1))).collect();
    let lo2 = enclose_rho(v, eps, 20_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + eps);
    let (rho_lo2, rho_hi2) = (&rho_lo * &rho_lo, &rho_hi * &rho_hi);
    let mut pinches: Vec<Pinch> = Vec::new();
    let mut saddle_levels: Vec<(Q, bool)> = Vec::new(); // (level^2, witnessed)
    for c in chords(v) {
        if c.r2 > rho_hi2 {
            break; // sorted by level; nothing is deeper than rho
        }
        let mid = ((&c.a.0 + &c.b.0) / qi(2), (&c.a.1 + &c.b.1) / qi(2));
        let saddle = bd2(v, &mid) == c.r2;
        let w0 = witness_depth(v, &c.pieces[0], &c.r2, &vf);
        let w1 = if w0.is_some() { witness_depth(v, &c.pieces[1], &c.r2, &vf) } else { None };
        let mut witnessed = false;
        if let (Some(w0), Some(w1)) = (w0, w1) {
            // re-checked here, exactly: each point in its own piece, deeper than the level
            let ok = inside(&c.pieces[0], &w0.0) && inside(&c.pieces[1], &w1.0) && bd2(v, &w0.0) > c.r2 && bd2(v, &w1.0) > c.r2 && inside(v, &w0.0) && inside(v, &w1.0);
            if ok {
                witnessed = true;
                pinches.push(Pinch { r2: c.r2.clone(), a: c.a.clone(), b: c.b.clone(), saddle, wit: [w0, w1] });
            }
        }
        if saddle {
            saddle_levels.push((c.r2.clone(), witnessed));
        }
    }
    let lowest_saddle2 = saddle_levels.first().map(|s| s.0.clone());
    let rs_hi2 = pinches.first().map_or(rho_hi2.clone(), |p| p.r2.clone());
    let rs_lo2 = match &lowest_saddle2 {
        Some(s) => s.clone().min(rho_lo2.clone()),
        None => rho_lo2.clone(),
    };
    let unwitnessed_below = saddle_levels.iter().filter(|s| !s.1 && s.0 < rs_hi2 && s.0 < rho_lo2).count();
    let nonsaddle_below = pinches.iter().filter(|p| !p.saddle && lowest_saddle2.as_ref().map_or(true, |s| &p.r2 < s)).count();
    let (mut squares, mut families, mut s2) = (0, 0, None);
    if with_squares {
        let sq = inscribed_squares(v);
        squares = sq.squares.len();
        families = sq.families.len();
        s2 = sq.squares.iter().map(|s| s.side2.clone()).max();
    }
    let t_lo2 = if with_t { Some(turning_lower(v, 8)) } else { None };
    Ok(Study { n, parallel_pairs, rho_lo2, rho_hi2, saddles: saddle_levels.len(), rs_is_pinch: !pinches.is_empty(), pinches, lowest_saddle2, unwitnessed_below, nonsaddle_below, rs_lo2, rs_hi2, squares, families, s2, t_lo2 })
}

impl Study {
    fn rs_exact(&self) -> bool {
        self.rs_lo2 == self.rs_hi2
    }
    /// `S >= c * r*` with `c^2 = c2` (c2 = 2: Conjecture 1).
    fn conj_rstar(&self, c2: i64) -> Verdict {
        let Some(s2) = &self.s2 else { return Verdict::Undecided };
        if s2 >= &(qi(c2) * &self.rs_hi2) {
            Verdict::True
        } else if self.families == 0 && s2 < &(qi(c2) * &self.rs_lo2) {
            Verdict::False
        } else {
            Verdict::Undecided
        }
    }
    /// `S < sqrt2 rho` (the later papers' statement about these polygons).
    fn below_sqrt2_rho(&self) -> Verdict {
        let Some(s2) = &self.s2 else { return Verdict::Undecided };
        if self.families == 0 && s2 < &(qi(2) * &self.rho_lo2) {
            Verdict::True
        } else if s2 >= &(qi(2) * &self.rho_hi2) {
            Verdict::False
        } else {
            Verdict::Undecided
        }
    }
    /// Remark 3: `S >= min(sqrt2 rho, 2 r*)`.
    fn remark3(&self) -> Verdict {
        let Some(s2) = &self.s2 else { return Verdict::Undecided };
        if s2 >= &(qi(4) * &self.rs_hi2) || s2 >= &(qi(2) * &self.rho_hi2) {
            Verdict::True
        } else if self.families == 0 && s2 < &(qi(4) * &self.rs_lo2) && s2 < &(qi(2) * &self.rho_lo2) {
            Verdict::False
        } else {
            Verdict::Undecided
        }
    }
    /// Sharp three-point conjecture `S T >= sqrt2 rho`; only TRUE can be proved from a lower
    /// bound of T.
    fn conj_t(&self) -> Verdict {
        match (&self.s2, &self.t_lo2) {
            (Some(s2), Some((t2, _, _))) if &(s2 * t2) >= &(qi(2) * &self.rho_hi2) => Verdict::True,
            _ => Verdict::Undecided,
        }
    }
    fn rstar_text(&self, digits: usize) -> String {
        if self.rs_exact() { dec_sqrt(&self.rs_hi2, digits) } else { interval(&self.rs_lo2, &self.rs_hi2, digits) }
    }
    fn ratio_text(&self, c2: i64, digits: usize) -> String {
        match &self.s2 {
            Some(s2) => {
                let (lo, hi) = (s2 / (qi(c2) * &self.rs_hi2), s2 / (qi(c2) * &self.rs_lo2));
                if lo == hi { dec_sqrt(&lo, digits) } else { interval(&lo, &hi, digits) }
            }
            None => "-".into(),
        }
    }
    fn print(&self, name: &str) {
        println!("POLYGON {name}  vertices {}  simple yes (exact)  exactly parallel edge pairs {}", self.n, self.parallel_pairs);
        println!("  rho in {}  (witness and covering)", interval(&self.rho_lo2, &self.rho_hi2, 9));
        println!(
            "  saddle chords with level <= rho_hi: {}   chords with a proved deeper point on each side: {}   lowest saddle chord level {}",
            self.saddles,
            self.pinches.len(),
            self.lowest_saddle2.as_ref().map_or("none".into(), |s| dec_sqrt(s, 9))
        );
        println!("  saddle chords below the lowest witnessed chord (and below rho_lo) without witnesses: {}   witnessed non-saddle chords below the lowest saddle chord: {} (the characterisation of the note predicts 0)", self.unwitnessed_below, self.nonsaddle_below);
        for (k, p) in self.pinches.iter().take(3).enumerate() {
            println!("  pinch #{k}{}  level {}  r^2 = {}", if p.saddle { "" } else { " (not a saddle)" }, dec_sqrt(&p.r2, 9), p.r2);
            println!("    ends {} and {}", pt(&p.a), pt(&p.b));
            for (x, d2) in &p.wit {
                println!("    witness {}  d^2 = {} > r^2 (exact)  d/r >= {}", pt(x), dec(d2, 12, false), dec(&(sqrt_down(d2) / sqrt_up(&p.r2)), 6, false));
            }
        }
        if self.pinches.len() > 3 {
            println!("  ... {} further witnessed chords, levels {}", self.pinches.len() - 3, self.pinches.iter().skip(3).map(|p| dec(&sqrt_down(&p.r2), 6, false)).collect::<Vec<_>>().join(", "));
        }
        if self.rs_exact() {
            println!("  r* = {}  EXACT: r*^2 = {}  (upper bound proved by the witnesses; lower bound: lowest saddle chord, by the note's pinch characterisation)", dec_sqrt(&self.rs_hi2, 9), self.rs_hi2);
        } else if self.rs_is_pinch {
            println!("  r* in {}  (upper end: a proved pinch; lower end: lowest saddle chord, not proved to trap a disc)", interval(&self.rs_lo2, &self.rs_hi2, 9));
        } else {
            println!("  r* in {}  (no chord with witnesses: upper end is rho_hi; lower end min(rho_lo, lowest saddle chord))", interval(&self.rs_lo2, &self.rs_hi2, 9));
        }
        if let Some(s2) = &self.s2 {
            println!("  inscribed squares {}  sliding families {}  ({})  S = {}  S^2 = {}", self.squares, self.families, if self.families == 0 { "list complete" } else { "list NOT certified complete: S is a lower bound" }, dec_sqrt(s2, 9), if s2.denom().bits() < 200 { s2.to_string() } else { format!("(rational, {} bit denominator)", s2.denom().bits()) });
            println!("  S / rho in {}   S < sqrt2 rho: {}", interval(&(s2 / &self.rho_hi2), &(s2 / &self.rho_lo2), 6), self.below_sqrt2_rho().word());
            println!("  S / r* = {}   S / (sqrt2 r*) = {}   S / (2 r*) = {}", self.ratio_text(1, 6), self.ratio_text(2, 6), self.ratio_text(4, 6));
            println!("  CONJECTURE 1  S >= sqrt2 r*  (compared: S^2 against 2 r*^2, exact): {}", self.conj_rstar(2).word());
            let exact4 = self.rs_exact() && s2 == &(qi(4) * &self.rs_hi2);
            println!("  REMARK 3      S >= min(sqrt2 rho, 2 r*): {}{}", self.remark3().word(), if exact4 { "   (S^2 = 4 r*^2 EXACTLY: the square is as wide as the pinch)" } else { "" });
            if let Some((t2, a, b)) = &self.t_lo2 {
                println!("  T >= {}  (exact pair {} , {})", dec(&sqrt_down(t2), 6, false), pt(a), pt(b));
                println!("  S T / rho >= {}   CONJECTURE 3 (sharp)  S >= sqrt2 rho / T  (compared: S^2 T_lo^2 against 2 rho_hi^2): {}", dec(&(sqrt_down(s2) * sqrt_down(t2) / sqrt_up(&self.rho_hi2)), 6, false), self.conj_t().word());
            }
        }
    }
}

// ------------------------------------------------------------------ validation

fn zoo(file: &str) -> Result<Vec<(String, Vec<Pt>)>, String> {
    let body = std::fs::read_to_string(format!("{DIR}/data/{file}")).map_err(|e| format!("{file}: {e}"))?;
    let mut out = Vec::new();
    for line in body.lines().filter(|l| !l.starts_with('#') && l.contains('|')) {
        let (name, poly) = line.split_once('|').ok_or("bad line")?;
        out.push((name.trim().to_string(), parse_poly(poly)?));
    }
    Ok(out)
}

/// `|sqrt(x2) - printed| <= one unit of the last printed digit`, decided exactly.
fn matches(x2: &Q, printed: &str) -> Result<bool, String> {
    let p = parse_q(printed)?;
    let digits = printed.split_once('.').map_or(0, |(_, fr)| fr.len());
    // significant-figure tables: the unit is that of the last printed digit
    let u = Q::one() / Q::from_integer(num_traits::pow(BigInt::from(10), digits));
    Ok(sqrt_down(x2) >= &p - &u && sqrt_up(x2) <= &p + &u)
}

/// The note prints a lower bound of rho, rounded down, from an enclosure of relative width
/// `10^-4`.  It agrees with ours if it is at most our upper bound and our lower bound is at
/// most `(printed + one unit) (1 + 10^-4)`; both tests exact.
fn encloses(st: &Study, printed: &str) -> Result<bool, String> {
    let p = parse_q(printed)?;
    let digits = printed.split_once('.').map_or(0, |(_, fr)| fr.len());
    let u = Q::one() / Q::from_integer(num_traits::pow(BigInt::from(10), digits));
    let top = (&p + &u) * parse_q("1.0001")?;
    Ok(&p * &p <= st.rho_hi2 && st.rho_lo2 <= &top * &top)
}

/// The three-room polygon P(m) of Appendix A of the note (data/rooms13.txt of the public
/// repository; the same rows as the self-test of `exact`).
fn rooms(m: i64) -> Vec<Pt> {
    let spec: [(i64, i64, i64, i64); 13] = [(-8, 0, 0, 3), (0, 0, -3, -3), (-6, 0, 3, -1), (-6, -6, -2, 1), (0, -6, 4, -2), (0, 0, 3, -16), (0, -7, 7, -1), (6, -8, 8, 2), (6, 0, 5, 1), (0, 0, 9, 0), (0, 0, 0, 9), (0, 6, 4, 1), (-7, 6, -8, 1)];
    spec.iter().map(|&(x, y, dx, dy)| (qi(m * x + dx), qi(m * y + dy))).collect()
}

fn validate(eps: &Q) -> Result<bool, String> {
    println!("VALIDATION against the values printed in conjecture.tex (Table 1, Table 2, Appendix A)");
    println!("  a printed decimal is matched if it differs from the exact value by at most one unit of its last digit (exact test)");
    let mut all = true;
    let mut check = |ok: bool, text: String| {
        println!("  {} {text}", if ok { "PASS" } else { "FAIL" });
        all &= ok;
    };
    let mut polys = zoo("quasi_zoo.txt")?;
    polys.push(("kite".into(), parse_poly("1,0;0.1,0.6;-1,0.05;0,-0.65")?));
    let find = |name: &str| polys.iter().find(|p| p.0 == name).map(|p| p.1.clone()).ok_or(format!("polygon {name} not in data/quasi_zoo.txt"));
    // (name in the data file, row of Table 1, S, r* or "" when no disc is trapped, rho lower end, S/r*)
    let rows: [(&str, &str, &str, &str, &str, &str); 14] = [
        ("regular pentagon", "regular pentagon", "1.2467", "", "0.80901", ""),
        ("kite", "a kite", "0.77479", "", "0.51862", ""),
        ("blob at the circle's value", "extremal 8-gon from a search", "114.78", "", "81.163", ""),
        ("Pochuev 10-gon", "Pochuev's 10-gon", "1692.4", "840.31", "1201.2", "2.014"),
        ("Schwartz-Szabo pentagon", "a pentagon of [ss]", "0.33396", "0.16698", "0.29297", "2.000"),
        ("pentagon (1,2),(3,5),(8,0),(7,7),(0,8)", "pentagon of [small, Appendix]", "2.5686", "1.2727", "1.8856", "2.018"),
        ("ring octagon", "ring octagon of [annulus]", "7.2801", "3.6400", "5.2564", "2.000"),
        ("dumbbell (neck-idea)", "two rooms, corridor (Fig. 2)", "2.5842", "0.34161", "1.1158", "7.565"),
        ("three rooms P(40)", "three rooms, P(40)", "33.058", "5.3033", "120.88", "6.234"),
        ("three rooms P(640)", "three rooms, P(640)", "30.630", "5.3033", "1920.8", "5.776"),
        ("three rooms P(5000)", "three rooms, P(5000)", "30.498", "5.3033", "15000", "5.751"),
        ("hub 16-gon, m = 1", "hub 16-gon, m = 1", "40.716", "18.741", "1540.4", "2.173"),
        ("hub 16-gon, m = 1000", "hub 16-gon, m = 1000", "40.716", "18.741", "", "2.173"),
        ("widest_best_K3", "30-gon, wide doorway", "0.70521", "0.27269", "107.76", "2.586"),
    ];
    for (name, row, s_p, rs_p, rho_p, ratio_p) in rows {
        let v = find(name)?;
        let st = study(&v, eps, true, false)?;
        let s2 = st.s2.clone().ok_or("no square")?;
        let s_ok = matches(&s2, s_p)?;
        let rho_ok = rho_p.is_empty() || encloses(&st, rho_p)?;
        let (rs_ok, got) = if rs_p.is_empty() {
            // the note: no disc trapped, r* = rho
            (!st.rs_is_pinch && st.lowest_saddle2.as_ref().map_or(true, |s| s >= &st.rho_lo2), format!("no pinch, r* = rho in {}", interval(&st.rs_lo2, &st.rs_hi2, 5)))
        } else {
            (st.rs_exact() && matches(&st.rs_hi2, rs_p)? && matches(&(&s2 / &st.rs_hi2), ratio_p)?, format!("r* = {} exact, S/r* = {}", st.rstar_text(5), st.ratio_text(1, 4)))
        };
        check(
            s_ok && rho_ok && rs_ok && st.unwitnessed_below == 0 && st.nonsaddle_below == 0,
            format!("{row}: note S {s_p}, rho >= {}, r* {}, S/r* {}; got S {}, rho_lo {}, {got}", if rho_p.is_empty() { "-" } else { rho_p }, if rs_p.is_empty() { "= rho" } else { rs_p }, if ratio_p.is_empty() { "-" } else { ratio_p }, dec_sqrt(&s2, 5), dec(&sqrt_down(&st.rho_lo2), 5, false)),
        );
    }
    // Appendix A / Section 2: r* = 5.30 for every m; exactly r*^2 = 225/8
    for m in [20i64, 40, 80, 100, 171, 640, 5000] {
        let st = study(&rooms(m), eps, false, false)?;
        check(st.rs_exact() && st.rs_hi2 == parse_q("225/8")?, format!("P({m}) built from the corner table of Appendix A: r*^2 = {} (note: r* = 5.30 for every m; 225/8 exactly)", st.rs_hi2));
    }
    // Table 2: the first Koch-type family, r* = 3.1349, 1.0141, 0.2843
    let fr = zoo("fractal.txt")?;
    for (level, rs_p) in [(1, "3.1349"), (2, "1.0141"), (3, "0.2843")] {
        let name = format!("koch-A tri h=.2887 j=.03 level {level}");
        let v = fr.iter().find(|p| p.0 == name).map(|p| p.1.clone()).ok_or(format!("{name} not in data/fractal.txt"))?;
        let st = study(&v, eps, false, false)?;
        check(st.rs_exact() && matches(&st.rs_hi2, rs_p)? && st.unwitnessed_below == 0 && st.nonsaddle_below == 0, format!("Koch family 1, level {level} ({} sides): note r* = {rs_p}; got r* = {} exact", st.n, st.rstar_text(5)));
    }
    // three-point constant: the note states T = sqrt 26 for a 10 x 1 rectangle, at the midpoints of the long sides
    let (t2, _, _) = turning_lower(&parse_poly("0,0;10,0;10,1;0,1")?, 8);
    check(t2 == qi(26), format!("10 x 1 rectangle: explicit pair gives T^2 >= {t2} (note: T = sqrt 26)"));
    // three states: an L-shape has a saddle chord that traps nothing; the program must not
    // call it a pinch and must not claim r* = rho either
    let l = parse_poly("0,0;2,0;2,1;1,1;1,2;0,2")?;
    let st = study(&l, eps, false, false)?;
    check(!st.rs_is_pinch && !st.rs_exact() && st.rs_lo2 == parse_q("1/4")?, format!("L-shape (convex corner pocket, true r* = rho): reported as the interval r* in {}, not as a value (undecided is reported as undecided)", interval(&st.rs_lo2, &st.rs_hi2, 6)));
    // the comparison S < sqrt2 rho of the later certificate is reproduced for the 26-gon
    let v = parse_poly(&std::fs::read_to_string(format!("{DIR}/results/gap/nonarrow_26b.poly")).map_err(|e| e.to_string())?)?;
    let st = study(&v, &parse_q("1/1000000")?, true, false)?;
    let s2 = st.s2.clone().ok_or("no square")?;
    let r = &s2 / &st.rho_lo2;
    check(st.squares == 3 && st.families == 0 && st.below_sqrt2_rho() == Verdict::True && sqrt_down(&(&s2 / &st.rho_hi2)) <= parse_q("1.086279")? && sqrt_up(&r) >= parse_q("1.086278")?, format!("nonarrow_26b: certificate says 3 squares, 0 families, S/rho in [1.086278, 1.086279], S < sqrt2 rho; got {} squares, {} families, S/rho in {}, S < sqrt2 rho {}", st.squares, st.families, interval(&(&s2 / &st.rho_hi2), &r, 6), st.below_sqrt2_rho().word()));
    println!("{}", if all { "VALIDATION ALL PASS" } else { "VALIDATION FAILED" });
    Ok(all)
}

// ------------------------------------------------------------------ main

fn run() -> Result<bool, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let eps = parse_q("1/1000000")?;
    println!("rstar: the trapped-ball radius r* of conjecture.tex and its two conjectures on the later polygons");
    println!("rational arithmetic; every verdict is an exact comparison; decimals are renderings (x.. is rounded down, intervals are rounded outwards)");
    println!();
    let ok = validate(&parse_q("1/10000")?)?;
    if !ok {
        println!("validation failed: no results are reported");
        return Ok(false);
    }
    if args.iter().any(|a| a == "--validate") {
        return Ok(true);
    }
    let mut targets: Vec<(&str, &str)> = vec![
        ("nonarrow_26b", "results/gap/nonarrow_26b.poly"),
        ("nonarrow_26a", "results/sqrt2n/certified_26gon.poly"),
        ("nonarrow_25", "results/gap/nonarrow_25.poly"),
        ("descent_41", "results/gap/descent_41.poly"),
        ("broken1", "results/onesq/broken1.poly"),
        ("broken2", "results/onesq/broken2.poly"),
        ("broken3", "results/onesq/broken3.poly"),
    ];
    if args.iter().any(|a| a == "--extra") {
        targets.extend([("best_gap_40", "results/gap/best_gap_40.poly"), ("best_gap_41", "results/gap/best_gap_41.poly"), ("cand_b", "results/sqrt2n/cand_b.poly"), ("cand_c1", "results/sqrt2n/cand_c1.poly"), ("quick_6_best", "results/sqrt2n/quick_6_best.poly")]);
    }
    println!();
    println!("TARGET POLYGONS  (rho enclosed with eps = {eps})");
    let mut table = Vec::new();
    for (name, path) in targets {
        let body = std::fs::read_to_string(format!("{DIR}/{path}")).map_err(|e| format!("{path}: {e}"))?;
        let line = body.lines().find(|l| l.contains(';')).ok_or(format!("{path}: no polygon"))?;
        let v = parse_poly(line)?;
        match study(&v, &eps, true, true) {
            Ok(st) => {
                st.print(&format!("{name} ({path})"));
                let s2 = st.s2.clone().unwrap_or_else(Q::zero);
                table.push(format!(
                    "| {name} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
                    st.n,
                    interval(&st.rho_lo2, &st.rho_hi2, 6),
                    st.rstar_text(6),
                    dec_sqrt(&s2, 6),
                    interval(&(&s2 / &st.rho_hi2), &(&s2 / &st.rho_lo2), 6),
                    st.ratio_text(2, 6),
                    st.conj_rstar(2).word(),
                    st.remark3().word(),
                    st.conj_t().word()
                ));
            }
            Err(e) => {
                println!("POLYGON {name}: {e}");
                table.push(format!("| {name} | {e} |"));
            }
        }
        println!();
    }
    println!("TABLE");
    println!("| polygon | n | rho in | r* | S | S/rho in | S/(sqrt2 r*) | Conj. 1: S >= sqrt2 r* | Remark 3: S >= min(sqrt2 rho, 2 r*) | Conj. 3: S >= sqrt2 rho/T |");
    println!("|---|---|---|---|---|---|---|---|---|---|");
    for row in table {
        println!("{row}");
    }
    Ok(true)
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}
