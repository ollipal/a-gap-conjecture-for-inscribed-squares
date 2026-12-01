//! Validation printed first (project rule: a tool is validated against known exact answers
//! before use, and prints that validation in its output).
//!
//! A certifying program builds a [`Checks`], calls [`Checks::library`] for the routines of
//! [`crate::exact`] that it shares with the other programs, adds its own cases with
//! [`Checks::case`], and calls [`Checks::finish`], which prints the verdict and stops the
//! program with exit code 1 if a case failed.  Every case is one line
//!
//!   validation: <case>: expected <x>, got <y>: PASS
//!
//! The expected values are known independently of the programs (hand computations; the reason
//! is part of the name of the case).  At least one case of every block is NEGATIVE: an input
//! that must be rejected or reported as undecided.
use crate::exact::{enclose_rho, inscribed_squares, is_simple, parse_poly, Pt, Q};
use num_traits::One;
use std::fmt::Display;

/// The right triangle with legs 4 and 3 (hypotenuse 5, inradius 1).
pub const TRI345: &str = "0,0;4,0;0,3";
/// The triangle with sides 14, 15, 13 (area 84, inradius 4, all angles acute).
pub const TRI131415: &str = "0,0;14,0;5,12";
/// The unit square (inradius 1/2; its inscribed squares form sliding families).
pub const UNIT: &str = "0,0;1,0;1,1;0,1";
/// The square with corners on the axes at distance 1 (regular 4-gon, inradius^2 = 1/2).
pub const DIAMOND: &str = "1,0;0,1;-1,0;0,-1";
/// A closed path that crosses itself (not a simple polygon).
pub const BOWTIE: &str = "0,0;1,1;1,0;0,1";
/// Two 4 x 4 rooms joined by a corridor of width 1 and length 2 (inradius 2, gap 1).
pub const DUMBBELL: &str = "0,0;4,0;4,3/2;6,3/2;6,0;10,0;10,4;6,4;6,5/2;4,5/2;4,4;0,4";

/// The polygon of one of the constants above.
pub fn poly(text: &str) -> Vec<Pt> {
    parse_poly(text).unwrap_or_default()
}

/// A rational number from two integers.
pub fn rat(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

/// The validation block of one program.
pub struct Checks {
    prog: String,
    lines: Vec<String>,
    failed: usize,
}

impl Checks {
    /// Starts the block of the program `prog` (printed as its first line).
    pub fn new(prog: &str) -> Self {
        let mut c = Checks { prog: prog.to_string(), lines: vec![], failed: 0 };
        c.push(format!("validation: {prog}: cases with answers known independently, run before anything else"));
        c
    }
    fn push(&mut self, line: String) {
        println!("{line}");
        self.lines.push(line);
    }
    /// One case: prints the line and records a failure.
    pub fn case(&mut self, name: &str, expected: &str, got: &str, pass: bool) {
        if !pass {
            self.failed += 1;
        }
        self.push(format!("validation: {name}: expected {expected}, got {got}: {}", if pass { "PASS" } else { "FAIL" }));
    }
    /// One case that passes iff the two values are equal.
    pub fn eq<T: PartialEq + Display>(&mut self, name: &str, expected: T, got: T) {
        let pass = expected == got;
        self.case(name, &expected.to_string(), &got.to_string(), pass);
    }
    /// The shared routines of `exact`: square enumeration, inradius enclosure, simplicity.
    pub fn library(&mut self) {
        // 13-14-15 triangle: one inscribed square on each side a, of side a h / (a + h), h the
        // height on a (area 84): 84/13, 840/131, 2184/337.
        let sq = inscribed_squares(&poly(TRI131415));
        let mut sides: Vec<String> = sq.squares.iter().map(|s| s.side2.to_string()).collect();
        sides.sort();
        let mut want: Vec<String> = [rat(84, 13), rat(840, 131), rat(2184, 337)].iter().map(|s| (s * s).to_string()).collect();
        want.sort();
        self.case(
            "exact::inscribed_squares, triangle 13-14-15 (acute: one square on each side, side a h/(a+h) = 84/13, 840/131, 2184/337; no sliding family)",
            &format!("3 squares, side^2 {}, families 0", want.join(" ")),
            &format!("{} squares, side^2 {}, families {}", sq.squares.len(), sides.join(" "), sq.families.len()),
            sides == want && sq.families.is_empty(),
        );
        // 3-4-5 triangle: the square in the right angle has side ab/(a+b) = 12/7, the square on
        // the hypotenuse has side abc/(c^2 + ab) = 60/37.
        let sq = inscribed_squares(&poly(TRI345));
        let sides: Vec<String> = sq.squares.iter().map(|s| s.side2.to_string()).collect();
        let want = vec![(rat(12, 7) * rat(12, 7)).to_string(), (rat(60, 37) * rat(60, 37)).to_string()];
        self.case(
            "exact::inscribed_squares, right triangle 3-4-5 (square in the right angle 12/7, square on the hypotenuse 60/37), largest first",
            &format!("side^2 {}", want.join(" ")),
            &format!("side^2 {}", sides.join(" ")),
            sides == want,
        );
        // inradius of the 13-14-15 triangle: area / half perimeter = 84 / 21 = 4.
        let eps = rat(1, 1000);
        let one_eps = Q::one() + &eps;
        match enclose_rho(&poly(TRI131415), &eps, 1_000_000) {
            Ok(lo2) => {
                let hi2 = &lo2 * &one_eps * &one_eps;
                let r2 = rat(16, 1);
                self.case(
                    "exact::enclose_rho, triangle 13-14-15 (rho = area / half perimeter = 84/21 = 4), eps 1/1000",
                    "lo2 <= 16 <= lo2 (1 + eps)^2",
                    &format!("lo2 = {:.6}, hi2 = {:.6}", crate::exact::f(&lo2), crate::exact::f(&hi2)),
                    lo2 <= r2 && r2 <= hi2,
                );
            }
            Err(e) => self.case("exact::enclose_rho, triangle 13-14-15", "an enclosure of 16", &format!("error {e}"), false),
        }
        // regular 4-gon with circumradius 1: rho = 1/sqrt2.
        match enclose_rho(&poly(DIAMOND), &eps, 1_000_000) {
            Ok(lo2) => {
                let hi2 = &lo2 * &one_eps * &one_eps;
                let r2 = rat(1, 2);
                self.case(
                    "exact::enclose_rho, regular 4-gon of circumradius 1 (rho^2 = 1/2), eps 1/1000",
                    "lo2 <= 1/2 <= lo2 (1 + eps)^2",
                    &format!("lo2 = {:.6}, hi2 = {:.6}", crate::exact::f(&lo2), crate::exact::f(&hi2)),
                    lo2 <= r2 && r2 <= hi2,
                );
            }
            Err(e) => self.case("exact::enclose_rho, regular 4-gon", "an enclosure of 1/2", &format!("error {e}"), false),
        }
        // NEGATIVE: the unit square has infinitely many inscribed squares; the list must not be
        // reported as complete.
        let sq = inscribed_squares(&poly(UNIT));
        self.case(
            "NEGATIVE exact::inscribed_squares, unit square (infinitely many inscribed squares: the list must be reported incomplete)",
            "sliding families > 0",
            &format!("sliding families {}", sq.families.len()),
            !sq.families.is_empty(),
        );
        // NEGATIVE: a self-crossing path must be rejected.
        self.case(
            "NEGATIVE exact::is_simple, bow-tie 0,0;1,1;1,0;0,1 (two sides cross at (1/2, 1/2): must be rejected)",
            "not simple",
            if is_simple(&poly(BOWTIE)) { "simple" } else { "not simple" },
            !is_simple(&poly(BOWTIE)),
        );
    }
    /// Prints the verdict; stops the program with exit code 1 if a case failed.  Returns the
    /// whole block (for programs that also write it into report files).
    pub fn finish(mut self) -> String {
        let n = self.lines.len() - 1;
        if self.failed > 0 {
            self.push(format!("validation: {}: {} of {} cases FAIL; nothing is computed", self.prog, self.failed, n));
            std::process::exit(1);
        }
        self.push(format!("validation: {}: {} of {} cases PASS", self.prog, n, n));
        let mut s = self.lines.join("\n");
        s.push('\n');
        s
    }
}

/// Cases for the copies of the exact reach routine (`qpos`, `qarc`) kept in several programs:
/// reach(a, b)^2 = min over the two arcs from a to b of max(largest squared distance from a
/// to a corner inside the arc, |a - b|^2), on the 3-4-5 triangle, values found by hand.
#[macro_export]
macro_rules! validate_reach {
    ($c:expr, $qpos:ident, $qarc:ident) => {{
        let t = $crate::selfcheck::poly($crate::selfcheck::TRI345);
        let r = $crate::selfcheck::rat;
        let reach2 = |a: &$crate::exact::Pt, ea: usize, b: &$crate::exact::Pt, eb: usize| -> $crate::exact::Q {
            let (pa, pb) = ($qpos(&t, a, ea), $qpos(&t, b, eb));
            let d = { let (x, y) = (&a.0 - &b.0, &a.1 - &b.1); &x * &x + &y * &y };
            $qarc(&t, &pa, &pb, a).max(d.clone()).min($qarc(&t, &pb, &pa, a).max(d))
        };
        let p = |x: $crate::exact::Q, y: $crate::exact::Q| -> $crate::exact::Pt { (x, y) };
        $c.eq("reach^2 on the triangle 3-4-5, a = (3, 0), b = (4, 0) (joined by a straight piece of length 1; the other arc passes (0, 3))", r(1, 1), reach2(&p(r(3, 1), r(0, 1)), 0, &p(r(4, 1), r(0, 1)), 0));
        $c.eq("reach^2 on the triangle 3-4-5, a = (2, 0), b = (0, 3/2) (one arc passes (0, 0) at distance 2, the other (4, 0) at distance 2; |a - b| = 5/2)", r(25, 4), reach2(&p(r(2, 1), r(0, 1)), 0, &p(r(0, 1), r(3, 2)), 2));
        $c.eq("reach^2 on the triangle 3-4-5, a = (3, 0), b = (0, 0) given as the end of side 2 (straight piece of length 3; the other arc passes (0, 3) at distance sqrt 18)", r(9, 1), reach2(&p(r(3, 1), r(0, 1)), 0, &p(r(0, 1), r(0, 1)), 2));
        $c.eq("reach^2 on the triangle 3-4-5, a = (4, 0), b = (0, 3) (the two ends of the hypotenuse: both arcs give |a - b| = 5)", r(25, 1), reach2(&p(r(4, 1), r(0, 1)), 1, &p(r(0, 1), r(3, 1)), 1));
    }};
}

/// Cases for the copies of the machinery of `lawcheck` kept in `lawcheck`, `bridgex` and
/// `laws4`: Sturm root isolation (`roots`), jump points of first exit (`jumps`) and the count
/// of r-small labellings (`count_b`).
///
/// Known by hand: a jump point of first exit at radius r is a point p of a side, at distance r
/// from the corner E at the end of that side, such that the curve turns back into the disc at
/// E; this happens exactly when the angle of the polygon at E is acute (for r below the
/// lengths of the sides).  So J = number of acute corners: 2 for the triangle 3-4-5, 3 for
/// the triangle 13-14-15, 0 for the unit square (a right angle is the tangential case and is
/// flagged).  A labelling of a square is r-small when the
/// arc through its other three corners lies in the open disc of radius r about the first; all
/// are small for r above the diameter, none is for r below the side.
#[macro_export]
macro_rules! validate_law {
    ($c:expr, $roots:ident, $jumps:ident, $count_b:ident, $margin:ident) => {{
        use $crate::selfcheck::{poly, rat, TRI131415, TRI345, UNIT};
        let zp = |co: &[i64]| -> Vec<::num_bigint::BigInt> { co.iter().map(|x| ::num_bigint::BigInt::from(*x)).collect() };
        let tol = rat(1, 1_000_000_000);
        let near = |x: &$crate::exact::Q, n: i64, d: i64| -> bool { let e = x - rat(n, d); e < tol && -e < tol };
        // 6x^2 - 5x + 1 = (2x - 1)(3x - 1)
        let mut fl: Vec<String> = Vec::new();
        let mut rs = $roots(&zp(&[1, -5, 6]), &rat(0, 1), &rat(1, 1), 60, &mut fl);
        rs.sort();
        let ok = rs.len() == 2 && near(&rs[0], 1, 3) && near(&rs[1], 1, 2) && fl.is_empty();
        $c.case("Sturm: roots of 6x^2 - 5x + 1 = (2x - 1)(3x - 1) in (0, 1)", "2 roots, at 1/3 and 1/2, no flag", &format!("{} roots at {:?}, flags {:?}", rs.len(), rs.iter().map(|x| format!("{:.9}", $crate::exact::f(x))).collect::<Vec<_>>(), fl), ok);
        // x^2 - 2 on (0, 2): one root r with (r - 1e-9)^2 < 2 < (r + 1e-9)^2
        let mut fl: Vec<String> = Vec::new();
        let rs = $roots(&zp(&[-2, 0, 1]), &rat(0, 1), &rat(2, 1), 60, &mut fl);
        let ok = rs.len() == 1 && { let (a, b) = (&rs[0] - &tol, &rs[0] + &tol); &a * &a < rat(2, 1) && rat(2, 1) < &b * &b } && fl.is_empty();
        $c.case("Sturm: roots of x^2 - 2 in (0, 2)", "1 root r with (r - 1e-9)^2 < 2 < (r + 1e-9)^2, no flag", &format!("{} roots at {:?}, flags {:?}", rs.len(), rs.iter().map(|x| format!("{:.9}", $crate::exact::f(x))).collect::<Vec<_>>(), fl), ok);
        let mut fl: Vec<String> = Vec::new();
        let rs = $roots(&zp(&[1, 0, 1]), &rat(-5, 1), &rat(5, 1), 60, &mut fl);
        $c.case("Sturm: roots of x^2 + 1 in (-5, 5)", "0 roots, no flag", &format!("{} roots, flags {:?}", rs.len(), fl), rs.is_empty() && fl.is_empty());
        // NEGATIVE: a double root must be flagged, not counted silently
        let mut fl: Vec<String> = Vec::new();
        let _ = $roots(&zp(&[1, -4, 4]), &rat(0, 1), &rat(1, 1), 60, &mut fl);
        $c.case("NEGATIVE Sturm: (2x - 1)^2 in (0, 1) (double root: the count is not certain, must be flagged)", "flag: polynomial not squarefree", &format!("flags {:?}", fl), fl.iter().any(|s| s.contains("not squarefree")));
        // NEGATIVE: a root at an end of the interval must be flagged
        let mut fl: Vec<String> = Vec::new();
        let _ = $roots(&zp(&[-1, 1]), &rat(0, 1), &rat(1, 1), 60, &mut fl);
        $c.case("NEGATIVE Sturm: x - 1 in (0, 1) (root at the end of the interval: must be flagged)", "flag: root at an end of the interval", &format!("flags {:?}", fl), fl.iter().any(|s| s.contains("root at an end")));
        // jump points: number of acute corners
        let r2 = rat(1, 4);
        // (at a right angle the turn back is tangential: not a jump point, and flagged)
        for (name, text, want, tang) in [("right triangle 3-4-5 (2 acute corners, 1 right angle)", TRI345, 2usize, true), ("triangle 13-14-15 (3 acute corners)", TRI131415, 3, false), ("NEGATIVE unit square (4 right angles, no acute corner: no jump point may be reported, the tangential touches must be flagged)", UNIT, 0, true)] {
            let v = poly(text);
            let (mut mg, mut fl) = ($margin::new(), Vec::new());
            let (js, _) = $jumps(&v, &r2, &mut mg, &mut fl);
            fl.sort();
            fl.dedup();
            let wantfl: Vec<String> = if tang { vec!["tangential touch".to_string()] } else { vec![] };
            $c.case(&format!("jump points of first exit at radius 1/2, {name}"), &format!("J = {want}, flags {:?}", wantfl), &format!("J = {}, flags {:?}", js.len(), fl), js.len() == want && fl == wantfl);
        }
        // r-small labellings of the two squares of the 3-4-5 triangle (sides 12/7, 60/37; diameter 5)
        let v = poly(TRI345);
        let sq = $crate::exact::inscribed_squares(&v);
        let b = $count_b(&v, &sq, &rat(1, 1));
        $c.case("r-small labellings, triangle 3-4-5, r = 1 (below both sides 12/7, 60/37: none is small, both squares r-large)", "squares 2, B = 0, large 2", &format!("squares {}, B = {}, large {}", b.total, b.b, b.large), b.total == 2 && b.b == 0 && b.large == 2);
        let b = $count_b(&v, &sq, &rat(36, 1));
        $c.case("r-small labellings, triangle 3-4-5, r = 6 (above the diameter 5: all 4 labellings of both squares are small)", "squares 2, B = 8, large 0", &format!("squares {}, B = {}, large {}", b.total, b.b, b.large), b.total == 2 && b.b == 8 && b.large == 0);
    }};
}
