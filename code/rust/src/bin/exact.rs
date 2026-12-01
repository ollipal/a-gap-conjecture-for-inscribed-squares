//! Exact report for one polygon: inscribed squares, doorways (splits), area shares, inradius,
//! and the yardsticks r* and Y_A(theta).  See `doorways::exact` for what is proved and how.
//!
//!   exact "x,y;x,y;..." [--eps 1/1000] [--theta 1/50,3/25,1/5] [--no-squares] [--turning]
//!        --turning: also a PROVED enclosure of the bounded-turning constant K
//!        --keps 1/100: its relative width
//!        --no-doorways: only the squares, the diameter and the enclosure of K
//!        --no-splits: as --no-doorways, plus the inradius (for polygons with many edges)
//!   exact --file PATH        first line starting with POLY, or a bare vertex list
//!   exact --selftest
use doorways::exact::{analyse, diameter2, f, inscribed_squares, is_simple, parse_poly, parse_q, sqrt_down, sqrt_up, turning_enclose, turning_lower, yard_area, Pt, Q};
use num_traits::Zero;
use std::process::ExitCode;

fn report(v: &[Pt], eps: &Q, thetas: &[Q], squares: bool, turning: bool, keps: &Q, doorways: bool, rho_too: bool) -> Result<(), String> {
    if !is_simple(v) {
        println!("NOT SIMPLE");
        return Ok(());
    }
    if !doorways {
        // squares, diameter, inradius and the bounded-turning constant; no splits
        let sq = inscribed_squares(v);
        let s2 = sq.squares.first().map(|s| s.side2.clone()).ok_or("no inscribed square found")?;
        let diam2 = diameter2(v);
        println!("vertices {}  simple true", v.len());
        println!(
            "inscribed squares {}   edge quadruples leaving a family of squares {}   largest side {:.9}",
            sq.squares.len(), sq.families.len(), f(&s2).sqrt()
        );
        let (lo2, hi) = turning_enclose(v, keps, 200_000_000)?;
        println!("bounded turning K in [{:.6}, {:.6}]   (PROVED: witness and covering, eps = {keps})", f(&sqrt_down(&lo2)), f(&hi));
        println!("diameter in [{:.6}, {:.6}]", f(&sqrt_down(&diam2)), f(&sqrt_up(&diam2)));
        println!(
            "S K / diameter in [{:.8}, {:.8}]   (S and diameter exact, K enclosed)",
            f(&(sqrt_down(&s2) * sqrt_down(&lo2) / sqrt_up(&diam2))),
            f(&(sqrt_up(&s2) * &hi / sqrt_down(&diam2)))
        );
        if rho_too {
            let r2 = doorways::exact::enclose_rho(v, eps, 20_000_000)?;
            let (rlo, rhi) = (sqrt_down(&r2), sqrt_up(&r2) * (Q::from_integer(1.into()) + eps));
            println!("inradius rho in [{:.9}, {:.9}]   (witness and covering, eps = {eps})", f(&rlo), f(&rhi));
            println!(
                "S K / rho in [{:.6}, {:.6}]   (S exact, K and rho enclosed)",
                f(&(sqrt_down(&s2) * sqrt_down(&lo2) / &rhi)),
                f(&(sqrt_up(&s2) * &hi / &rlo))
            );
        }
        return Ok(());
    }
    let res = analyse(v, eps)?;
    println!("vertices {}  simple true  area {:.6}", v.len(), f(&res.area));
    println!("inradius rho in [{:.9}, {:.9}]   (witness and covering, eps = {eps})", f(&res.rho_lo), f(&res.rho_hi));
    println!(
        "splits {}   saddle chords proved not to split {}   undecided {}   chords that are not saddles {}",
        res.splits.len(),
        res.non_splits,
        res.undecided.len(),
        res.filtered
    );
    if res.filtered_lower > 0 {
        println!("  WARNING: {} non-saddle chord(s) below the lowest split separate two deep places; r* below is too high", res.filtered_lower);
    }
    for s in &res.splits {
        println!(
            "  split level {:.9}  share {:.6}  both sides at least {:.3} x deeper  from ({:.5},{:.5}) to ({:.5},{:.5})   r^2 = {}",
            f(&s.r2).sqrt(),
            f(&s.share),
            f(&(sqrt_down(&s.depth2) / sqrt_up(&s.r2))),
            f(&s.a.0),
            f(&s.a.1),
            f(&s.b.0),
            f(&s.b.1),
            if s.r2.denom().bits() < 64 { s.r2.to_string() } else { format!("{:.12}", f(&s.r2)) }
        );
    }
    for s in &res.undecided {
        println!(
            "  UNDECIDED level {:.9} share {:.6} from ({:.5},{:.5}) to ({:.5},{:.5}): a side exceeds the level by less than eps",
            f(&s.r2).sqrt(),
            f(&s.share),
            f(&s.a.0),
            f(&s.a.1),
            f(&s.b.0),
            f(&s.b.1)
        );
    }
    let mut s2: Option<Q> = None;
    if squares {
        let sq = inscribed_squares(v);
        s2 = sq.squares.first().map(|s| s.side2.clone());
        println!(
            "inscribed squares {}   edge quadruples leaving a family of squares {}   largest side {:.9}",
            sq.squares.len(),
            sq.families.len(),
            s2.as_ref().map_or(f64::NAN, |x| f(x).sqrt())
        );
        for s in &sq.squares {
            println!(
                "  side {:.9}  edges {:?}  corners {}",
                f(&s.side2).sqrt(),
                s.edges,
                s.corners.iter().map(|c| format!("({:.6},{:.6})", f(&c.0), f(&c.1))).collect::<Vec<_>>().join(" ")
            );
        }
        if !sq.families.is_empty() {
            println!("  WARNING: the list of squares is not complete (families on {:?} ...)", sq.families[0]);
        }
    }
    let line = |name: String, y: (Q, Q, bool)| {
        let (lo, hi, is_split) = y;
        let tail = match &s2 {
            Some(s2) if !lo.is_zero() => format!("   S / Y in [{:.6}, {:.6}]", f(&(sqrt_down(s2) / &hi)), f(&(sqrt_up(s2) / &lo))),
            _ => String::new(),
        };
        println!("{name:<24} in [{:.9}, {:.9}]  ({}){tail}", f(&lo), f(&hi), if is_split { "a split level" } else { "no such split: the inradius" });
    };
    // bounded turning: a proved lower bound for K, and with it a lower bound for S K / diam
    let (k2, ka, kb) = turning_lower(v, 8);
    let diam2 = diameter2(v);
    println!(
        "bounded turning K >= {:.6}  (witness pair ({:.5},{:.5}), ({:.5},{:.5}); lower bound only)   diameter {:.6}",
        f(&sqrt_down(&k2)), f(&ka.0), f(&ka.1), f(&kb.0), f(&kb.1), f(&sqrt_down(&diam2))
    );
    if let Some(s2) = &s2 {
        println!("S K / diameter >= {:.6}   S / diameter = {:.8}", f(&(sqrt_down(s2) * sqrt_down(&k2) / sqrt_up(&diam2))), f(&(sqrt_down(s2) / sqrt_up(&diam2))));
        println!("S K / rho >= {:.6}   (PROVED lower bound: S exact, K from the witness pair, rho from its upper bound)", f(&(sqrt_down(s2) * sqrt_down(&k2) / &res.rho_hi)));
    }
    if turning {
        let keps = keps.clone();
        let (lo2, hi) = turning_enclose(v, &keps, 20_000_000)?;
        println!("bounded turning K in [{:.6}, {:.6}]   (PROVED: witness and covering, eps = {keps})", f(&sqrt_down(&lo2)), f(&hi));
        if let Some(s2) = &s2 {
            println!(
                "S K / rho in [{:.6}, {:.6}]   (S exact, K and rho enclosed)",
                f(&(sqrt_down(s2) * sqrt_down(&lo2) / &res.rho_hi)),
                f(&(sqrt_up(s2) * &hi / &res.rho_lo))
            );
        }
    }
    line("r* (trapped ball)".into(), yard_area(&res, &Q::zero()));
    for th in thetas {
        line(format!("Y_A(theta = {th})"), yard_area(&res, th));
    }
    Ok(())
}

fn selftest() -> Result<bool, String> {
    let mut ok = true;
    let mut check = |cond: bool, text: String| {
        println!("{}{text}", if cond { "  ok    " } else { "  FAIL  " });
        ok &= cond;
    };
    let eps = parse_q("1/1000")?;
    // squares: a 4 x 3 rectangle has sliding families; the pentagon of the paper has one square
    let pent = parse_poly("1,2;3,5;8,0;7,7;0,8")?;
    let sq = inscribed_squares(&pent);
    check(sq.squares.len() == 1 && sq.families.is_empty(), format!("pentagon (1,2),(3,5),(8,0),(7,7),(0,8): {} square", sq.squares.len()));
    check((f(&sq.squares[0].side2).sqrt() - 2.5686).abs() < 1e-4, format!("its side is {:.4} (paper: 2.5686)", f(&sq.squares[0].side2).sqrt()));
    let rect = parse_poly("0,0;4,0;4,3;0,3")?;
    check(!inscribed_squares(&rect).families.is_empty(), "rectangle 4 x 3: sliding families are reported".into());
    let r = analyse(&rect, &eps)?;
    check(r.splits.is_empty() && r.undecided.is_empty(), "rectangle: no split".into());
    check(r.rho_lo <= parse_q("3/2")? && parse_q("3/2")? <= r.rho_hi, "rectangle 4 x 3: inradius 3/2 enclosed".into());
    // the dumbbell of the conjecture paper
    let d = parse_poly("-3,-1.2;-1,-1.3;-0.9,-0.35;1,-0.42;1.1,-1.4;3.2,-1.1;3,1.3;1.05,1.2;0.9,0.4;-1,0.33;-1.1,1.3;-3.1,1.1")?;
    let r = analyse(&d, &eps)?;
    let (_, hi, sp) = yard_area(&r, &Q::zero());
    check(sp && (f(&hi) - 0.3416).abs() < 1e-3, format!("dumbbell: r* = {:.4} (paper: 0.3416)", f(&hi)));
    let sq = inscribed_squares(&d);
    check(sq.squares.len() == 11 && (f(&sq.squares[0].side2).sqrt() - 2.5842).abs() < 1e-4, format!("dumbbell: {} squares, largest {:.4} (paper: 11, 2.5842)", sq.squares.len(), f(&sq.squares[0].side2).sqrt()));
    // the three-room 13-gon P(40)
    let spec: [(i64, i64, i64, i64); 13] = [(-8, 0, 0, 3), (0, 0, -3, -3), (-6, 0, 3, -1), (-6, -6, -2, 1), (0, -6, 4, -2), (0, 0, 3, -16), (0, -7, 7, -1), (6, -8, 8, 2), (6, 0, 5, 1), (0, 0, 9, 0), (0, 0, 0, 9), (0, 6, 4, 1), (-7, 6, -8, 1)];
    let p40 = parse_poly(&spec.iter().map(|&(x, y, dx, dy)| format!("{},{}", 40 * x + dx, 40 * y + dy)).collect::<Vec<_>>().join(";"))?;
    let r = analyse(&p40, &eps)?;
    let lv: Vec<String> = r.splits.iter().map(|s| format!("{:.4}", f(&s.r2).sqrt())).collect();
    check(lv == ["5.3033", "7.1589", "8.5440"], format!("P(40): splits {lv:?} (floating program: 5.3033, 7.1589, 8.5440)"));
    check(r.splits[0].r2 == parse_q("225/8")?, "P(40): lowest split r^2 = 225/8 exactly".into());
    check(r.filtered_lower == 0, "P(40): no non-saddle chord below the lowest split".into());
    let sq = inscribed_squares(&p40);
    check(sq.squares.len() == 1 && (f(&sq.squares[0].side2).sqrt() - 33.059).abs() < 1e-3, format!("P(40): {} square of side {:.3} (paper: 1, 33.06)", sq.squares.len(), f(&sq.squares[0].side2).sqrt()));
    // bounded turning: a square has K = sqrt 2 (opposite corners, across the diagonal ... or
    // midpoints of opposite sides); a 1 x 10 rectangle has K = sqrt(26) (from the middle of a
    // long side to the middle of the other: the nearer arc reaches a corner at distance sqrt(26))
    let k_eps = parse_q("1/100")?;
    let (lo2, hi) = turning_enclose(&parse_poly("0,0;1,0;1,10;0,10")?, &k_eps, 2_000_000)?;
    check(f(&sqrt_down(&lo2)) <= 26f64.sqrt() + 1e-9 && 26f64.sqrt() <= f(&hi) + 1e-9, format!("rectangle 1 x 10: K in [{:.4}, {:.4}], expected sqrt 26 = 5.0990", f(&sqrt_down(&lo2)), f(&hi)));
    let (lo2, hi) = turning_enclose(&parse_poly("0,0;4,0;4,3;0,3")?, &k_eps, 2_000_000)?;
    check(f(&hi) < 2.6 && f(&sqrt_down(&lo2)) >= 1.0, format!("rectangle 4 x 3: K in [{:.4}, {:.4}]", f(&sqrt_down(&lo2)), f(&hi)));
    println!("{}", if ok { "ALL OK" } else { "FAILED" });
    Ok(ok)
}

fn run() -> Result<bool, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--selftest") {
        return selftest();
    }
    let (mut eps, mut thetas, mut text, mut squares) = (parse_q("1/1000")?, vec![parse_q("1/50")?, parse_q("3/25")?, parse_q("1/5")?], None, true);
    let mut turning = false;
    let mut doorways = true;
    let mut rho_too = false;
    let mut keps = parse_q("1/100")?;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--eps" => {
                eps = parse_q(args.get(i + 1).ok_or("--eps needs a value")?)?;
                i += 1;
            }
            "--theta" => {
                thetas = args.get(i + 1).ok_or("--theta needs a value")?.split(',').map(parse_q).collect::<Result<_, _>>()?;
                i += 1;
            }
            "--no-squares" => squares = false,
            "--turning" => turning = true,
            "--no-doorways" => doorways = false,
            "--no-splits" => {
                doorways = false;
                rho_too = true;
            }
            "--keps" => {
                keps = parse_q(args.get(i + 1).ok_or("--keps needs a value")?)?;
                i += 1;
            }
            "--file" => {
                let body = std::fs::read_to_string(args.get(i + 1).ok_or("--file needs a path")?).map_err(|e| e.to_string())?;
                let lines: Vec<&str> = body.lines().filter(|l| !l.trim().is_empty()).collect();
                let line = lines.iter().find(|l| l.starts_with("POLY")).or(lines.first()).ok_or("empty file")?;
                text = Some((*line).to_string());
                i += 1;
            }
            other => text = Some(other.to_string()),
        }
        i += 1;
    }
    let Some(text) = text else {
        println!("usage: exact \"x,y;x,y;...\" [--eps 1/1000] [--theta 1/50,3/25] [--no-squares] | --file PATH | --selftest");
        return Ok(false);
    };
    report(&parse_poly(&text)?, &eps, &thetas, squares, turning, &keps, doorways, rho_too)?;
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
