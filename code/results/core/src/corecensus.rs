//! corecensus: the "core" of a polygon at a scale tau, by iterated cuts, for the note
//! drafts/moonshot-core-lemma.md (2026-12-02).  New, unreviewed.  All decisions exact
//! (BigRational); the joint criterion is decided by the project's program gapj (called as a
//! subprocess; its own validation block is checked for "PASS" counts and a failure aborts).
//!
//! One polygon per run:
//!   corecensus --gapj PATH_TO_GAPJ --file POLY --glo G_LO [--name N] [--maxcuts 8] [--secs 60]
//!   corecensus --gapj PATH_TO_GAPJ --validate
//! tau = G_LO - 2e-9 (G_LO: certified lower bound of g_mid printed to 9 places, as in jcensus).
//! Loop, K_0 = P:
//!   gapj on K_i at tau^2.  GOOD -> stop (CORE_GOOD after i cuts).  UNDECIDED / OUT / timeout ->
//!   stop (UNDECIDED).  BAD with the exact witness pair (p, q), |p - q| < tau, neither arc
//!   confined: let m = (p + q)/2 and rho_lo(K_i) from exact::enclose_rho.  If exactly one of the
//!   two arcs lies in the open disc B(m, rho_lo(K_i)) (max of |x - m|^2 over its corners and
//!   ends < rho_lo^2), that arc is replaced by the chord [p, q]: K_{i+1}.  If none: stop
//!   (NO_ARC_IN_DISC; cannot happen for i = 0 when tau < g_mid, up to rho_lo < rho).  If K_{i+1}
//!   is not a simple polygon: stop (CHORD_NOT_CLEAN).
//! Reported per cut: door (chord midpoint strictly inside K_i) or notch (strictly outside) or
//! boundary; chord / tau; corners removed.  At CORE_GOOD: the exact list of inscribed squares of
//! the core; number of cyclic squares of side >= tau, with and without a corner on an inserted
//! chord.  A cyclic square of the core with no corner on an inserted chord is a cyclic square of
//! P (the core lies in P u chords, and the order of the surviving points is that of P).
//! The corner-on-chord test uses the inserted chords that are sides of the final core (a chord
//! removed by a later cut is not part of the core).  A corner at an end point of a chord counts
//! as on the chord (it is a point of P all the same, so "off-chord" is undercounted, never over).
use doorways::exact::{area2, bd2, enclose_rho, f, inscribed_squares, inside, is_simple, parse_poly, parse_q, seg_d2, Pt, Q};
use doorways::selfcheck::{poly, rat, Checks};
use num_traits::{Signed, Zero};
use std::process::Command;

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn d2(a: &Pt, b: &Pt) -> Q { let s = sub(a, b); dot(&s, &s) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn lerp(a: &Pt, b: &Pt, t: &Q) -> Pt { (&a.0 + t * (&b.0 - &a.0), &a.1 + t * (&b.1 - &a.1)) }
fn fmt_poly(v: &[Pt]) -> String { v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";") }
fn push(k: &mut Vec<Pt>, p: &Pt) { if k.last() != Some(p) { k.push(p.clone()); } }
fn close(mut k: Vec<Pt>) -> Vec<Pt> { while k.len() > 1 && k.first() == k.last() { k.pop(); } k }

/// The two arcs of the pair (edge i, s), (edge j, t) as point lists: forward p -> q, backward q -> p.
fn two_arcs(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> (Pt, Pt, Vec<Pt>, Vec<Pt>) {
    let n = v.len();
    let p = lerp(&v[i], &v[(i + 1) % n], s);
    let r = lerp(&v[j], &v[(j + 1) % n], t);
    let mut fw = vec![p.clone()];
    let mut k = (i + 1) % n;
    loop { push(&mut fw, &v[k]); if k == j { break } k = (k + 1) % n; }
    push(&mut fw, &r);
    let mut bw = vec![r.clone()];
    let mut k = (j + 1) % n;
    loop { push(&mut bw, &v[k]); if k == i { break } k = (k + 1) % n; }
    push(&mut bw, &p);
    (p, r, fw, bw)
}
/// K = (kept arc) closed by the chord.
fn cut(kept: &[Pt]) -> Vec<Pt> { close(kept.to_vec()) }
fn in_disc(arc: &[Pt], m: &Pt, r2: &Q) -> bool { arc.iter().all(|x| d2(x, m) < *r2) }

fn cyclic(v: &[Pt], edges: &[usize; 4], corners: &[Pt; 4]) -> bool {
    let key: Vec<(usize, Q)> = (0..4).map(|k| (edges[k], d2(&corners[k], &v[edges[k]]))).collect();
    let mut idx: Vec<usize> = (0..4).collect();
    idx.sort_by(|&a, &b| key[a].cmp(&key[b]));
    let up = (0..4).all(|k| (idx[k] + 1) % 4 == idx[(k + 1) % 4]);
    let dn = (0..4).all(|k| (idx[k] + 3) % 4 == idx[(k + 1) % 4]);
    up || dn
}

enum G { Good, Bad(usize, Q, usize, Q), Other(String) }
fn gapj(bin: &str, v: &[Pt], tau2: &Q, secs: u64, tmp: &str) -> G {
    std::fs::write(tmp, fmt_poly(v) + "\n").expect("write tmp");
    let out = Command::new("timeout").arg(secs.to_string()).arg(bin).args(["--file", tmp, "--tau2", &tau2.to_string(), "--name", "K"]).output().expect("run gapj");
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    if text.contains(": FAIL") { eprintln!("gapj validation FAIL"); std::process::exit(1); }
    let Some(row) = text.lines().find(|l| l.starts_with("ROW\t")) else {
        let e = text.lines().find(|l| l.starts_with("ERROR")).unwrap_or("timeout or no row");
        return G::Other(e.to_string());
    };
    let fl: Vec<&str> = row.split('\t').collect();
    match fl[3] {
        "GOOD" => G::Good,
        "BAD" => {
            // "... witness edge I s = S, edge J t = T: p = ..."
            let m = fl[4];
            let a = m.find("witness edge ").expect("witness") + 13;
            let rest = &m[a..];
            let (i, rest) = rest.split_once(" s = ").unwrap();
            let (s, rest) = rest.split_once(", edge ").unwrap();
            let (j, rest) = rest.split_once(" t = ").unwrap();
            let (t, _) = rest.split_once(':').unwrap();
            G::Bad(i.trim().parse().unwrap(), parse_q(s).unwrap(), j.trim().parse().unwrap(), parse_q(t).unwrap())
        }
        x => G::Other(x.to_string()),
    }
}

struct Out { status: String, cuts: Vec<String>, k: Vec<Pt>, chords: Vec<(Pt, Pt)> }
fn core(bin: &str, v0: &[Pt], tau2: &Q, maxcuts: usize, secs: u64, tmp: &str) -> Out {
    let mut k = v0.to_vec();
    let mut cuts = vec![];
    let mut chords = vec![];
    let eps = rat(1, 100000);
    loop {
        match gapj(bin, &k, tau2, secs, tmp) {
            G::Good => return Out { status: "CORE_GOOD".into(), cuts, k, chords },
            G::Other(e) => return Out { status: format!("UNDECIDED({e})"), cuts, k, chords },
            G::Bad(i, s, j, t) => {
                if cuts.len() >= maxcuts { return Out { status: "MAXCUTS".into(), cuts, k, chords }; }
                let (p, r, fw, bw) = two_arcs(&k, i, &s, j, &t);
                let m = mid(&p, &r);
                let rho2 = match enclose_rho(&k, &eps, 2_000_000) { Ok(x) => x, Err(e) => return Out { status: format!("UNDECIDED(rho: {e})"), cuts, k, chords } };
                let (a, b) = (in_disc(&fw, &m, &rho2), in_disc(&bw, &m, &rho2));
                let kept = match (a, b) { (true, false) => &bw, (false, true) => &fw, (false, false) => return Out { status: "NO_ARC_IN_DISC".into(), cuts, k, chords }, (true, true) => return Out { status: "BOTH_ARCS_IN_DISC(impossible)".into(), cuts, k, chords } };
                let removed = if a { fw.len() } else { bw.len() } - 2;
                let kind = if inside(&k, &m) { "door" } else if bd2(&k, &m).is_zero() { "boundary" } else { "notch" };
                let nk = cut(kept);
                let dd = d2(&p, &r);
                cuts.push(format!("{kind} chord/tau {:.4} removed {removed} corners", (f(&dd) / f(tau2)).sqrt()));
                if nk.len() < 3 || !is_simple(&nk) || !area2(&nk).is_positive() { return Out { status: "CHORD_NOT_CLEAN".into(), cuts, k, chords }; }
                chords.push((p, r));
                k = nk;
            }
        }
    }
}

fn squares(k: &[Pt], chords: &[(Pt, Pt)], tau2: &Q) -> (usize, usize, usize, usize) {
    // only the chords that are sides of the final core (both ends consecutive corners of k)
    let n = k.len();
    let fin: Vec<&(Pt, Pt)> = chords.iter().filter(|(a, b)| (0..n).any(|i| (&k[i] == a && &k[(i + 1) % n] == b) || (&k[i] == b && &k[(i + 1) % n] == a))).collect();
    let sq = inscribed_squares(k);
    let (mut with, mut without) = (0, 0);
    for s in &sq.squares {
        if s.side2 < *tau2 || !cyclic(k, &s.edges, &s.corners) { continue; }
        let on = s.corners.iter().any(|c| fin.iter().any(|(a, b)| seg_d2(c, a, b).is_zero()));
        if on { with += 1 } else { without += 1 }
    }
    println!("INFO chords inserted {}, of which sides of the final core {}", chords.len(), fin.len());
    (sq.squares.len(), sq.families.len(), with, without)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let bin = get("--gapj").expect("--gapj PATH");
    let secs: u64 = get("--secs").map(|x| x.parse().unwrap()).unwrap_or(60);
    let maxcuts: usize = get("--maxcuts").map(|x| x.parse().unwrap()).unwrap_or(8);
    let tmp = format!("{}/corecensus_{}.poly", std::env::temp_dir().display(), std::process::id());
    let tmp = get("--tmp").unwrap_or(tmp);

    let mut ch = Checks::new("corecensus");
    // cut geometry: a 4-square with a 1 x 1 bump on its top side; cutting the bump gives the square (area 16).
    let bump = poly("0,0;4,0;4,4;5/2,4;5/2,5;3/2,5;3/2,4;0,4");
    let (p, r, fw, bw) = two_arcs(&bump, 2, &q(1), 6, &q(0));
    ch.eq("two_arcs on the bumped square: forward arc has 4 points, backward 6", "4,6".to_string(), format!("{},{}", fw.len(), bw.len()));
    let kb = cut(&bw);
    ch.eq("cut: twice the area of the bumped square without the bump = 32", q(32), area2(&kb));
    ch.eq("cut: chord^2 = 1", q(1), d2(&p, &r));
    ch.case("in_disc: the bump lies in B(m, 6/5)", "true", &in_disc(&fw, &mid(&p, &r), &rat(36, 25)).to_string(), in_disc(&fw, &mid(&p, &r), &rat(36, 25)));
    ch.case("NEGATIVE in_disc: the rest of the square does not lie in B(m, 2)", "false", &in_disc(&bw, &mid(&p, &r), &q(4)).to_string(), !in_disc(&bw, &mid(&p, &r), &q(4)));
    ch.case("NEGATIVE in_disc: the bump is not in B(m, 1) (corner at distance sqrt(5)/2)", "false", &in_disc(&fw, &mid(&p, &r), &q(1)).to_string(), !in_disc(&fw, &mid(&p, &r), &q(1)));
    // whole pipeline, known answers: (a) the 3-4-5 triangle at tau = 1 is refused by gapj (tau > (2/sqrt5) rho): UNDECIDED, no cut;
    let tri = poly("0,0;4,0;0,3");
    let o = core(&bin, &tri, &q(1), 4, 30, &tmp);
    ch.case("NEGATIVE pipeline: 3-4-5 triangle at tau = 1 refused, no cut", "UNDECIDED.., 0 cuts", &format!("{}, {} cuts", o.status, o.cuts.len()), o.status.starts_with("UNDECIDED") && o.cuts.is_empty());
    // (b) a 100-square (rho = 50) with a room 20 x 25 behind a neck 10 wide and 5 long, tau = 11: pairs across the
    //     neck are closer than tau and the room is not confined (width 20, F >= 25, E >= 25): BAD; the cut is
    //     somewhere across the neck; what is left is the square with a stub of the neck (width 10 < tau: confined): GOOD.
    let deep = poly("0,0;100,0;100,100;55,100;55,105;60,105;60,130;40,130;40,105;45,105;45,100;0,100");
    let o = core(&bin, &deep, &q(121), 4, 30, &tmp);
    let a2 = area2(&o.k);
    ch.case("pipeline: 100-square with a 20 x 25 room behind a 10 x 5 neck at tau = 11: one door cut, core = the square with a stub, GOOD", "CORE_GOOD, 1 cut (door), 20000 <= 2 area <= 20100", &format!("{}, {} cut [{}], 2 area {}", o.status, o.cuts.len(), o.cuts.join(";"), a2), o.status == "CORE_GOOD" && o.cuts.len() == 1 && o.cuts[0].starts_with("door") && a2 >= q(20000) && a2 <= q(20100));
    let (_, fam, with, without) = squares(&o.k, &o.chords, &q(121));
    ch.case("NEGATIVE squares: the core is a square (sliding families reported)", "families > 0", &format!("families {fam}, with {with}, without {without}"), fam > 0);
    // (c) the same at tau = 9: the door (10) is longer than tau: GOOD with no cut
    let o = core(&bin, &deep, &q(81), 4, 30, &tmp);
    ch.case("pipeline: the same polygon at tau = 9: GOOD with no cut", "CORE_GOOD, 0 cuts", &format!("{}, {} cuts", o.status, o.cuts.len()), o.status == "CORE_GOOD" && o.cuts.is_empty());
    ch.finish();
    if args.iter().any(|a| a == "--validate") { return; }

    let path = get("--file").expect("--file");
    let name = get("--name").unwrap_or(path.clone());
    let v = parse_poly(std::fs::read_to_string(&path).expect("read").lines().next().unwrap()).expect("parse");
    let glo = parse_q(&get("--glo").expect("--glo")).unwrap();
    let tau = &glo - rat(2, 1_000_000_000);
    let tau2 = &tau * &tau;
    let o = core(&bin, &v, &tau2, maxcuts, secs, &tmp);
    let sqs = if o.status == "CORE_GOOD" { let (a, b, c, d) = squares(&o.k, &o.chords, &tau2); format!("squares {a} families {b}; cyclic side>=tau: on-chord {c}, off-chord {d}") } else { "-".into() };
    println!("ROW\t{name}\tn {}\ttau {:.9}\t{}\tcuts {}\t[{}]\tcore n {}\t{}\tcore simple {}", v.len(), f(&tau), o.status, o.cuts.len(), o.cuts.join("; "), o.k.len(), sqs, is_simple(&o.k));
    if let Some(d) = get("--out") { std::fs::write(d, fmt_poly(&o.k) + "\n").ok(); }
    let _ = std::fs::remove_file(&tmp);
}
