// refbeadrect: referee's variant of beadrect.rs with the diagonal angle phi as an INTERVAL.
// For drafts/referee-beads-dividing-line.md (the author's working notes, not part of this repository), section "phi as an interval".
//
// Build:  cargo build --release --bin refbeadrect      (from code/rust; uses coilline.rs as its library, as beadrect.rs does)
// Run:    refbeadrect DELTA SECONDS [THREADS]
//
// STATEMENT CERTIFIED (only if the run ends with "RESULT (CERTIFIED)", 0 undecided boxes, within the time limit):
//   bead c = 1/2, k = 4; explicit arms E0 = { A(p), B(p) : -0.95 <= p <= 3.002 }, F = { 0 <= x <= x(3.002) };
//   for EVERY phi_s in [pi/2 - DELTA, pi/2] (that is: every rectangle whose diagonals make an angle phi with
//   |phi - pi/2| <= DELTA) there is no rectangle with corners a, b, Q1, Q2 such that a = A(pa), -0.95 <= pa,
//   x(a) >= 0.01; b = A(pb) or B(pb), pa <= pb <= 3.002; (a, b) a side (short or long, either orientation) or a
//   diagonal (either orientation); Q1, Q2 in E0 or F with x <= x(a).
// METHOD: branch and bound on (pa, pb, phi). The discard tests (G), (D) are those of coilline.rs, called
//   unchanged; the pattern handed to (G) carries tan(phi/2), cot(phi/2), cos phi, sin phi as intervals over the
//   current phi-box (Pat already stores intervals), and (D) is called with FAC = sup 1/sin(phi_s/2) over the
//   whole phi-interval. A box is split in phi when the phi-width moves the fourth corners more than the
//   parameter widths do. Boxes whose parameter widths fall below MINW are UNDECIDED; what the program cannot
//   decide it reports as undecided.
// VALIDATION (printed first; the program aborts on failure): elementary functions; the refereed control square;
//   on the control bead c = k = 1/2, rectangles of three shapes INSIDE the phi-interval are found (FLOAT),
//   Krawczyk certified, and (i) nested boxes (pa, pb, phi-subinterval) containing each of them are kept by the
//   tests called with the interval pattern, (ii) the three-dimensional branch and bound on a window around
//   one of them never discards a box containing it and ends with an UNDECIDED box that contains it.
// The thin-zone hypotheses (Q'), (S'), (L') are evaluated with phi_s as the interval (thin_check of coilline.rs,
//   which takes phi_s as an interval; kappa, t_max, eta are then bounds over the interval).

#[path = "coilline.rs"]
mod cl;
use cl::*;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// the six labelled patterns for phi_s in the interval ph (subset of (0, pi/2 + tiny]); same order as cl::shape
fn pats_for(ph: I) -> Vec<Pat> {
    let (sh, ch) = i_sin_cos(ph * I::p(0.5));
    assert!(sh.lo > 0.0 && ch.lo > 0.0);
    let t = sh / ch;
    let ti = ch / sh;
    let (s, c) = i_sin_cos(ph);
    vec![
        Pat::Side { tau: t, left: true },
        Pat::Side { tau: t, left: false },
        Pat::Side { tau: ti, left: true },
        Pat::Side { tau: ti, left: false },
        Pat::Diag { cs: c, sn: s },
        Pat::Diag { cs: c, sn: -s },
    ]
}

#[derive(Default, Clone)]
struct St3 {
    general: u64,
    disc: u64,
    outside: u64,
    undecided: Vec<(I, I, I)>,
    nund: u64,
    maxdepth: u32,
    phisplits: u64,
    minphiw: f64,
    witness_undecided: bool,
}

struct Ctl<'a> {
    t0: Instant,
    limit: f64,
    stop: &'a AtomicBool,
    boxes: &'a AtomicU64,
}

// three-dimensional branch and bound. witness: a point (pa, pb, phi) known to be a rectangle (validation);
// discarding a box that contains it is a failure of the tool.
fn bnb3(m: &Model, sb: f64, kind: usize, fac: f64, ia: I, ib: I, iph: I, minw: f64, st: &mut St3, ctl: &Ctl, witness: Option<[I; 3]>) {
    let mut stack = vec![(ia, ib, iph, 0u32)];
    let mut cnt: u64 = 0;
    let has_w = |pa: I, pb: I, ph: I| match witness {
        Some(w) => !pa.disjoint(w[0]) && !pb.disjoint(w[1]) && !ph.disjoint(w[2]),
        None => false,
    };
    while let Some((pa, pb, ph, dep)) = stack.pop() {
        cnt += 1;
        if cnt % 4096 == 0 {
            ctl.boxes.fetch_add(4096, Ordering::Relaxed);
            if ctl.stop.load(Ordering::Relaxed) {
                return;
            }
            if ctl.t0.elapsed().as_secs_f64() > ctl.limit {
                ctl.stop.store(true, Ordering::SeqCst);
                return;
            }
        }
        if dep > st.maxdepth {
            st.maxdepth = dep;
        }
        if pb.hi < pa.lo {
            st.outside += 1;
            continue;
        }
        if sb > 0.0 && discard_disc(m, pa, pb, fac) {
            assert!(!has_w(pa, pb, ph), "VALIDATION FAILED: (D) discarded a box containing a certified rectangle");
            st.disc += 1;
            continue;
        }
        let pat = pats_for(ph)[kind];
        if discard_general(m, sb, &pat, pa, pb) {
            assert!(!has_w(pa, pb, ph), "VALIDATION FAILED: (G) discarded a box containing a certified rectangle");
            st.general += 1;
            continue;
        }
        let wp = pa.width().max(pb.width());
        if wp < minw {
            st.nund += 1;
            if has_w(pa, pb, ph) {
                st.witness_undecided = true;
            }
            if st.undecided.len() < 64 {
                st.undecided.push((pa, pb, ph));
            }
            if st.nund > 200000 {
                ctl.stop.store(true, Ordering::SeqCst);
                return;
            }
            continue;
        }
        // FLOAT heuristic (affects only the order of splitting, never a decision): how far the phi-width and the
        // parameter widths move the other corners
        let a = m.ptf(1.0, pa.mid());
        let b = m.ptf(sb, pb.mid());
        let dab = ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt();
        let ra = (a.0 * a.0 + a.1 * a.1).sqrt();
        let eff_phi = ph.width() * dab;
        let eff_p = wp * ra;
        if eff_phi > eff_p && ph.width() > 1e-13 {
            let c = ph.mid();
            st.phisplits += 1;
            if st.minphiw == 0.0 || ph.width() * 0.5 < st.minphiw {
                st.minphiw = ph.width() * 0.5;
            }
            stack.push((pa, pb, I::new(ph.lo, c), dep + 1));
            stack.push((pa, pb, I::new(c, ph.hi), dep + 1));
        } else if pa.width() >= pb.width() {
            let c = pa.mid();
            stack.push((I::new(pa.lo, c), pb, ph, dep + 1));
            stack.push((I::new(c, pa.hi), pb, ph, dep + 1));
        } else {
            let c = pb.mid();
            stack.push((pa, I::new(pb.lo, c), ph, dep + 1));
            stack.push((pa, I::new(c, pb.hi), ph, dep + 1));
        }
    }
    ctl.boxes.fetch_add(cnt % 4096, Ordering::Relaxed);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        println!("usage: refbeadrect DELTA SECONDS [THREADS]");
        return;
    }
    let delta: f64 = args[1].parse().expect("DELTA");
    let limit: f64 = args[2].parse().expect("SECONDS");
    let nthreads: usize = args.get(3).map_or(14, |s| s.parse().expect("THREADS"));
    assert!(delta > 0.0 && delta < 1.2);
    let half_pi = PI_I * I::p(0.5);
    // the phi_s-interval [pi/2 - delta, pi/2]: lower end rounded down, upper end an upper bound of pi/2
    let phi_all = I::new((half_pi.lo - delta).next_down(), half_pi.hi);
    let (sh_lo, _) = pt_sin_cos(phi_all.lo * 0.5);
    let fac = (I::p(1.0) / sh_lo).hi; // sup of 1/sin(phi_s/2) over the interval (sin increasing on (0, pi/4])
    println!("VALIDATION (refbeadrect, phi_s in [pi/2 - {}, pi/2] = [{:.12}, {:.12}], FAC = sup diagonal/side <= {:.6})", delta, phi_all.lo, phi_all.hi, fac);
    validate_elem();
    validate_control();
    // control bead: rectangles of shapes inside the interval
    let (mc, pdc, _) = kfam_model(0.5);
    let pes = mc.law.p_of_l(27.0, 0.0, 60.0);
    let stop = AtomicBool::new(false);
    let boxes = AtomicU64::new(0);
    let mut total_tested = 0;
    let mut window_done = 0;
    for &f in &[0.0, 0.5, 0.97] {
        let phi0 = std::f64::consts::FRAC_PI_2 - f * delta;
        assert!(phi0 >= phi_all.lo && phi0 <= phi_all.hi);
        let shp = Shape { name: format!("rectangle, phi = pi/2 - {} x DELTA = {:.12}", f, phi0), phi_s: I::p(phi0), pats: pats_for(I::p(phi0)), fac };
        let cands = float_search(&mc, &shp.pats, mc.pfar, pdc, pes, 0.004);
        println!("  V3 ({}): control bead c = k = 1/2, FLOAT search, then Krawczyk, then the box tests with the POINT pattern:", shp.name);
        let good = certify_list(&mc, &shp, &cands, 0.01, true);
        assert!(!good.is_empty(), "V3 FAILED: no certified rectangle of this shape on the control bead");
        // (i) nested boxes with the INTERVAL pattern
        let mut ntest = 0;
        for (c, bx) in good.iter() {
            if bx[1].hi > mc.pe {
                continue;
            }
            for e in 0..=10 {
                let w = 10f64.powi(-e);
                // phi-subintervals containing phi0: the whole interval, and nested ones of width delta * w
                let lo = (phi0 - 0.37 * delta * w).max(phi_all.lo);
                let hi = (phi0 + 0.63 * delta * w).min(phi_all.hi);
                for ph in [phi_all, I::new(lo, hi)] {
                    let pat = pats_for(ph)[c.pi];
                    for &(fa, fb) in &[(0.5, 0.5), (0.1, 0.9), (0.93, 0.07)] {
                        let pa = I::new(bx[0].lo - fa * w * 0.1, bx[0].hi + (1.0 - fa) * w * 0.1);
                        let pb = I::new(bx[1].lo - fb * w * 0.1, bx[1].hi + (1.0 - fb) * w * 0.1);
                        assert!(!discard_general(&mc, c.sg[1], &pat, pa, pb), "V3 FAILED: (G) with an interval pattern discarded a box containing a certified rectangle");
                        if c.sg[1] > 0.0 {
                            assert!(!discard_disc(&mc, pa, pb, fac), "V3 FAILED: (D) discarded a box containing a certified rectangle");
                        }
                        ntest += 1;
                    }
                }
            }
        }
        total_tested += ntest;
        println!("  V3 passed ({} certified descriptions): {} boxes (pa, pb, phi-interval) containing a certified rectangle are kept by (G) and (D) called with the interval pattern", good.len(), ntest);
        // (ii) three-dimensional branch and bound on a window around certified rectangles (at most 2 per shape)
        let mut wn = 0;
        for (c, bx) in good.iter() {
            if bx[1].hi > mc.pe - 0.3 || wn >= 2 {
                continue;
            }
            let mut st = St3::default();
            let ia = I::new(bx[0].mid() - 0.021, bx[0].mid() + 0.017);
            let ib = I::new(bx[1].mid() - 0.019, bx[1].mid() + 0.023);
            let ctl = Ctl { t0: Instant::now(), limit: 600.0, stop: &stop, boxes: &boxes };
            bnb3(&mc, c.sg[1], c.pi, fac, ia, ib, phi_all, 1e-4, &mut st, &ctl, Some([bx[0], bx[1], I::p(phi0)]));
            assert!(!stop.load(Ordering::SeqCst), "V3 FAILED: window run did not finish");
            assert!(st.witness_undecided, "V3 FAILED: the window run did not end with an undecided box containing the certified rectangle");
            println!("  V3 passed: 3-d branch and bound on pa in [{:.4}, {:.4}], pb in [{:.4}, {:.4}], the whole phi-interval (pattern {}, b on {}): no box containing the certified rectangle discarded; {} UNDECIDED boxes, one of which contains it ({} discarded by (G), {} by (D), {} phi-splits)", ia.lo, ia.hi, ib.lo, ib.hi, c.pi, if c.sg[1] > 0.0 { "A" } else { "B" }, st.nund, st.general, st.disc, st.phisplits);
            wn += 1;
            window_done += 1;
        }
    }
    assert!(total_tested > 0 && window_done > 0, "V3 FAILED: no box test or no window test was run");
    println!("VALIDATION PASSED");
    println!();
    // the bead
    let law = Law::Sinh { c: 0.5, k: 4.0 };
    let (pfar, pe, pd, xd) = (-0.95, 3.002, 1.097, 0.01);
    let m = Model::new(law, true, pfar, pe, -1.0);
    let rfar = (I::p(1.0) + law.x_pt(pfar)).isqrt();
    assert!(law.x_pt(pd).hi < xd && m.epsf < 4.0e-8);
    let rad = (I::p(2.0).isqrt() * (I::p(1.0) + I::p(2.0) * I::p(fac))).hi;
    println!("BEAD c = 1/2, k = 4; ALL shapes phi_s in [{:.12}, {:.12}] (|phi - pi/2| <= {})", phi_all.lo, phi_all.hi, delta);
    println!("  explicit arms {} <= p <= {} (law valid from p = -1); r({}) in [{:.6}, {:.6}]; F = [0 <= x <= {:.4e}]; x({}) <= {:.6} < {}", pfar, pe, pfar, rfar.lo, rfar.hi, m.epsf, pd, law.x_pt(pd).hi, xd);
    println!("  sqrt2 (1 + 2 FAC) <= {:.6}; this is {} r({}) (certified comparison): a rectangle of these shapes with two corners in the core |z| <= sqrt2 lies {} the disc covered by the explicit arms", rad, if rad < rfar.lo { "<" } else { "NOT <" }, pfar, if rad < rfar.lo { "inside" } else { "NOT NECESSARILY inside" });
    println!("  THIN ZONE x <= 0.01, hypotheses with phi_s the whole interval (kappa, t_max, eta are bounds over the interval):");
    let shi = Shape { name: format!("all rectangles with phi_s in [pi/2 - {}, pi/2]", delta), phi_s: phi_all, pats: pats_for(phi_all), fac };
    let t1 = thin_check(&law, true, &shi, 0.01, false);
    let t2 = thin_check(&law, true, &shi, 0.01, true);
    println!("  OUTER ZONE x >= 0.01: three-dimensional branch and bound, minimal parameter width 1e-9, time limit {} s, {} threads:", limit, nthreads);
    let nslab = 64;
    let mut jobs = Vec::new();
    for &sb in &[1.0, -1.0] {
        for kind in 0..6usize {
            for s in 0..nslab {
                let lo = pfar + (pd - pfar) * s as f64 / nslab as f64;
                let hi = pfar + (pd - pfar) * (s + 1) as f64 / nslab as f64;
                jobs.push((sb, kind, lo, hi));
            }
        }
    }
    let jobs = Mutex::new(jobs);
    let res = Mutex::new(std::collections::BTreeMap::<(i32, usize), St3>::new());
    let t0 = Instant::now();
    let stop = AtomicBool::new(false);
    let boxes = AtomicU64::new(0);
    std::thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| loop {
                let job = jobs.lock().unwrap().pop();
                let (sb, kind, lo, hi) = match job {
                    Some(j) => j,
                    None => break,
                };
                if stop.load(Ordering::SeqCst) {
                    break;
                }
                let mut st = St3::default();
                let ctl = Ctl { t0, limit, stop: &stop, boxes: &boxes };
                bnb3(&m, sb, kind, fac, I::new(lo, hi), I::new(pfar, pe), phi_all, 1e-9, &mut st, &ctl, None);
                let mut r = res.lock().unwrap();
                let e = r.entry((-(sb as i32), kind)).or_default();
                e.general += st.general;
                e.disc += st.disc;
                e.outside += st.outside;
                e.nund += st.nund;
                e.phisplits += st.phisplits;
                e.maxdepth = e.maxdepth.max(st.maxdepth);
                if st.minphiw > 0.0 && (e.minphiw == 0.0 || st.minphiw < e.minphiw) {
                    e.minphiw = st.minphiw;
                }
                for u in st.undecided.iter() {
                    if e.undecided.len() < 8 {
                        e.undecided.push(*u);
                    }
                }
            });
        }
    });
    let names = ["side, other side = tan(phi/2) |ab|, Q left of a->b", "side, other side = tan(phi/2) |ab|, Q right", "side, other side = cot(phi/2) |ab|, Q left", "side, other side = cot(phi/2) |ab|, Q right", "diagonal, rotation by +phi", "diagonal, rotation by -phi"];
    let r = res.lock().unwrap();
    let mut und = 0;
    for (&(sbn, kind), v) in r.iter() {
        println!("  a on A, b on {}, {}: discarded by (G) {}, by (D) {}, outside pb >= pa {}, UNDECIDED {}, max depth {}, phi-splits {}, smallest phi-width {:.3e}", if sbn < 0 { "A" } else { "B" }, names[kind], v.general, v.disc, v.outside, v.nund, v.maxdepth, v.phisplits, v.minphiw);
        und += v.nund;
        for (pa, pb, ph) in v.undecided.iter() {
            println!("      undecided: pa in [{:.9}, {:.9}], pb in [{:.9}, {:.9}], phi in [{:.9}, {:.9}]", pa.lo, pa.hi, pb.lo, pb.hi, ph.lo, ph.hi);
        }
    }
    let secs = t0.elapsed().as_secs_f64();
    let stopped = stop.load(Ordering::SeqCst);
    println!("  boxes examined: about {}; wall time {:.0} s", boxes.load(Ordering::Relaxed), secs);
    if stopped {
        println!("RESULT: NOT FINISHED (time limit or too many undecided boxes). UNDECIDED. Nothing is claimed for DELTA = {}.", delta);
    } else if und == 0 && r.len() == 12 {
        println!("RESULT (CERTIFIED): for every phi_s in [pi/2 - {}, pi/2] there is no rectangle with diagonal angle phi_s with a = A(pa), {} <= pa, x(a) >= {}, b on the explicit arms with pa <= pb <= {}, and both other corners on the explicit arms or in F with x <= x(a). All boxes discarded. Thin-zone hypotheses over the whole interval: arms only {}, bead version {}.", delta, pfar, xd, pe, if t1 { "CERTIFIED" } else { "not certified" }, if t2 { "CERTIFIED" } else { "not certified" });
    } else {
        println!("RESULT: UNDECIDED ({} boxes not discarded). Nothing is claimed for DELTA = {}.", und, delta);
    }
}
