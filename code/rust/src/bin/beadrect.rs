// beadrect: inscribed RECTANGLES on the refereed bead (double coil x = exp(-8 sinh(p/2)), arm B = -A),
// for drafts/beads-dividing-line-and-rectangles.md (the author's working notes, not part of this repository), Task B.
//
// Build:  cargo build --release --bin beadrect      (from code/rust; uses coilline.rs as its library)
// Run:    beadrect NUM DEN        shape phi = NUM pi / DEN <= pi/2 (the supplement pi - phi is the same shape
//                                  and is covered: all labelled patterns of both orientations are run)
//
// STATEMENT CERTIFIED per shape (if the run ends with 0 undecided boxes):
//   bead c = 1/2, k = 4; explicit arms E0 = { A(p), B(p) : -0.95 <= p <= PE }, F = { 0 <= x <= x(PE) };
//   there is no rectangle of the shape with corners a, b, Q1, Q2 such that a = A(pa), -0.95 <= pa,
//   x(a) >= 0.01; b = A(pb) or B(pb), pa <= pb <= PE; (a, b) a side (short or long, either orientation) or a
//   diagonal (either orientation); Q1, Q2 in E0 or F with x <= x(a).
//   By the note this covers every rectangle of the shape whose four corners lie on the arms and the cap of the
//   bead inside the disc |z| <= r(-0.95) and whose outermost corner has x >= 0.01.
// VALIDATION (printed first; the program aborts on failure): elementary functions; the refereed control square;
//   on the control bead c = k = 1/2 rectangles of the SAME shape are found (FLOAT), Krawczyk certified, and
//   every box containing one is kept by the discard tests; a branch and bound on a window around one of them
//   ends with UNDECIDED boxes meeting it.
// If rectangles are found on the bead itself they are Krawczyk certified and reported; then no exclusion is claimed.

#[path = "coilline.rs"]
mod cl;
use cl::*;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        println!("usage: beadrect NUM DEN");
        return;
    }
    let num: u32 = args[1].parse().expect("NUM");
    let den: u32 = args[2].parse().expect("DEN");
    let sh = shape(num, den);
    println!("VALIDATION (beadrect, {})", sh.name);
    validate_elem();
    validate_control();
    // control bead: rectangles of this shape exist?
    let (mc, pdc, _) = kfam_model(0.5);
    let pes = mc.law.p_of_l(27.0, 0.0, 60.0);
    let cands = float_search(&mc, &sh.pats, mc.pfar, pdc, pes, 0.004);
    println!("  V3: control bead c = k = 1/2, pa in [{}, {}], explicit arms up to {}: FLOAT search, then Krawczyk, then the box tests on every certified description:", mc.pfar, pdc, mc.pe);
    let good = certify_list(&mc, &sh, &cands, 0.01, true);
    assert!(!good.is_empty(), "V3 FAILED: no certified rectangle of this shape on the control bead; the exclusion below would be unvalidated");
    // window around the first certified rectangle whose b is explicit
    let mut windows = 0;
    for (c, bx) in good.iter() {
        if bx[1].hi > mc.pe - 0.3 || windows >= 2 {
            continue;
        }
        let mut st = Stats::default();
        let ia = I::new(bx[0].mid() - 0.21, bx[0].mid() + 0.17);
        let ib = I::new(bx[1].mid() - 0.19, bx[1].mid() + 0.23);
        bnb(&mc, c.sg[1], &sh.pats[c.pi], sh.fac, ia, ib, 1e-7, &mut st);
        assert!(st.undecided.iter().any(|(pa, pb)| !pa.disjoint(bx[0]) && !pb.disjoint(bx[1])), "V3 FAILED: branch and bound discarded a window containing a certified rectangle");
        println!("  V3: branch and bound on the window pa in [{:.4}, {:.4}], pb in [{:.4}, {:.4}] ({}; b on {}) ends with {} UNDECIDED boxes, one of which meets the certified rectangle ({} discarded by (G), {} by (D))", ia.lo, ia.hi, ib.lo, ib.hi, sh.pats[c.pi].name(), if c.sg[1] > 0.0 { "A" } else { "B" }, st.undecided.len(), st.general, st.disc);
        windows += 1;
    }
    assert!(windows > 0, "V3 FAILED: no window test was run");
    println!("VALIDATION PASSED");
    println!();
    // the bead
    let law = Law::Sinh { c: 0.5, k: 4.0 };
    let (pfar, pe, pd, xd) = (-0.95, 3.002, 1.097, 0.01);
    let m = Model::new(law, true, pfar, pe, -1.0);
    let rfar = (I::p(1.0) + law.x_pt(pfar)).isqrt();
    assert!(law.x_pt(pd).hi < xd && m.epsf < 4.0e-8);
    println!("BEAD c = 1/2, k = 4, {}", sh.name);
    println!("  explicit arms {} <= p <= {} (law valid from p = -1); r({}) in [{:.6}, {:.6}]; F = [0 <= x <= {:.4e}]; x({}) <= {:.6} < {}", pfar, pe, pfar, rfar.lo, rfar.hi, m.epsf, pd, law.x_pt(pd).hi, xd);
    println!("  largest ratio diagonal/side <= {:.6}; sqrt2 (1 + 2 x that) = {:.4} (radius within which a rectangle with two corners in the core |z| <= sqrt2 lies)", sh.fac, 2f64.sqrt() * (1.0 + 2.0 * sh.fac));
    println!("  THIN ZONE x <= 0.01:");
    let t1 = thin_check(&law, true, &sh, 0.01, false);
    let t2 = thin_check(&law, true, &sh, 0.01, true);
    let pes = law.p_of_l(27.0, 0.0, 60.0);
    let cands = float_search(&m, &sh.pats, pfar, pd, pes, 0.002);
    println!("  OUTER ZONE x >= 0.01: FLOAT search (grid 0.002, strands up to p = {:.3}), then Krawczyk:", pes);
    let good = certify_list(&m, &sh, &cands, xd, false);
    if !good.is_empty() {
        println!("RESULT: RECTANGLES OF THIS SHAPE EXIST ON THE BEAD (Krawczyk certified above). No exclusion is claimed.");
        return;
    }
    println!("  exclusion (branch and bound, minimal width 1e-9):");
    let (u, samples) = run_excl(&m, &sh, pd, 1e-9);
    if u == 0 {
        println!("RESULT (CERTIFIED): no rectangle of this shape with a = A(pa), {} <= pa, x(a) >= {}, b on the explicit arms with pa <= pb <= {}, and both other corners on the explicit arms or in F with x <= x(a). All boxes discarded. Thin-zone hypotheses: arms only {}, bead version {}.", pfar, xd, pe, if t1 { "CERTIFIED" } else { "not certified" }, if t2 { "CERTIFIED" } else { "not certified" });
    } else {
        println!("RESULT: UNDECIDED ({} boxes not discarded). Nothing is claimed. Sample:", u);
        for (sb, pi, pa, pb) in samples.iter().take(16) {
            println!("    b on {} ({}): pa in [{:.9}, {:.9}], pb in [{:.9}, {:.9}]", if *sb > 0.0 { "A" } else { "B" }, sh.pats[*pi].name(), pa.lo, pa.hi, pb.lo, pb.hi);
        }
    }
}
