Sharp polygons of revision 2 (papers B and C) and the ratio S/M.  Commands: code/REPRODUCE.md,
section "Sharp polygons and the ratio S/M"; checked byte for byte by code/reproduce.sh.

sharp_51.poly, sharp_47.poly, sharp_48.poly, sharp_43.poly
    the four polygons of paper C, Proposition mid:sharp2(2) (the "51-gon", "47-gon", "48-gon",
    "43-gon"); NAME.gapmid.txt (rho, g_mid, complete list of squares) and NAME.gapx.txt (g).
    sharp_51/47/48 are the end points out_s26/out_s43/out_br of descents on S/g_mid (float,
    unconfirmed; inputs, logs and the first certificates in descents/); sharp_43 is
    results/midsearch/round2/out/ratio_best_gap_41_1.poly (that directory is not tracked).
finger_square.poly, finger_dumbbell.poly
    P_1 and P_2 of paper B, Proposition mid:finger; NAME.gapmid.txt, NAME.gapx.txt (default
    accuracy); fingercheck.txt: exact check of the pairs named in the proof and of the
    arithmetic of the last paragraph (program fingercheck).
table_ratio.txt
    program refratio: S/M, M = min(sqrt2 rho, g_mid), with outward rounding, for every row of
    Tables tab:midcert and tab:midattack of paper C, the four polygons above and P_1, P_2.
descents/
    the descents behind sharp_51/47/48 (input NAME.poly, end point out_NAME.poly, log_NAME.txt,
    certificate cert_NAME.txt as first computed); house, waist, ch26 are descents that are not
    quoted (house: gapmid undecided; waist, ch26: not certified).
mlarge/
    a referee program (exact) that tests whether the cyclic squares of a polygon are m-large at
    rho (paper B, Definition mid:mlarge).  Archived as evidence only: no statement of papers B
    or C is computer-assisted through it.  It is a separate crate depending on code/rust by an
    absolute path; build with cargo build --release --manifest-path results/sharp/mlarge/Cargo.toml.
