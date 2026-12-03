Reruns of 2026-12-02 (verification of hubmid, gapmid, midsearch, midattack and reproduce.sh).
Run from code/ with the binaries of rust/target/release built from commit 2fc8604.
Each FILE.txt is the standard output of one command, FILE.txt.err its standard error with
"elapsed <s>, exit <code>" (GNU time) and the exit code of timeout.  Commands: REPRODUCE.md,
section "Midpoint gap (revision 2)".

hubmid_H_from28.txt, hubmid_P_from6.txt     byte-identical to results/hubmid/H_from28.txt, P_from6.txt
gapmid_sup3_2.txt                           byte-identical to results/midsearch/cert/run2_sup3_2.txt
gapmid_r2_ratio_ngon8_2.txt, gapmid_r2_srho_ngon20_3.txt, gapmid_r2_gg_random_6_2_4.txt
                                            byte-identical to results/midsearch/round2/cert/NAME.gapmid.txt
                                            (--eps 1/20000 --rho-eps 1/1000000)
gapmid_nonarrow_26b, gon41, pent2, hept1    default eps 1/1000, rho-eps 1/100000
gon41.poly                                  copy of results/hubproof/gon41.poly (untracked there)
r2_NAME.poly                                copies of results/midsearch/round2/out/NAME.poly (not tracked there)
gapmid_paloviita_P100, paloviita_H100, arm_family_G1000, arm_family_G100(_eps200)
                                            polygons NAME.poly = the line "NAME|..." of results/armtest/his*.txt
                                            arm_family_G100 with the default eps stops undecided (exit 1);
                                            with --eps 1/200 it is proved
gapx_*.txt                                  gapx with default settings on the same polygons (g)
midattack_validate.txt                      midattack validate
midattack_lobes.txt, midattack_slit.txt     midattack eval of lobes_cert.txt, round2/slit_cert.txt; identical to
                                            out_lobes.txt (except the line "eval: rho-eps ..." that the committed
                                            file lacks) and round2/out_slit.txt
xcheck_input.txt, midattack_xcheck.txt      midattack eval (its own copy of the gapx/gapmid enclosures) on five
                                            polygons; enclosures overlap those of gapmid and gapx in every case
midsearch_eval_sup3_2.txt                   midsearch eval (FLOATING POINT, UNCONFIRMED)
broken1_c1_both.txt, broken1_c1_simplicity_scan.txt
                                            the two different polygons named broken1_c1_l0.3_w0.02_mid
                                            (results/armtest/gen_broken.txt: NOT SIMPLE; gen_broken_p.txt: simple,
                                            the one evaluated in out_broken.txt), exact is_simple via midattack scan
reproduce_sh.txt                            output of ./reproduce.sh before the midpoint-gap checks were added (16 of 16 IDENTICAL, 30 min)
reproduce_sh_new_checks.txt                 the added checks and figcheck alone (8 of 8 IDENTICAL)
