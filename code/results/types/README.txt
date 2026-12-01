types census (bin/types.rs), 2026-12-01. Polygons: results/oddfold/census_polys.txt, index k -> row_k.txt.
Command per row: ODDFOLD_EPS_INV=e types census results/oddfold/census_polys.txt k   (e = 10000 for k = 0, 1, 18; else 10000000).
Row 19 (chain69_r1_v2_fwd): direction fwd only (bwd stopped for time). Rows 16, 17, 20, 21, 22 not run.
All 35 rows: checks all hold, decided at rho, no flags; N, crossed, J, T, B, n_L equal to the filed rows of results/oddfold/census/.
table.md: the table by type. Notes: drafts/hugelmeyer-types.md in the notes repo.
validate.txt: output of `types validate`; since the referee repair R4 it begins with the validation block (squares of
hand-known type III and II, a bridge trapezoid of hand-known sign, reversed traversal and mirror image), which `census`
prints first as well. The row files hold the census lines only; rerun 2026-12-01 with that block: all lines identical
to the files except the run time at the end of the ROW lines (rows 0-15, 18; row 19 not rerun).
