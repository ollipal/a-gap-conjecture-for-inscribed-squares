# Certified counts of special trapezoids on bridges (hypothesis of Theorem nb:U)

Program: `src/bin/bridgex.rs` (exact machinery copied from `lawcheck.rs`). Run: `results/bridgex/run.sh`
from `crates/doorways` (list of the float scan: `results/parity/polygons.txt`,
`results/prove2/polygons_germs.txt`), plus `results/bottleneck/examples.txt`.
Rows: `rows.tsv` (one per polygon and orientation), raw output in `raw/`.

Radius: r = 0.999 * rho_float, the same f64 number as in `bottleneck scan`, taken as an exact
rational. **r <= rho is PROVED in all rows** (exact interior point of depth >= r from
`exact::enclose_rho`; r is at most 0.99938 of that depth).

## Tallies (172 polygons with at most 45 vertices, both orientations)

| | exact | float scan |
|---|---|---|
| no special trapezoid on a bridge in at least one orientation (Theorem nb:U applies) | 134 | 138 |
| otherwise an even number in some orientation | 27 | 25 |
| odd number in both orientations | 9 (7 distinct shapes) | 9 |
| not generic, undecided | 2 | - |
| without an r-large cyclic square | 0 | 0 |

In all 134 polygons of the first row the count is 0 in BOTH orientations; 10 polygons have no
jump point at all in either orientation.

Differences from the float scan (7 rows; exact never below float):
- `hub 16-gon, m = 127` and `hub 16-gon, m = 1000`: T = 2 in both orientations (float 0,1 and 0,0);
  float also lost one square (6 cyclic squares, 4 r-large; exact 7 and 5). Class T0 -> even.
  Theorem nb:U does NOT apply to them at this radius (as for H(135), H(1000)).
- `area_cont_theta0.12_P160_best`, rev: T = 2 (float 1). Class unchanged (even).
- `Lleg` (L with a narrow leg): T reported 1 (float 0) in both orientations, but with margin
  8e-43: the configuration has a = b to the precision of the root, i.e. it is an inscribed SQUARE
  with a corner at the jump point, not a trapezoid. The polygon is not generic (squares with
  corners at vertices, a sliding family, tangential touch at r = rho). Classified "not generic".
- `flared L (neck-idea)`: flag "tangential touch" at a jump candidate (T = 0 both ways, 3 jumps).
  Classified "not generic".

Odd in both orientations (name, n; per orientation ccw / cw: jumps, T, B, r-large of cyclic squares):
- comb, 3 flared teeth, 16: 12, 1, 3, 48 of 51 / 14, 1, 3, 48 of 51
- d_spiral_0.6#1 (= wild d_spiral_0.6 #1), 27: 10, 5, 9, 20 of 29 / 12, 1, 13, 16 of 29
- g1_aispiral_alpha0.5#2 (= wild g1_aispiral_alpha0.5 #2), 45: 27, 31, 51, 152 of 203 / 21, 35, 53, 150 of 203
- quasi_prod_K2best_best (long-arm 16-gon), 16: 5, 1, 1, 2 of 3 / 5, 1, 1, 2 of 3
- widest_best_K2, 30: 9, 1, 1, 4 of 5 / 8, 1, 1, 4 of 5
- wild g1_aispiral_alpha1 #1, 27: 5, 1, 13, 8 of 21 / 6, 1, 15, 6 of 21
- wild g1_aispiral_alpha1 #2, 45: 7, 5, 91, 18 of 109 / 6, 3, 95, 14 of 109

## Law L as a by-product
T = B (mod 2) in **332 of 332** rows of the 166 polygons whose list of squares is complete
(T > 0 in 72 rows, B > 0 in 152, both in 72). The 6 polygons with sliding families of squares
(Lleg, Lnarrow, Schwartz-Szabo pentagon, chain of 3 rooms, flared L, regular 24-gon) have B and
the number of r-large squares only as lower bounds (each still has an r-large square listed);
their T is unaffected. No square has two small labelings; no arc exactly at the threshold; no
square corner at a vertex outside those six.

## How certain
Same status as `lawcheck`: squares, cyclic order, B and r-large are exact rational comparisons.
T is exact for a rational point within 2^-190 of each jump point (roots isolated to 2^-140 by
Sturm sequences); the transfer to the true jump point rests on margins, not on an interval
enclosure. Smallest margin of a deciding inequality over the 170 generic polygons: 2.95e-6
(area_cont_theta0.12_P160_best), then 6.5e-6 and 5.1e-5 (hub 16-gons m = 1000, 127), 6.2e-5
(widest_best_K2); all others above 1.6e-4. Jump points are decided by signs at the 2^-200
approximation with a flag for anything within 1e-30; the only flags are the two listed.
"skipped" in rows.tsv counts candidate points at distance r from the start of their own side
(the curve would have to make a full turn inside a disc of radius r <= rho: impossible), not jumps.
Not done: the 14 polygons with more than 45 vertices (skipped as in the float scan).

## At r = rho_float (supplementary, `at_rho/`)
For the examples of Table nb:anat with f = 1: H135 T = 2, 2 and gon41 T = 0, 0 with r <= rho
proved; P40 T = 0, 0 and dumbbell T = 0, 0 but r <= rho NOT proved (the float inradius exceeds
the exact witness by 3e-4); Lleg, Lnarrow, twosq are degenerate at r = rho (tangential touch).
