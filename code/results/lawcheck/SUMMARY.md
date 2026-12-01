# Exact recheck of Law L:  T(r) = B(r) (mod 2)

Task: decide whether the 11 floating-point failures of `prove2` (see `../prove2/README.md`) are
real failures of Law L or numerical errors.

**Result: the law holds in all 336 cases of the collection, including the 11 that failed in
floating point. All 11 failures were numerical: the floating-point trapezoid finder missed
roots. No counterexample was found, so nothing was minimised.**

Program: `src/bin/lawcheck.rs` (rational arithmetic, `num-rational`).
Run: `lawcheck ../prove2/polygons_collection.txt "<name>" 0.02,0.05,0.1,0.15,0.22,0.3,0.38,0.45`
(`VERBOSE=1` prints every jump point and every counted or nearly counted root).
The radius is the same number as in `prove2`: the f64 value `fr * diam`, taken as an exact rational.

## The 11 failing cases

| polygon | r/diam | float J, T, B | exact J, T, B | exact parity |
|---|---|---|---|---|
| area_cont_theta0.12_P160_best | 0.02 | 6, 0, 1 | 6, 1, 1 | equal |
| area_cont_theta0.12_P160_best | 0.15 | 5, 1, 2 | 5, 2, 2 | equal |
| area_cont_theta0.12_P160_best | 0.22 | 6, 1, 2 | 6, 2, 2 | equal |
| hub 16-gon, m = 127 | 0.05 | 7, 1, 2 | 7, 2, 2 | equal |
| hub 16-gon, m = 1000 | 0.02 | 7, 1, 2 | 7, 2, 2 | equal |
| quasi_prod_K2best_best (long-arm 16-gon) | 0.02 | 4, 0, 3 | 4, 1, 3 | equal |
| quasi_prod_K2best_best | 0.05 | 4, 0, 3 | 4, 1, 3 | equal |
| quasi_prod_K2best_best | 0.15 | 5, 0, 3 | 5, 1, 3 | equal |
| quasi_prod_K2best_best | 0.22 | 5, 0, 3 | 5, 1, 3 | equal |
| quasi_prod_K2best_best | 0.38 | 5, 0, 3 | 5, 1, 3 | equal |
| quasi_prod_comb_best | 0.1 | 4, 2, 1 | 4, 3, 1 | equal |

In every one of them B and the number of jump points J were already right in floating point;
only T was wrong, always too small by one. In four of the five polygons the trapezoid with
the smallest margin is nearly a square (relative excess (a^2 - b^2)/a^2 between 1.2e-6 and
8.5e-6), on a polygon whose scales differ by many orders of magnitude; which test of the float
finder dropped the missed root was not investigated.
In the two hub rows the float enumerator finds 6 squares where the exact count is 7, but the
seventh square has no r-small labeling at these radii, so B was unaffected.

## All 336 cases, not only a sample

Instead of a sample of 30 passing cases, all 336 cases of `../prove2/law_collection.txt` were
recomputed (`all_exact.txt`, one line per case; `exact.tsv` the same in columns; `compare.txt`
the case-by-case differences from the float run in `float_cases.tsv`).

- T = B (mod 2) in **336 of 336** cases.
- T > 0 in 124 cases, B > 0 in 120 cases, both in 106 cases.
- J and B agree with floating point in all 336 cases.
- T differs from floating point in 21 cases, all in the same five polygons: the 11 failures
  (float short by one) and 10 cases counted as passes by `prove2` where float had T = 0 and
  the exact count is T = 2 (hub 16-gon m = 127 at 0.1-0.3, m = 1000 at 0.05-0.3,
  area_cont at 0.3). The exact count is never below the float count.
- Extra: the 65-gon `level2b_K27_cold_n70_best`, skipped by `prove2`, at the six radii
  0.02-0.3: (T, B) = (0,6), (1,9), (0,10), (0,10), (0,10), (0,10). Law holds. The two largest
  radii were not finished (stopped for time).
- No square had two small labelings (multi = 0 everywhere), as in the float run, so the test
  still does not distinguish "labelings" from "squares".

## How certain the counts are

**B(r): exact.** Squares from `exact::inscribed_squares`; positions, cyclic order and the
comparison of the largest squared distance over each three-gap arc with r^2 are rational
comparisons. No corner at a vertex (ties = 0), no arc exactly at the threshold, no sliding
family, in any case.

**T(r): exact for a point within 2^-190 of each jump point, with margins.** A jump point p has
quadratic-irrational coordinates. It is replaced by a rational point p' on the same side with
|p' - p| < 2^-190 of the side. For p' the count is exact: for each triple of sides for
x2, x3, x4 the two conditions (|x2x3| = |x1x2|; the mirror image of x1 in the bisector of x2x3
lies on the line of the third side) are reduced to one polynomial R(u) of degree <= 6 with
rational coefficients, by exact elimination; its real roots in the admissible interval are
counted and isolated with a Sturm sequence on the squarefree part, after dividing out exact
roots at the two ends, to width 2^-140. The strict conditions (x3, x4 on their sides, order
along the curve, x4 inside the disc, a > b) are then evaluated in rational arithmetic.

What is not a formal proof: the transfer from p' to p, and from the isolated root to the
approximate root, rests on margins and not on an interval enclosure. The margins are large
compared with the errors: over all 342 lines the smallest normalised margin of any counted
condition, or of the deciding violated condition of a rejected root, is 1.2e-6 (the relative
excess a > b of the nearly square trapezoid in the long-arm 16-gon), against 2^-190 ~ 6e-58 and
2^-140 ~ 7e-43. No case raised a flag: no multiple admissible root, no trapezoid with a corner
at a vertex, no vertex at distance r from a jump point, no tangential touch.

Conventions followed (those of `prove2`): only the mirror-symmetric configuration is a special
trapezoid (the other solution of the distance equations, the parallelogram x4 = x2 + x3 - x1,
always has b >= a); jump points are touches from inside at a vertex after which the curve turns
back into the disc; the dip ends at the first exit.

## Two bugs met while writing the checker (fixed before the runs reported here)

The first version of `lawcheck` reproduced 7 of the 11 failures. Cause: R(u) always has an
exact root at the end u = t of the interval when x2 is on the side of x1 (x2 = x1, a = 0), and
is often not squarefree; the Sturm count was applied without removing these, and lost roots.
After taking the squarefree part and dividing out the end roots (each classified: a = 0, or
x3 = x1 with x2 at a vertex, neither a trapezoid) all counts are as above.
