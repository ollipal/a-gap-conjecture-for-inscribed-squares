# badarc: search for a bad arc of special trapezoids

Program `src/bin/badarc.rs` (floating-point tracer and nearly greedy descents; proposals only).
Note: `drafts/badarc.md` (the author's working notes, not part of this repository). Certificate of the one find:
`best_badarc_59_certificate.txt`.

## Result

- LEVEL 1: a BAD ARC EXISTS. `best_badarc_59.poly` (59-gon, 111 inscribed squares, no sliding
  family). In the reversed boundary direction the arc of convex special trapezoids from the
  rho-small labelled square #71 (side 0.666 rho, threshold 0.983 rho) ends at labelling 1 of
  square #19 (side 2.16 rho), whose base has the incentre on its far side: W = 0 at the start,
  W = 1 at the end, so the short base sweeps over the incentre on the way (b >= 2 rho there;
  floating point: b reaches 2.17 rho, height 3.72 rho).
  Certified: squares, thresholds, inradius enclosure (exact, `rlarge check`); the arc and both
  its ends (`ztrace`, interval tubes); the side of the base on which every incentre lies
  (subdivision, f64 with margins; margin 0.0051 rho = 2.40 units against a box of 0.014).
  Margins are thin by construction (the descent minimised the distance of the base from c0):
  the start threshold is 1.7 per cent below rho, the incentre 0.5 per cent of rho inside #19.
- The polygon is NOT a counterexample to (R) or to the conjecture: `rlarge check` proves (R) in
  both directions, (R2) and (N); 87 / 83 of its 95 cyclic squares are rho-large.
- LEVEL 2: (R) SURVIVES. Smallest margin L with every cyclic square of side < rho/sqrt2:
  L = +0.447 (`best_S1.poly`, 76-gon; exact squares and proved inradius: largest cyclic side
  0.7042 rho, three rho-large cyclic squares, largest threshold 1.447 rho).

## Batches (all floating point; schedule: temperature 0.001, at most 60 vertices)

| batch | objective | starts x seconds | evaluations | outcome |
|---|---|---|---|---|
| screen | - | 220 polygons | - | no bad arc; 116 with a small labelling; largest b = 1.19 rho, smallest D = 0.95 |
| A | D - 0.3 B over arcs from small labellings | 116 x 300 s | 728,367 | ONE bad arc (start `rooms_m160_lam0.95`, a three-room hub of results/kstat); next best D: 0.19, 0.23, 0.25, 0.30 rho; largest b without a sweep 2.04 rho |
| T1 | threshold of the start of a sweeping arc | 36 x 600 s | 80,951 | smallest 1.046 rho (needs < 1), from the 25-gon without narrow place |
| T2 | same, continued | 14 x 580 s | 19,701 | 1.045 rho; b along arcs from small labellings <= 0.75 rho |
| S1 | L, cyclic squares held below rho/sqrt2 | 14 x 560 s | 456,547 | L = +0.447 (from the 78-gon of `greedy`), then +0.603, +0.685, +0.695; hubs H(135), P(40): +1.07, +1.43 |

Largest b along an arc from a rho-small labelling: D15 0.63 rho, H(135) 0.09 rho (start
values); 2.17 rho on the bad arc of the 59-gon (floating point; b >= 2 rho at the sweep is
implied by the certified change of W).

## Files

- `starts_*.txt`, `screen_A.txt`, `screen_T.txt`; `A/`, `T1/`, `T2/`, `S1/` with `progress.txt`
  (one line per chain) and `best_*.poly`; `A/candidates.txt`.
- `cand59.txt`, `best_badarc_59.poly`, `best_badarc_59_certificate.txt`, `ztrace/cand59_rev.txt`.
- `best_S1.poly`.

## Not done / undecided

- The bad arc was not reproduced with a comfortable margin; no second, independent example.
- General position (Z1)-(Z3) of the 59-gon is not checked beyond what the tubes certify along
  the traced arcs and the absence of sliding families.
- The incentre box and the winding number at the end are f64 computations with margins, not
  interval arithmetic.
- The float tracer jumps between close arcs (H(135): two nearly equal hub squares); every
  flagged arc must be confirmed with `ztrace`, as was done for the one above.

## Second round: arc types, the top, two sweeps (all floating point, nothing here certified)

Arc types of the 931 arcs from rho-small labellings in the 220 screen polygons and the 59-gon
(`screen_types.txt`; step 2e-4; "W" and "wT" are the winding numbers about the incentre of the
pair and of the quadrilateral at the end square):

| count | base sweeps | long-side sweeps | end |
|---|---|---|---|
| 720 | 0 | 0/0/0 | small labelling of another square (W 0, wT 0) |
| 191 | 0 | 0/0/0 | non-small labelling, square of side < rho/sqrt2 (W 0, wT 0) |
| 11 | 0 | 0/0/0 | square of side >= rho/sqrt2 (W 0, wT 0) |
| 8 | 0 | 0/0/0 | undecided (tracer stopped) |
| 1 | 1 | 0/0/0 | square of side >= rho/sqrt2 round the incentre (W 1, wT 1): the 59-gon |

No arc ends at the top; no long side ever sweeps the incentre. For the 59-gon the winding vector
(w1, w2, w3, w4, wT) goes from (0,0,0,1,0) to (0,0,0,0,1) (up to the sign of the direction),
a <= 2.21 rho: exactly the one-sweep case of Theorem 10(2) of `short-bases.md`.

| batch (5 chains x 600 s from the 59-gon) | objective | evaluations | outcome |
|---|---|---|---|
| Btop | keep a bad arc, drive its end square to a fold | 43,919 | fold reached (|d delta/ds| at the end square from 0.50 down to 0.0009); NO arc to the top |
| Ctwo | keep a bad arc, bring a long side over c0 | 50,093 | NO long-side sweep; smallest distance of c0 from a long side after the base sweep 0.9995 rho |
| Dl | minimise L keeping a bad arc | 55,887 | L = +2.30 (start +4.26) |

What happens to the arc when its end square is removed (`badarc nbhd` on `best_Btop.poly`, 600
random perturbations of relative size 3e-4, the arc from the small labelling of side 0.65 rho):
311 end at a square round the incentre after one base sweep; 174 end at a large square
(side >= rho/sqrt2) not round the incentre after TWO base sweeps (W back to 0); 28 one sweep with
W 0 at the end (the incentre on the base within the step: undecided); 5 end at a small labelling
without a sweep; none at the top, none at a wrong labelling of a small square. At relative size
2e-3 the same types, plus arcs without a sweep ending at a large square.

Correction: four chains of Ctwo report "two 1". That flag (bad arc whose end square does not wind
round the incentre) fired when the incentre lay ON the base of the end square to four decimals
(one counted sweep, W 0 at the end, long-side sweeps 0/0/0). They are not two-sweep arcs.

## Admissible-point test (floating point)

`badarc eval` reports, for each arc from a small labelling whose ends differ in W about the
incentre, how many admissible points of a 60 x 60 grid see the same parity of W at both ends.
59-gon: 498 of 758; `best_Btop.poly`: 358 of 669; `best_Dl.poly`: 666 of 1308. All three arcs
are therefore harmless in the sense of `move-the-point.md`; no candidate for a genuinely bad arc
(every admissible point changing parity) has been found.
