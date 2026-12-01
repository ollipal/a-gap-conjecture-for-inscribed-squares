# satcheck: summary

Program crates/doorways/src/bin/satcheck.rs; reports <name>_<dir>.txt (full mode) and <name>_<dir>_kmin.txt (closing-side check only); progress.txt is the append log (later lines supersede earlier ones for the same polygon and direction). Method and validation: drafts/satcheck.md in the notes repository and the header of the program.

## 1. The (K-min) condition, arc by arc (certified)

Condition tested, for every arc of special trapezoids that starts at a rho-small labelled square
(labellings with exact threshold < rho_hi are all treated as rho-small): the closing side
[x4, x1] never passes through an interior point c of exact depth d(c); certified by
b = |x4 - x1| < 2 d(c) over every tube of the arc. d(c) >= 0.9988 rho_hi except for the comb and
rooms_m40_lam0.95 (0.996 rho_hi) and the long-arm 16-gon (0.915 rho_hi), where the point comes
from a floating-point search and is checked exactly. Whether this is the hypothesis the theorem
of kstar-alternatives.md needs (it speaks of the incentre) is for its referee; what is certified
here is the statement about this c.

Totals over all runs (47 distinct names, both directions; 138 distinct arc lines):
- **136 arcs: b < 2 d(c) along the whole arc (certified); the largest ratio b / 2d(c) is 0.3157 (D15).**
  No arc needed the chord-through-c test.
- ends (certified): 102 at another rho-small labelling of another square, 34 at a labelling of
  a square that has no rho-small labelling, **0 at the top, 0 at another labelling of the same
  square**, 2 undecided (below).
- winding number W_c = 0 at both ends of each of the 136 arcs (interval tests on exact points).
- convex type at every tube end of every arc.
- no labelling has its threshold between r and rho_hi in any polygon (the sliver is empty).
- 2 arcs UNDECIDED: hub 16-gon m = 1000 of the EARLIER family (not the published H(1000)),
  the arc from sq4 lab0 in both directions: step limit 3,000,000 of the tracer.
- NOT GENERIC (a square with a corner at a vertex, or a sliding family), nothing claimed:
  integer 41-gon, flared L, chain of 3 rooms, ring octagon, Schwartz-Szabo pentagon.

Columns: small arcs = number of arcs from rho-small labellings (forward / reversed);
max b/r = certified upper bound of the closing side over those arcs; rho-large squares =
squares with no rho-small labelling, and in brackets how many of them have a neighbouring pair
of corners of reach >= rho_hi by exact comparison (non-local).

| polygon | n | small arcs (fwd / rev) | max b / r | hypothesis (fwd / rev) | rho-large squares (non-local), fwd / rev |
|---|---|---|---|---|---|
| quad | 4 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| pentagon | 5 | 0 / 0 | – | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| rect-like | 4 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| D15 | 15 | 1 / 1 | 0.6320 | CERTIFIED / CERTIFIED | 2 (2) / 2 (2) |
| H(135) | 16 | 2 / 2 | 0.0874 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| P(40) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| comb, 3 flared teeth | 16 | 3 / 3 | 0.5450 | CERTIFIED / CERTIFIED | 48 (48) / 48 (48) |
| P1 tadpole | 14 | 6 / 6 | 0.3321 | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| P2 deep bulb | 14 | 4 / 4 | 0.2361 | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| P3 wedge bulb | 10 | 2 / 2 | 0.3127 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| P5 slit bulb | 16 | 10 / 10 | 0.3321 | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| P(40) published | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| P(171) published | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| H(135) published | 16 | 2 / 2 | 0.0874 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| H(200) published | 16 | 2 / 2 | 0.0596 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| integer 41-gon | 41 | 2 / 2 | 0.1336 | NOT GENERIC / NOT GENERIC | 0 (0) / 0 (0) |
| 69-gon (reach2) | 69 | 13 / 10 | 0.4620 | CERTIFIED / CERTIFIED | 8 (8) / 11 (11) |
| 60-gon (reach2) | 60 | 14 / 12 | 0.4730 | CERTIFIED / CERTIFIED | 9 (9) / 11 (11) |
| 52-gon best_C1 (rlarge) | 52 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| regular pentagon | 5 | 0 / 0 | – | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| square (sheared) | 4 | 0 / 0 | – | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| blob at the circle's value | 8 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| dumbbell (neck-idea) | 12 | 0 / 0 | – | CERTIFIED / CERTIFIED | 11 (11) / 11 (11) |
| flared L (neck-idea) | 6 | 0 / 0 | – | NOT GENERIC / NOT GENERIC | 3 (3) / 3 (3) |
| chain of 3 rooms, corridors 0.3, 0.6 | 20 | 2 / 2 | 0.5908 | NOT GENERIC / NOT GENERIC | 13 (13) / 13 (13) |
| pentagon (1,2),(3,5),(8,0),(7,7),(0,8) | 5 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| ring octagon | 8 | 0 / 0 | – | NOT GENERIC / NOT GENERIC | 0 (0) / 0 (0) |
| Schwartz-Szabo pentagon | 5 | 0 / 0 | – | NOT GENERIC / NOT GENERIC | 1 (1) / 1 (1) |
| Pochuev 10-gon | 10 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(20), 13-gon | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(40) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(80) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms, neck 5.8 | 20 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| rooms_m40_lam0.95 | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 3 (3) / 3 (3) |
| rooms_m160_lam0.95 | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| rooms_m640_lam0.2 | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(171) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(640) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| three rooms P(5000) | 13 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| kite | 4 | 0 / 0 | – | CERTIFIED / CERTIFIED | 1 (1) / 1 (1) |
| widest_best_K2 | 30 | 1 / 1 | 0.0073 | CERTIFIED / CERTIFIED | 4 (4) / 4 (4) |
| hub 16-gon, m = 1 | 16 | 2 / 2 | 0.0234 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| hub 16-gon, m = 10 | 16 | 2 / 2 | 0.0024 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| hub 16-gon, m = 127 | 16 | 2 / 2 | 0.0002 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| H(1000) published | 16 | 2 / 2 | 0.0121 | CERTIFIED / CERTIFIED | 5 (5) / 5 (5) |
| quasi_prod_K2best_best | 16 | 1 / 1 | 0.0122 | CERTIFIED / CERTIFIED | 2 (2) / 2 (2) |
| hub 16-gon, m = 1000 | 16 | 2 / 2 | – | UNDECIDED / UNDECIDED | 5 (5) / 5 (5) |

Not run to the end in full mode (time limits) and therefore only in this table, not in the next:
widest_best_K2, the three hub 16-gons of the earlier family (m = 1, 10, 127), the published
H(1000), the long-arm 16-gon quasi_prod_K2best_best. The rows "H(135)" and "H(135) published"
are the same polygon, as are "P(40)", "P(40) published" and "three rooms P(40)", and the two
comb entries.

## 2. The raised region: is the level-1 loop the saturated loop? (certified search)

For every polygon with something taken in. "other" = special trapezoids in the raised region
that are not on a taken-in arc (searched over all cells, both types, arcs with or without
square ends). "K* CERTIFIED (at radius r)" means: exact bridge count T agrees (no other
trapezoid on a bridge), the search of the raised region found nothing else, so the level-1 loop
is the saturated loop of first exit at radius r, and it is admissible.

| polygon | dir | level-1 reach / r <= | other | stable | final reach / r <= | loop | verdict |
|---|---|---|---|---|---|---|---|
| D15 | fwd | 2.4301 | none | yes | 2.4301 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| D15 | rev | 2.4381 | none | yes | 2.4381 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(135) | fwd | 1.9578 | none | yes | 1.9589 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(135) | rev | 1.9564 | none | yes | 1.9565 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| comb, 3 flared teeth | fwd | 2.6073 | none | yes | 2.6073 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| comb, 3 flared teeth | rev | 2.5772 | none | yes | 2.5772 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P1 tadpole | fwd | 0.5053 | none | yes | 0.5053 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P1 tadpole | rev | 0.5072 | none | yes | 0.5072 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P2 deep bulb | fwd | 0.5686 | none | yes | 0.5686 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P2 deep bulb | rev | 0.5647 | none | yes | 0.5647 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P3 wedge bulb | fwd | 0.4543 | none | yes | 0.4543 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P3 wedge bulb | rev | 0.4458 | none | yes | 0.4458 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P5 slit bulb | fwd | 0.5095 | none | yes | 0.5095 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| P5 slit bulb | rev | 0.5072 | none | yes | 0.5072 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(135) published | fwd | 1.9578 | none | yes | 1.9589 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(135) published | rev | 1.9564 | none | yes | 1.9565 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(200) published | fwd | 1.9712 | none | yes | 1.9722 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| H(200) published | rev | 1.9705 | none | yes | 1.9706 | ADMISSIBLE | K* CERTIFIED (at radius r): true saturation computed and admissible |
| integer 41-gon | fwd | 0.3856 | none | yes | 0.3856 | ADMISSIBLE | NOT GENERIC |
| integer 41-gon | rev | 0.4058 | none | yes | 0.4058 | ADMISSIBLE | NOT GENERIC |
| 69-gon (reach2) | fwd | 1.0162 | none | yes | 1.0162 | ADMISSIBLE | level-1/partial loop admissible; saturation NOT certified final |
| 69-gon (reach2) | rev | 0.6886 | none | yes | 0.6886 | ADMISSIBLE | level-1/partial loop admissible; saturation NOT certified final |
| 60-gon (reach2) | fwd | 0.9318 | none | yes | 0.9318 | ADMISSIBLE | level-1/partial loop admissible; saturation NOT certified final |
| 60-gon (reach2) | rev | 1.0265 | none | yes | 1.0265 | ADMISSIBLE | level-1/partial loop admissible; saturation NOT certified final |
| chain of 3 rooms, corridors 0.3, 0.6 | fwd | 0.8955 | none | yes | 0.8955 | ADMISSIBLE | NOT GENERIC |
| chain of 3 rooms, corridors 0.3, 0.6 | rev | 0.9091 | none | yes | 0.9091 | ADMISSIBLE | NOT GENERIC |

All other polygons of the first table that ran in full mode have no rho-small labelling whose
arc leaves the small set: nothing is taken in and the loop is first exit itself (54 runs).

- **H(135), H(200) (published), D15, the comb, the probes P1, P2, P3, P5: (K*) is certified
  for both directions at radius r:** the true saturation is the level-1 loop.
- 60-gon and 69-gon: nothing else found in the raised region, loop admissible, but bridgex
  gives no exact bridge count for more than 45 sides, so "no other trapezoid on a bridge" is
  not certified: level 1 only.
- In H(135) and H(200) the fat tubes fail on long stretches (thin wedges): there about 1.5
  million (0.8 million) left-over boxes per direction are recognised by local tubes containing
  a tube of a taken-in arc, and 95/96 (58/83) by tracing the arc through the box, with
  certified tubes, to a taken-in labelled square. Nothing was left undecided.
- Gluing: no pair in the raised region carries a second special trapezoid in any of these
  polygons, so no later level occurs.

## 3. Data for Theorem 7 of kstar-proof-attempt.md

- (W0): W_c = 0 at every labelled-square end of every taken-in arc, in all 80 full runs, and
  b < 2 d(c) on every taken-in arc (so W_c is constant along them).
- (IE), tested exactly at the non-small square ends only (the bases along the arcs are not
  examined): holds in 72 runs; FAILS in the 8 runs of H(135) and H(200): the base of sq5 lab0
  lies outside P and the open base of sq6 lab0 MEETS P. So Theorem 7 does not apply to H(m);
  there admissibility comes from Corollary nb:W1 (reach < 2r) instead. D15 and the comb: one
  base each, inside P; their admissibility is by the pair test.

## Undecided and not done

- hub 16-gon m = 1000 (earlier family): one arc from a small labelling not traced to its end.
- Full-mode runs that hit the time limit (1500 to 1800 s): widest_best_K2, hub 16-gons
  m = 1, 10, 127, 1000 of the earlier family, published H(1000), long-arm 16-gon: the raised
  region is not searched for them.
- 60-gon, 69-gon, 52-gon: no exact bridge count (bridgex stops at 45 sides); r = 0.999 rho_lo.
- Everything is at radius r = 0.999 rho_float <= rho; no labelling lies in the sliver, but
  trapezoids on bridges between r and rho are not examined.
- The reach of a neighbouring pair is tested from the first corner of each labelling to the
  second and to the fourth corner, in the direction of the run.
