# ztrace: certified arcs of special trapezoids from labelled squares

Program `src/bin/ztrace.rs`; method and what is certified: header of the source and
`drafts/ztrace.md`. Runs: `run.sh` (polygons in `polys.txt`, then the collection polygons with
at most 20 vertices, reports in `collection/`). One line per polygon and direction in
`progress.txt` and `collection/progress.txt`; full reports `<name>_<dir>.txt`.
Units: r = 0.999 rho_float as in bridgex (r <= rho proved there).

## Validation

| Check | Expected | ztrace |
|---|---|---|
| D15, both directions (float tracer zset: 2 arcs square-square, 8 square-triangle; swallowed arc 0.957 rho -> 2.427 rho) | same | 4 labellings end at squares (2 arcs), 8 at the top; small labelling 0.9582 r -> sq2 lab3, 2.4293 r; symmetry holds |
| convex quadrilateral, near-rectangle (1 square; ellipse case of small-arcs.md: each labelling runs to the top) | 4 top ends | 4 top ends, both directions |
| convex pentagon (3 squares) | even number of square ends; symmetric pairing | 6 square ends (3 arcs), 6 top ends |
| pairing symmetry (arc from q ends at q' => arc from q' ends at q), all runs | no failure | 0 failures in polys.txt runs; 1 in the collection (hub 16-gon m = 1000, an arc hit the step limit) |
| number of r-small labellings = B of bridgex, all runs (26 collection polygons + 12 others, both directions) | equal | equal in every run |
| parity T = B with T from bridgex | holds | holds in every run |
| T = number of r-small labellings whose arc leaves the r-small set | — | holds in every run (so no other arc crosses the bridges) |

## Arcs from r-small labellings: where they end (certified)

| Polygon | fwd | rev | level-1 loop |
|---|---|---|---|
| D15 | 1 -> another square (2.4293 r) | same | admissible, pair test, reach <= 2.4301 r / 2.4381 r |
| H(135) (published) | 2 -> another square | same | admissible (W1), reach <= 1.9578 r / 1.9564 r |
| P(40) | no r-small labelling | same | first exit itself |
| comb, 3 flared teeth | 1 -> another square, 2 -> another small | same | admissible, pair test, reach <= 2.6073 r / 2.5772 r |
| widest_best_K2 | 1 -> another square | same | admissible (W1), reach <= 1.9954 r / 1.9955 r |
| quasi_prod_K2best_best (long-arm 16-gon) | NOT RUN: 40 min time limit | | |
| P1 tadpole | 6 -> another small | same | admissible (W1), reach <= 0.51 r |
| P2 deep bulb | 4 -> another small | same | admissible (W1), reach <= 0.57 r |
| P3 wedge bulb | 2 -> another small | same | admissible (W1), reach <= 0.46 r |
| P5 slit bulb | 10 -> another small | same | admissible (W1), reach <= 0.51 r |

All runs together (38 polygons, both directions): 164 arcs from r-small labellings: 112 end at
another r-small labelling, 50 at a labelling of another square, 2 UNDECIDED (hub 16-gon m = 1000
of the earlier family, step limit); NONE at the top, NONE at another labelling of the same
square. Every traced arc is of convex type at every tube end.

## Hypothesis (M) of small-arcs.md (reach along an arc from a small labelling <= larger end threshold)

FALSE as stated (certified lower bounds): P2 deep bulb, arcs between two r-small labellings with
end thresholds <= 0.3733 r reach >= 0.5686 r (ratio 1.52; reversed 1.55); P1 1.04, P5 1.05, comb
1.002-1.004. In all of these the arc stays below r. For arcs ending at a non-small labelling
the reach stayed within the tube slack (at most 0.2 per cent) of the larger end threshold.

## UNDECIDED items

- Non-small labellings whose arc stalls: (i) two corners at vertices at once (hand-built probes
  with symmetric walls: P1, P2, P5; not generic); (ii) close to a top end before t4 < 1e-4
  (step underflow); (iii) step limit on polygons with extreme scales (hub 16-gon m = 1000).
  Counts per run are in the progress files (column undecided).
- collection index 33 (hub 16-gon m = 1000: forward ran, reverse hit the 15 min limit) and 34 (quasi_prod_K2best_best) and
  polys.txt index 10 (the same long-arm 16-gon): time limit, no result.
- Not certified anywhere: that no arc WITHOUT a square end (triangle-triangle arcs, closed
  curves, crossed-type components) meets the raised part of the loop; the limit points of top
  ends; the sliver between r and rho.
