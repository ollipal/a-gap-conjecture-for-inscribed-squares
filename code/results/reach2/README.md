# The reach-2rho question (T2): results

Question: does every simple polygon have an inscribed square two corners of which (any two)
have reach >= 2 rho, i.e. is tau >= 2?  **No.**  See `drafts/reach2.md` (the author's working notes, not part of this repository).

- `counterexample_69.poly`: 69-gon, 29 inscribed squares (exact program, no sliding family),
  inradius proved in [16.373099552, 16.373263283] (`best.gapx`), largest reach over all pairs of
  corners of all squares = 1.744465 x (lower bound of the inradius) (`reach2 check`, squares
  from `best.exact`).  `best.anat`: per-square table (floating point).
- `counterexample_60.poly`: 60-gon, 39 squares, inradius >= 21880.138178504, tau <= 1.793518
  (`cand1.*`).
- `search1.txt`: annealing on tau, 11 starts x 3 chains x 420 s, T0 = 0.02: all ends >= 2.004.
- `search2.txt`: nearly greedy (T0 = 0.001), 8 starts x 3 chains x 480 s: below 2 from the
  integer 41-gon (1.794, 1.801, 1.987), from `sharp_g24_best` (1.809, 1.823, 1.833) and the
  ring octagon (1.9986); the others end at 2.00 to 2.29.
- `search3.txt`: continued from the two best, 4 chains x 1500 s each: 1.762 and 1.744.
- `collection.tsv`: name, n, S/rho, tau, tau (cyclic squares only), tau over neighbouring
  corners, S/g_{2 rho}, kind of the attaining pair; 47 collection polygons (floating point).
- `anat/`: per-square anatomy of H(135), H(1000), P(40), P(171), the integer 41-gon, the
  Schwartz-Szabo pentagon, Pochuev's 10-gon.
- `unbalanced_P.txt`: P(m) with one room scaled.  `dominant_room.txt`: 450 000 random hub
  polygons with one dominant room (`reach2 dom 11|12|13 150000 4|5|3`).

Commands: `reach2 anat POLY`, `reach2 check POLY RHO_LOWER EXACTFILE`, `reach2 dom SEED COUNT KMAX`,
`gapattack anneal POLY CHAINS SECONDS T0 SEED NMAX`, `exact POLY --squares-only`, `gapx POLY`.
All tau values are floating point except that the two counterexamples use the exact program's
squares and a proved lower bound of the inradius; the margin to 2 is 10 to 13 per cent.
