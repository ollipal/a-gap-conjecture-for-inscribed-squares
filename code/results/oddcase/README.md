# Loops above first exit: the case left open by Theorem U

Note: the author's working notes (`odd-case.md`, not part of this repository).
Program: `src/bin/oddcase.rs` (floating point; an experiment, not a proof).

- `<polygon>.txt`: `oddcase FILE NAME 0.999 MTOT S`, both orientations. For each: the cyclic
  squares with their labelings (s = small, g = gap-local, U = both arcs reach r, `*` = on or below
  the raised loop), the arcs of special trapezoids that the raised loop has to cover, where each
  ends, how far the loop arcs reach, and whether a parametrisation with all loop arcs below 1/2
  exists ("least possible largest mass"). The last line of each file is the running time.
  - `comb__3_flared_teeth.txt`: grid 6000, 400 samples per side.
  - `H135.txt` (grid 20000) and `H135_fine.txt` (the same with `FINE=7.1550:7.1566:6000`, which
    resolves the end of one arc in the reverse orientation).
  - `quasi_prod_K2best_best.txt`: grid 20000 with
    `FINE=4:5:6000,3.9995:4:3000,8:9:6000,8.2975:8.2985:6000` (the two walls that carry the
    bridge, and the short stretches where the wedge family turns into a square).
  - `widest_best_K2_fine.txt`: grid 20000 with
    `FINE=20.0105:21:12000,21:21.45:6000,20.0085:20.0105:8000`, which resolves the reverse
    orientation; `widest_best_K2.txt` is the uniform grid (86550 points), where the end of the
    arc is not resolved.
  - `d_spiral_0_6_1.txt`, `wild_g1_aispiral_alpha1__1__n_27_.txt`,
    `wild_g1_aispiral_alpha1__2__n_45_.txt`, `g1_aispiral_alpha0_5_2.txt`: see the note for which
    orientations are resolved (the two 27-gons: grid 30000, 400 samples per side). The two 45-gons were run with 60 samples per side and an earlier
    version of the end classification (bridge ends may be printed as squares missing from the
    list); they are not resolved.
- A verdict "trapezoid-free raised loop exists" in a file written before the parity check was
  added to the program must be read together with the line "labelings below the raised loop":
  an odd number there means an arc or a square was missed (this happens for `d_spiral_0.6#1`
  reverse and for the 45-gons).
- `rscan_nonT0.txt`: `oddcase rscan FILE 0.999,1.1,1.25,1.5,1.75,2,2.5,3 names` (FILE = the three polygon lists `results/parity/polygons.txt`, `results/prove2/polygons_germs.txt`, `results/bottleneck/examples.txt` joined) on the 34 entries
  of the collection for which the scan of `results/bottleneck/scan_all.txt` found a special
  trapezoid on a bridge at 0.999 rho in both orientations. Per radius: jump points J, trapezoids
  on the bridges T, r-large squares and the range of their sides in units of g, and the least
  possible largest mass of an arc of the bridged first-exit loop.
