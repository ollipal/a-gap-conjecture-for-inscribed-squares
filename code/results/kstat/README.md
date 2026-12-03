# Statement (K): admissibility and special trapezoids of loops above first exit

Note: the author's working notes (`statement-K.md`, not part of this repository).
Program: `src/bin/kstat.rs` (floating point; exploration, not proof). Exact counts in the
`*_exact_scan.tsv` files are rows of `bridgex` (see `src/bin/bridgex.rs` for the columns:
column 4 direction, 6 the factor f, 7 the radius r = f * rho_float, 15 jump points, 17 special
trapezoids on the bridges, 20 r-large squares, 23 the parity check, 26 flags).

- `collection.txt`: `results/parity/polygons.txt`, `results/prove2/polygons_germs.txt` and
  `results/bottleneck/examples.txt` joined (187 lines `name|polygon`).
- `screen.txt`: `kstat screen collection.txt 4 1000`. Per polygon: best class (A-D, see the
  header of `kstat.rs`), number of squares and of cyclic squares, cover radius r_adm / rho in the
  two directions, min_p max_x |x - p| / rho, per direction the numbers of thresholds below rho,
  in [rho, 2 rho) and above, and whether a jump-free radius function R(p) in [rho, 2 rho) exists
  (`yes(top t)`: possible with R <= t rho; `const c`: the constant radius c rho has no jump point).
- `spikes.txt`: `kstat spikes 72 1.5 0.01`, the circumscribed regular 72-gon of the unit circle
  with two thin spikes; `kstat report` gives r_adm = 2.0003 rho.
- `comb.txt`, `comb_exact_scan.tsv`: the comb with three flared teeth; `bridgex comb.txt 0 f`
  for f = 1.005, 1.0175, ..., 2.005 (r / rho = 0.99503 f with the certified rho = 0.5145896).
- `search_D2.tsv`: `kstat search collection.txt search_D2.tsv 20 6 11 40` (name, initial cost,
  final cost, evaluations, vertices, polygon); run with an earlier, less accurate inradius
  estimate, so the end points were re-evaluated: `D2_candidates.txt` (the 154 end points with
  cost 0), `D2_screen.txt` (`kstat screen` of them).
- `D_starts.txt`, `search_D.tsv`, `D_candidates.txt`, `D_screen.txt`: the same towards class D
  (`kstat search D_starts.txt search_D.tsv 40 6 23 30 adm`).
- `examples.txt`: the 15-gon D15 (class D) and the 9-gon C9 (class C);
  `examples_exact_scan.tsv`: `bridgex examples.txt 0 f` and `... 1 f` at the radii listed in the
  note. Exact squares and thresholds: `rlarge check "<polygon>"`.
- `D15_oddcase.txt`: `oddcase examples.txt D15 0.999 8000 300` (the raised loop for D15).
