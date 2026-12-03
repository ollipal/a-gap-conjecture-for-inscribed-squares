# Statement (K*): search for a polygon with no admissible trapezoid-free loop

Note: the author's working notes (`kstar-search.md`, not part of this repository).
Program: `src/bin/kstar.rs`. FLOATING POINT (a decision procedure for experiments, not a proof).
Only `B1_exact.tsv` is exact (program `bridgex`).

- `starts_all.txt`: D15, the 48 + 154 polygons of `results/kstat` (prefix `D:`, `D2:`) and the
  187 collection entries (prefix `C:`).
- `screen_all.tsv`: `NMAX=45 kstar screen starts_all.txt 4 0.999` (375 polygons, both directions).
  Columns: jump points J, bridge trapezoids T, pieces of Z the loop must cover, their ends
  (square / below first exit / top / closed / bad), rounds, columns examined, harmless pieces
  (wholly under the loop), final check (pieces leaving the loop that were not followed / columns),
  reach of first exit -> of the saturated loop (units of rho), longest loop arc (fraction of the
  perimeter), cover margin of first exit -> of the saturated loop (fraction of the perimeter;
  <= 0 iff two loop arcs cover the polygon), cyclic squares: all / with no arc T_i under the
  loop / labellings under the loop / undecided at grid resolution, verdict.
  `ADMISSIBLE?parity`: the loop is admissible but the number of squares outside it is even, which
  happens when the floating-point list has an even number of cyclic squares.
- `unresolved_cases.txt`, `unresolved_cases2.txt`: `kstar one` on the cases `odd-case.md` left
  unresolved (second file: grid 4000 and 9000, with the final version of the program).
- `big_cases.txt`: the 69-gon and 60-gon of `results/reach2` and the integer 41-gon.
- Search (`kstar search FILE OUT secs threads seed nmax`; score = minus the cover margin,
  minimum over the two directions, plus 0.002 * reach; grid 1200, at most 8 rounds):
  - `search_A.tsv`: all starts with at most 40 vertices, 60 s each, temperature 0.05 -> 0.002.
  - `starts_B.txt`, `search_B.tsv`: the 40 best end points of A, 1000 s each, 0.05 -> 0.002.
  - `starts_C.txt`, `search_C.tsv`: D15, H(135), the integer 41-gon, the 48 + 154 polygons of
    `results/kstat`; 150 s each, constant temperature 0.001 (`TEMP0=0.001 TEMP1=0.001`).
  - `starts_C_big.txt`, `search_C_big.tsv`: the 69-gon, 60-gon, 41-gon and H(135); 2400 s each,
    pure descent (`TEMP0=0`), up to 75 vertices.
  Columns: start, initial score, best score, minus margin fwd, minus margin rev, reach fwd, reach
  rev, evaluations, vertices, polygon.
- `best_candidates.txt`, `best_candidates_check.txt`: the best end points (B1, B2, C1, Cbig1)
  re-evaluated with `kstar one` at grid 4000 and 9000.
- `B1_exact.tsv`: `bridgex best_candidates.txt 0 0.999` (exact counts for B1).
