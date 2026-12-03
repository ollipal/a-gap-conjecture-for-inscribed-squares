# Anatomy of the bridged first-exit loop at radii up to the inradius

Note: the author's working notes (`bottleneck-crossing.md`, not part of this repository).
Program: `src/bin/bottleneck.rs` (floating point; adapted from `prove2.rs`).

- `an_*.txt`: `bottleneck "<poly>" RHO r1,r2,...` on the examples of `examples.txt`: squares with
  their labeling thresholds, jump points of first exit, dips, special trapezoids on the bridges.
- `an_H135_beyond_rho.txt`: the wedge trapezoid of H(135) followed to the pinch vertex.
- `scan_all.txt`: `bottleneck scan FILE 0.999,0.9,0.7` on `results/parity/polygons.txt` and
  `results/prove2/polygons_germs.txt`, both orientations. Last column: T0 / Teven / Todd /
  NO-LARGE (never occurs).
