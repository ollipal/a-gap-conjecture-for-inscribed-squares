# Test of the law T(r) = B(r) (mod 2)

See the author's working notes (`proof-attempt-gap-2.md`, Section 2; not part of this repository).
Program: `src/bin/prove2.rs` (floating point). Run: `SAMPLES=4000 prove2 FILE 0.02,0.05,0.1,0.15,0.22,0.3,0.38,0.45`
(radii as fractions of the diameter). Per radius: J = jump points of first exit, T = special
trapezoids on the bridges, B = r-small labelings, L = squares with no small labeling, M = squares
with two or more, XX = parity of T and B differ.

- `law_collection.txt`: 42 collected polygons without sliding families, 336 cases: 325 agree.
  The 11 disagreements are in five polygons with extreme ratios of scales (hub 16-gon m = 127 and
  1000, quasi_prod_K2best_best, quasi_prod_comb_best, area_cont_theta0.12_P160_best); in the two
  hub rows the floating-point enumerator already finds 6 squares instead of the exact 7, and T
  changes with r where B does not. They are attributed to floating point, not checked further.
- `law_germs_partial.txt`: 27 germ polygons (horn, coils, zigzags), 216 cases: all agree.
  The run was stopped before the remaining 10 polygons of `polygons_germs.txt`.
