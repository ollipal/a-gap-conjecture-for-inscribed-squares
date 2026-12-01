# Parity of r-large uncrossed inscribed squares

Program: `crates/doorways/src/bin/parity.rs`; driver `run.sh`; input `polygons.txt` (name|polygon);
one report per polygon in `reports/`. Everything is exact (rational arithmetic) except `g` and
`rho`, which are floating point from `search gap` (200 samples per edge).

## Conventions

For an uncrossed square (corners in the cyclic order of the square along the boundary, either
direction) with corners y0 < y1 < y2 < y3 in boundary order, T_i is the boundary arc from y_i
forward through the next two corners to y_{i+3}; y_i and y_{i+3} are neighbours in the square, so
|y_{i+3} - y_i| = s, the side. Vf_i (Vb_i) is the largest distance from y_i (from y_{i+3}) to a
polygon vertex strictly inside T_i.

- FORWARD. First-exit arc of p at radius r = arc from p forward up to and including the first
  point at distance >= r. The square is r-small iff for some i the other three corners lie in the
  first-exit arc of y_i, i.e. iff Vf_i < r and s <= r. Threshold theta_f = min_i max(Vf_i, s):
  r-large for r < theta_f, r-small for r > theta_f.
- BACKWARD: the same measured from the last corner going backward, theta_b = min_i max(Vb_i, s).
- STRICT ("some arc through all four corners stays within distance < r of its first corner"):
  r-small iff r > theta_f; differs from FORWARD only at r = theta_f.
- EITHER: min(theta_f, theta_b).

N(r) = number of uncrossed squares with theta > r. It drops by one at every threshold, so its
parity alternates from threshold to threshold; r* = the first threshold at which the parity is
even = the smallest threshold (the number of uncrossed squares was odd in every polygon and no
two squares of a polygon had equal thresholds). theta_max = the largest threshold: an r-large
uncrossed square exists exactly for r < theta_max.

Exact consequence of an r-large uncrossed square (Lemma C' of drafts/mechanism-note.md, whose
hypothesis "every T_i contains a point at distance >= r from its first corner" is exactly
"r-large" in the FORWARD convention): its side s satisfies g_{r1} <= s for every
0 < r1 <= r - sqrt2*s, hence s >= min(r/(2 sqrt2), g_{r/2}). To conclude s >= g = g_rho one
needs r >= rho + sqrt2*s.

## Result

- 143 polygons; 4 skipped (sliding families: Schwartz-Szabo pentagon, chain of 3 rooms, flared L,
  regular 24-gon); 139 used (48 collected polygons incl. H(135), H(1000), P(40) and the two search
  winners; 91 germ polygons of results/wild with at most 70 vertices).
- Classical parity check: the number of uncrossed squares is ODD in all 139. Crossed squares
  occur (even in number wherever they occur). One square in the whole collection has a corner at a
  vertex (reported as TIE in its report).
- There is NO law "odd for all r <= c*g" or "<= c*rho" with a fixed c: r* is simply the smallest
  threshold, i.e. the scale of the most local square. min r*/g = 0.0053 (coils germ, level 2),
  min r*/rho = 0.000075 (hub 16-gon, m = 1000). The parity of N(r) is even on every second
  interval between thresholds; by Matschke's identity this just says that special trapezoids of
  that size have odd parity there.
- At the single radius r = g the parity is odd in all 139 polygons (FORWARD convention), and also
  at r = sqrt2*g. But this is not robust: only 18 of the 139 have any threshold <= g (in all 18
  the number of squares with theta_f <= g is even: 2, 4, 8, 16, 24, 34, 4, 8, 12, 22, 30, 38, 46,
  2, 28, 220, 28, 220), these 18 come from 4 families (horn, coils, one spiral, one search
  winner), and in the horn family thresholds sit at 0.996 g and 1.006 g, inside the error of the
  floating-point g. At 0.9 g the parity is even for 4 polygons, at 1.2 g for 11, at g/2 for 8; in
  the BACKWARD convention it is even at r = g for 10. Odd counts out of 139 (FORWARD) at
  r/g = 0.25, 0.5, 0.7, 1, 1.2, sqrt2, 1.7, 2, 3: 134, 131, 138, 139, 128, 139, 135, 133, 101;
  at r/rho = 0.5, 1, 2: 130, 127, 128.
- What IS robust is existence, not parity: every polygon has an uncrossed square that is r-large
  for all r < 2.00 g (min theta_max/g = 2.0046, sharp_blob_best) and for all r < 1.707 rho
  (min theta_max/rho = 1.7074, sharp_g24_best); theta_max >= sqrt2 * S in every polygon. At
  r = 2 rho one polygon (sharp_g24_best) has no r-large square at all.

## Table (FORWARD convention, sorted by r*/g)

| polygon | n | uncrossed | crossed | ties | S | rho | g | r* | r*/g | r*/rho | theta_max/g | theta_max/rho | N(g) | N(rho) | N(2rho) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| wild g2_coils_0.5 #2 (n=62) | 62 | 221 | 196 | 0 | 1.5849e+08 | 8.84067e+07 | 8.19057e+07 | 433990 | 0.005 | 0.0049 | 2.82 | 2.62 | g:1o | rho:1o | 2rho:1o |
| wild g2_coils_0.65 #2 (n=62) | 62 | 221 | 196 | 0 | 1.5849e+08 | 8.87519e+07 | 8.24686e+07 | 513372 | 0.006 | 0.0058 | 2.80 | 2.61 | g:1o | rho:1o | 2rho:1o |
| wild g2_coils_0.65 #1 (n=27) | 27 | 29 | 8 | 0 | 1.5849e+08 | 8.90139e+07 | 8.27256e+07 | 1.53131e+06 | 0.019 | 0.0172 | 2.80 | 2.60 | g:1o | rho:1o | 2rho:1o |
| wild g2_coils_0.5 #1 (n=27) | 27 | 29 | 8 | 0 | 1.5849e+08 | 8.84502e+07 | 8.19473e+07 | 1.68275e+06 | 0.021 | 0.0190 | 2.82 | 2.61 | g:1o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #7 (n=51) | 51 | 55 | 0 | 0 | 1.5849e+08 | 6.48254e+07 | 2.55803e+07 | 957142 | 0.037 | 0.0148 | 9.04 | 3.57 | g:9o | rho:1o | 2rho:1o |
| wild f_horn_0.5 #5 (n=39) | 39 | 39 | 0 | 0 | 1.5849e+08 | 6.3931e+07 | 2.54586e+07 | 1.13313e+06 | 0.045 | 0.0177 | 9.08 | 3.62 | g:5o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #6 (n=45) | 45 | 47 | 0 | 0 | 1.5849e+08 | 6.48254e+07 | 2.55803e+07 | 1.47253e+06 | 0.058 | 0.0227 | 9.04 | 3.57 | g:9o | rho:1o | 2rho:1o |
| wild f_horn_0.5 #4 (n=33) | 33 | 29 | 0 | 0 | 1.5849e+08 | 6.3931e+07 | 2.54586e+07 | 2.26626e+06 | 0.089 | 0.0354 | 9.08 | 3.62 | g:5o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #5 (n=39) | 39 | 39 | 0 | 0 | 1.5849e+08 | 6.48254e+07 | 2.55803e+07 | 2.26543e+06 | 0.089 | 0.0349 | 9.04 | 3.57 | g:9o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #4 (n=33) | 33 | 31 | 0 | 0 | 1.5849e+08 | 6.48254e+07 | 2.55803e+07 | 3.48529e+06 | 0.136 | 0.0538 | 9.04 | 3.57 | g:9o | rho:1o | 2rho:1o |
| wild f_horn_0.5 #3 (n=27) | 27 | 21 | 0 | 0 | 1.5849e+08 | 6.3931e+07 | 2.54586e+07 | 4.53255e+06 | 0.178 | 0.0709 | 9.08 | 3.62 | g:5o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #3 (n=27) | 27 | 19 | 0 | 0 | 1.5849e+08 | 6.50225e+07 | 2.57237e+07 | 5.362e+06 | 0.208 | 0.0825 | 8.99 | 3.56 | g:7o | rho:1o | 2rho:1o |
| search winner best_gap2 (41-gon) | 41 | 3 | 4 | 0 | 13.6384 | 17.8045 | 13.5624 | 3.99854 | 0.295 | 0.2246 | 2.93 | 2.23 | g:1o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #2 (n=21) | 21 | 11 | 0 | 0 | 1.5849e+08 | 6.51152e+07 | 2.57911e+07 | 8.24923e+06 | 0.320 | 0.1267 | 8.97 | 3.55 | g:3o | rho:1o | 2rho:1o |
| wild f_horn_0.5 #2 (n=21) | 21 | 13 | 0 | 0 | 1.5849e+08 | 6.3931e+07 | 2.54586e+07 | 9.06509e+06 | 0.356 | 0.1418 | 9.08 | 3.62 | g:5o | rho:1o | 2rho:1o |
| wild f_horn_0.65 #1 (n=15) | 15 | 5 | 0 | 0 | 1.5849e+08 | 6.5115e+07 | 2.5791e+07 | 1.26911e+07 | 0.492 | 0.1949 | 8.97 | 3.55 | g:1o | rho:1o | 2rho:1o |
| wild f_horn_0.5 #1 (n=15) | 15 | 5 | 0 | 0 | 1.5849e+08 | 6.48184e+07 | 2.60202e+07 | 1.81302e+07 | 0.697 | 0.2797 | 8.89 | 3.57 | g:1o | rho:1o | 2rho:1o |
| wild g1_aispiral_alpha1 #3 (n=63) | 63 | 353 | 530 | 0 | 1.5849e+08 | 5.52977e+07 | 8.81641e+06 | 7.87025e+06 | 0.893 | 0.1423 | 26.23 | 4.18 | g:351o | rho:22e | 2rho:1o |
| quasi_rho_P40_best | 30 | 3 | 0 | 0 | 12.8268 | 148.88 | 5.72324 | 5.81195 | 1.015 | 0.0390 | 58.71 | 2.26 | g:3o | rho:1o | 2rho:1o |
| wild d_spiral_0.6 #3 (n=63) | 63 | 313 | 410 | 0 | 1.5849e+07 | 5.31742e+06 | 623836 | 746795 | 1.197 | 0.1404 | 37.07 | 4.35 | g:313o | rho:77o | 2rho:1o |
| wild g1_aispiral_alpha1 #2 (n=45) | 45 | 109 | 102 | 0 | 1.5849e+08 | 5.52977e+07 | 8.81641e+06 | 1.084e+07 | 1.230 | 0.1960 | 26.23 | 4.18 | g:109o | rho:18e | 2rho:1o |
| wild g1_aispiral_alpha1 #1 (n=27) | 27 | 21 | 4 | 0 | 1.5849e+08 | 5.52977e+07 | 8.81641e+06 | 1.74216e+07 | 1.976 | 0.3151 | 26.23 | 4.18 | g:21o | rho:8e | 2rho:1o |
| wild d_spiral_0.6 #2 (n=45) | 45 | 131 | 126 | 0 | 1.5849e+07 | 5.31742e+06 | 623836 | 1.24462e+06 | 1.995 | 0.2341 | 37.07 | 4.35 | g:131o | rho:48e | 2rho:1o |
| sharp_blob_best | 30 | 1 | 0 | 0 | 84.3841 | 59.6648 | 59.6648 | 119.604 | 2.005 | 2.0046 | 2.00 | 2.00 | g:1o | rho:1o | 2rho:1o |
| sharp_pent12358_best | 30 | 1 | 0 | 0 | 0.484469 | 0.342533 | 0.342533 | 0.686752 | 2.005 | 2.0049 | 2.00 | 2.00 | g:1o | rho:1o | 2rho:1o |
| sharp_circle_best | 30 | 1 | 0 | 0 | 10.0498 | 7.10585 | 7.10585 | 14.2534 | 2.006 | 2.0059 | 2.01 | 2.01 | g:1o | rho:1o | 2rho:1o |
| sharp_ringoct_best | 29 | 1 | 0 | 0 | 1.384 | 0.978506 | 0.978506 | 1.96332 | 2.006 | 2.0064 | 2.01 | 2.01 | g:1o | rho:1o | 2rho:1o |
| sharp_sspent_best | 30 | 1 | 0 | 0 | 0.209046 | 0.147815 | 0.147815 | 0.296561 | 2.006 | 2.0063 | 2.01 | 2.01 | g:1o | rho:1o | 2rho:1o |
| sharp_pochuev_best | 30 | 1 | 0 | 0 | 326.389 | 230.771 | 230.771 | 463.576 | 2.009 | 2.0088 | 2.01 | 2.01 | g:1o | rho:1o | 2rho:1o |
| comb, 3 flared teeth | 16 | 51 | 12 | 0 | 1.89382 | 0.51459 | 0.200237 | 0.407658 | 2.036 | 0.7922 | 16.18 | 6.30 | g:51o | rho:48e | 2rho:46e |
| area_cont_theta0.12_P160_best | 27 | 5 | 0 | 0 | 0.308237 | 477.189 | 0.203236 | 0.417085 | 2.052 | 0.0009 | 6640.88 | 2.83 | g:5o | rho:3o | 2rho:1o |
| square (sheared) | 4 | 3 | 0 | 0 | 0.999005 | 0.50025 | 0.50025 | 1.11848 | 2.236 | 2.2358 | 2.83 | 2.83 | g:3o | rho:3o | 2rho:3o |
| regular pentagon | 5 | 5 | 0 | 0 | 1.24669 | 0.809017 | 0.809017 | 1.81822 | 2.247 | 2.2474 | 2.25 | 2.25 | g:5o | rho:5o | 2rho:5o |
| wild a_controls #1 (n=7) | 7 | 1 | 0 | 0 | 1.5849e+07 | 8.98094e+06 | 8.98094e+06 | 2.31278e+07 | 2.575 | 2.5752 | 2.58 | 2.58 | g:1o | rho:1o | 2rho:1o |
| blob at the circle's value | 8 | 1 | 0 | 0 | 114.787 | 81.1636 | 66.4294 | 181.96 | 2.739 | 2.2419 | 2.74 | 2.24 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #1 (n=11) | 11 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #2 (n=14) | 14 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #3 (n=17) | 17 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #4 (n=20) | 20 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #5 (n=23) | 23 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #6 (n=26) | 26 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #7 (n=29) | 29 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #8 (n=32) | 32 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.5 #9 (n=35) | 35 | 1 | 0 | 0 | 1.5849e+07 | 8.70573e+06 | 8.36956e+06 | 2.31278e+07 | 2.763 | 2.6566 | 2.76 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #1 (n=11) | 11 | 1 | 0 | 0 | 1.5849e+07 | 8.34603e+06 | 7.96968e+06 | 2.31278e+07 | 2.902 | 2.7711 | 2.90 | 2.77 | g:1o | rho:1o | 2rho:1o |
| sharp_g24_best | 29 | 1 | 0 | 0 | 11.7574 | 14.6537 | 8.55501 | 25.0193 | 2.925 | 1.7074 | 2.92 | 1.71 | g:1o | rho:1o | 2rho:0e |
| wild e_zigzag2_0.5 #2 (n=14) | 14 | 1 | 6 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #3 (n=17) | 17 | 1 | 16 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #4 (n=20) | 20 | 1 | 30 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #5 (n=23) | 23 | 1 | 56 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #6 (n=26) | 26 | 1 | 88 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #7 (n=29) | 29 | 1 | 138 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #8 (n=32) | 32 | 1 | 198 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.5 #9 (n=35) | 35 | 1 | 274 | 0 | 1.5849e+07 | 8.23944e+06 | 7.85293e+06 | 2.31278e+07 | 2.945 | 2.8070 | 2.95 | 2.81 | g:1o | rho:1o | 2rho:1o |
| widest_best_K3 | 30 | 5 | 0 | 0 | 0.705215 | 107.766 | 0.492567 | 1.45597 | 2.956 | 0.0135 | 621.05 | 2.84 | g:5o | rho:3o | 2rho:1o |
| wild e_zigzag_0.7 #1 (n=11) | 11 | 1 | 0 | 0 | 1.5849e+07 | 8.78524e+06 | 7.70269e+06 | 2.31278e+07 | 3.003 | 2.6326 | 3.00 | 2.63 | g:1o | rho:1o | 2rho:1o |
| wild a_controls #2 (n=9) | 9 | 1 | 0 | 0 | 1.5849e+07 | 7.64443e+06 | 7.64443e+06 | 2.31278e+07 | 3.025 | 3.0254 | 3.03 | 3.03 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #2 (n=14) | 14 | 1 | 6 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #3 (n=17) | 17 | 1 | 12 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #4 (n=20) | 20 | 1 | 20 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #5 (n=23) | 23 | 1 | 26 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #6 (n=26) | 26 | 1 | 34 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #7 (n=29) | 29 | 1 | 40 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #8 (n=32) | 32 | 1 | 46 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag_0.7 #9 (n=35) | 35 | 1 | 54 | 0 | 1.5849e+07 | 8.69304e+06 | 7.64248e+06 | 2.31278e+07 | 3.026 | 2.6605 | 3.03 | 2.66 | g:1o | rho:1o | 2rho:1o |
| Pochuev 10-gon | 10 | 1 | 0 | 0 | 1692.47 | 1201.2 | 835.51 | 2540.25 | 3.040 | 2.1148 | 3.04 | 2.11 | g:1o | rho:1o | 2rho:1o |
| kite | 4 | 1 | 0 | 0 | 0.774797 | 0.518621 | 0.456019 | 1.39779 | 3.065 | 2.6952 | 3.07 | 2.70 | g:1o | rho:1o | 2rho:1o |
| widest_best_K2 | 30 | 5 | 2 | 0 | 1.09069 | 111.712 | 0.766112 | 2.36013 | 3.081 | 0.0211 | 440.85 | 3.02 | g:5o | rho:4e | 2rho:1o |
| wild e_zigzag2_0.7 #1 (n=11) | 11 | 1 | 0 | 0 | 1.5849e+07 | 8.63782e+06 | 7.50342e+06 | 2.31278e+07 | 3.082 | 2.6775 | 3.08 | 2.68 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #2 (n=14) | 14 | 1 | 6 | 0 | 1.5849e+07 | 8.32477e+06 | 7.33297e+06 | 2.31278e+07 | 3.154 | 2.7782 | 3.15 | 2.78 | g:1o | rho:1o | 2rho:1o |
| wild d_spiral_0.6 #1 (n=27) | 27 | 29 | 6 | 0 | 1.5849e+07 | 5.31742e+06 | 654139 | 2.07438e+06 | 3.171 | 0.3901 | 35.36 | 4.35 | g:29o | rho:19o | 2rho:1o |
| wild e_zigzag2_0.7 #3 (n=17) | 17 | 1 | 24 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #4 (n=20) | 20 | 1 | 54 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #5 (n=23) | 23 | 1 | 90 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #6 (n=26) | 26 | 1 | 136 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #7 (n=29) | 29 | 1 | 194 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #8 (n=32) | 32 | 1 | 268 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| wild e_zigzag2_0.7 #9 (n=35) | 35 | 1 | 352 | 0 | 1.5849e+07 | 8.23283e+06 | 7.28245e+06 | 2.31278e+07 | 3.176 | 2.8092 | 3.18 | 2.81 | g:1o | rho:1o | 2rho:1o |
| quasi_prod_dumbbell_best | 27 | 1 | 0 | 0 | 2.55742e+06 | 1.80579e+06 | 1.6954e+06 | 5.54761e+06 | 3.272 | 3.0721 | 3.27 | 3.07 | g:1o | rho:1o | 2rho:1o |
| widest_27gon | 27 | 5 | 0 | 0 | 1.79846 | 111.646 | 0.93127 | 3.38568 | 3.636 | 0.0303 | 352.95 | 2.94 | g:5o | rho:3o | 2rho:1o |
| search winner best_gap (40-gon) | 40 | 3 | 0 | 0 | 12.4026 | 15.4702 | 10.977 | 40.695 | 3.707 | 2.6305 | 3.71 | 2.63 | g:3o | rho:3o | 2rho:3o |
| ring octagon | 8 | 1 | 0 | 1 | 7.28011 | 5.25645 | 3.83668 | 14.4222 | 3.759 | 2.7437 | 3.76 | 2.74 | g:1o | rho:1o | 2rho:1o |
| area_cont_theta0.12_P40_best | 27 | 5 | 0 | 0 | 0.226715 | 124.127 | 0.155665 | 0.590823 | 3.795 | 0.0048 | 2260.54 | 2.83 | g:5o | rho:3o | 2rho:1o |
| wild d_spiral_0.75 #3 (n=63) | 63 | 807 | 538 | 0 | 1.5849e+07 | 5.10212e+06 | 336641 | 1.33e+06 | 3.951 | 0.2607 | 68.70 | 4.53 | g:807o | rho:578e | 2rho:1o |
| dumbbell (neck-idea) | 12 | 11 | 0 | 0 | 2.58425 | 1.11586 | 0.683221 | 2.88652 | 4.225 | 2.5868 | 7.26 | 4.44 | g:11o | rho:11o | 2rho:11o |
| wild c_nest_grow1.5 #3 (n=40) | 40 | 43 | 2 | 0 | 2653.17 | 1341.87 | 26.9258 | 114.817 | 4.264 | 0.0856 | 343.80 | 6.90 | g:43o | rho:39o | 2rho:38e |
| wild c_nest_grow1.5 #4 (n=52) | 52 | 53 | 2 | 0 | 3894.05 | 1970.73 | 26.9258 | 114.817 | 4.264 | 0.0583 | 581.78 | 7.95 | g:53o | rho:49o | 2rho:49o |
| wild c_nest_grow1.5 #5 (n=64) | 64 | 63 | 2 | 0 | 5897.63 | 2981.84 | 26.9258 | 114.817 | 4.264 | 0.0385 | 950.40 | 8.58 | g:63o | rho:59o | 2rho:59o |
| wild c_nest_grow2 #3 (n=40) | 40 | 61 | 14 | 0 | 6541.92 | 2366.78 | 26.9258 | 114.817 | 4.264 | 0.0485 | 535.97 | 6.10 | g:61o | rho:57o | 2rho:56e |
| wild c_nest_grow2 #4 (n=52) | 52 | 73 | 14 | 0 | 13188.8 | 4611.17 | 26.9258 | 114.817 | 4.264 | 0.0249 | 1096.55 | 6.40 | g:73o | rho:69o | 2rho:69o |
| wild c_nest_grow2 #5 (n=64) | 64 | 83 | 14 | 0 | 27762.7 | 9265.46 | 26.9258 | 114.817 | 4.264 | 0.0124 | 2259.51 | 6.57 | g:83o | rho:79o | 2rho:79o |
| wild c_nest_grow3 #2 (n=28) | 28 | 59 | 16 | 0 | 4933.41 | 1768.65 | 26.9258 | 114.817 | 4.264 | 0.0649 | 310.33 | 4.72 | g:59o | rho:55o | 2rho:54e |
| wild c_nest_grow3 #3 (n=40) | 40 | 93 | 30 | 0 | 15726.1 | 5282.5 | 26.9258 | 114.817 | 4.264 | 0.0217 | 981.12 | 5.00 | g:93o | rho:89o | 2rho:88e |
| wild c_nest_grow3 #4 (n=52) | 52 | 127 | 40 | 0 | 47863.5 | 15364.9 | 26.9258 | 114.817 | 4.264 | 0.0075 | 3215.05 | 5.63 | g:127o | rho:120e | 2rho:119o |
| wild c_nest_grow3 #5 (n=64) | 64 | 157 | 50 | 0 | 121999 | 46130.7 | 26.9258 | 114.817 | 4.264 | 0.0025 | 9790.98 | 5.71 | g:157o | rho:149o | 2rho:149o |
| wild d_spiral_0.75 #2 (n=45) | 45 | 227 | 138 | 0 | 1.5849e+07 | 5.10212e+06 | 336641 | 1.77334e+06 | 5.268 | 0.3476 | 68.70 | 4.53 | g:227o | rho:198e | 2rho:1o |
| pentagon (1,2),(3,5),(8,0),(7,7),(0,8) | 5 | 1 | 0 | 0 | 2.56864 | 1.88562 | 1.13137 | 6.00049 | 5.304 | 3.1822 | 5.30 | 3.18 | g:1o | rho:1o | 2rho:1o |
| wild d_spiral_0.75 #1 (n=27) | 27 | 37 | 12 | 0 | 1.5849e+07 | 5.10212e+06 | 431545 | 2.36446e+06 | 5.479 | 0.4634 | 53.59 | 4.53 | g:37o | rho:33o | 2rho:1o |
| wild g1_aispiral_alpha0.5 #1 (n=27) | 27 | 37 | 4 | 0 | 1.5849e+08 | 5.20047e+07 | 3.68455e+06 | 2.22518e+07 | 6.039 | 0.4279 | 62.77 | 4.45 | g:37o | rho:33o | 2rho:1o |
| 24-gon of 12.14 (S/rho = 0.975) | 24 | 3 | 2 | 0 | 12.2134 | 12.524 | 2.43671 | 14.7166 | 6.040 | 1.1751 | 11.59 | 2.26 | g:3o | rho:3o | 2rho:1o |
| wild g1_aispiral_alpha0.5 #3 (n=63) | 63 | 727 | 658 | 0 | 1.5849e+08 | 5.20047e+07 | 2.44029e+06 | 1.50183e+07 | 6.154 | 0.2888 | 94.77 | 4.45 | g:727o | rho:434e | 2rho:1o |
| rooms_m640_lam0.2 | 13 | 1 | 0 | 0 | 3832.17 | 1916.52 | 806.092 | 5419.5 | 6.723 | 2.8278 | 6.72 | 2.83 | g:1o | rho:1o | 2rho:1o |
| wild c_nest_grow2 #2 (n=28) | 28 | 47 | 14 | 0 | 3456.67 | 1183.22 | 16.1755 | 114.817 | 7.098 | 0.0970 | 399.74 | 5.46 | g:47o | rho:43o | 2rho:42e |
| quasi_prod_K2best_best | 16 | 3 | 0 | 0 | 1.45668 | 122.178 | 0.473621 | 3.36939 | 7.114 | 0.0276 | 776.79 | 3.01 | g:3o | rho:2e | 2rho:1o |
| wild g1_aispiral_alpha0.5 #2 (n=45) | 45 | 203 | 172 | 0 | 1.5849e+08 | 5.20047e+07 | 2.44029e+06 | 1.76071e+07 | 7.215 | 0.3386 | 94.77 | 4.45 | g:203o | rho:152e | 2rho:1o |
| hub 16-gon, m = 1000 | 16 | 7 | 0 | 0 | 40.7165 | 1.543e+06 | 15.8741 | 115.693 | 7.288 | 0.0001 | 287954.43 | 2.96 | g:7o | rho:5o | 2rho:3o |
| hub 16-gon, m = 127 | 16 | 7 | 0 | 0 | 40.7165 | 195958 | 15.8738 | 115.692 | 7.288 | 0.0006 | 36573.02 | 2.96 | g:7o | rho:5o | 2rho:3o |
| hub 16-gon, m = 10 | 16 | 7 | 0 | 0 | 40.7165 | 15427.4 | 15.87 | 115.677 | 7.289 | 0.0075 | 2882.73 | 2.97 | g:7o | rho:5o | 2rho:3o |
| hub 16-gon, m = 1 | 16 | 7 | 0 | 0 | 40.7165 | 1540.46 | 15.8326 | 115.504 | 7.295 | 0.0750 | 291.21 | 2.99 | g:7o | rho:5o | 2rho:3o |
| H(135) | 16 | 7 | 0 | 0 | 40.7165 | 402.644 | 13.8284 | 114.275 | 8.264 | 0.2838 | 93.10 | 3.20 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #1 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 402.644 | 13.8284 | 114.275 | 8.264 | 0.2838 | 93.10 | 3.20 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #7 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 38397.6 | 13.9982 | 115.682 | 8.264 | 0.0030 | 8433.31 | 3.07 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #6 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 9597.57 | 13.9929 | 115.648 | 8.265 | 0.0120 | 2111.34 | 3.08 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #5 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 4797.57 | 13.9859 | 115.602 | 8.266 | 0.0241 | 1057.68 | 3.08 | g:7o | rho:5o | 2rho:3o |
| H(1000) | 16 | 7 | 0 | 0 | 40.7165 | 2997.57 | 13.9773 | 115.544 | 8.267 | 0.0385 | 662.57 | 3.09 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #4 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 2397.58 | 13.9717 | 115.505 | 8.267 | 0.0482 | 530.87 | 3.09 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #2 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 597.617 | 13.8851 | 114.817 | 8.269 | 0.1921 | 135.84 | 3.16 | g:7o | rho:5o | 2rho:3o |
| wild b_hub_control #3 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 1197.59 | 13.9431 | 115.296 | 8.269 | 0.0963 | 267.49 | 3.11 | g:7o | rho:5o | 2rho:3o |
| wild c_nest_grow1.5 #1 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 597.617 | 13.8851 | 114.817 | 8.269 | 0.1921 | 135.84 | 3.16 | g:7o | rho:5o | 2rho:3o |
| wild c_nest_grow1.5 #2 (n=28) | 28 | 35 | 2 | 0 | 2389.11 | 891.348 | 13.8851 | 114.817 | 8.269 | 0.1288 | 336.34 | 5.24 | g:35o | rho:33o | 2rho:30e |
| wild c_nest_grow2 #1 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 597.617 | 13.8851 | 114.817 | 8.269 | 0.1921 | 135.84 | 3.16 | g:7o | rho:5o | 2rho:3o |
| wild c_nest_grow3 #1 (n=16) | 16 | 7 | 0 | 0 | 40.7165 | 597.617 | 13.8851 | 114.817 | 8.269 | 0.1921 | 135.84 | 3.16 | g:7o | rho:5o | 2rho:3o |
| wild g1_aispiral_alpha0.25 #1 (n=27) | 27 | 37 | 12 | 0 | 1.5849e+08 | 5.00248e+07 | 2.10123e+06 | 2.52433e+07 | 12.014 | 0.5046 | 110.07 | 4.62 | g:37o | rho:33o | 2rho:2e |
| wild g1_aispiral_alpha0.25 #2 (n=45) | 45 | 219 | 218 | 0 | 1.5849e+08 | 5.00248e+07 | 1.27514e+06 | 2.24765e+07 | 17.627 | 0.4493 | 181.37 | 4.62 | g:219o | rho:215o | 2rho:4e |
| quasi_prod_comb_best | 21 | 1 | 0 | 0 | 67963.9 | 226870 | 27955.6 | 594886 | 21.280 | 2.6221 | 21.28 | 2.62 | g:1o | rho:1o | 2rho:1o |
| wild g1_aispiral_alpha0.25 #3 (n=63) | 63 | 885 | 822 | 0 | 1.5849e+08 | 5.00248e+07 | 890911 | 2.07648e+07 | 23.307 | 0.4151 | 259.60 | 4.62 | g:885o | rho:881o | 2rho:6e |
| quasi_prod_hub3_best | 21 | 1 | 0 | 0 | 68749.6 | 226465 | 24962.9 | 598280 | 23.967 | 2.6418 | 23.97 | 2.64 | g:1o | rho:1o | 2rho:1o |
| rooms_m40_lam0.95 | 13 | 3 | 0 | 0 | 47.619 | 117.636 | 3.47877 | 354.943 | 102.031 | 3.0173 | 102.53 | 3.03 | g:3o | rho:3o | 2rho:3o |
| area_force_P160orig_best | 29 | 7 | 0 | 0 | 11.293 | 567.765 | 0.983109 | 116.637 | 118.641 | 0.2054 | 1427.88 | 2.47 | g:7o | rho:5o | 2rho:3o |
| three rooms P(20), 13-gon | 13 | 1 | 0 | 0 | 35.9876 | 60.9054 | 1.25797 | 211.434 | 168.076 | 3.4715 | 168.08 | 3.47 | g:1o | rho:1o | 2rho:1o |
| three rooms, neck 5.8 | 20 | 1 | 0 | 0 | 5.80257 | 120.989 | 1.67401 | 381.96 | 228.170 | 3.1570 | 228.17 | 3.16 | g:1o | rho:1o | 2rho:1o |
| three rooms, free delta 0.25 | 26 | 1 | 0 | 0 | 5.01836 | 121.397 | 1.3239 | 381.996 | 288.538 | 3.1467 | 288.54 | 3.15 | g:1o | rho:1o | 2rho:1o |
| P(40) | 13 | 1 | 0 | 0 | 33.059 | 120.891 | 1.25463 | 394.162 | 314.164 | 3.2605 | 314.16 | 3.26 | g:1o | rho:1o | 2rho:1o |
| three rooms P(40) | 13 | 1 | 0 | 0 | 33.059 | 120.891 | 1.25463 | 394.162 | 314.164 | 3.2605 | 314.16 | 3.26 | g:1o | rho:1o | 2rho:1o |
| rooms_m160_lam0.95 | 13 | 1 | 0 | 0 | 35.5654 | 484.464 | 2.54696 | 1393.52 | 547.132 | 2.8764 | 547.13 | 2.88 | g:1o | rho:1o | 2rho:1o |
| three rooms P(80) | 13 | 1 | 0 | 0 | 31.7255 | 240.884 | 1.25247 | 762.727 | 608.980 | 3.1664 | 608.98 | 3.17 | g:1o | rho:1o | 2rho:1o |
| three rooms P(171) | 13 | 1 | 0 | 0 | 31.0517 | 513.879 | 1.23122 | 1601.18 | 1300.478 | 3.1159 | 1300.48 | 3.12 | g:1o | rho:1o | 2rho:1o |
| three rooms P(640) | 13 | 1 | 0 | 0 | 30.6305 | 1920.88 | 1.21877 | 5924.81 | 4861.302 | 3.0844 | 4861.30 | 3.08 | g:1o | rho:1o | 2rho:1o |
| three rooms P(5000) | 13 | 1 | 0 | 0 | 30.4988 | 15000.9 | 1.21486 | 46121.9 | 37964.869 | 3.0746 | 37964.87 | 3.07 | g:1o | rho:1o | 2rho:1o |
