# Wild-point experiment (step 4)

Program: `crates/doorways/src/bin/wild.rs`. Every count below is exact for the integer polygon on
the corresponding `POLY` line of the named result file. Shapes are built in floating point, then
rounded to integers with a small point-dependent jitter so that no edges are parallel; simplicity,
the complete list of inscribed squares, and the order of each square's corners along the curve
are then computed in rational arithmetic. "families" (edge quadruples leaving a sliding family)
is 0 in every row, so every list is complete.

Reproduce a row: `target/release/wild <germ> <levels> <lambda> [seed] [m]`; a whole table:
`target/release/wild track <germ> <lambda> <n0> <n1> [seed] [m]`.

Base for germs (d)-(g): an irregular convex hexagon with exactly ONE inscribed square, of side
0.574957 x diameter. The germ is grafted into its bottom edge at a point p.

Columns. "crossed": squares whose four corners are met along the curve in an order different
from their order round the square (the classical parity theorem does not count these).
"uncrossed": the rest. "persist": squares of level n found again at level n+1 (same side and
centre to 0.2 %). "lost": the others.

## What was observed

1. **Parity.** In all 111 polygons the total number of squares is odd, the number of crossed
   squares is even, and the number of uncrossed squares is odd. No corner ties occurred. So no
   count needed explaining by crossed squares; they only ever come in even numbers here.
2. **No germ made the largest square shrink.** For every germ grafted on the hexagon, at every
   level, the largest inscribed square is the hexagon's own, unchanged to six digits
   (side/diam 0.574957). A stable square away from p is not affected by what happens at p.
3. **No germ swallowed a square.** Zigzag, horn and coils: every square of level n is still
   there at level n+1 (one exception, coils 0.65 level 2 -> 3, where the jitter seed changed
   between the two levels and 13 squares failed to match); each level only ADDS squares.
   Spirals: a few squares per level belong to the cut-off end and are replaced at the next
   level; that number is odd or even without pattern, while thousands of squares persist.
4. **The squares added by the zigzags are all crossed.** For both zigzag germs and both ratios
   the number of uncrossed squares stays exactly 1 at every level 1..9, while the total grows to
   as many as 353. The equal-ratio zigzag with lambda = 0.5 adds no square of either kind.
5. **The Asano-Ike spirals (g1) behave like any other spiral.** Exponent alpha = 1/4 and 1/2
   (not Liouville regular by their Theorem 6.3) and alpha = 1 (Liouville regular) give the same
   picture: odd totals, the hexagon's square untouched, tens of thousands of small squares.
   Nothing distinguishes the non-regular exponents at 1 to 7 turns.
6. **The detector works.** The hub family (control b): largest side/diam falls like 1/m, from
   0.0156 (m = 135) to 0.00017 (m = 12800), with 7 squares throughout, none crossed.
7. **Chaining rooms onto the hub polygon brings large squares back.** One further room behind
   each room of H(200) raises the largest square from 0.0106 x diam to 0.26-0.34 x diam, and it
   stays between 0.12 and 0.34 for up to four further levels.

Conclusion: negative, as expected. Nothing here is a shrinkout with a Jordan limit. The
structural point is (2): a germ at one point cannot matter while the rest of the curve has a
stable square of its own. A real test needs a curve with no stable square away from the wild
set, not a tame base with one wild point.

## Not done, and caveats

- (g2) is only an analogue of Asano-Ike's Proposition 6.6. There coil n has n 2^(6n) turns in a
  disc of radius 2^(-3n); here coil k has k turns in a disc of radius proportional to lambda^k.
  The shape (finite coils accumulating at a point) is kept, the divergence of the primitive is
  not. (g1) uses radius (1 + theta/2 pi)^(-alpha), without the logarithmic factor, and the curve
  runs in along the spiral and back along the same spiral turned by half a turn.
- (c) was done only as chains of rooms. A tree in which every junction is a balanced three-room
  hub was not built: equal child rooms collide with the parent rooms, and smaller ones make the
  junction unbalanced, which already restores large squares. The limit of the chains has a
  triple point at the hub, so it is not a Jordan curve in any case.
- Horn, lambda = 0.5, level 6: the rounded polygon is not simple. Levels 1-5 are fine.
- Persistence is to the next level only, with a 0.2 % matching tolerance.
- One base polygon and one position of p. Spirals have 8 or 9 points per turn.
- "macroscopic versus deep" was not tabulated separately: with the hexagon's single large square
  always present and all germ squares small, the split is "1 large, the rest at the scale of the
  germ" in every row of (d)-(g). The smallest side is given instead.

## (a) Controls: no germ, a corner

| germ | vertices | squares | crossed | uncrossed | families | largest side/diam |
|---|---|---|---|---|---|---|
| none | 7 | 1 (odd) | 0 | 1 (odd) | 0 | 0.574956 |
| corner | 9 | 1 (odd) | 0 | 1 (odd) | 0 | 0.574956 |

File: `a_controls.txt`.

## (b) Control: the hub family H(m) (known shrinkout; the limit is not a Jordan curve)

| m | vertices | squares | crossed | uncrossed | families | largest side/diam |
|---|---|---|---|---|---|---|
| 135 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.015602 |
| 200 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.010572 |
| 400 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.005307 |
| 800 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.002659 |
| 1600 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.001331 |
| 3200 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.000666 |
| 12800 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 0.000166 |

File: `b_hub_control.txt`.

## (c) Rooms chained onto the three rooms of H(200); the parameter is the growth factor of each new room

growth = 1.5 (file `c_nest_grow1.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 7 | 0 | 0.010572 | 3.66e-3 |
| 1 | 28 | 37 (odd) | 2 | 35 (odd) | 0 | 35 | 2 | 0.261719 | 1.54e-3 |
| 2 | 40 | 45 (odd) | 2 | 43 (odd) | 0 | 44 | 1 | 0.156363 | 8.30e-4 |
| 3 | 52 | 55 (odd) | 2 | 53 (odd) | 0 | 54 | 1 | 0.132992 | 4.81e-4 |
| 4 | 64 | 65 (odd) | 2 | 63 (odd) | 0 |  |  | 0.123544 | 2.95e-4 |

growth = 2 (file `c_nest_grow2.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 7 | 0 | 0.010572 | 3.66e-3 |
| 1 | 28 | 61 (odd) | 14 | 47 (odd) | 0 | 60 | 1 | 0.317549 | 1.29e-3 |
| 2 | 40 | 75 (odd) | 14 | 61 (odd) | 0 | 74 | 1 | 0.263921 | 5.68e-4 |
| 3 | 52 | 87 (odd) | 14 | 73 (odd) | 0 | 86 | 1 | 0.245058 | 2.62e-4 |
| 4 | 64 | 97 (odd) | 14 | 83 (odd) | 0 |  |  | 0.248512 | 1.26e-4 |

growth = 3 (file `c_nest_grow3.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 16 | 7 (odd) | 0 | 7 (odd) | 0 | 7 | 0 | 0.010572 | 3.66e-3 |
| 1 | 28 | 75 (odd) | 16 | 59 (odd) | 0 | 74 | 1 | 0.342500 | 9.78e-4 |
| 2 | 40 | 123 (odd) | 30 | 93 (odd) | 0 | 121 | 2 | 0.344939 | 3.09e-4 |
| 3 | 52 | 167 (odd) | 40 | 127 (odd) | 0 | 166 | 1 | 0.334610 | 9.85e-5 |
| 4 | 64 | 207 (odd) | 50 | 157 (odd) | 0 |  |  | 0.281174 | 3.25e-5 |

## (d) Spiral channel winding n times into p, radius lambda^turns

lambda = 0.6 (file `d_spiral_0.6.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 35 (odd) | 6 | 29 (odd) | 0 | 33 | 2 | 0.574957 | 2.10e-2 |
| 2 | 45 | 257 (odd) | 126 | 131 (odd) | 0 | 249 | 8 | 0.574957 | 1.26e-2 |
| 3 | 63 | 723 (odd) | 410 | 313 (odd) | 0 | 710 | 13 | 0.574957 | 7.57e-3 |
| 4 | 81 | 1259 (odd) | 726 | 533 (odd) | 0 | 1245 | 14 | 0.574957 | 4.54e-3 |
| 5 | 99 | 1787 (odd) | 1034 | 753 (odd) | 0 |  |  | 0.574957 | 2.72e-3 |

lambda = 0.75 (file `d_spiral_0.75.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 49 (odd) | 12 | 37 (odd) | 0 | 46 | 3 | 0.574957 | 1.49e-2 |
| 2 | 45 | 365 (odd) | 138 | 227 (odd) | 0 | 359 | 6 | 0.574957 | 1.12e-2 |
| 3 | 63 | 1345 (odd) | 538 | 807 (odd) | 0 | 1324 | 21 | 0.574957 | 8.37e-3 |
| 4 | 81 | 3153 (odd) | 1432 | 1721 (odd) | 0 | 3122 | 31 | 0.574957 | 6.28e-3 |
| 5 | 99 | 5629 (odd) | 2746 | 2883 (odd) | 0 |  |  | 0.574957 | 4.71e-3 |

## (e) Zigzag, equal ratio: tooth k has width and height proportional to lambda^k

lambda = 0.5 (file `e_zigzag_0.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 11 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 2 | 14 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 3 | 17 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 4 | 20 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 5 | 23 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 6 | 26 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 7 | 29 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 8 | 32 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 9 | 35 | 1 (odd) | 0 | 1 (odd) | 0 |  |  | 0.574957 | 5.75e-1 |

lambda = 0.7 (file `e_zigzag_0.7.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 11 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 2 | 14 | 7 (odd) | 6 | 1 (odd) | 0 | 7 | 0 | 0.574957 | 3.03e-2 |
| 3 | 17 | 13 (odd) | 12 | 1 (odd) | 0 | 13 | 0 | 0.574957 | 2.12e-2 |
| 4 | 20 | 21 (odd) | 20 | 1 (odd) | 0 | 21 | 0 | 0.574957 | 1.48e-2 |
| 5 | 23 | 27 (odd) | 26 | 1 (odd) | 0 | 27 | 0 | 0.574957 | 1.04e-2 |
| 6 | 26 | 35 (odd) | 34 | 1 (odd) | 0 | 35 | 0 | 0.574957 | 7.27e-3 |
| 7 | 29 | 41 (odd) | 40 | 1 (odd) | 0 | 41 | 0 | 0.574957 | 5.09e-3 |
| 8 | 32 | 47 (odd) | 46 | 1 (odd) | 0 | 47 | 0 | 0.574957 | 3.56e-3 |
| 9 | 35 | 55 (odd) | 54 | 1 (odd) | 0 |  |  | 0.574957 | 2.49e-3 |

## (e') Zigzag, tall teeth: width lambda^k, height lambda^(k/2)

lambda = 0.5 (file `e_zigzag2_0.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 11 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 2 | 14 | 7 (odd) | 6 | 1 (odd) | 0 | 7 | 0 | 0.574957 | 3.75e-2 |
| 3 | 17 | 17 (odd) | 16 | 1 (odd) | 0 | 17 | 0 | 0.574957 | 1.74e-2 |
| 4 | 20 | 31 (odd) | 30 | 1 (odd) | 0 | 31 | 0 | 0.574957 | 8.33e-3 |
| 5 | 23 | 57 (odd) | 56 | 1 (odd) | 0 | 57 | 0 | 0.574957 | 4.07e-3 |
| 6 | 26 | 89 (odd) | 88 | 1 (odd) | 0 | 89 | 0 | 0.574957 | 2.01e-3 |
| 7 | 29 | 139 (odd) | 138 | 1 (odd) | 0 | 139 | 0 | 0.574957 | 9.95e-4 |
| 8 | 32 | 199 (odd) | 198 | 1 (odd) | 0 | 199 | 0 | 0.574957 | 4.95e-4 |
| 9 | 35 | 275 (odd) | 274 | 1 (odd) | 0 |  |  | 0.574957 | 2.46e-4 |

lambda = 0.7 (file `e_zigzag2_0.7.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 11 | 1 (odd) | 0 | 1 (odd) | 0 | 1 | 0 | 0.574957 | 5.75e-1 |
| 2 | 14 | 7 (odd) | 6 | 1 (odd) | 0 | 7 | 0 | 0.574957 | 2.95e-2 |
| 3 | 17 | 25 (odd) | 24 | 1 (odd) | 0 | 25 | 0 | 0.574957 | 2.05e-2 |
| 4 | 20 | 55 (odd) | 54 | 1 (odd) | 0 | 55 | 0 | 0.574957 | 1.43e-2 |
| 5 | 23 | 91 (odd) | 90 | 1 (odd) | 0 | 91 | 0 | 0.574957 | 9.98e-3 |
| 6 | 26 | 137 (odd) | 136 | 1 (odd) | 0 | 137 | 0 | 0.574957 | 6.98e-3 |
| 7 | 29 | 195 (odd) | 194 | 1 (odd) | 0 | 195 | 0 | 0.574957 | 4.88e-3 |
| 8 | 32 | 269 (odd) | 268 | 1 (odd) | 0 | 269 | 0 | 0.574957 | 3.41e-3 |
| 9 | 35 | 353 (odd) | 352 | 1 (odd) | 0 |  |  | 0.574957 | 2.39e-3 |

## (f) Horn (cusp) with a pocket at every scale

lambda = 0.5 (file `f_horn_0.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 15 | 5 (odd) | 0 | 5 (odd) | 0 | 5 | 0 | 0.574957 | 3.65e-2 |
| 2 | 21 | 13 (odd) | 0 | 13 (odd) | 0 | 13 | 0 | 0.574957 | 1.82e-2 |
| 3 | 27 | 21 (odd) | 0 | 21 (odd) | 0 | 21 | 0 | 0.574957 | 4.59e-3 |
| 4 | 33 | 29 (odd) | 0 | 29 (odd) | 0 | 29 | 0 | 0.574957 | 1.17e-3 |
| 5 | 39 | 39 (odd) | 0 | 39 (odd) | 0 |  |  | 0.574957 | 8.22e-5 |
| 6 | 45 | not simple | | | | | | | |

lambda = 0.65 (file `f_horn_0.65.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 15 | 5 (odd) | 0 | 5 (odd) | 0 | 5 | 0 | 0.574957 | 2.55e-2 |
| 2 | 21 | 11 (odd) | 0 | 11 (odd) | 0 | 11 | 0 | 0.574957 | 1.66e-2 |
| 3 | 27 | 19 (odd) | 0 | 19 (odd) | 0 | 19 | 0 | 0.574957 | 1.08e-2 |
| 4 | 33 | 31 (odd) | 0 | 31 (odd) | 0 | 31 | 0 | 0.574957 | 6.98e-3 |
| 5 | 39 | 39 (odd) | 0 | 39 (odd) | 0 | 39 | 0 | 0.574957 | 2.61e-3 |
| 6 | 45 | 47 (odd) | 0 | 47 (odd) | 0 | 47 | 0 | 0.574957 | 1.13e-3 |
| 7 | 51 | 55 (odd) | 0 | 55 (odd) | 0 |  |  | 0.574957 | 4.15e-4 |

## (g1) Asano-Ike spiral, radius theta^(-alpha), n turns (not Liouville regular for alpha <= 1/2)

alpha = 0.25 (file `g1_aispiral_alpha0.25.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 49 (odd) | 12 | 37 (odd) | 0 | 46 | 3 | 0.574957 | 7.05e-3 |
| 2 | 45 | 437 (odd) | 218 | 219 (odd) | 0 | 428 | 9 | 0.574957 | 4.33e-3 |
| 3 | 63 | 1707 (odd) | 822 | 885 (odd) | 0 | 1694 | 13 | 0.574957 | 3.05e-3 |
| 4 | 81 | 4829 (odd) | 2352 | 2477 (odd) | 0 | 4804 | 25 | 0.574957 | 2.32e-3 |
| 5 | 99 | 10935 (odd) | 5354 | 5581 (odd) | 0 | 10892 | 43 | 0.574957 | 1.86e-3 |
| 6 | 117 | 21345 (odd) | 10608 | 10737 (odd) | 0 | 21299 | 46 | 0.574957 | 1.54e-3 |
| 7 | 135 | 38241 (odd) | 18966 | 19275 (odd) | 0 |  |  | 0.574957 | 1.31e-3 |

alpha = 0.5 (file `g1_aispiral_alpha0.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 41 (odd) | 4 | 37 (odd) | 0 | 39 | 2 | 0.574957 | 1.18e-2 |
| 2 | 45 | 375 (odd) | 172 | 203 (odd) | 0 | 367 | 8 | 0.574957 | 6.55e-3 |
| 3 | 63 | 1385 (odd) | 658 | 727 (odd) | 0 | 1371 | 14 | 0.574957 | 4.30e-3 |
| 4 | 81 | 3631 (odd) | 1756 | 1875 (odd) | 0 | 3603 | 28 | 0.574957 | 3.10e-3 |
| 5 | 99 | 7933 (odd) | 4028 | 3905 (odd) | 0 | 7899 | 34 | 0.574957 | 2.37e-3 |
| 6 | 117 | 15359 (odd) | 7664 | 7695 (odd) | 0 | 15314 | 45 | 0.574957 | 1.89e-3 |
| 7 | 135 | 26879 (odd) | 13514 | 13365 (odd) | 0 |  |  | 0.574957 | 1.55e-3 |

alpha = 1 (file `g1_aispiral_alpha1.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 25 (odd) | 4 | 21 (odd) | 0 | 24 | 1 | 0.574957 | 1.66e-2 |
| 2 | 45 | 211 (odd) | 102 | 109 (odd) | 0 | 207 | 4 | 0.574957 | 7.50e-3 |
| 3 | 63 | 883 (odd) | 530 | 353 (odd) | 0 | 873 | 10 | 0.574957 | 4.27e-3 |
| 4 | 81 | 2187 (odd) | 1156 | 1031 (odd) | 0 | 2169 | 18 | 0.574957 | 2.76e-3 |
| 5 | 99 | 4489 (odd) | 2116 | 2373 (odd) | 0 | 4464 | 25 | 0.574957 | 1.92e-3 |
| 6 | 117 | 8035 (odd) | 3918 | 4117 (odd) | 0 | 7996 | 39 | 0.574957 | 1.42e-3 |
| 7 | 135 | 13415 (odd) | 6840 | 6575 (odd) | 0 |  |  | 0.574957 | 1.09e-3 |

## (g2) Coils accumulating at p (analogue of Asano-Ike Proposition 6.6): coil k has k turns

lambda = 0.5 (file `g2_coils_0.5.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 37 (odd) | 8 | 29 (odd) | 0 | 37 | 0 | 0.574957 | 4.13e-3 |
| 2 | 62 | 417 (odd) | 196 | 221 (odd) | 0 | 417 | 0 | 0.574957 | 1.09e-3 |
| 3 | 113 | 2059 (odd) | 1028 | 1031 (odd) | 0 | 2059 | 0 | 0.574957 | 3.62e-4 |
| 4 | 180 | 6843 (odd) | 3448 | 3395 (odd) | 0 |  |  | 0.574957 | 1.36e-4 |

lambda = 0.65 (file `g2_coils_0.65.txt`)

| level | vertices | squares | crossed | uncrossed | families | persist | lost | largest side/diam | smallest side/diam |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 27 | 37 (odd) | 8 | 29 (odd) | 0 | 37 | 0 | 0.574957 | 3.75e-3 |
| 2 | 62 | 417 (odd) | 196 | 221 (odd) | 0 | 404 | 13 | 0.574957 | 1.28e-3 |
| 3 | 113 | 2059 (odd) | 1028 | 1031 (odd) | 0 | 2059 | 0 | 0.574957 | 5.57e-4 |
| 4 | 180 | 6851 (odd) | 3448 | 3403 (odd) | 0 |  |  | 0.574957 | 2.72e-4 |

