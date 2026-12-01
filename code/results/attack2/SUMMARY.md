# Designed attacks on the gap conjecture, second campaign

Target: a simple polygon ALL of whose inscribed squares are local (no two neighbouring corners
a, b with both boundary arcs between them leaving the open disc B(a, rho)); equivalently S < g.

**Result: none found.** 53 families, 5927 polygons generated and evaluated (floating point:
all inscribed squares, rho, g, and tau = the largest reach/rho over corner pairs of all squares),
plus about 215 000 further evaluations in 21 greedy descents. In every polygon at least one
inscribed square has a counting pair among its corners: the number of polygons with all squares
local is 0; the smallest tau anywhere is 2.0068 (a square is local only if tau < 1 for all
its pairs; tau = 2 is the square of the inscribed circle). The best member of every family has a
PROVED enclosure of S/g (program gapx, rational arithmetic). Smallest proved S/g:
(1.0, 1.001001) for F51_descent_from_41gon; nothing is below 1.

Generators: `src/bin/attack2.rs`. Scripts: `eval_one.sh`, `prove_one.sh`, `descend.sh`, `descend_tau.sh`.

| family | idea | members | best: squares / families | proved S/g of best | min tau | why it failed |
|---|---|---:|---|---|---:|---|
| F01_H_one_room_scaled | H(m) with one room scaled by k (0.25 to 8) | 27 | 17 / 0 | [2.5661, 2.5686] | 2.481 | room-sized squares return as soon as the rooms are unequal; the largest is non-local across the big room |
| F02_H_two_rooms_scaled | H(m) with two rooms scaled | 18 | 17 / 0 | [8.5018, 8.5103] | 2.449 | same: squares of the size of the larger rooms |
| F03_H_rooms_geometric | H(m), rooms in geometric progression | 20 | 17 / 0 | [25.3708, 25.3961] | 2.293 | hub squares stay; the gap is set by a doorway or slit, S/g large |
| F04_P_one_room_scaled | P(m) with one room scaled | 21 | 11 / 0 | [4.0065, 4.0106] | 2.515 | room-sized squares return |
| F05_P_rooms_geometric | P(m), rooms in geometric progression | 12 | 5 / 0 | [23.7777, 23.8015] | 2.336 | the single hub square stays non-local; g is the doorway |
| F06_H_rooms_as_wedges | H(m) with rooms replaced by thin wedges | 28 | 17 / 0 | [31.6616, 31.6933] | 2.868 | wedge apexes are acute corners with long sides, so g is tiny; hub squares stay |
| F07_arm_family_G | Devigili's arm family G(m), small rooms and arm rescaled | 60 | 5 / 0 | [6.1378, 6.1440] | 3.161 | the hub doorways still count at threshold rho; g stays a doorway width |
| F08_H_L_shaped_room | H(m) with an L-shaped room | 15 | 7 / 0 | [2.9324, 2.9353] | 3.105 | squares of the size of the notch and of the room appear |
| F09_pinwheel_3_rooms | pinwheel hub, 3 rooms, thin slits | 27 | 51 / 0 | [8.5635, 8.5721] | 4.471 | many hub squares, all across slits whose two sides are long arcs: non-local |
| F10_pinwheel_4_rooms | pinwheel hub, 4 rooms | 27 | 37 / 0 | [11.8348, 11.8467] | 5.351 | same |
| F11_pinwheel_5_rooms | pinwheel hub, 5 rooms | 27 | 97 / 0 | [12.3470, 12.3593] | 5.634 | same |
| F12_pinwheel_6_rooms | pinwheel hub, 6 rooms | 27 | 149 / 0 | [13.8809, 13.8948] | 5.730 | same |
| F13_pinwheel_unequal | pinwheel hub, unequal rooms | 60 | 183 / 0 | [4.7856, 4.7904] | 2.882 | same; large rooms add room-sized squares |
| F14_pinwheel_long_wedge | pinwheel hub with one long thin wedge room | 18 | 55 / 0 | [6.3988, 6.4052] | 2.834 | the wedge apex makes g small; hub squares stay |
| F15_chamber_with_pocket_hubs | big chamber with one to three small three-room hubs in pockets | 27 | 296 / 44 | [1.6189, 1.6205] | 2.085 | the chamber keeps its own squares of side about sqrt2 rho; they are non-local |
| F16_two_hubs_on_a_corridor | two small hubs joined by a corridor | 8 | 129 / 63 | [12.6014, 12.6140] | 5.141 | squares across the corridor and in the hubs; many sliding families |
| F17_tapered_band | tapered band (quadrilateral with non-parallel long sides) | 16 | 3 / 2 | [1.8911, 1.9102] | 2.828 | a square sits at the wide end with corners on three sides; g = rho |
| F18_kite_and_triangle | kites and thin triangles | 19 | 3 / 0 | [1.8564, 1.8583] | 2.494 | one square with a side on the longest side; non-local (diagonal reach 2 rho or more) |
| F19_tapered_band_pocket_caps | tapered band with pockets as end caps | 8 | 14 / 14 | [2.5215, 2.5240] | 2.828 | the band keeps its end square; pockets add small squares |
| F20_zigzag_band | zigzag band with tapering width | 48 | 9 / 0 | [1.9395, 1.9415] | 6.207 | squares at the bends, with corners on both walls of the band |
| F21_spiral_band | spiral band | 18 | 11 / 0 | [3.7239, 3.7276] | 8.305 | squares across the band at each turn |
| F22_open_ring | ring that almost closes | 24 | 5 / 0 | [5.3968, 5.4022] | 7.627 | squares across the band and across the opening |
| F23_keyhole_spike | round chamber with a long thin spike | 9 | 3 / 0 | [4.2111, 4.2153] | 2.065 | the chamber keeps the square of its inscribed circle |
| F24_rosette_of_pockets | rosette of pockets around a disc | 24 | 23 / 6 | [1.7582, 1.7600] | 2.072 | pockets do not count; the disc keeps squares of side about sqrt2 rho |
| F25_comb_tapered_teeth | comb with tapered teeth shorter than rho | 18 | 5 / 0 | [2.0523, 2.0544] | 2.902 | the body keeps its squares |
| F26_star_thin_points | star with thin points shorter than rho | 24 | 5 / 0 | [1.5452, 1.5467] | 2.255 | the central disc keeps its squares |
| F27_disc_exterior_slits | disc with deep exterior slits | 32 | 5 / 0 | [1.7788, 1.7806] | 2.369 | slits lower g; the disc keeps squares, some using the slit walls |
| F28_disc_exterior_wedges | disc with exterior wedges | 24 | 1 / 1 | [1.8182, 1.8200] | 2.553 | same |
| F29_sawtooth_disc | sawtooth disc (many short acute teeth) | 18 | 15 / 0 | [1.4396, 1.4410] | 2.050 | g stays near rho; squares of side near sqrt2 rho persist |
| F30_lens_and_teardrop | lens (two cusps) and teardrop | 16 | 1 / 0 | [1.5021, 1.5037] | 2.046 | one square, across the widest part; g = rho or set by the cusp |
| F31_crescent | crescent | 8 | 1 / 0 | [2.6238, 2.6265] | 3.048 | one square across the thick part |
| F32_random_convex | random convex polygons (control) | 12 | 1 / 0 | [1.7598, 1.7616] | 2.447 | one square, of side at least sqrt2 rho |
| F33_orthogonal_shapes | orthogonal L, T, U, plus shapes | 12 | 3 / 0 | [1.6475, 1.6492] | 2.443 | squares in the junction |
| F34_dumbbell | dumbbell, corridor shorter or longer than rho | 18 | 9 / 0 | [2.6677, 2.6704] | 2.532 | room squares, and squares across the corridor |
| F35_shrinking_chain_of_rooms | chain of rooms shrinking geometrically | 12 | 9 / 0 | [3.1907, 3.1939] | 2.804 | the largest room keeps its squares |
| F36_H_perturbed | H(m) and P(m) with random perturbations | 60 | 5 / 0 | [4.6992, 4.7039] | 3.152 | the hub squares persist under perturbation |
| F37_H_rooms_with_pockets | H(m) with pockets smaller than rho on its rooms | 18 | 13 / 5 | [79.6986, 79.7783] | 3.155 | pockets add squares, none removed; g a slit |
| F38_pinwheel_alternating | pinwheel hub with rooms of alternating size | 12 | 131 / 0 | [32.4871, 32.5196] | 4.869 | hub squares across slits |
| F39_pinwheel_wide_wedges | pinwheel hubs with wide exterior wedges | 360 | 1 / 0 | [1.4324, 1.4339] | 3.525 | becomes a star; ends at one square with S = sqrt2 g |
| F40_41gon_affine | the 41-gon stretched in four directions | 32 | 21 / 0 | [2.9155, 2.9184] | 3.213 | stretching unbalances the hub; room-sized squares return |
| F40_41gon_perturbed | the 41-gon with random perturbations | 240 | 9 / 0 | [1.0041, 1.0142] | 2.244 | the largest square stays the hub square; its side is a counting pair |
| F40_41gon_radial | the 41-gon with rooms pulled towards or pushed from the hub | 50 | 7 / 0 | [1.0707, 1.0717] | 2.313 | same, until the rooms are small, then larger squares appear |
| F41_hub_radial | H(m) and P(m) with rooms pulled towards the hub | 64 | 33 / 0 | [69.1285, 69.1977] | 4.377 | room-sized squares return |
| F42_random_hubs | 600 random hubs (random angles, radii, slit widths) | 548 | 5 / 0 | [2.2375, 2.2398] | 2.252 | hub squares across slits; never all local |
| F43_random_blobs_pockets_slits | 400 random blobs with random pockets and slits | 400 | 1 / 0 | [1.4207, 1.4221] | 2.077 | blob keeps a square of side about sqrt2 rho |
| F44_hub_with_tapered_arms | hubs some of whose rooms are long tapered arms | 108 | 15 / 0 | [5.3131, 5.3184] | 3.844 | arm ends make g small; hub squares stay |
| F45_sawtooth_dense | sawtooth discs, dense scan | 1400 | 3 / 0 | [1.4163, 1.4177] | 2.007 | ends at S = sqrt2 g |
| F46_star_dense | stars, dense scan | 495 | 1 / 0 | [1.4179, 1.4193] | 2.010 | ends at S = sqrt2 g |
| F47_chamber_one_pocket_hub_dense | chamber with one small pocket hub, dense scan | 116 | 145 / 33 | [1.5286, 1.5301] | 2.085 | the chamber keeps its squares |
| F48_lens_dense | lenses, dense scan | 288 | 1 / 0 | [1.4414, 1.4429] | 2.039 | ends near S = sqrt2 g at the thick end of the scan |
| F49_orthogonal_dense | orthogonal shapes, dense scan | 369 | 1 / 0 | [1.6116, 1.6132] | 2.440 | squares in the junction |
| F50_H_one_room_dense | H(m), one room scaled, dense in k and m | 585 | 7 / 0 | [2.9107, 2.9136] | 2.365 | minimum at k = 1 (the balanced hub) for every m |
| F51_descent_from_41gon | greedy descent of S/g from the 41-gon | 1 | 7 / 0 | [1.0000, 1.0010] | 2.244 | ends at S = g exactly: two neighbouring corners of the largest square are polygon corners and are the closest counting pair |

## Greedy descents (float S/g, random perturbations of all corners or of one corner)

| start | end value (float) | proved enclosure of the end point |
|---|---:|---|
| the best perturbed 41-gon (F40) | 1.00000 | [1.000000, 1.001001] |
| F01_H_one_room_scaled | 1.87050 | not a simple polygon exactly (corners touch); discarded |
| F04_P_one_room_scaled | 2.30174 | not a simple polygon exactly (corners touch); discarded |
| F07_arm_family_G | 1.76950 | [1.7688, 1.7706] |
| F17_tapered_band | 1.87777 | [1.8790, 1.8980] |
| F24_rosette_of_pockets | 1.51427 | not a simple polygon exactly (corners touch); discarded |
| F26_star_thin_points | 1.46923 | [1.4692, 1.4707] |
| F29_sawtooth_disc | 1.43375 | [1.4337, 1.4352] |
| F30_lens_and_teardrop | 1.41422 | [1.4142, 1.4156] |
| F33_orthogonal_shapes | 1.61071 | [1.6107, 1.6123] |
| F39_pinwheel_wide_wedges | 1.41421 | [1.4142, 1.4156] |
| F42_random_hubs | 1.85715 | [1.8571, 1.8590] |
| F43_random_blobs_pockets_slits | 1.41434 | [1.4143, 1.4158] |
| F08_H_L_shaped_room | 1.54242 | [1.5424, 1.5440] |
| F13_pinwheel_unequal | 2.56036 | not a simple polygon exactly (corners touch); discarded |
| F15_chamber_with_pocket_hubs | 1.58635 | not a simple polygon exactly (corners touch); discarded |
| F47_chamber_one_pocket_hub_dense | 1.47715 | not a simple polygon exactly (corners touch); discarded |

A descent on tau itself (60 rounds x 400 perturbations from the end point of the 41-gon descent)
ended at tau = 2.163, with squares of side about rho reappearing (S/g = 1.38).

## What the failures have in common

1. **A chamber that carries the inradius keeps a square of about its own size.** Pockets, teeth,
   points, slits and small hubs attached to it do not remove that square, and its corners see
   the whole chamber on both sides, so it is non-local. (F15, F19, F23-F29, F35, F43, F47.)
2. **A hub removes room-sized squares only when its rooms are balanced, and then its doorways
   are counting pairs.** Unbalancing the rooms in any pattern (F01-F05, F08, F13, F41, F50, F40
   affine) brings room-sized squares back; the minimum of S/g over the room ratio is at the
   balanced hub. In the balanced hub the surviving square spans the hub, with corners on walls
   of different rooms, each room larger than rho: non-local.
3. **Thin shapes with non-parallel walls still have an end square.** Tapered bands, kites,
   triangles, lenses, zigzags and spirals (F17-F22, F30, F31, F48) have a square with corners on
   three sides at the wide end or at a bend, and for them g = rho or g is set by an acute corner,
   which only lowers g.
4. **Acute corners, slits and wedge apexes lower g, not S** (F06, F14, F27, F28, F44).
5. **The floor.** Descents end either at S = sqrt2 g (round shapes with g = rho) or at S = g
   exactly (F51): there two neighbouring corners of the largest square are corners of the polygon
   and are themselves the closest counting pair. Going below would need that square to become
   local, and the descent on tau shows that pushing it there brings back a larger square.

## Caveats

- The floating-point evaluator accepts some polygons whose corners touch or nearly touch; six
  descent end points were rejected as not simple by the exact programs and are discarded. Only
  the best member of each family (and the valid descent end points) was checked exactly; the
  other members' numbers are floating point. A first version of the pocket-hub generator made
  overlapping rooms (families F15, F16, F47); it was corrected and those families were rerun.
- Four best members have sliding families of squares (F15, F16, F47, and F17, F19, F24, F28, F37
  in part): for them S, and so S/g, is a lower bound.
- "Family" means a parametrised construction; some families are dense rescans of an earlier one
  (F45-F50) or the same construction applied to a different base polygon.
