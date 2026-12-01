# Hub statement: log of configuration families (30 November 2026)

Program: `crates/doorways/src/bin/hub.rs` (floating point, proposes). Every ratio marked PROVED
comes from `gapx` (exact rational square enumeration, proved enclosures of rho and g).
Polygons are in the `.poly` files next to this log.

## 1. Idealised hubs: m exterior wedges with infinite walls (`hub ideal M SAMPLES SEED CLIMB`)

A hub is m disjoint closed wedges (the complement of the polygon near the hub); the rooms are the
gaps between consecutive wedges; w = smallest distance between two different wedges. All squares
with four corners on the 2m wall rays are enumerated (one 4x4 linear system per ordered choice of
four rays, corners must lie on the rays).

| m | valid samples | hubs with NO square on the hub walls | smallest positive S_max/w (after hill climbing) |
|---|---|---|---|
| 3 | 159 821 (seed 3) | 31 088 (19.5 %) | not recorded in that run |
| 3 | 31 867 (seed 101, `ideal_3.txt`) | 6 110 (19.2 %) | 1.051011 |
| 4 | 4 051 (seed 102, `ideal_4.txt`) | 51 (1.3 %) | 1.102098 |

Histogram bin 0.5 <= S_max/w < 1 is empty in every run. That is a theorem, not a finding
(a square on the walls of at least two wedges has two neighbouring corners on different wedges).
m = 5 was started and stopped: 10^4 systems per hub made the run too slow; no result.

Example without any hub-wall square (seed 3): tips (0.6217,0.6870), (0.3560,1.6199),
(-0.1868,-1.5612); axes -1.58, 84.38, 281.06 degrees; openings 14.66, 5.59, 37.31 degrees; w = 0.970052.

## 2. That squareless hub closed to a polygon (`nosquare_hub.poly`, 14 corners)

Hub scaled by 1000, walls 60 000 long, generic far sides. Exact enumeration: 27 inscribed squares,
no sliding family, every one uses at least one far side (hub walls are edges 0,1,4,5,10,11),
smallest side 32 381.02, largest 100 447.53.
PROVED: rho in [32140.26, 32140.59], g in [969.21, 970.18], S/g in [103.535, 103.639].
No refutation: the square exists, it is room-sized and not on the hub walls.

## 3. Hub corners of the families P(300) and H(300) moved, rooms fixed (`hub anneal`)

| run | free corners | box | polygons evaluated | best S/g (float, 24 samples per edge) | PROVED S/g |
|---|---|---|---|---|---|
| `anneal_P300.txt` | 1,5,9,10 | 25 | 15 761 041 | 9.79426 | [9.804939, 9.814754] (`best_P300.poly`) |
| `anneal_H300.txt` | 1,2,6,7,11,12 | 40 | 12 136 787 | 1.90049 | [1.903771, 1.905676] (`best_H300.poly`) |
| `anneal_P300_all.txt` | all 13 | 25 | 16 671 293 | 2.71219 | [2.922212, 2.925137] (`best_P300_all.poly`) |
| `anneal_H300_all.txt` | all 16 | 40 | 11 631 694 | 1.41438 | [1.414376, 1.415792] (`best_H300_all.poly`) |

Total 56.2 million polygons. No polygon with S < g.

Notes.
* In H(300) and in all its descendants the gap is NOT a hub doorway: the gap pair sits at the far
  end of a slit between two rooms (for example (39,-1787)-(52.2,-1786.9), width 13.2), while the hub
  doorways are about 37 wide. So S/g of these polygons measures the hub square against the slit,
  and the annealer simply shrank the hub square (40.7 -> 25.2) until it met the slit square 25.15.
* `best_H300_all.poly` ends at S/g = 1.4144 in five of six chains, i.e. sqrt 2 to four digits
  (PROVED S/(sqrt2 g) in [1.000115, 1.001116]). It has four squares of side 57.27-57.53 = g sitting
  in the slits and one hub square of side 80.995. The search did not get below sqrt 2 here; the
  41-gon of the earlier search (S/g in [1.0056, 1.0066]) remains the record.
* Chains started away from the template (random displacement of half the box) all ended with
  room-sized largest squares (S/g 63-576): unbalancing restores large squares, as observed before.
