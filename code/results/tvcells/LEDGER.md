# Smallest Conjecture C counterexample (by cells): ledger

The run logs, pools and seed files (runs/, pool/, seeds8/) are not in the repository; the
files named below under those folders are referred to as they were during the searches.

Every entry below is certified by `tverberg check` (integer arithmetic plus the rational
all-edge-quadruple cross-check), validation passed, unless marked otherwise.

## Shapes found (upper bounds)
| Shape | Cells | Edges | Box | i | S^2 | 2S^2 vs i^2 | File |
|---|---|---|---|---|---|---|---|
| Devigili | 319 | 114 | 22x23 | 10 | 41 | 82 < 100 | ../gridall/devigili_curve.txt |
| earlier search | 289 | 120 | 22x23 | 10 | | | ../tverberg/best_cells289.txt |
| author by hand | 280 | 110 | 23x22 | 10 | | | best_280_hand.txt |
| search (from 280) | 271 | 104 | 23x21 | 10 | 41 | 82 < 100 | best_edges104_box23x21.* |
| search (from 280) | 258 | 116 | 23x21 | 10 | 45 | 90 < 100 | best_cells258.* |
| session of 2026-12-04 (from 258) | 227 | 100 | 21x20 | 9 | 40 | 80 < 81 | records/n227_i9.* |
| **SAT descent from 227 (2026-12-04/05)** | **214** | **100** | **19x20** | **8** | **29** | **58 < 64** | records/n214_i8.* |

258: no single cell can be removed keeping a violator (local minimum of the search).

## Lower bounds (proved)
- No violator with <= 16 cells; none inside a 13x13 box (literature / earlier runs).
- Certified by SAT with drat-trim checked proofs (see the SAT section below): none in an 11x11
  box; none in a 12x12 box with i not in {4, 5}; none with i = 8 in a 14x14 box.

## Family runs (tvrooms, exact; "nothing in family" is exact for the stated ranges)
| Date | Family | Members | Violators | Best near miss | Time |
|---|---|---|---|---|---|
| 2026-12-04 | k 10, block + 2 rooms, R 3, sizes 2..7, corner cut <= 1 | 63,286,875 | 0 | | 20 s, 14 cores |
| 2026-12-04 | k 10, block + 2 rooms, R 3, sizes 2..9, corner cut <= 3 | 249,571,311 | 0 | 112 cells, 2 S^2 = 100 (equality, not a violator) | 142 s, 14 cores |

Conclusion: block plus two cut-corner rectangles is too poor a family; real violators need more
structure (bumps, staircase joins). Penalty annealing from the 112-cell near misses: no violator.

## Pool annealing (drive.sh, `tverberg sa` with exact acceptance; every record re-checked)
Started 2026-12-04 00:09, 6 hours, 14 workers; log runs/log.txt, records runs/records.txt.

### Round 1 (2026-12-04 00:17-00:44, 14 cores, `tverberg sa`, half with penalty lambda 0.5-2)
- RECORD 227 cells, 100 edges, box 21x20, i 9, S^2 40 (2 S^2 = 80 < 81). Exact check passed,
  rational cross-check clean: records/n227_i9.{txt,check}. Reached from the 258 (i 10) within a
  minute by the penalty runs; then 25 minutes without improvement.
- Lesson: pool must be deduplicated (it collapsed to 40 copies of the 258). Done since, by the
  canonical form among the 8 rotations/reflections (`tvrooms canon`).
- Incident: a cleanup run with a failing self-test (wrong working directory) gave every shape
  the same fingerprint and deleted the pool except one 227 shape; the 228-233 intermediates are
  lost (the 227 survived and was re-verified). Fixed: paths now fixed at compile time; the
  driver refuses to deduplicate on a failed self-test; records are copied to records/.

### Round 2 (00:44-01:14): no record
- Seeds made by shrinking (scale 8/9, 7/9) never became violators, even with lambda up to 50:
  the old penalty only sees the largest square.  Runs from the 227 always return to it.

### Between rounds
- New annealer `tvrooms anneal` (penalty = sum over all too-large squares, floor on i).
  From the 227: 28 runs, all end at 227 again.
- New `tvrooms shrink`: delete every combination of rows/columns. From the 227, deleting
  2 rows + 2 columns gives 194 cells, i 8, S^2 32 (needs <= 31): a near miss by one unit.
  Annealing reaches 185 cells, i 8, with a single offending square, vector (4,4), S^2 32
  (equality 2 S^2 = i^2): the "spine" square of the design.

### Round 3 (from 01:50): repair of the i = 8 near misses, 14 cores, 30 min
- Result: no violator. With lambda <= 10 the annealer drifts to tiny equality shapes (an 8x8
  block plus a few cells, 74 cells, pen 4): equality squares 2 S^2 = i^2 are cheap there.

### Beam repair (`tvrooms repair`: toggles of boundary cells, beam by (penalty, cells), exact)
- 185-cell i = 8 near miss: depth 14, beam 2000: the (4,4) spine square never breaks (pen 4).
- Same with one spine corner forbidden on the curve (each of the 4 corners): best penalty
  76-148 after 14 edits. The i = 8 near misses are far from violators; i = 8 needs another design.
- 227 record, i >= 9, depth 16, beam 3000: no violator below 227 (local minimum at that depth;
  a beam is not exhaustive).
- Row/column deletion from the 258, 271 and Devigili shapes: deletions keep the spine vector
  ((5,4) stays S^2 41), so they cannot reach i = 8 violators.

### Round 4 (02:21-03:21): 227 from every feasible walk; strong-penalty anneals too slow (none finished in 30 min)

### Round 5 (04:04-04:49, 14 cores): penalty descents (`tverberg sa`, lambda 0.3-2) from all i = 10 shapes
- 243 runs. From Devigili (319), 280 and 289 the descents reach i = 9. Devigili's reaches the SAME
  227-cell shape as the record (identical up to symmetry); 280 and 289 reach 228 and 229.
  (Corrected 2026-12-04: this line first said all three reached the 227.) Other distinct i = 9 violators found:
  228-248 cells (runs/r5/keep). From 258 and 271 the runs stay at i = 10 (258-270).
- Reading: the 227 is the bottom of this design's basin at i = 9 (search evidence, not a proof).

### Round 6 (from 04:50, 60 min): descents from the distinct i = 9 shapes toward i = 8
- 556 runs, none reaches i = 8 or fewer than 227 cells; best results 227 (the record again),
  228-234 (many distinct shapes, runs/r6/keep).

## Summary at the end of the session (2026-12-04 05:50)
- Best violator by cells: 227 (i 9, S^2 40, 100 edges, box 21x20), certified by `tverberg check`
  (records/n227_i9.check). Reached independently from the 258 and from Devigili (319); from 280 and 289 the descents reached 228 and 229 (i 9). (Corrected 2026-12-04: an earlier line here said all four reached the 227.)
- Proved lower bound unchanged: no violator with <= 16 cells, none in a 13x13 box.
- i = 8 not reached: the best i = 8 shapes (185 cells) keep one square with 2 S^2 = 64 = i^2
  (equality), and every repair tried makes it worse; i = 8 needs a different design.
- Tools: `tvrooms` (validate, run, anneal, shrink, repair, canon, scale, vec), drivers
  drive.sh and round3-6.sh in this folder.

## Hub study (2026-12-04, from about 08:00): why i = 8 fails
Observation (author): in the 227 the S^2 = 40 squares (vector (6,2)) lie in the top and left
rooms, not at the hub; the hub squares are (4,4), S^2 = 32, with slack at i = 9.
Removing the left room or the top room destroys the violator (S^2 113 / 185): both rooms block squares.
At i = 8 the hub square (4,4), S^2 = 32 = i^2/2 (equality), is the only obstruction; the hub
of the clover construction does not scale with m (data/rooms13.txt), so shrinking keeps it.

Exact searches on the 185-cell i = 8 near miss (seeds8/end185.txt), `tvrooms window`
(all 2^n fillings of the listed cells, rest fixed, every filling evaluated exactly):
| Window | Fillings | Violators |
|---|---|---|
| 5x5 cells around each of the 4 hub-square corners (4 runs) | 4 x 33,554,432 | 0 |
| 4x3 cells around each pair of corners (6 runs) | 6 x 16,777,216 | 0 |
| all 27 boundary cells in x 9..18, y 8..17 (the hub) | 134,217,728 | 0 |
Sanity check: a 16-cell window on the 227 finds exactly one violator, the 227 itself.
Also no violator from: partial row/column deletions (single and pairs, `pshrink`), shifting any
rectangle of the shape by one unit (`shift`, 194,040 moves), and 2-row/2-column shrinks of
all 258 kept shapes of rounds 5-6 (best i = 8 result always penalty 4, the same hub square).
Conclusion (exact, for these neighbourhoods): the hub of this design cannot be repaired
locally; an i = 8 violator needs a different global geometry.

## Best by category (2026-12-04 ~10:45; 275 distinct saved violators, all files on disk)
| Category | Shape | Cells | Edges | Box | i | S^2 | Certified |
|---|---|---|---|---|---|---|---|
| fewest cells | records/n227_i9 | 227 | 100 | 21x20 | 9 | 40 | yes |
| fewest edges | records/n228_e98_i9 | 228 | 98 | 20x21 | 9 | 34 | yes |
| smallest box (side 21) | the two above | | | 21 | | | yes |
| most slack (2S^2/i^2) | n228_e98_i9: 68/81 = 0.84 at i 9; best at i 10: 82/100 = 0.82 (268 cells) | | | | | | |
Not kept: round 1 intermediates 228-233 (deleted, see incident), pool entries above 40,
and annealing states between saves. None of these was below 227 cells.
Note: before 10:30 `tvrooms` traced boundaries without rejecting pinches (corner contact); all
"no violator" statements stand (the searches covered a superset), certified shapes unaffected.

## Two-room check (block + one room), 2026-12-04, 6 threads
`TV_ONE=1 tvrooms run K 8 16 5 9999 6`: k x k block plus ONE room (rectangle w, h in 2..16,
corner cuts 0..5, placed with x, y in [-8, k+8-w]); every member evaluated exactly.
| k | rooms (members) | violators | best near miss (excess 2S^2-k^2+1, cells) |
|---|---|---|---|
| 7 | 92,323 | 0 | 10, 54 |
| 8 | 122,185 | 0 | 5, 71 |
| 9 | 158,095 | 0 | 10, 88 |
| 10 | 195,822 | 0 | 5, 109 |
| 11 | 238,522 | 0 | 10, 130 |
| 12 | 282,416 | 0 | 5, 155 |
No block-plus-one-room shape in this family is a violator (exact within the family).
Also: the 30-cell hub window on the 228's 2x2 shrink (s228_22): 2^30 fillings, 0 violators;
the second one (s228_12) was stopped unfinished to free the CPU.

## Local minimality of the 227 (exact), 2026-12-04, `tvrooms local FILE 3 6`
Every set of at most 3 cell toggles with net cell change <= 0, among cells within L1 distance
2 of the boundary band (a toggle further away cannot give a simple curve), evaluated exactly:
5,373,120 toggle sets, 311,913 simple curves: no violator with fewer than 227 cells, and no
other violator with 227 cells. The 227 is a strict local minimum within 3 cell changes.
Validation: 258 with 1 toggle reproduces "no single removal"; from two different 228-cell
violators the same search finds a 227 within 2 toggles (positive control).

## Attach runs (2026-12-04; recorded 2026-12-05 from the first version of the note)
`tvrooms attach` on the i = 8 near misses: a rectangular room of width w = 2..10 and depth
d = 1..10 attached across a midpoint of a side of the block. No violator; in every case tried,
removing the (4,4) square created another at a neighbouring corner of the block.

## SAT searches (2026-12-04/05; program `code/sat/`, see its README)
Every UNSAT is CaDiCaL 3.1.0 or kissat 4.0.4 with a DRAT proof checked by drat-trim
(`s VERIFIED`) against the exact CNF solved; time-outs are UNDECIDED. The encoder is trusted.
Every SAT model is re-evaluated by tvsat and checked by `tverberg check`.

Local mode (free = band, or band plus cells within L1 distance D; cells elsewhere fixed):
| Start | Free | K | Cap | Result |
|---|---|---|---|---|
| J227 (records/n227_i9) | band, 156 cells | 7..11 | 226 | certified UNSAT (any i) |
| J228 (records/n228_e98_i9) | band, 154 | 7..11 | 226 | certified UNSAT (any i) |
| near194_i8.txt (2 rows, 2 cols deleted from 227) | band, 140 | 8 | 226 | certified UNSAT |
| near194_i8.txt | D = 1 | 8 | 226 | certified UNSAT |
| J227 | D = 1, 292 cells | 8 | 226 | SAT (30 min, CaDiCaL): a 226-cell violator, i 8, S^2 29 |
| J227 | D = 1 | 5, 9 | 226 | UNDECIDED (30 min) |
| J228 | D = 1 | 8 | 226 | SAT: another 226-cell violator, i 8, S^2 29 |
| descent (K 8, cap n-1, D = 0 then 1) | | 8 | | 226 -> 225 -> 224 -> 222 -> ... -> 215 -> 214 (records/n2xx_i8.*); from the J228 seed the same 214 up to symmetry (records/b_n2xx_i8.*) |
| J214 (records/n214_i8) | band, 158 | 6..10 | 213 | certified UNSAT (any i) |
| J214 | D = 1, 293 | 9 | 213 | certified UNSAT |
| J214 | D = 1 | 7, 8 | 213 | UNDECIDED (30 min; K 8 with both solvers) |
| J214, windows (step 4) | D,S = 1,8; 1,12; 2,12; 1,16 (49 each); 4,10 (64); 3,12; 6,12 (81 each) | 8 | 213 | all certified UNSAT |
| J214, windows | D,S = 2,16 | 8 | 213 | 48 of 49 certified UNSAT, 1 UNDECIDED |
| J214, windows | D,S = 8,14 | 8 | 213 | 15 certified UNSAT, 4 UNDECIDED, 30 not run |

Box mode (chord clauses off): 10x10 and 11x11 all K certified UNSAT; 12x12 by the span reduction
certified for K in {1, 2, 3, 6, ..., 12}, UNDECIDED for K = 4, 5; K = 8 in 14x14 certified UNSAT;
K = 8 span 15 UNDECIDED; K = 7 in 14x14 UNDECIDED.

i = 7 (tvsat4, chord clauses on): design 15x16, block at (8, 2), cap 213: certified UNSAT;
16x17 and 17x18 with the block against the right side: UNDECIDED. Relaxed T = 26 (S^2 <= 25):
SAT with 76 cells (`tverberg check`: i 7, S^2 25, not a violator). Row/column deletions of J214:
254 shrinks, 168 with i = 7, best S^2 29, no violator. Scaled skeletons of J214 (7/8) and J227
(7/9), R <= 2: 40 of 41 classes certified UNSAT, 1 UNDECIDED.

Summary: smallest known violator 214 cells (i 8, S^2 29, 100 edges, box 19x20).

Rerun 2026-12-05 with the i >= k filter of `local` removed (referee finding F1): 5,373,120 sets,
311,913 simple curves, no violator of any i(J) other than the start.

- 2026-12-05: `span 7 12 12` rerun (the proof of the original run was deleted early): CNF 331 vars / 3258 clauses, kissat UNSAT 83.5 s, drat-trim 63.9 s `s VERIFIED`. Certified.
