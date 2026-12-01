# doorcont: convex rooms joined through doors

Program: `crates/doorways/src/bin/doorcont.rs`. Note: `drafts/door-continuation.md` in the
solution repository.

All inscribed squares (of the union J and of each closed room) are enumerated exactly with
`doorways::exact::inscribed_squares`; samples in which some choice of four sides leaves a sliding
family are dropped. Inradii, the gap g, and the distances between arcs are floating point, so the
ratios below that involve them are floating-point numbers.

    doorcont scan <samples> <seed> [threads] [kind]   two convex rooms through a door
        kind 3: every wall at an end of a room's side on the door line makes an angle >= 90 degrees
        kind 2: no such condition (rooms from random points in a box or near a circle)
    doorcont hub <samples> <seed> [threads] [P]       three convex rooms round a triangular hub
    doorcont one "<A>" "<B>"                          one pair of rooms
    doorcont loop "<room>" "<other room>" [steps]     right isosceles triangles inscribed in a room
                                                      and the position of their fourth corner

Files:

- `scan_P.tsv`: kind 3: `doorcont scan 4390 1 5 3` followed by `doorcont scan 11390 100000 3 3` (two interrupted runs, trimmed to these complete seed ranges)
- `scan_general.tsv`: kind 2: `doorcont scan 10760 500000 3 2` (an interrupted run, trimmed likewise)
- `hub_P.tsv`: `doorcont hub 5000 1 3 1`; `hub_noP.tsv`: `doorcont hub 2500 900000 3 0`
- `SUMMARY.txt`: the tallies
- (two earlier scans, 83,058 rows, were made with a generator that could not put a room's corner
  to the left of its side on the door line, a mistake in the orientation of the hull; they were
  not kept. In them every sample had an odd number of squares except 61 with a corner of a
  square at a vertex, and S/g was at least 1.425.)
- `loop_seed516_roomB.txt`: the triangle family of the example without a mixed square
- `summarize.awk`, `summarize_hub.awk`: the tallies quoted in the note
  (`awk -f summarize.awk scan_P.tsv`)

The first line of each `.tsv` names the columns. What is checked in every row:

- parity: J and both (all three) closed rooms have an odd number of inscribed squares, and the
  squares of J with all corners on one room's walls are exactly that room's squares without a
  corner in an open door;
- the horn lemma's consequence: the smallest square with corners on two rooms, divided by
  min(w, eta) (two rooms) or min(shortest door, delta) (hub), is at least 1/sqrt2;
- the convex bound: the smallest square on one room's walls is at least sqrt2 times that
  room's inradius;
- the theorem: the smallest inscribed square is at least the bound.
