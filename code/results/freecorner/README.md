# freecorner: the free-corner curve (floating point, illustration only)

`freecorner "<polygon>" [name]` (source `src/bin/freecorner.rs`). Per quarter turn J it lists the
components of the curve of triples (y1, y2, y3), y3 - y2 = J(y1 - y2), their ends at vertices with
the side of P on which the fourth corner starts, the squares met (fourth corner on P) and whether
they are non-local, and the part of each component where (y1, y2) or (y2, y3) has reach >= rho.

Files: `<name>.poly`, `<name>.txt` for P(40), H(135), D15, the 15-gon cand_c1, a dumbbell, the
dovetail 16-gon, the squareless three-slit hub (14-gon), the integer 41-gon (not in general
position), and the 89-gon end polygon of the nsmall search from P(40); `collection_labels.txt`:
number of in-out arcs for the collection polygons with at most 30 sides.

Nothing here is certified. Note: drafts/route3-freecorner.md (the author's working notes, not part of this repository).
