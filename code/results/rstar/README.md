# rstar: the earlier trapped-ball conjecture on the later polygons

`report.txt` is the output of

    cargo run --release -p doorways --bin rstar -- --extra

(program `src/bin/rstar.rs`, rational arithmetic, about 3 minutes). It prints its validation
against the values of the public note (`conjecture.tex`: Table 1, Table 2, Appendix A) first,
then one block per polygon with the pinch chords and their exact witnesses, then the table.

Result: on all twelve polygons `S >= sqrt2 r*` is TRUE (exact comparison), and so are Remark 3
and the sharp three-point conjecture of that note. None of them refutes the earlier note.
The polygons with g = rho and S < sqrt2 rho all have pinches: r* is about rho / 2.

Note: `drafts/rstar-26gon.md` (the author's working notes, not part of this repository).
