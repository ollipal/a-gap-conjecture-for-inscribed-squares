# tvsat: grid curves violating Conjecture C as a SAT problem

The SAT encoder behind Sections 2.2 to 4 of the note *Smaller grid curves violating
Conjecture C* (`papers/notes/gridcurves`). It is kept outside `code/rust/` because it depends on
the crate `varisat` (used only for the in-process back end); the main crate has no such
dependency.

- `src/tvsat.rs`: modes `validate`, `box K W H [T]`, `span K W H`, `win K R [T]`,
  `lns FILE K D CAP [T]` (local mode: the cells of the curve in FILE are fixed outside its band
  and the cells within distance D of the band; with `TV_WIN="x0 y0 x1 y1"` the cells at distance
  1..D are free only inside that rectangle).
- `src/tvsat4.rs`: the same plus `design K W H BX BY CAP [T]` (block fixed at (BX, BY) in a
  W x H box), `anat FILE K`, and `TV_HINT`.

The default threshold is T = ceil(K^2/2): the formula asks for a curve with i(J) = K whose lattice
squares all have s^2 < T, i.e. a violator.

## Build

    cd code/sat
    cargo build --release        # binaries in target/release/tvsat, target/release/tvsat4

## External solvers and proof checking (needed for every result in the note)

With `TV_EXT=1` each formula is written as DIMACS to `$TV_OUT/cnf.cnf` (default `/tmp/tvsat_ext`)
and solved by CaDiCaL (default) or kissat (`TV_SOLVER=kissat`), which write a DRAT proof; an
unsatisfiable answer is accepted only if `drat-trim` prints `s VERIFIED` for that proof against
the same file. A time-out (`TV_TL`, seconds, default 1800) or an unverified proof is reported as
UNDECIDED. The tools are looked up in `$TV_TOOLS` (default `code/sat_tools`):

    $TV_TOOLS/cadical/build/cadical     github.com/arminbiere/cadical   (3.1.0, commit e4d9bd9)
    $TV_TOOLS/kissat/build/kissat       github.com/arminbiere/kissat    (4.0.4, commit 8af8e56)
    $TV_TOOLS/drat-trim/drat-trim       github.com/marijnheule/drat-trim (commit 2e3b2dc)

Build each from its repository (`./configure && make` for CaDiCaL and kissat, `make` for
drat-trim). Without `TV_EXT=1` the program uses `varisat` and checks no proof; such answers were
not used in the note.

Every run prints its validation first (brute force on small boxes, known curves accepted and
rejected); `TV_NOVAL=1` skips it. The record files are read from `code/results/` (override
with `TV_RESULTS`).

## Reproducing the note

From `code/`:

    # Proposition 2(1): no violator with <= 213 cells agrees with J214 outside its band
    for K in 6 7 8 9 10; do TV_EXT=1 TV_SOLVER=kissat sat/target/release/tvsat lns results/tvcells/records/n214_i8.txt $K 0 213; done
    # Proposition 2(2): i = 9, cells within distance 1 of the band (about 13 min + 9 min proof check)
    TV_EXT=1 TV_SOLVER=kissat sat/target/release/tvsat lns results/tvcells/records/n214_i8.txt 9 1 213
    # Proposition 2(3)
    for K in 7 8 9 10 11; do TV_EXT=1 sat/target/release/tvsat lns results/tvcells/records/n227_i9.txt $K 0 226; done
    # Section 4: boxes
    for K in $(seq 1 11); do TV_EXT=1 TV_CHORD=0 sat/target/release/tvsat box $K 11 11; done
    TV_EXT=1 TV_CHORD=0 TV_SOLVER=kissat sat/target/release/tvsat box 8 14 14
    # Section 3: i = 7, 15 x 16 box, block at (8, 2), at most 213 cells
    TV_EXT=1 TV_SOLVER=kissat sat/target/release/tvsat4 design 7 15 16 8 2 213

Large runs write DRAT proofs of several GB to `$TV_OUT`.
