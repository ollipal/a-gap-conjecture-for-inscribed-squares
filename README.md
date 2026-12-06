# Inscribed squares

Toeplitz asked in 1911 whether every closed curve in the plane that does not cross itself, a
Jordan curve, contains four points forming a square. This collection of thirteen papers, two
notes and four reports is about how large such a square must be, where it lies, how many there
are, and what happens near points where the curve is rough. **The problem itself is not solved
here, in either direction.**

## Main results

A square is *inscribed* in a curve if its four corners lie on the curve. Throughout, **ρ** is the
inradius, the radius of the largest disc inside the curve, and **S** is the side of the largest
inscribed square.

### How large is the square?

- **[Inscribed squares can be small (paper A)](papers/pdf/small.pdf).** It was conjectured (the big peg conjecture) that
  every polygon containing a disc of radius ρ has an inscribed square of side at least a constant
  times ρ. This is false: there are polygons containing arbitrarily large discs whose inscribed
  squares all stay below one fixed size. In one family every polygon has exactly seven inscribed
  squares, the largest of side √3988088116/1551, however large the disc; in another, exactly one,
  of side less than 37. Consequences, following observations of B. Matschke: there are smooth
  curves containing a disc of radius 1 all of whose inscribed squares are as small as one likes.
  For curves made of edges of the square grid, Pettersson, Tverberg and Östergård conjectured a
  bound of the same kind (their Conjecture C); F. Devigili refuted it with a grid curve built
  from the second family, and it fails with every positive constant.
  *Earlier:* polygons with S below √2 ρ, the value for a circle, by Szabó–Schwartz and Pochuev;
  whether the ratio S/ρ can tend to zero was open.
- **[The gap conjecture (paper B)](papers/pdf/gap.pdf).** Since ρ alone does not bound the square, something must see
  the narrow necks. F. Devigili proposed a bound of this kind first, in terms of his bottleneck
  width, together with the reduction of the inscribed square problem to such a bound and a sharp
  theorem for convex curves; that conjecture turned out to be false and he retracted it, while
  his reduction and his convex theorem stand. The quantity used here measures a neck at the
  scale of the inradius. The **midpoint gap** g is the length of the shortest chord neither of
  whose arcs stays within distance ρ of the chord's midpoint.

  <img src="papers/img/midpoint-gap.svg" alt="A curve with a narrow neck: the pair a, b, the dashed disc of radius ρ about their midpoint, and the largest inscribed square" width="640">

  *A midpoint neck. Both arcs from a to b leave the dashed disc of radius ρ about their midpoint m,
  so the pair counts, and here g = |a − b|. The largest inscribed square (green) lies in the other room.*

  > **Conjecture.** Every simple polygon has S ≥ min(√2 ρ, g).
  >
  > **Weak form.** For some constant c > 0, every simple polygon has S ≥ c·g.

  If even the weak form holds for polygons, then every Jordan curve has an inscribed square, of
  side at least c·g. The bound cannot be improved: the circle has S = √2 ρ, and a polygon
  has g < √2 ρ and S < 1.00002 g. **Proved** for convex curves, centrally symmetric
  curves, curves with g > (2/√5) ρ, curves in which every two points closer than g are
  joined by an arc of the curve that stays in a narrow strip or a small disc (paper D), and the
  two families of paper A. **Open** for curves in which a wide room lies behind a narrower door
  at every scale between g and (2/√5) ρ; a counterexample with S < ρ/√2 must contain a
  continuous family of such rooms. Exact computations confirm the conjecture on every grid curve of at most 15 cells and
  on several thousand polygons.
- **[Position and size (paper C)](papers/pdf/trapezoids.pdf).** Matschke proved that a curve has an inscribed
  square unless it has a *special trapezoid*, an inscribed quadrilateral with three equal sides,
  equal diagonals and a shorter fourth side, of a prescribed size. Here: an elementary proof of
  where on the curve that square lies, also when the prescribed size varies along the curve.
  From it, two size bounds. If the midpoint gap g is larger than (2/√5) ρ, then
  S ≥ min(√2 ρ, g), which is sharp for the circle. The second bound uses
  the **endpoint gap** g_end, defined like the midpoint gap but with the disc of radius ρ placed
  about an end of the chord instead of its midpoint: if g_end ≥ ρ/√2, then S ≥ g_end.
  *Earlier:* Matschke, the position of the square for a constant size and its existence for a
  varying one.
- **[Confined arcs (paper D)](papers/pdf/scales.pdf).** The **width gap** is the largest
  scale below ρ such that any two points of the curve closer than that scale are joined by an arc
  of the curve lying in a strip narrower than the scale. Theorem: for every Jordan curve, S is at
  least the width gap. More generally the arc may be confined in a strip or in a small disc
  about one of the two points or about their midpoint, the scale may vary along the curve, and
  parts of the curve behind a narrow door may be left out. A Jordan curve without an inscribed
  square contains continuous families of *fat* arcs, arcs wider than the distance between their
  ends.
  *Earlier:* no lower bound in terms of a neck or a width apart from Devigili's for convex curves
  and Matschke's for annuli. No new existence of a square is claimed.
- **[Matschke's annulus constant is optimal (paper E)](papers/pdf/annulus.pdf).** Matschke proved that every closed
  curve winding once around the annulus between the circles of radii 1 and 1 + √2 has an
  inscribed square of side at least √2, and asked whether the outer radius can be increased. It
  cannot: for every outer radius larger than 1 + √2 there is a curve winding once in the annulus
  all of whose inscribed squares have side less than √2 (computer-assisted, rational arithmetic).
  *Earlier:* Matschke's theorem for 1 + √2, with the question left open.

### Squares near rough points

By a theorem of Asano and Ike, a Jordan curve can fail to have an inscribed square only if it has
a point near which it is not *Liouville regular*, a condition of theirs on the areas swept by
smooth approximating curves.

- **[Monotone spirals have squares (paper F)](papers/pdf/spirals.pdf).** A spiral whose distance from its centre decreases
  to zero has inscribed squares arbitrarily near its centre whenever the area swept by its radius
  is infinite, with no condition on how fast it shrinks; for smooth, strictly decreasing radius
  these are exactly the monotone spirals that are not Liouville regular. The case of strictly
  decreasing radius is formalised in Lean. The same holds for rectangles whose diagonals meet at
  an angle above 2 arctan(2√3 − √10). Squares also appear between two reversals of the sense of
  rotation when the windings involved are thin and shrink slowly. This gives squares on curves
  where none were known.
- **[A non-regular arc with no square (paper G)](papers/pdf/beads.pdf).** An explicit arc, continuously differentiable
  except at one end point and not Liouville regular there, with no inscribed square near that
  point (computer-assisted): squares need not appear near a non-regular point. Closed up along
  its axis, the curve has a square, given a theorem of Asano and Ike.
- **[Finite 2-variation (paper H)](papers/pdf/variation.pdf).** A curve has finite 2-variation if the sums of the squared
  steps between consecutive points along it stay bounded; this allows curves of infinite length.
  Every Jordan arc of finite 2-variation is Liouville regular, and the exponent 2 is sharp. So,
  given the theorem of Asano and Ike, every Jordan curve of finite 2-variation inscribes a
  rectangle of every shape. A second criterion: arcs that wind a bounded number of times around
  every point are regular.
  *Earlier:* exponents below 2, by Asano–Ike and by Li–Pan.
- **[Spirals without squares (paper I)](papers/pdf/nosquare.pdf).** A logarithmic spiral whose distance from the centre
  falls by at least the factor e^(π/2) in every turn has no inscribed square, and neither has a
  symmetric double coil whose rate varies but stays above the same bound (computer-assisted); an
  analytic arc can wind any number of times in a thin annulus without a square. So winding alone
  does not force a square.
- **[One singular point, and closed sets of them (paper J)](papers/pdf/onepoint.pdf).** Greene and Lobb proved that a curve of
  finite length has an inscribed square when it encloses more than half the area of a circle of
  the same diameter. Here this is extended to every Jordan curve, with a correction term. Call a
  point *bad* if the curve is not Liouville regular near it. Given the theorem of Asano and Ike:
  when the bad points form a closed set containing no arc, finitely many short arcs close them
  off into regular curves, and if the original curve has no square, every square of these curves
  has a corner on an added arc and lies near the bad points. Whether every curve of finite
  length away from one point has a square remains open.

### How many squares?

- **[An odd number (paper K)](papers/pdf/oddcount.pdf).** A simple polygon in general position with at least five vertices
  has an odd number of inscribed squares whose corners follow one another along the curve in
  their order round the square (*cyclic* squares). General position is an explicit condition
  that holds for all polygons outside a closed set of measure zero.
  *Earlier:* Schnirelman (smooth curves), Pak (polygons, in outline), Schwartz (graceful squares
  on an open dense class). *Added:* a complete proof.
- **[Parity laws (paper L)](papers/pdf/parity.pdf).** Laws that tie the number of cyclic squares, odd or even,
  to the number of Matschke's special trapezoids, for polygons and, under a nondegeneracy
  condition, for every closed curve without self-intersections. A consequence: every point
  inside a Jordan curve, at distance d from it, lies in a cyclic square of side at least √2 d or
  on the short side of a special trapezoid whose sides are all at least 2d. Also a law for what
  happens to the count when one side of a polygon is replaced by an arc.
  *Earlier:* squares of one type odd, of the other even (Hugelmeyer).

### What a counterexample must look like

- **[Profile (paper M)](papers/pdf/profile.pdf).** A table of every property that a Jordan curve without an
  inscribed square is proved to have, each with its source. New there: a Jordan curve no piece
  of which is Liouville regular, which nevertheless has squares in every piece, so that being
  rough everywhere excludes nothing; squares that survive every change of the curve away from
  the four arcs carrying their corners; and, for curves of box dimension below 2, narrow necks
  at arbitrarily small scales near every bad point.

### Notes

- **[Every polygon (note)](papers/pdf/polygons.pdf).** A simple polygon with shortest side e has a cyclic square of side at least
  the smaller of e/(6√2) and the endpoint gap measured with discs of radius e/6 in place of ρ.
- **[Stability (note)](papers/pdf/stability.pdf).** Every curve that stays within a small distance η of a well-behaved curve has a cyclic square of explicit
  size. For example, a curve within η of a rectangle with sides L ≥ 2R, where η ≤ R/41, has one of side at least R − 5η.
- **[Smaller grid curves violating Conjecture C (note)](papers/pdf/gridcurves.pdf).** A grid curve enclosing 214 cells (100 boundary
  edges, 19×20 box, i = 8, S² = 29) violates Conjecture C of Pettersson, Tverberg and Östergård, down from 289; it was found by
  local searches from Devigili's curve followed by SAT searches. Verified in integer
  arithmetic; unsatisfiability proofs checked by drat-trim show that no smaller counterexample agrees with it outside the cells
  along its boundary, and that none with i = 8 fits in a 14×14 box.

### What rests on what

No result is claimed to give an inscribed square on a curve where none was known, except where
said above (papers F and M unconditionally; paper H given the theorem of Asano and Ike). Results
that use the theorem of Asano and Ike say so; one step in the proof of that theorem we have not
been able to check independently, and paper J names it as a premise where it is used directly.
The papers on size and count (A, B, C, D, E, K, L) do not use it.

## Documents

The PDFs are in `papers/pdf/`. To rebuild them: `cd papers && ./build.sh` (they appear in
`papers/build/` and are copied to `papers/pdf/`). The build also updates
the page counts below and the checksums in `papers/common/SHA256SUMS`.

| | Title | Pages | Source | Depends on | DOI |
|---|---|---|---|---|---|
| A | [Inscribed squares can be small](papers/pdf/small.pdf) | 22 | `papers/small` | — | [zenodo.24784937](https://doi.org/10.5281/zenodo.24784937) |
| B | [A gap conjecture for inscribed squares](papers/pdf/gap.pdf) | 74 | `papers/gap` | C, D | [zenodo.24784965](https://doi.org/10.5281/zenodo.24784965) |
| C | [Position and size of inscribed squares](papers/pdf/trapezoids.pdf) | 71 | `papers/trapezoids` | K | [zenodo.24784961](https://doi.org/10.5281/zenodo.24784961) |
| D | [Confined arcs and the size of inscribed squares](papers/pdf/scales.pdf) | 32 | `papers/scales` | C | [zenodo.24784991](https://doi.org/10.5281/zenodo.24784991) |
| E | [The constant in Matschke's annulus theorem is optimal](papers/pdf/annulus.pdf) | 12 | `papers/annulus` | — | [zenodo.24785038](https://doi.org/10.5281/zenodo.24785038) |
| F | [Inscribed squares on monotone spirals](papers/pdf/spirals.pdf) | 46 | `papers/spirals` | D, H | [zenodo.24784987](https://doi.org/10.5281/zenodo.24784987) |
| G | [A non-regular arc with no inscribed square](papers/pdf/beads.pdf) | 28 | `papers/beads` | — | [zenodo.24785004](https://doi.org/10.5281/zenodo.24785004) |
| H | [Inscribed rectangles in curves of finite 2-variation](papers/pdf/variation.pdf) | 17 | `papers/variation` | — | [zenodo.24784981](https://doi.org/10.5281/zenodo.24784981) |
| I | [Spirals without inscribed squares](papers/pdf/nosquare.pdf) | 19 | `papers/nosquare` | F | [zenodo.24785035](https://doi.org/10.5281/zenodo.24785035) |
| J | [Inscribed squares on curves with one singular point](papers/pdf/onepoint.pdf) | 36 | `papers/onepoint` | — | [zenodo.24785010](https://doi.org/10.5281/zenodo.24785010) |
| K | [An odd number of inscribed squares](papers/pdf/oddcount.pdf) | 13 | `papers/oddcount` | — | [zenodo.24785028](https://doi.org/10.5281/zenodo.24785028) |
| L | [Parity laws for inscribed squares](papers/pdf/parity.pdf) | 35 | `papers/parity` | C, K | [zenodo.24784976](https://doi.org/10.5281/zenodo.24784976) |
| M | [What a counterexample to the inscribed square problem must look like](papers/pdf/profile.pdf) | 36 | `papers/profile` | B, C, D, F, G, H, J, K, L | [zenodo.24785018](https://doi.org/10.5281/zenodo.24785018) |
| note | [A bound for every polygon, and a local form](papers/pdf/polygons.pdf) | 12 | `papers/notes/polygons` | B | [zenodo.24785051](https://doi.org/10.5281/zenodo.24785051) |
| note | [Inscribed squares near tame curves](papers/pdf/stability.pdf) | 10 | `papers/notes/stability` | B | [zenodo.24785059](https://doi.org/10.5281/zenodo.24785059) |
| note | [Smaller grid curves violating Conjecture C](papers/pdf/gridcurves.pdf) | 8 | `papers/notes/gridcurves` | A, B | — |
| report | [Structure of the open case](papers/pdf/structure.pdf) | 64 | `papers/reports/structure` | A, B, C, D | [zenodo.24785067](https://doi.org/10.5281/zenodo.24785067) |
| report | [Routes that did not work](papers/pdf/routes.pdf) | 48 | `papers/reports/routes` | B, C | [zenodo.24785073](https://doi.org/10.5281/zenodo.24785073) |
| report | [Relations to the literature](papers/pdf/literature.pdf) | 25 | `papers/reports/literature` | all | [zenodo.24785082](https://doi.org/10.5281/zenodo.24785082) |
| report | [Polygons, formalisation, notation](papers/pdf/computations.pdf) | 19 | `papers/reports/computations` | all | [zenodo.24785086](https://doi.org/10.5281/zenodo.24785086) |

The reports are records, not papers: what a polygon without a large square must look like, the
attempts that failed and where each stops, what the cited literature proves, and the polygons,
the Lean formalisation and the notation.

## Reproducing

`code/` holds the Rust programs, the Lean formalisation, the input data and the result files the
papers cite. To rebuild and recheck the certificates:

```sh
cd code
cargo build --release --manifest-path rust/Cargo.toml
./reproduce.sh
```

`code/REPRODUCE.md` lists the command behind every certified claim.

## Layout

```
papers/
  pdf/            the built PDFs
  <name>/         LaTeX sources, one directory per paper (see the table above)
  notes/          the two notes
  reports/        the four reports
  common/         preamble, bibliography, checksums of the PDFs
  build.sh        builds everything with tectonic
code/
  rust/           all programs
  results/        result files and certificates cited in the papers
  data/           input data
  lean/           Lean 4 / Mathlib formalisation
  REPRODUCE.md    the command behind every certified claim
  reproduce.sh    rebuilds and rechecks the certificates
```

Paths of the form `drafts/…` in program comments and result notes name the author's working
notes, which are not part of this repository.

## How this was produced and checked

I did this research with AI assistance. The statements, proofs,
computations and literature summaries in this collection were developed with AI systems under my
direction, and the proofs were refereed by AI referees. Some of it may still contain errors. What can be
checked by machine has been: the certified computations use exact rational or interval
arithmetic and are reproducible from `code/`, and part of the mathematics is formalised in Lean
(the reports say exactly which part). I am making the work public because someone who can judge
it might find ideas worth developing, and because the dead ends are recorded too, so that nobody
needs to walk them again. Paper A uses a note communicated by B. Matschke (personal
communication, 27 November 2026), which, as he informs us, was produced by an AI system that he
ran. Corrections are welcome: please open an issue.

## Motivation

I have had this problem on my mind for over ten years, ever since I saw the 3Blue1Brown video
[*Who cares about topology? (Inscribed rectangle problem)*](https://www.youtube.com/watch?v=AmgkSdhK4K8),
which explains Vaughan's proof that every closed curve that does not cross itself has an
inscribed rectangle. Thank you, Grant Sanderson, for making it.

## Licence

The papers, notes and reports are released under CC BY-NC 4.0 on Zenodo (see `papers/LICENSE`);
the code is released under the MIT licence (see `LICENSE`).
