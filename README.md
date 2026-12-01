# A gap conjecture for inscribed squares

[![DOI](https://zenodo.org/badge/github/1479731897.svg)](https://doi.org/10.5281/zenodo.24730428)

Does every closed curve in the plane that does not cross itself contain four points that form
a square? This is the inscribed square problem of Toeplitz (1911), still open for general
curves. This repository holds a paper that proposes a conjecture implying it, proves it for
several classes of curves, and contains the computations and formal proofs behind it.

**📄 Paper: [paper/paper.pdf](paper/paper.pdf)**

> **Disclaimer.** I am a software developer, not a mathematician. The paper was produced very
> quickly with the help of AI tools, which also produced and checked the statements, proofs,
> programs and the summary of the literature. No mathematician has read it, and much of it goes
> into mathematics I cannot fully follow, so I cannot vouch for all of it. I am making it public
> because someone who can judge it might find ideas worth developing further, and because the
> dead ends are recorded too, so that nobody needs to walk them again. The main part (about 50
> pages, up to the references) is the paper proper. The appendices hold the details, the
> computations and the routes that did not work. Corrections are welcome. Please open an issue.

## The conjecture

Let ρ be the inradius of a closed curve, the radius of the largest disc inside it. Two points
a and b of the curve form an *admissible pair* if both arcs of the curve from a to b leave the
disc of radius ρ about a. The **gap** g is the least distance between two points of an
admissible pair.

![Inradius ρ, gap g and largest inscribed square of a polygon](paper/src/figures/gap.svg)

*Blue: the largest disc inside the polygon, radius ρ ≈ 4.131. Red: both arcs from a to b leave
the dashed disc of radius ρ about a, so a, b is an admissible pair and g ≈ |ab| = 2. Grey: a′
and b′ are closer, but the short arc between them stays inside the disc about a′, so they do
not count. Green: the largest inscribed square, side S ≈ 6.805 ≥ g.*

> **Gap conjecture.** There is a constant c > 0 such that every simple polygon has an
> inscribed square of side at least c·g. In its sharp form, c = 1.

If this holds for polygons with *any* c > 0, then every closed curve has an inscribed square,
which would solve the inscribed square problem. The conjecture is open.

Earlier conjectures of this kind used the inradius ρ in place of g (the "big peg conjecture")
or a related width. Polygons with long, narrow rooms refute them. The gap is designed to see
such necks.

## Main results

The paper has a main part of about 50 pages and about 185 pages of appendices.

- **Reduction.** The gap is positive and behaves well under limits, so the conjecture for
  polygons gives an inscribed square on every closed curve.
  *Earlier:* the form of this argument is in Pettersson–Tverberg–Östergård and Matschke's
  survey. New are the gap and the proof of its two properties.
- **Grid form.** It is enough to prove the conjecture for curves made of unit grid edges, with
  lattice squares.
- **General loops.** An elementary proof of a theorem of Matschke's type that locates an
  inscribed square relative to a loop of pairs of points.
- **Squares at the scale of the inradius.** Curves with no neck (g = ρ) have a square of side at
  least ρ. So do smooth curves of bounded curvature and polygons with long sides.
  *Earlier:* existence near smooth curves is Matschke's. New is the size bound.
- **Parity law.** For polygons in general position, the numbers of bridge trapezoids and of
  large squares have opposite parity, separately for each orientation type of square.
  *Earlier:* that the number of squares is odd is due to Schnirelman, with later proofs by Pak,
  Matschke, Schwartz and Hugelmeyer.
- **Dichotomy at every interior point.** Each interior point lies in a large inscribed square
  or on the short base of a special trapezoid.
- **The big peg conjecture is false.** Families of polygons H(m) and P(m) have growing inradius
  but bounded largest square. The gap conjecture holds for them, also checked in Lean.
  A grid curve built from them refutes Conjecture C of Pettersson–Tverberg–Östergård
  (F. Devigili), and Devigili's bottleneck conjecture also fell to such polygons.
- **The constant.** A 41-gon has g ≤ S < 1.00002·g, so c = 1 is essentially best possible.
- **Stability.** Curves close to a suitable tame curve, spirals included, have a square of
  explicit size (a quantitative form of a result of Matschke).
- **Exhaustive check.** All 15 335 987 grid curves with up to 16 cells satisfy the sharp
  conjecture.

### Appendices

| Appendix | Contents |
|---|---|
| A | Second proof of the general-loop theorem (obstruction theory, after Matschke) |
| B | Simple classes of curves and a local form |
| C | Deferred proofs, other loops, bad arcs, states, further parity laws |
| D | Structure of the conjecture: heights, rooms and hubs |
| E | The last large square, one room with one side opened, single vertex moves |
| F | Relations to the literature (Schwartz, Greene–Lobb, Asano–Ike, Tao, Matschke) |
| G | Searches and data |
| H | Limitations |
| I | Formalisation report (Lean) |
| J | Notation and terminology |

## Code

`paper/` holds the PDF and its LaTeX sources (`paper/src/`, built with `tectonic gap.tex`).
`code/` holds the Rust programs, the Lean formalisation, the input data and the result files
the paper cites. To rebuild and recheck the certificates:

```sh
cd code
cargo build --release --manifest-path rust/Cargo.toml
./reproduce.sh
```

`code/REPRODUCE.md` lists the command behind every certified claim.

## Motivation

I have had this problem on my mind for over ten years, ever since I saw the 3Blue1Brown video
[*Who cares about topology? (Inscribed rectangle problem)*](https://www.youtube.com/watch?v=AmgkSdhK4K8),
which explains Vaughan's proof that every closed curve that does not cross itself has an
inscribed rectangle. Thank you,
Grant Sanderson, for making it.

## Related

The earlier notes, including the counterexample to the big peg conjecture, are in
[small-inscribed-squares](https://github.com/ollipal/small-inscribed-squares).
