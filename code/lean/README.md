# Lean check of the elementary part of the gap draft

Machine-checked statements (Lean 4 with Mathlib) for the draft
`paper/gap.tex` ("A gap that is positive for every Jordan curve ..."), and for
the lemma of the annulus paper. Every theorem listed below is fully proved: no `sorry`, no extra
axioms.

## Versions and build

- Lean `leanprover/lean4:v4.34.1` (file `lean-toolchain`)
- Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` (file `lake-manifest.json`)

```sh
# needs elan (https://github.com/leanprover/elan); nothing else
lake exe cache get        # downloads prebuilt Mathlib, about 8 GB unpacked
lake build                # builds the files of this project (the 81 cases of ThreeRaysCore take a few minutes)
lake env lean Axioms.lean # prints the axioms of every main theorem
```

Last run: `Build completed successfully (8950 jobs)`, and `Axioms.lean` printed for each of the
156 theorems listed in it

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

(the three standard axioms of Lean/Mathlib). No `sorry` anywhere.

## The model

A closed curve is a map `φ : ℝ → ℂ` of period 1; `IsJordanParam φ` means continuous, period 1,
injective on `[0, 1)`. For a real threshold `r`, `IsGapPair r φ s t` means `s < t < s + 1` and
each of the parameter arcs `[s, t]`, `[t, s + 1]` contains a parameter `u` with
`r ≤ ‖φ u - φ s‖`. `gap r φ` is the infimum of `‖φ s - φ t‖` over the gap pairs.
`IsInscribedSquare φ z w` means that `z + w`, `z + i w`, `z - w`, `z - i w` lie on the curve;
`w` is the half-diagonal, so the side is `√2 ‖w‖`.

In the files `Defs` to `Squares` the threshold is an arbitrary number `r`. The inradius is
defined in `Gap/Inradius.lean` WITHOUT the Jordan curve theorem: `IsInside φ c` means that `c`
is off the curve and its connected component in the complement of the curve is bounded, and
`inradius φ` is the supremum of the distances from the inside points to the curve (`0` if there
are none). For a Jordan curve this is the inradius `ρ(J)` of the draft; that identification
(inside points = the inner domain) is the Jordan curve theorem and is not formalised, and it is
not used.

## What is proved

| Draft (`gap.tex`) | Lean name | File | Hypotheses actually needed |
|---|---|---|---|
| Definition of reach; "reach(a,b) ≥ r" is the condition of a gap pair | `reach`, `isGapPair_iff_le_reach` | `Gap/Reach.lean` | `φ` continuous |
| Lemma (basic) 2, upper bound: a pair at distance exactly `r` exists and `g ≤ r` | `exists_isGapPair_of_far`, `gap_le` | `Gap/Semicont.lean` | `φ` continuous, period 1; two points at distance ≥ `r` (in the draft this is part 1, `diam ≥ 2ρ`, NOT formalised) |
| Lemma (basic) 2, attained | `exists_isGapPair_eq_gap` | `Gap/Semicont.lean` | `φ` continuous, period 1; a gap pair exists. Injectivity is not needed |
| Lemma (basic) 2, positivity `g > 0` | `gap_pos` | `Gap/Semicont.lean` | `IsJordanParam φ`, `r > 0`, a gap pair exists |
| Lemma (semicontinuity) 2, at the level of pairs | `key`, `gapPair_lowerSemicontinuous` | `Gap/Basic.lean`, `Gap/Semicont.lean` | `φ` continuous, period 1 (not injective); the nearby maps `γ` only of period 1 (not continuous, not injective); thresholds `r' ≥ r - η` |
| Lemma (semicontinuity) 2, for `g` | `gap_lowerSemicontinuous` | `Gap/Semicont.lean` | the same, plus: `γ` has a gap pair |
| Lemma (limits of squares) | `inscribedSquare_of_approx` | `Gap/Squares.lean` | `φ` continuous, period 1; nearby maps of period 1 |
| Theorem (reduction), abstract form | `reduction` | `Gap/Squares.lean` | see below |
| Annulus paper, Lemma: two neighbouring corners on the unit circle ⇒ the other two within `1 + √2` | `norm_far_corner_le`, `norm_far_corner_le'` | `Gap/Annulus.lean` | `‖p‖ = ‖q‖ = 1` |

`reduction` (abstract form, first round) reads: let `φ` be a continuous closed curve, `ρ` a real
functional on curves with `ρ φ > 0`, `Nice` a class of curves, `c ≥ 0`, and assume (1) `ρ` is
lower semicontinuous at `φ` along nice curves; (2) `φ` is a uniform limit of nice maps of period
1; (3) every nice curve `γ` has a gap pair for the threshold `ρ γ`; (4) every nice curve `γ` has
an inscribed square with half-diagonal at least `c * gap (ρ γ) γ`. Then `φ` has an inscribed
square with half-diagonal at least `c * gap (ρ φ) φ`.

Added in the second round (`Gap/Inradius.lean`, `Gap/Extras.lean`, end of `Gap/Annulus.lean`):

| Draft (`gap.tex`) | Lean name | Hypotheses actually needed |
|---|---|---|
| Every ray from an inside point meets the curve | `exists_mem_ray` | none (definition of inside) |
| Lemma (basic) 1, `diam J ≥ 2ρ` | `exists_two_mul_inradius_le` | `φ` continuous, period 1 |
| Lemma (basic) 2 with its hypothesis discharged: a gap pair at threshold `ρ`, at distance exactly `ρ`; `g ≤ ρ` | `exists_isGapPair_inradius`, `gap_inradius_le` | `φ` continuous, period 1, `ρ > 0` |
| Lemma (basic) 2, `g > 0` at threshold `ρ` | `gap_inradius_pos` | `IsJordanParam φ`, `ρ > 0` |
| Lemma (basic) 3, similarities `z ↦ a z + b` | `gap_smul_add` | `a ≠ 0` (orientation-preserving similarities) |
| Lemma (basic) 3, all similarities (third round, `Gap/Similarity.lean`): any `f : ℂ → ℂ` with `‖f z - f w‖ = λ‖z - w‖` multiplies reach and gap by `λ`; conjugation; `z ↦ a conj z + b` | `isGapPair_comp_similarity`, `reach_comp_similarity`, `gap_comp_similarity`; `isGapPair_conj`, `reach_conj`, `gap_conj`; `gap_smul_conj_add`, `reach_smul_conj_add` (and `gap_smul_add'`, the old statement rederived) | `λ > 0`; resp. `a ≠ 0`. No continuity or injectivity of `φ` |
| Inradius under a similarity: `inradius (e ∘ φ) = λ · inradius φ`; inside points go to inside points | `inradius_comp_similarity`, `isInside_comp_similarity`; `inradius_smul_add`, `inradius_smul_conj_add` | `e : ℂ ≃ₜ ℂ` a homeomorphism multiplying distances by `λ > 0`; resp. `a ≠ 0` |
| Lemma (basic) 3 at the threshold of the inradius: `g(aφ + b) = |a| g(φ)`, `g(a conj φ + b) = |a| g(φ)` | `gap_inradius_smul_add`, `gap_inradius_smul_conj_add` | `a ≠ 0` |
| Lemma (basic) 4, `g ≥ ρ / T` | `le_mul_gap` | `φ` continuous; `T ≥ 0` with `reach ≤ T · distance` for all pairs; a gap pair exists. Stated as `r ≤ T * gap r φ`, so no convention for `T = ∞` is needed |
| Lemma (basic) 5, the circle | `norm_circ_sub`, `gap_circle` | `0 < r ≤ 2R`: the gap of the circle of radius `R` for the threshold `r` is `r` |
| Lemma (semicontinuity) 1, lower half | `inradius_lowerSemicontinuous` | the topological statement `InsideStable φ` (below) |
| Theorem (reduction) for the inradius | `reduction_inradius` | see below |
| Annulus lemma, equality case: far corner at `1 + √2` ⇒ side² = `2 + √2` | `norm_sub_sq_of_far_corner_eq` | `‖p‖ = ‖q‖ = 1` |

## Fourth round: the statements in the paper's own form

A statement audit found three places where the formal statement was weaker than the wording of
the draft. They are closed by `Gap/Strong.lean` and `Gap/AnnulusEq.lean` (21 further theorems;
existing statements are unchanged).

| Draft (`gap.tex`, annulus paper) | Lean name | Statement |
|---|---|---|
| When does a pair exist? | `exists_isGapPair_iff_far`, `gap_eq_zero_of_not_far` | for `φ` continuous of period 1 and `r > 0`: a gap pair for `r` exists **iff** the curve has two points at distance `≥ r`. So `gap r φ = 0` by the empty-infimum convention exactly when the diameter of the curve is `< r` |
| Lemma (basic) 2, attained | `exists_isGapPair_eq_gap_of_far` | two points at distance `≥ r` ⇒ some gap pair has distance exactly `g_r` |
| Lemma (basic) 2, positivity | `gap_pos_of_far`, `gap_pos_iff_far` | Jordan parametrisation, two points at distance `≥ r > 0` ⇒ `g_r > 0`; and conversely |
| Lemma (basic) 4 | `le_mul_gap_of_far` | `reach ≤ T · distance` for all pairs, two points at distance `≥ r > 0` ⇒ `r ≤ T g_r` |
| Lemma (semicontinuity) 2 **with the limit pair** (Remark "What the proofs use") | `exists_isGapPair_of_tendsto` | `φ` continuous of period 1, `r > 0`; `γ n : ℝ → ℂ` arbitrary maps (not assumed continuous, injective or periodic) with `γ n → φ` uniformly; `ρ n → r`; `(s n, t n)` a gap pair of `γ n` for `ρ n`; `‖γ n (s n) − γ n (t n)‖ → l`. Then `φ` has a gap pair for `r` at distance **exactly** `l`. No alternative "or `l = 0`" is needed |
| consequences | `gap_le_of_tendsto`, `pos_of_tendsto` | under the same hypotheses `g_r(φ) ≤ l`; and `l > 0` if `φ` is a Jordan parametrisation |
| Annulus lemma, both far corners at the same distance | `norm_far_corner_eq_norm`, `norm_far_corner_neg_eq_norm` | `‖p + i(q−p)‖ = ‖q + i(q−p)‖`, and the same with `−i` |
| Annulus lemma, **equality case in full** | `norm_far_corner_eq_iff`, `norm_far_corner_eq_iff'` | for `‖p‖ = ‖q‖ = 1`: the far corner is at distance exactly `1 + √2` **iff** `‖q − p‖² = 2 + √2` **and** the square lies on the far side of the chord: `0 < re(conj m · i(q − p))`, `m = (p+q)/2` (the displacement from the chord to the opposite side points away from the centre; in coordinates this is `im(conj q · p)`, lemma `side_eq`) |
| the square on the other side of the chord (`−i`) | `norm_far_corner_neg_le`, `norm_far_corner_neg_le'`, `norm_far_corner_neg_eq_iff`, `norm_far_corner_neg_lt_of_eq` | the same bound and the same equality characterisation; and if one of the two squares on a chord reaches `1 + √2`, the other does not |
| not on the far side | `norm_far_corner_le_sqrt_five`, `norm_far_corner_lt_of_near`, `norm_far_corner_diameter` | if `re(conj m · i(q − p)) ≤ 0` the far corners are at distance `≤ √5 < 1 + √2`; `√5` is attained for a diameter |

How the limit-pair theorem relates to the earlier ones: `gapPair_lowerSemicontinuous` is the
`ε`–`η` form (all pairs of all nearby maps are at distance `≥ g_r(φ) − ε`); it follows from the
definition of the gap and needs the nearby maps to have period 1 only for the normalisation of
parameters. `exists_isGapPair_of_tendsto` is the sequential form and is stronger in that it
produces the pair of the limit curve; `gap_le_of_tendsto` recovers the inequality from it.

## The reduction theorem for the inradius and what it still assumes

`reduction_inradius` is the draft's theorem with the inradius as defined here:

> Let `φ` be a continuous closed curve with `inradius φ > 0` and `InsideStable φ`. Let `Nice` be
> a class of continuous closed curves such that `φ` is a uniform limit of nice curves, and
> suppose every nice curve `γ` has an inscribed square with half-diagonal at least
> `c * gap (inradius γ) γ`. Then `φ` has an inscribed square with half-diagonal at least
> `c * gap (inradius φ) φ`.

Of the four hypotheses of `reduction`, two are now theorems (existence of a gap pair at the
threshold of the inradius, for every continuous closed curve; lower semicontinuity of the
inradius, given `InsideStable`). What remains:

1. **`InsideStable φ`**, the one topological statement: if `c` is an inside point of `φ` and `γ`
   is a continuous closed curve with `sup ‖γ - φ‖ < dist(c, curve of φ)`, then `c` is an inside
   point of `γ`. It is true for Jordan curves (the winding number of `φ` about an inside point is
   `±1` by the Jordan curve theorem, it is unchanged along the straight-line homotopy to `γ`,
   and a point with non-zero winding number is in a bounded component). It is false for general
   closed curves (a circle traversed forwards and then backwards). Mathlib has neither a winding
   number for continuous curves nor the Jordan curve theorem, so this stays a hypothesis.
2. **`inradius φ > 0`**: for a Jordan curve, the Jordan curve theorem (there is an inner domain).
3. **Approximation**: `φ` is a uniform limit of nice curves. In the draft: Carathéodory's theorem
   and the polygon argument. Not formalised (Carathéodory's theorem is not in Mathlib; the
   elementary half, that fine inscribed polygons of a regular `C¹` embedding are simple, was
   not attempted).
4. The conjecture itself for nice curves.

## Status of each statement of `gap.tex`

| Statement | Status |
|---|---|
| Definition of reach and of the gap | machine-checked equivalence (`isGapPair_iff_le_reach`) |
| Lemma (basic) 1, `diam ≥ 2ρ` | machine-checked (for the inradius as defined here) |
| Lemma (basic) 2, `0 < g ≤ ρ`, attained | machine-checked, given `ρ > 0`; for a general threshold `r`: given two points of the curve at distance `≥ r`, which is equivalent to the existence of a pair |
| Lemma (basic) 3, similarities | machine-checked for every similarity of the plane (`z ↦ a z + b` and `z ↦ a conj z + b`, `a ≠ 0`), for an abstract threshold and for the inradius as defined here |
| Lemma (basic) 4, `g ≥ ρ/T` | machine-checked in the form `ρ ≤ T g` |
| Lemma (basic) 5, circle | machine-checked for every threshold `0 < r ≤ 2R`; that the inradius of the circle is `R` is paper only |
| Lemma (semicontinuity) 1, `ρ(J_n) → ρ(J)` | lower half machine-checked modulo `InsideStable`; upper half paper only (not needed for the reduction) |
| Lemma (semicontinuity) 2, `liminf g(J_n) ≥ g(J)` | machine-checked, including the existence of the limit pair at distance exactly the limit (`exists_isGapPair_of_tendsto`) |
| Lemma (limits of squares) | machine-checked |
| Theorem (reduction) | machine-checked modulo `InsideStable φ`, `ρ(φ) > 0` and the approximation by nice curves |
| Every Jordan curve is a uniform limit of simple polygons | paper only |
| The identification of `inradius` with the draft's `ρ(J)` | paper only (Jordan curve theorem) |

## What formalising showed about the draft

No statement of the draft had to be corrected. Three hypotheses turned out to be weaker than the
draft uses:

- the semicontinuity of gap pairs needs no injectivity at all, and the approximating maps need
  not even be continuous;
- the gap is attained for every continuous closed curve; injectivity is needed only for `g > 0`;
- the reduction needs the functional `ρ` to be only lower semicontinuous at the limit curve.

One thing the formal statement makes explicit: `gap r γ` is an infimum, so a lower bound for it
needs `γ` to have at least one gap pair (otherwise the infimum of the empty set is `0` by
convention). In the draft this is guaranteed by `g ≤ ρ`; in `gap_lowerSemicontinuous` and
`reduction` it is a hypothesis.

From the second round:

- `diam J ≥ 2ρ`, the gap pair at threshold `ρ` and `g ≤ ρ` need no injectivity: they hold for
  every continuous closed curve, with "inside" meaning "bounded component of the complement".
- The stability of inside points under uniform perturbation, which the draft proves by a
  winding-number homotopy, genuinely needs the curve to be Jordan: it is false for a circle
  traversed forwards and then backwards. The draft's proof uses "`c` lies inside `J_n` since
  `γ_n` winds around `c` as `γ` does", which is correct for Jordan curves but silently uses
  that an inside point of a Jordan curve has non-zero winding number (Jordan curve theorem) and
  that a point with non-zero winding number is inside. It would be worth saying so in the draft.
- With the inradius equal to `0` every pair is a gap pair, so `reduction_inradius` does not need
  the nice curves to have positive inradius.

## Fifth round: the elementary parts of the new sections

Five further files, 41 declarations, for the sections added to the draft after the first four
rounds (`gap_nobottle.tex`, `gap_structure.tex`, `gap_thresholds.tex`, `gap_floor.tex`). They
are the steps that are plane geometry or real analysis. The topological theorem on which
Section 9 rests (Theorem `loc:Mprime`, our written-out version of the general-loop case of
Matschke's theorem) is NOT formalised, and neither are Theorem `nb:U`, Theorem `nb:main` or the
parity law as wholes: what is checked is what those proofs do with the square once the
topology has produced it.

| Draft | Lean name | File | Statement |
|---|---|---|---|
| Lemma `nb:angle` (1) | `half_le_dot`, `half_lt_dot`, `half_le_dot_sub`, `half_lt_dot_sub` | `Gap/Large.lean` | `ρ ≤ ‖x - c‖`, `ρ ≤ ‖p - c‖`, `‖x - p‖ ≤ ρ` (resp. `<`) ⇒ `‖x - c‖ ‖p - c‖ ≤ 2 ⟨x - c, p - c⟩` (resp. `<`): the angle at `c` is at most (less than) 60° |
| Lemma `nb:angle` (2) | `dot_pos`, `dot_pos_sub` | `Gap/Large.lean` | the same with `‖x - p‖ < √2 ρ` ⇒ `0 < ⟨x - c, p - c⟩`: the angle is less than 90° |
| the "150°" step of Lemma `nb:S` and the "120°" step of Lemma `nb:Sprime` | `exists_far_from_corners` | `Gap/Large.lean` | `c` an inside point of the closed curve `φ` at distance `≥ ρ > 0` from it; `P` a set of points at distance `≥ ρ` from `c` and `< √2 ρ` from one point `q` with `‖q - c‖ ≥ ρ`. Then some point of the curve is at distance `≥ √2 ρ` from every point of `P` |
| Lemma `cls:trivial` | `isGapPair_of_le_dist` | `Gap/Large.lean` | parameters `s < t < s + 1` with `‖φ t - φ s‖ ≥ r` are a gap pair for `r` (`reach(a,b) ≥ |a - b|`) |
| Lemma `nb:S`, first statement | `isGapPair_of_large`, `side_ge_or_isGapPair` | `Gap/Large.lean` | four points of the curve at parameters `s₁ < s₂ < s₃ < s₄ < s₁ + 1`, pairwise within `√2 s`, `r`-large (each arc `Tᵢ` reaches distance `r` from `pᵢ`), `0 < r ≤ ρ`: then `r ≤ s`, or some pair `(pᵢ, pᵢ₋₁)` is a gap pair for `r` |
| Lemma `nb:S`, `s ≥ g_r` | `gap_le_side_of_large` | `Gap/Large.lean` | the same with the four sides `≤ s` and `φ` continuous: `gap r φ ≤ s` |
| Lemma `nb:Sprime`, geometric step | `not_two_small` | `Gap/Large.lean` | the curve is not covered by two open discs of radius `r ≤ √2 ρ` about two of its points at distance `< √2 ρ` |
| Proposition `str:profile` (1), monotone | `isGapPair_mono`, `gap_mono`, `gap_mono_of_far` | `Gap/Thresholds.lean` | `r ≤ r'` and a pair for `r'` exists ⇒ `g_r ≤ g_{r'}` |
| Proposition `str:profile` (2), left-continuous | `gap_leftContinuous`, `continuousWithinAt_gap` | `Gap/Thresholds.lean` | `φ` continuous of period 1, `r > 0`, two points at distance `≥ r`: `r ↦ g_r` is continuous from the left at `r` |
| Proposition `str:profile` (3), plateaus | `gap_eq_of_realising_pair`, `exists_realising_pair_of_gap_eq`, `plateau_iff` | `Gap/Thresholds.lean` | for `r ≤ r'` (two points at distance `≥ r'`): `g_{r'} = g_r` iff some pair that realises `g_r` is a gap pair for `r'` |
| Lemma `str:floorlem` | `exists_sep_eq_height`, `square_of_abs_eq`, `floor_lemma`, `floor_lemma_curve` | `Gap/Floor.lean` | as in the draft, for any set `J` (and for `J = range φ` with `IsInscribedSquare`); the square has side `y ∈ [w, H]` |
| Lemma `str:threelines` | `threeLines_AB_up`, `threeLines_AB_down`, `threeLines_BA_up`, `threeLines_BA_down`, `threeLines_side`; existence: `threeLines_exists_small`, `threeLines_exists_large_of_lt`, `threeLines_exists_large_of_gt` | `Gap/ThreeLines.lean` | coordinates `X = (0,0)`, `Y = (L,0)`, `Z = (p,h)`: the squares with a side on `C` and one corner on each of `A`, `B` have side `Lh/(L+h)` or `Lh/|L-h|` (then `L ≠ h`), on the sides of `C` stated in the draft, and they exist |
| Proposition `str:threerays` | `threeRays_core` (`Gap/ThreeRaysCore.lean`), `no_square_on_three_rays`, `no_square_on_three_rays_from`, `omega_sq`, `omega_cube`, `onThreeRays_of_eq` | `Gap/ThreeRays.lean` | no square `z, z+w, z+w+iw, z+iw` with `w ≠ 0` has its four corners on the three closed rays `{t ωᵏ : t ≥ 0}`, `ω = -1/2 + (√3/2) i`; in particular none on the rays `{(r+s) ωᵏ : s ≥ 0}`, `r ≥ 0` |

Not formalised from these sections: Theorem `loc:Mprime` and everything topological; Lemma
`nb:arc`, Lemma `nb:param` (the parametrisation with 24 rays), Lemma `nb:bridge`, Theorems `nb:U`
and `nb:main` as wholes, the parity law; Lemma `str:hubwall` (no square on the two boundary rays
of one wedge: not attempted, the angle is a parameter and the case analysis is not linear);
Theorem `str:equihub`; Lemma `str:ramp`, Proposition `str:triangle`; the corollaries of the
floor lemma; the lemmas on rooms and doorways. Positivity and attainment in Proposition
`str:profile` (1) were already in `Gap/Strong.lean` (`gap_pos_of_far`,
`exists_isGapPair_eq_gap_of_far`).

### What formalising showed, fifth round

No statement had to be corrected. Three hypotheses are weaker than the draft states:

- **Lemma `nb:S` and Lemma `nb:Sprime` do not need the 60° bound**, only the 90° bound of
  Lemma `nb:angle` (2), twice. A point `x` of the curve within `√2 ρ` of a corner is seen from
  `c` within less than 90° of that corner, the corner within less than 90° of `p₁`; so `x` is
  not on the ray opposite to `p₁`. Consequently the covering step holds for discs of radius up
  to `√2 ρ` (not only `ρ`) about the corners, as long as the corners are pairwise closer than
  `√2 ρ`; `isGapPair_of_large` is stated that way (`r ≤ √2 ρ`, pairwise distances `< √2 ρ`).
  For Lemma `nb:S` this gives, for `ρ < r ≤ √2 ρ`: an `r`-large square has side `≥ ρ` or a
  neighbouring pair of reach `≥ r`.
- **The point `c` need not be an incentre**: any inside point works, with `ρ` replaced by its
  distance to the curve. (The draft uses an incentre, which gives the largest `ρ`.)
- **Proposition `str:threerays` holds with corners allowed at the origin and for `r = 0`
  without a separate argument**; the formal statement is for rays from the origin with
  parameter `t ≥ 0`, which contains all cases.

One point about a formal statement: in `isGapPair_of_large` the reach is measured from `pᵢ`,
as in the draft (`reach(pᵢ, pᵢ₋₁)`), and the pair is written with parameters `(sᵢ, sᵢ₋₁ + 1)`
for `i = 2, 3, 4` so that the first parameter is the smaller one.

`Axioms.lean` now lists 101 theorems; each depends only on `propext`, `Classical.choice`,
`Quot.sound`.

## Sixth round: horns, corners, hubs, the parametrisation count, and the analytic part of Theorem `nb:U`

Eight further files, 55 declarations (`Gap/TwoRays.lean`, `Gap/Horn.lean`, `Gap/Hubs.lean`,
`Gap/Ramp.lean`, `Gap/Param.lean`, `Gap/Deduction.lean`, `Gap/Rhombus.lean`, `Gap/Angle2.lean`).
As before, Theorem `loc:Mprime` is NOT formalised; where a proof uses it, it is an explicit
hypothesis of the Lean statement (never an `axiom`).

| Draft | Lean name | File | Statement |
|---|---|---|---|
| "two rays from a point carry no square" (proof of Lemma `str:hubwall`; remark after Proposition `str:triangle`) | `no_square_on_two_rays`; real form `degen_of_two_rays` with `degen_of_three`, `degen_of_side`, `degen_of_diag`, `Sq.rot`, `Degen.unrot`, `sq_of_complex` | `Gap/TwoRays.lean` | for any point `V` and any directions `u`, `u'` (any angle; the rays may coincide or be opposite), no square `z ± v, z ± i v`, `v ≠ 0`, has its four corners on `{V + t u} ∪ {V + t u'}`, `t ≥ 0` |
| Lemma `door:horn` (subsection "Convex rooms") | `no_square_on_horn`, `no_square_on_monotone_arcs`; real form `degen_of_horn`, `horn_aux` | `Gap/Horn.lean` | two sets `Γp`, `Γm` with: `Im ≥ 0` on `Γp`, `Im ≤ 0` on `Γm`; on `Γp` (on `Γm`) a point with strictly larger real part has imaginary part at least (at most) as large; two points of one set with the same non-zero imaginary part are equal. No square has its four corners in `Γp ∪ Γm`. The second form: `Γp`, `Γm` are the images of `[0,1]` under maps from the origin, monotone in the coordinates |
| Theorem `door:two` (2), the step after the horn lemma | `diag_ge_of_two_horns`, `dist_corners_le` | `Gap/Horn.lean` | `L`, `R` carry no square and are at distance `≥ w`; a square with corners in `L ∪ R ∪ OA ∪ OB`, one corner at distance `≥ ηA` from `OA` and one at distance `≥ ηB` from `OB`, has diagonal `2‖v‖ ≥ min(w, ηA, ηB)` (side `≥ min(w, ηA, ηB)/√2`) |
| Lemma `str:hubwall` | `hubwall`, general form `side_ge_of_separated`; `norm_side`, `norm_one_sub_I`, `norm_one_add_I` | `Gap/Hubs.lean` | wedges with tips `V i` and boundary directions `u i`, `u' i`; if boundary rays of different wedges are at distance `≥ w`, a square with its corners on the boundary rays has side `√2 ‖v‖ ≥ w` |
| Theorem `str:equihub`, existence | `equihub_square` | `Gap/Hubs.lean` | triangle `(0,0)`, `(L,0)`, `(L/2, √3L/2)`, cuts `wa, wb ≤ (2-√3)L` at the base, `wc ≤ (2√3-3)L` at the apex: the square `(x₀,0), (x₀+s,0), (x₀+s,s), (x₀,s)`, `s = (2√3-3)L`, `x₀ = (2-√3)L`, has its corners on the three remaining pieces, at the distances stated in the draft, and `s ≥ wc`, `s ≥ √3 wa`, `s ≥ √3 wb` |
| Lemma `str:corner`, Lemma `str:ramp` | `gap_le_ramp`, `isGapPair_of_corner`, `ramp_dist`, `ramp_side_a`, `ramp_side_b` | `Gap/Ramp.lean` | a closed curve that runs on a parameter arc from `a = r(c + s i)` straight to the corner `0` and along the real axis to `b = rc` (`c² + s² = 1`, `s ≥ 0`, `r > 0`) and has two points at distance `≥ 2r` has `g_r ≤ r s = r sin φ`. `isGapPair_of_corner` is the reach argument in general form |
| Proposition `str:triangle`, the inequalities | `triangle_key` | `Gap/Ramp.lean` | for `0 < φ ≤ π/6`: `2ℓ sin(φ/2) < ℓ`; `ℓ sin φ/(1 + sin(φ/2)) ≤ ℓ sin φ ≤ ℓ/2`; `λρ ≤ ℓ/2 ≤ ℓ ≤ ℓ/cos φ` for `0 ≤ λ ≤ 2` with `ρ = ℓ sin φ/(2(1 + sin(φ/2)))`; `sin φ < 1` |
| Lemma `nb:param`: "an arc of 120° contains at most nine of 24 directions" | `card_dirs_le_nine`; general `card_cos_le`, `card_directions_le`, `exists_int_abs_le_of_cos` | `Gap/Param.lean` | at most `δN/π + 1` of the directions `2πk/N` satisfy `cos(2πk/N - α) ≥ cos δ` (`0 ≤ δ ≤ π`); nine for `N = 24`, `δ = π/3` (this is also the count `2θ_κ N/360° + 1` of Lemma `nb:paramk`) |
| Lemma `nb:param`: "an arc has two end points" | `card_meet_le`, `inter_frontier_nonempty_of_preconnected` | `Gap/Param.lean` | `U k` pairwise disjoint preconnected, `z k ∈ U k`, the frontier of `I` has at most two points: `I` meets at most `#{k : z k ∈ I} + 2` of the `U k` |
| Lemma `nb:param`: the mass | `mass_le_of_meets`, `mass_arc_le`, `param_const` | `Gap/Param.lean` | for a monotone subadditive set function with `m ∅ = 0`: mass `≤ a` on each `U k`, `≤ b` on the rest, `I` meets at most `M` of them ⇒ `m I ≤ M a + b`; with `24` sets of mass `23/576`, rest `24/576`, at most nine `z k` in `I`: `m I ≤ 277/576 < 1/2` |
| Lemma `nb:paramk`: the constant | `param_const_kappa` | `Gap/Param.lean` | `(θN/π + 3) · (1/N)(1 - 1/N) + 1/N ≤ θ/π + 4/N` |
| Lemma `nb:angle2` | `kappa_dot`, `kappa_dot_sub`, `cos_two_arcsin_half`, `two_arcsin_half_lt`, `obtuse_dist` | `Gap/Angle2.lean` | (1) `‖x‖, ‖p‖ ≥ ρ`, `‖x - p‖ ≤ κρ` ⇒ `⟨x, p⟩ ≥ (1 - κ²/2) ‖x‖ ‖p‖`; `cos(2 arcsin(κ/2)) = 1 - κ²/2`; `2 arcsin(κ/2) < π/2` for `κ < √2`; (2) `⟨x, p⟩ ≤ 0` ⇒ `‖x - p‖² ‖x‖ ‖p‖ ≥ 2ρ² (‖x‖ ‖p‖ - ⟨x, p⟩)` |
| Theorem `nb:U`, Steps 2 and 3 of the proof (the passage from Theorem `loc:Mprime` to the dichotomy "an `r`-large square, or a square on a bridge") | `square_of_no_bridge_trapezoid`; `supConv`, `supConv_bdd`, `le_supConv`, `supConv_le`, `supConv_anti`, `supConv_lipschitz`, `supConv_continuous`, `supConv_le_add` | `Gap/Deduction.lean` | abstract form, see below |
| Theorem `nb:main` (no bridges, first exit continuous) | `square_of_continuous_exit` | `Gap/Deduction.lean` | with `loc:Mprime` as hypothesis: no special trapezoid on the loop of `ℓ` ⇒ the square outside the loop |
| "a rhombus with equal diagonals is a square" (end of the proof of Theorem `nb:U`, Case (ii)) | `square_of_rhombus`, `rhombus_real`, `eq_zero_of_orthogonal`, `rot_of_orthogonal_eq`, `sq_dist_eq` | `Gap/Rhombus.lean` | `|q₁q₂| = |q₂q₃| = |q₃q₄| = |q₄q₁| = b`, `|q₁q₃| = |q₂q₄|`, `q₁ ≠ q₃`, `q₂ ≠ q₄` ⇒ `q₁ = z + v`, `q₃ = z - v`, `{q₂, q₄} = {z + iv, z - iv}`, `v ≠ 0`, `b = √2 ‖v‖` |

### The abstract form of the proof of Theorem `nb:U`

`square_of_no_bridge_trapezoid` is stated for

* a compact metric space `S` (the circle of parameters);
* functions `ℓ ≤ ℓs` on `S`, `ℓ` lower semicontinuous, `ℓs` upper semicontinuous, `0 < ℓ`,
  `ℓs ≤ c < 1/2` (first exit, its bridged form `ℓ*`, `c = 277/576`);
* a compact metric space `Q` with continuous maps `x1 : Q → S`, `lam, a, b : Q → ℝ` (the closed
  set of quadruples with the distance pattern `(a, a, a, b, e, e)`, `lam = x₄ - x₁`; a special
  trapezoid is a point with `b < a`);
* `hstep1`: no point of `Q` has `b < a` and `ℓ(x₁) ≤ lam ≤ ℓs(x₁)` (Step 1 of the proof);
* `hM`, **Theorem `loc:Mprime` as a hypothesis**: for every continuous `L : S → (0, 1/2)` there
  is a point of `Q` with `b < a` and `lam = L(x₁)`, or `SqOut L` holds (`SqOut` is an arbitrary
  predicate standing for "a cyclic inscribed square not contained in the loop arc of any of its
  corners").

Conclusion: `SqOut L` for some continuous `L` with `ℓs ≤ L < 1/2`, or a point of `Q` with
`a = b` and `ℓ(x₁) ≤ lam ≤ ℓs(x₁)`. The proof is the one of the draft: the sup-convolutions
`ℓ_n(t) = sup_s (ℓs(s) - n d(s,t))` are `n`-Lipschitz, decrease, lie between `ℓs` and `c`, and
converge to `ℓs`; in Case (ii) a subsequence of the trapezoids converges, and the limit has
`ℓ(x₁) ≤ lam` by lower semicontinuity and `lam ≤ ℓs(x₁)` by the convergence.

What this leaves outside Lean in the proof of Theorem `nb:U`: Theorem `loc:Mprime` itself;
Lemma `nb:bridge` and Lemma `nb:param` (that the data `ℓ`, `ℓ*`, `Q` of a Jordan curve satisfy
the hypotheses, in particular the measure and the parametrisation); the identification of
`SqOut L`, `L ≥ ℓ`, with "`r`-large" (after which `gap_le_side_of_large` of the fifth round
applies); and, in Case (ii), that the limit quadruple is non-degenerate (`b ≥ g_r > 0`), after
which `square_of_rhombus` applies.

Still not formalised: Theorem `loc:Mprime` and the parity law (Section 10) — obstruction theory;
Lemma `nb:arc`, Lemma `nb:bridge`, Lemma `nb:limit`; the existence of the points `z_k`, the arcs
`U_k`, the measure and the parametrisation in Lemmas `nb:param`, `nb:paramk`; the link between
"angle at most 60°" in the form `⟨x - c, p - c⟩ ≥ ½ ‖x - c‖ ‖p - c‖` (`half_le_dot_sub`) and the
form `cos(2πk/24 - α) ≥ ½` used in `card_dirs_le_nine` (polar coordinates); the second half of
Proposition `str:triangle` (a triangle has no local minimum of the distance); the non-locality
statement of Theorem `str:equihub`; Theorem `door:two` (1) and (3), Corollary `door:cor`,
Remark `door:hub`; rooms and doorways (`gap_rooms.tex`); the corollaries of the floor lemma.

### What formalising showed, sixth round

No statement had to be corrected. Hypotheses that turned out to be unnecessary, and one proof
that became shorter:

- **Lemma `str:hubwall` needs no hypothesis on the wedges** beyond the distance `w` between the
  boundary rays of different wedges: not that the angles lie in `(0, π)`, not convexity, not
  disjointness of the wedges themselves. Two rays from a point carry no square whatever their
  angle (`no_square_on_two_rays`); the proof does not use "the two rays are not parallel".
- **Lemma `door:horn` is a statement about sets**, not arcs: polygonal arcs, continuity and
  connectedness play no role. What is used is listed in the table. The hypothesis "no segment
  parallel to `e` other than the first" enters only as: two points of one arc at the same
  non-zero level coincide.
- **Lemma `str:corner` / `str:ramp`**: `cos φ ≥ 0` (that is, `φ ≤ π/2`) is not used separately;
  it is implied by `b` lying on the segment. The reach argument (`isGapPair_of_corner`) holds
  for any arc from `a` to `b` inside the closed disc of radius `r` about `a` that touches the
  circle in a single point.
- **Lemma `nb:angle2` (1) holds for every `κ ≥ 0`**, and has a one-line proof by the identity
  `u² + d² - κ²ρ² - (2 - κ²) u d = (u - d)² + κ² (u d - ρ²)`; the monotonicity argument of the
  draft and the appeal to Lemma `nb:angle` (2) are not needed. (`κ < √2` is needed only for
  `θ_κ < 90°`.)
- **Lemma `nb:param`**: only *upper* bounds for the masses are used, and only that the `U_k` are
  pairwise disjoint and connected (not that their closures are disjoint) and that the arc has at
  most two frontier points.
- **Theorem `nb:U`, Steps 2–3**: no property of the circle is used (any compact metric space
  `S`), and `ℓ ≤ ℓ*` enters only through `0 < ℓ* ` and the lower bound in Case (ii).

`Axioms.lean` now lists 156 theorems; each depends only on `propext`, `Classical.choice`,
`Quot.sound`.

## Attribution

The model of a closed curve (`IsJordanParam`), the shape of the definition of a pair with two
long arcs (`IsGapPair`, compare `IsNeckPair`), the infimum definition (`gap`, compare
`neckWidth`), the description of an inscribed square by centre and half-diagonal, the small
lemma `periodic_sub_int`, and the injectivity step in `ne_of_isJordanParam` are adapted from
F. Devigili, *The bottleneck conjecture for inscribed squares* (2026),
https://github.com/fededevi/bottleneck-square-peg (CC BY 4.0): files
`InscribedSquare/Definitions/JordanCurve.lean`, `InscribedSquare/Definitions/NeckWidth.lean`,
`InscribedSquare/Proofs/NeckReduction.lean`. The overall strategy of `reduction` (squares that
do not collapse on approximating curves give a square on the limit, with approximation as a
hypothesis) is that of his `toeplitz_of_neck_bound`.

Nothing further was adapted from that repository in the second round (inradius, similarities,
three-point bound, circle, equality case).

Not taken from there: the abstract threshold; the sharp lower semicontinuity (`gap r φ - ε`,
where his `neckPair_norm_lower_bound` gives some positive bound) and its proof by nested compact
sets; attainment; existence of a pair at distance exactly `r`; the limit square with the exact
constant; the reach equivalence; the annulus lemma.

## Seventh round: the pair criterion (finite case), Lemma `nb:W`, Corollary `nb:W1`

Three further files, 20 theorems and 2 definitions (`Gap/OppositeRay.lean`, `Gap/AngleW.lean`,
`Gap/Pair.lean`); `Axioms.lean` now lists 176 theorems, all with
`[propext, Classical.choice, Quot.sound]`. Draft: `gap_nobottle.tex`, Section 9.8.

| Draft | Lean name | File | Statement |
|---|---|---|---|
| Corollary `nb:W1` (1), the geometric step | `dist_of_opposite_ray`, `two_rho_le_dist_of_opposite_ray`, `misses_opposite_ray` | `Gap/OppositeRay.lean` | `x - c = -t (p - c)`, `t ≥ 0` ⇒ `|x - p| = |x - c| + |p - c|`; with `|p - c|, |x - c| ≥ ρ` this is `≥ 2ρ`; a set of points at distance `≥ ρ` from `c` inside the closed disc of radius `r < 2ρ` about `p` misses the ray from `c` opposite to `p` |
| Lemma `nb:W`, given the continuous angle | `no_pair_cover_of_angle`; `angle_sum_ne_two_pi`, `abs_lt_pi_of_avoid`, `abs_angle_lt_pi`, `arcs_of_cover` | `Gap/AngleW.lean` | `θ : ℝ → ℝ` continuous with `θ(s+1) = θ(s) + 2π`; arcs `[s, s+ls]`, `[t, t+lt]` of `ℝ/ℤ` with `s ≤ t < s+1`, `0 ≤ ls < 1`, `lt < 1`, on each of which `cos(θ(u) - θ(start)) ≠ -1`: the two arcs do not cover the circle. Steps: a covering pair contains the arcs `s → t` and `t → s+1`; the angle stays within `π` of its initial value (intermediate value theorem); two changes of absolute value `< π` do not add up to `2π` |
| Theorem `nb:pair`, (ii) ⇒ (i) for finitely many arcs: the claim "`max_x d_w(x) > 1/2` for every `w`" | `exists_depth_gt_half`; for arcs `parc_helly`, `parc_end`, `PArc_window`, `right_notMem_PArc`, `isOpen_PArc`, `PArc_add_int` | `Gap/Pair.lean` | abstractly: a finite family of sets with Helly's property off every point and the end-point property has, for every probability vector `w`, a point in sets of total weight `> 1/2`; open arcs of `ℝ/ℤ` (`PArc a b`, `0 < b - a ≤ 1`), any two of which meet, have both properties |
| Theorem `nb:pair`, (ii) ⇒ (i) for finitely many arcs: the minimax step | `exists_weights_of_depth` | `Gap/Pair.lean` | if for every probability vector `w` some point has depth `> 1/2`, there are finitely many points with weights of sum `1` giving every set mass `> 1/2` (Hahn–Banach separation of the open orthant `{u_k > 1/2}` from the convex hull of the pay-off vectors) |
| Theorem `nb:pair`, (ii) ⇒ (i) for finitely many arcs: the measure | `pair_criterion_finite`, `pair_criterion_finite_closed` | `Gap/Pair.lean` | finitely many open arcs of `ℝ/ℤ`, none longer than the circle, any two of which meet: a finitely supported probability measure gives each mass `> 1/2`, hence each complementary closed arc mass `< 1/2` |
| Theorem `nb:pair`, (i) ⇒ (ii) | `not_both_gt_half` (weights), `not_both_lt_half_of_cover` (probability measures) | `Gap/Pair.lean` | two disjoint sets cannot both have mass `> 1/2`; two sets that cover the space cannot both have measure `< 1/2` |

Not formalised in this round:

* Theorem `nb:pair`: the last step of the finite case (spreading the atoms over cells and mixing
  with Lebesgue measure to get an atomless measure of full support, i.e. a parametrisation), and
  the general case (lower semicontinuity of the uncovered measure, compactness, reduction to
  finitely many enlarged arcs).
* Lemma `nb:W`: the existence of a continuous angle along a Jordan curve seen from an inside
  point, and that its total change is `2π` (winding number one); "the ray meets `J`".
* Corollary `nb:W1` (2)–(4); Remark `nb:cover` (the example with two spikes).

Remarks on the proofs (no statement of the draft had to be changed):

* the formal proof of the finite case does not use cells: the depth is compared at points of the
  circle, and the sentence "a cut point that lies in `C_k` has both neighbouring cells in `C_k`"
  is not needed; the atoms of the measure are points;
* the minimax theorem is replaced by one application of the separation theorem, and the
  attainment of the minimum over `w` is not needed;
* in `misses_opposite_ray` the point `c` need not be an incentre: any point at distance at least
  `ρ` from `p` and from the points of the arc works; the origin of the ray is excluded as well.

## Eighth round: the counting skeleton, signs and states, abstract models, the hub families

Seven further files, 232 theorems (`Gap/Skeleton.lean`, `Gap/SkeletonSigns.lean`,
`Gap/HubHData.lean`, `Gap/HubH.lean`, `Gap/HubPData.lean`, `Gap/HubP.lean`, `Gap/Small8.lean`);
`Axioms.lean` now lists 408 theorems; the new ones print `[propext, Classical.choice, Quot.sound]`
(two print `[propext]` only). `HubHData.lean` and `HubPData.lean` are generated by
`code/rust/src/bin/leangen.rs` from the data files of the public repository
(`leangen <data> <m0> <prefix> <module>`); 198 of the 232 theorems are in these two files.

### The counting skeleton (`gap_winding.tex`, `gap_counter.tex`; no geometry)

Model: a type `E` of ends of the curve of special trapezoids, `p : E → E` (the other end of the
arc), `lab : Sq → Fin 4 → E` (labelled squares; other ends are top ends), `small`, `W` (parity of
the winding number), `sweeps`, `sign`, `state`.

| Draft | Lean name | Hypotheses actually used |
|---|---|---|
| Theorem on arcs from small labellings | `partner_of_small_noSweep` | `p e ≠ e`; `W = 0` at a small labelling, `1` at the other three, `1` at top ends; `W` constant along an arc that does not sweep. Not used: `p ∘ p = id`, injectivity of `lab`, uniqueness of the small labelling |
| "at most one small labelling" | `small_unique_of_W` | follows from the two statements on `W`; it is not an independent hypothesis |
| ends of a compact 1-manifold | `even_card_of_invol`, `region_parity`, `region_parity_zmod` | `p` an involution without fixed points |
| the count `|S| = 2·pairs + β + ℓ` | `card_smallEnds`, `card_smallEnds_split`, `bad_iff` | involution; `lab` injective; uniqueness. No `W`, no sweeping |
| number of large squares mod 2 | `card_large_parity`: `#large ≡ N + β + ℓ` | the same |
| exact form | `odd_bad_of_no_large` | the same, and `N` odd |
| what suffices | `exists_large_of_even`: `N` odd and `β + ℓ` even ⇒ a large square | the same |
| Corollary | `exists_large_of_noSweep` | all of the above |
| signed region law, signed top ends | `signed_region`, `sum_sign_eq_zero`, `sum_sign_square`, `sum_sign_top` | `sign (p e) = - sign e`; alternation round a square; `lab` injective |
| a large square exists iff some labelled end is free | `large_iff_free` | only: `(Q, j)` is in state `k` iff the labelling `j - k` is small |
| law of state `k` | `state_law` | involution |
| models | `countermodel_small`, `countermodel_top`, `model_fifteen` | by `decide` |

The marked-family form (a family `S` of labelled squares, at most one per square) is the same
theorem: nothing in the proofs uses what "small" means, so `small` may be read as `S`.

**What the skeleton cannot prove.** `countermodel_small` is an instance with one square, four
ends and two arcs (the small labelling joined to another labelling of the same square, by an arc
that sweeps), `countermodel_top` one with one square, eight ends and four arcs (each labelling
joined to a top end). In both, every hypothesis above holds, including the signs (partner flips
the sign, the sign alternates round the square), the states (the four ends of the square in the
four states, top ends free, `W = 0` exactly in state 1) and `N` odd, and no square is large. So
an input that is not in the skeleton is needed: something that prevents the arc from the small
labelling from sweeping, or bounds `β + ℓ` modulo 2.

### The hub families (`gap_hubs.tex`)

| Draft | Lean name | Statement |
|---|---|---|
| Lemma (two far points) | `gapPair_of_two_far`, `gapPair_of_two_far_pi` | `3ρ² ≤ A` (or `πρ² ≤ A`) and a point with `3|x - φ s|² > A` on each arc ⇒ gap pair for `ρ`; `ρ ≥ 0` is not needed |
| `H(m)` simple, every real `m ≥ 28` | `hH_turn_i` (16), `hH_sep_i_j` (104) | no corner straight; every pair of non-adjacent sides passes the separation test |
| area of `H(m)` | `hH_area`, `hH_area_pos` | shoelace sum `= 7648 - 412m + 255m²`, positive |
| the square of `H(m)` | `hH_square`, `hH_on_sides` | the four printed points form a square of side² `3988088116/2405601`; they lie strictly inside the sides `0, 6, 11, 11` in order, for `m ≥ 28` |
| far vertices | `hH_far` | the ten inequalities `3|v - a|² > Area` used for the four corners |
| `P(m)` simple, every real `m ≥ 6` | `hP_turn_i` (13), `hP_sep_i_j` (65) | as for `H(m)` |
| area of `P(m)` | `hP_area`, `hP_area_pos` | `117 + 127m + 252m²` |

All of what the eighth round left open here is proved in the ninth round, below.

### Small facts (`Gap/Small8.lean`)

`tangent_poly`, `tangentDisc_lt` (`b < 2 r_T`), `not_mem_two_discs`, `collapse_line`.

## Ninth round: `H(m)` and `P(m)` with no hypothesis

The eighth round proved the polynomial facts for the hub families and left three statements
outside Lean: (A1) the separation tests make the polygon a Jordan curve, (A2) the area bound
`πρ² ≤ Area` for its inradius, (A3) the named far vertices lie on the two arcs. All three are
now removed, for both families. The final theorems have the single hypothesis on `m`.

```lean
theorem hH_main (m : ℝ) (hm : 28 ≤ m) :
    IsJordanParam (hHcurve m) ∧ IsInscribedSquare (hHcurve m) hHz hHw ∧
    ∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hHcurve m s₀ = hHz + hHw ∧ hHcurve m s₁ = hHz + Complex.I * hHw ∧
        hHcurve m s₂ = hHz - hHw ∧ hHcurve m s₃ = hHz - Complex.I * hHw) ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₀ s₁ ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₁ s₂ ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₃ (s₀ + 1)

theorem hP_main (m : ℝ) (hm : 6 ≤ m) :
    IsJordanParam (hPcurve m) ∧ hPw m ≠ 0 ∧ IsInscribedSquare (hPcurve m) (hPz m) (hPw m) ∧
    ∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hPcurve m s₀ = hPz m + hPw m ∧ hPcurve m s₁ = hPz m + Complex.I * hPw m ∧
        hPcurve m s₂ = hPz m - hPw m ∧ hPcurve m s₃ = hPz m - Complex.I * hPw m) ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₀ s₃ ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₁ (s₀ + 1) ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₂ (s₁ + 1)
```

| Step | Lean name | Statement |
|---|---|---|
| a polygon as a closed curve | `polyParam`, `polyParam_continuous`, `polyParam_periodic`, `polyParam_eval`, `polyParam_vertex` (`Gap/Polygon.lean`) | `polyParam n v` is continuous of period 1; on `[i/n, (i+1)/n]` it runs along side `i` |
| (A2) replaced | `inradius_le_half_height` | a closed curve in the strip `lo ≤ Im ≤ hi` has inradius at most `(hi - lo)/2`; from `exists_mem_ray` (the rays up and down from an inside point meet the curve), with no Jordan curve theorem and no area |
| (A3) | `gapPair_of_far` | a parameter in each of `[s, t]`, `[t, s+1]` at distance `≥ R ≥ ρ` from `φ s` gives a gap pair for `ρ`; "the vertex lies on the arc" is `k/n ∈ [s, t]` |
| (A1) | `polyParam_injOn`, `seg_ne_of_sepTest`, `seg_ne_of_turn`, `ne_of_turn` (`Gap/PolygonSimple.lean`) | consecutive corners distinct and the half-open sides pairwise disjoint ⇒ injective on `[0, 1)`; a pair of sides that passes the separation test is disjoint; two consecutive sides at a corner that is not straight meet only in the corner |
| `H(m)` is a Jordan curve | `hHcurve_injOn`, `hH_jordan` (`Gap/HubHSimple.lean`, generated) | from the 120 sign lemmas `hH_turn_i`, `hH_sep_i_j` |
| inradius of `H(m)` | `hH_inradius_le` | `ρ ≤ 7m + 9/2` |
| corners on the curve | `hH_corner_0 … 3` | the printed corners are the points at the parameters `hHs0 m < hHs1 < hHs2 < hHs3` |
| non-local | `hH_nonlocal`, `hH_main` | far corners 4, 14 (from `a₀`), 9, 4 (from `a₁`), 14, 4 (from `a₃`), each at distance `≥ 7m + 9/2` |
| `P(m)` is a Jordan curve | `hPcurve_injOn`, `hP_jordan` (`Gap/HubPSimple.lean`, generated) | from the 78 sign lemmas |
| the square of `P(m)` | `hPD_sign`, `hPpk_mem`, `hP_square` (`Gap/HubPSquare.lean`, generated) | the corner on side `e_k` (sides 1, 5, 8, 10) has parameter `hPN k m / hPD m`, with `hPD m < 0` and `0 < hPp k m < 1` for `m ≥ 6`; `b₂ - b₁ = i (b₁ - b₀)`, `b₃ - b₂ = i (b₂ - b₁)` |
| inradius of `P(m)` | `hP_inradius_le` | `ρ ≤ (14m - 1)/2` |
| far corners | `hP_dist_k_v` | corners 7, 12 (from `b₀`), 12, 3 (from `b₁`), 0, 7 (from `b₂`) at distance `≥ (14m - 1)/2` |
| non-local | `hP_nonlocal`, `hPw_ne`, `hP_main` (`Gap/HubPCurve.lean`) | as displayed |

The generated files come from `leangen` (`code/rust/src/bin/leangen.rs`), modes `simple`
and `square`:

```
leangen <polygon data> 28 hH HubHSimple simple HubHData
leangen <polygon data> 6  hP HubPSimple simple HubPData
leangen <polygon data> 6  hP HubPSquare square HubPSimple 1,5,8,10 0:7,0:12,1:12,1:3,2:0,2:7
```

### What formalising showed, ninth round

* The area is not needed. Half the height bounds the inradius and is enough for all six far
  corners of each family; the proof needs only that a ray from an inside point meets the curve.
  The conclusion in Lean is `reach ≥ ρ` (a gap pair for the inradius), not the paper's
  `reach > √(Area/3) > ρ`.
* For `P(m)` the far corner must be chosen with care at `m = 6`: corner 7 is closer to the
  square's corner on side 5 than half the height there, so corner 12 is used on that arc.
* `IsJordanParam` is injectivity on `[0, 1)` of a continuous map of period 1. That the
  complement of such a curve has exactly one bounded component is not used anywhere.

`Axioms.lean` now lists 486 theorems; every one depends on at most `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, no `axiom`.

## Tenth round: the two theorems of `gap_hubs.tex` in the paper's form

The ninth round ended at "three gap pairs for the inradius". Four differences from the printed
theorems were left: (1) the conclusion `S ≥ g` was not drawn; (2) `reach ≥ ρ` instead of
`reach > ρ`; (3) for `P(m)` other far corners than the paper's; (4) the side numbers were in
separate lemmas. All four are closed. New files: `Gap/StrictReach.lean` (general),
`Gap/HubHFinal.lean`, `Gap/HubPFinal.lean`.

```lean
theorem hH_final (m : ℝ) (hm : 28 ≤ m) :
    IsJordanParam (hHcurve m) ∧
    IsInscribedSquare (hHcurve m) hHz hHw ∧
    Real.sqrt 2 * ‖hHw‖ = Real.sqrt (3988088116 / 2405601) ∧
    ((∃ t : ℝ, 0 < t ∧ t < 1 ∧ hHa0.1 = hHx0 m + t * (hHx1 m - hHx0 m) ∧
        hHa0.2 = hHy0 m + t * (hHy1 m - hHy0 m)) ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ hHa1.1 = hHx6 m + t * (hHx7 m - hHx6 m) ∧
        hHa1.2 = hHy6 m + t * (hHy7 m - hHy6 m)) ∧
      (∃ t u : ℝ, 0 < t ∧ t < u ∧ u < 1 ∧
        hHa2.1 = hHx11 m + t * (hHx12 m - hHx11 m) ∧
        hHa2.2 = hHy11 m + t * (hHy12 m - hHy11 m) ∧
        hHa3.1 = hHx11 m + u * (hHx12 m - hHx11 m) ∧
        hHa3.2 = hHy11 m + u * (hHy12 m - hHy11 m))) ∧
    (∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hHcurve m s₀ = cz hHa0 ∧ hHcurve m s₁ = cz hHa1 ∧
        hHcurve m s₂ = cz hHa2 ∧ hHcurve m s₃ = cz hHa3) ∧
      (cz hHa0 = hHz + hHw ∧ cz hHa1 = hHz + Complex.I * hHw ∧
        cz hHa2 = hHz - hHw ∧ cz hHa3 = hHz - Complex.I * hHw) ∧
      IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) s₀ s₁ ∧
      IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) s₁ s₂ ∧
      IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) s₃ (s₀ + 1)) ∧
    gap (inradius (hHcurve m)) (hHcurve m) ≤ Real.sqrt (3988088116 / 2405601) ∧
    Real.sqrt (3988088116 / 2405601) ≤ supSide (hHcurve m)

theorem hP_final (m : ℝ) (hm : 6 ≤ m) :
    IsJordanParam (hPcurve m) ∧
    hPw m ≠ 0 ∧
    IsInscribedSquare (hPcurve m) (hPz m) (hPw m) ∧
    (∃ t₀ t₁ t₂ t₃ : ℝ, (0 < t₀ ∧ t₀ < 1) ∧ (0 < t₁ ∧ t₁ < 1) ∧ (0 < t₂ ∧ t₂ < 1) ∧
      (0 < t₃ ∧ t₃ < 1) ∧
      hPz m + hPw m = ((1 - t₀ : ℝ) : ℂ) * hPv m 1 + ((t₀ : ℝ) : ℂ) * hPv m 2 ∧
      hPz m + Complex.I * hPw m = ((1 - t₁ : ℝ) : ℂ) * hPv m 5 + ((t₁ : ℝ) : ℂ) * hPv m 6 ∧
      hPz m - hPw m = ((1 - t₂ : ℝ) : ℂ) * hPv m 8 + ((t₂ : ℝ) : ℂ) * hPv m 9 ∧
      hPz m - Complex.I * hPw m = ((1 - t₃ : ℝ) : ℂ) * hPv m 10 + ((t₃ : ℝ) : ℂ) * hPv m 11) ∧
    (∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hPcurve m s₀ = hPz m + hPw m ∧ hPcurve m s₁ = hPz m + Complex.I * hPw m ∧
        hPcurve m s₂ = hPz m - hPw m ∧ hPcurve m s₃ = hPz m - Complex.I * hPw m) ∧
      IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) s₁ (s₀ + 1) ∧
      IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) s₂ (s₁ + 1) ∧
      IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) s₃ (s₀ + 1)) ∧
    gap (inradius (hPcurve m)) (hPcurve m) ≤ Real.sqrt 2 * ‖hPw m‖ ∧
    Real.sqrt 2 * ‖hPw m‖ ≤ supSide (hPcurve m)
```

Reading the statements: `gap (inradius φ) φ` is the paper's `g(J)`, the infimum of `|φ s - φ t|`
over the pairs with `reach ≥ ρ`. `supSide φ` is the paper's `S(J)`, the supremum of the sides
`√2 ‖w‖` of the inscribed squares (corners in any order), `0` if there is none.
`IsStrictGapPair r φ s t` means `s < t < s + 1` and each of the arcs `[s, t]`, `[t, s + 1]`
contains a parameter at distance more than `r` from `φ s`; for a continuous curve this is
`r < reach φ s t` (`isStrictGapPair_iff_lt_reach`). `hHv m i`, `hPv m i` are the corners of the
polygons, `hHx i`, `hHy i` their coordinates.

| Step | Lean name | Statement |
|---|---|---|
| strict reach | `IsStrictGapPair`, `lt_arcMax_iff`, `isStrictGapPair_iff_lt_reach`, `IsStrictGapPair.isGapPair`, `strictGapPair_of_far`, `lt_norm_of_sq_lt` | the strict form of a gap pair is `r < reach`; it implies the gap pair; two far parameters at distance `> R ≥ ρ` give it |
| `S(J)` | `supSide`, `supSide_bddAbove`, `le_supSide`, `gap_le_supSide` | the sides of the inscribed squares of a continuous closed curve are bounded; a gap pair of neighbouring corners of an inscribed square gives `g ≤ side ≤ S` |
| Lemma `hub:far` (2) | `strictGapPair_of_far_area` | `3ρ² < A` and a parameter on each arc with `3|φ u - φ s|² > A` give `reach > ρ` |
| Lemma `hub:far` (1), half | `ball_subset_inside`, `pi_mul_inradius_sq_le`, `three_mul_inradius_sq_lt` | the disc of radius `dist(c, J)` round an inside point consists of inside points; so `πρ² ≤ A` and `3ρ² < A` whenever the set of inside points has Lebesgue measure at most `A` |
| `H(m)`, strict, paper's far corners | `hH_far_strict`, `hH_strict` | corners 4, 0 (from `a₀`), 9, 0 (from `a₁`), 14, 4 (from `a₃`) are at distance `> 7m + 9/2 ≥ ρ` |
| `H(m)`, the program's ten inequalities | `hH_far_norm` (from `hH_far`) | `3|v - a|² > Area` for the corners of the curve |
| `H(m)`, the paper's route | `hH_paper_route`, `hH_paper_route'` | all six ordered pairs of the program are strict gap pairs if `3ρ² < Area`, or if the inside has measure at most the shoelace area |
| `H(m)`, the end | `hH_side`, `hH_gap_le_side`, `hH_gap_le_supSide`, `hH_final` | side `= √(3988088116/2405601)`; `g ≤ side ≤ S` |
| `P(m)`, strict, paper's far corners | `hP_nsq_k`, `hP_hpoly_k_v`, `hP_sdist_k_v`, `hP_strict` | corners 0, 3 (from `b₁`), 0, 6 (from `b₂`), 12, 3 (from `b₃`) are at distance `> (14m - 1)/2 ≥ ρ`, for every `m ≥ 6` |
| `P(m)`, the program's eight inequalities | `hP_apoly_k_v`, `hP_adist_k_v` | `3|v - b_k|² > Area`: the six above and 12, 6 from `b₀` |
| `P(m)`, the paper's route | `hP_paper_route`, `hP_paper_route'` | the four ordered pairs of the program are strict gap pairs if `3ρ² < Area`, or if the inside has measure at most the shoelace area |
| `P(m)`, the end | `hP_side`, `hP_gap_le_side`, `hP_gap_le_supSide`, `hP_final` | `g ≤ side = √2‖w‖ ≤ S` |

### What is and is not machine-checked, tenth round

* `hH_final` and `hP_final` have no hypothesis except the bound on `m`. They use the bound
  `ρ ≤ half the height`, not the area.
* The paper's own route, `reach > √(Area/3) > ρ`, is checked up to ONE fact that is not in Lean:
  that the set of inside points of the polygon has Lebesgue measure at most the shoelace sum
  (`hHarea2 m / 2`, `hParea2 m / 2`). It is the hypothesis `hV` of `hH_paper_route'` and
  `hP_paper_route'`. Everything else on that route is proved: the disc round an inside point,
  `πρ² ≤ A`, `3ρ² < A`, all the far-corner inequalities of the program, the positions of the far
  corners on the arcs. Mathlib has no area formula for polygons and no Jordan curve theorem, so
  the missing fact was not attempted beyond this reduction.
* With the height bound the paper's far corners work for every `m` in the range, in both
  families, for the three pairs of the printed theorems. The earlier remark that `P(m)` needs
  other corners at `m = 6` concerned corner 7, which the paper does not use. One of the
  program's eight pairs for `P(m)` does not pass the height bound: corner 6 seen from `b₀`
  (the fourth ordered pair, `(b₀, b₃)`), whose distance is less than half the height for large
  `m` (numerically from about `m = 43.1`); it passes the area test (`hP_adist_0_6`). The pair
  `(b₃, b₀)` of the same two corners passes both.
* The printed theorem for `P(m)` gives no coordinates of the square; in Lean the corners are
  `hPz m ± hPw m`, `hPz m ± i hPw m`, rational functions of `m` (`hPb k m`).

`Axioms.lean` now lists 548 theorems; every one depends on at most `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, no `axiom`. Last run:
`Build completed successfully (8970 jobs)`.

## Eleventh round: the area identity, three points in a disc, transfer, heights, triangle moves

Elementary lemmas of the newer sections (`gap_action.tex`, `gap_failure.tex`, `gap_door.tex`,
Lemma `nb:half` of `gap_nobottle.tex`). None needs the Jordan curve theorem. New files:
`Gap/AreaIdentity.lean`, `Gap/ThreePoints.lean`, `Gap/Transfer.lean`.

### The model for a room and a door

Two closed curves `φ` (the paper's `M = W ∪ c`) and `ψ` (the paper's `P = W ∪ α`, or `W ∪ c'`)
of period 1 that agree on a parameter interval `[a, b]`. The walls `W` are the common image of
`[a, b]`; the closings are the images of `[b, a + 1]`. A cyclic inscribed square is given with
its parameters, as in `hH_final` and `hP_final`:

```lean
def IsCyclicSquareAt (φ : ℝ → ℂ) (z w : ℂ) (s₀ s₁ s₂ s₃ : ℝ) : Prop :=
  (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
    φ s₀ = z + w ∧ φ s₁ = z + Complex.I * w ∧ φ s₂ = z - w ∧ φ s₃ = z - Complex.I * w
```

The arc `T_i` of the paper (from `p_i` through the other three corners to `p_{i-1}`) is the
parameter interval `[s_i, s_{i-1} + 1]`, and `[s₀, s₃]` for `i = 0`. `IsLargeFwd r φ s₀ s₁ s₂ s₃`
says that each `T_i` contains a parameter at distance at least `r` from `φ s_i` (the paper's
`r`-large); `IsLargeBwd` is the same measured from the last point `p_{i-1}` of `T_i` (the other
direction along the curve). The heights are `arcMax φ s' x y` of `Gap/Reach.lean`, the largest
distance from `φ s'` on the parameter arc `[x, y]`.

### Statements

| Paper | Lean name | How the Lean statement differs from the printed one |
|---|---|---|
| Prop. `area:lobe` (1) (`gap_action.tex`) | `lobe_alternating`, `lobe_identity` | none in substance. `lobe_alternating`: for all `z, w, z', w'`, `∑_{k<4} (-1)^k (p_k × p_k')/2 = 0` with `p_k = z + i^k w`, `p_k' = z' + i^k w'`. `lobe_identity`: for `z, w : ℝ → ℂ` differentiable at `t`, `∑ (-1)^k (x_k y_k' - y_k x_k')/2 = 0` at `t`, with `deriv`. Parts (2), (3), (4) are not formalised (they need `Â`, the area of a polygon and the Jordan curve theorem) |
| Tao's form, quoted before Prop. `area:lobe` | `tao_alternating`, `tao_identity` | the paper prints no formula ("the change of a function of the side vector"). Lean: `∑ (-1)^k y_k x_k' = 2 (w_x w_y)'`, pointwise in `t`; the function is `2 w_x w_y`. It is not integrated along a path |
| Lemma `fail:T` (`gap_failure.tex`) | `three_points_sq`, `three_points_in_disc`, `three_points_in_disc_eq` | same statement, in `ℂ`. No sign condition on `g` is needed. The case of equality is `three_points_in_disc_eq`: if `R = g/√3` then the three distances are `g` and the three points are at distance `R` from the centre. The proof is not the paper's: instead of the angle at the centre it uses `∑|p_i - p_j|² = 3∑|p_i - x|² - |∑(p_i - x)|²` |
| Thm. `one:transfer` (1), square and order (`gap_door.tex`) | `IsCyclicSquareAt.transfer`, `isCyclicSquareAt_iff_of_agree`, `cyclic_transfer_of_mem_arc` | the common arc is given by a common parametrisation on `[a, b]`. First two: the four parameters are in `[a, b]`; then the same parameters give a cyclic square of the other curve. Third: `φ` periodic and injective on `[0, 1)`, `b < a + 1`, a cyclic square of `φ` with ANY parameters whose four corners are in `φ '' [a, b]`; then there are parameters in `[a, b]` at which it is cyclic in `φ` and in `ψ`, with `w` replaced by `i^j w` (the same square, corners renumbered cyclically). "Cyclic" is only the counter-clockwise order `z + w, z + iw, z - w, z - iw`; the reversed order is the same statement for the conjugate labelling and is not stated separately. That a NON-cyclic square stays non-cyclic is not stated |
| Thm. `one:transfer` (1), largeness | `transfer_large` | as printed, with `r` any real number (the paper has `r = ρ(P)`): side `√2‖w‖ ≥ r/√2` gives `r`-large in `ψ` in both directions. Needs only that `ψ` has period 1 |
| Thm. `one:transfer` (2), (3) | not formalised | (2) depends on Theorem `nb:main`; (3) is (1) read for every closing |
| Lemma `nb:half` (`gap_nobottle.tex`) | `large_of_side_ge` | as printed (first sentence), for a curve of period 1; the side is `√2‖w‖`, the hypothesis `r/√2 ≤ √2‖w‖`. It was not in Lean before |
| Lemma `one:grow` (`gap_door.tex`) | `exists_far_of_mem_convexHull`, `far_transfer`, `arcMax_le_of_hull`, `arcMax_eq_of_agree`, `heights_grow` | the hypothesis "`c` is contained in the convex hull of `c'`" is `φ '' [b, a+1] ⊆ convexHull (ψ '' [b, a+1])`. That the closings meet `W` only in `p, q` and that they are arcs is not used and not assumed. `heights_grow`: the square is cyclic in `ψ`; the height of the arc inside the walls is equal in both curves, the other three are `≤`; for both directions. Continuity of both curves is assumed for the `arcMax` form (to have a maximum); `far_transfer` is the pointwise form without continuity |
| Thm. `one:lossless`, first sentence | `IsLargeFwd.transfer`, `IsLargeBwd.transfer` | "`μ_M(Q) ≥ r` implies `μ_P(Q) ≥ r`" in the form "`r`-large in `φ` implies `r`-large in `ψ`", each direction separately, corners at parameters in `[a, b]`. The lid is any closing that lies in the convex hull of the other closing. The sentence on `ε ρ(M)`-large and the consequence for a polygon with the fewest vertices are not formalised (they need `ρ(M) ≥ ρ(P)`, Emch's theorem, Theorem `cls:convex`) |
| Prop. `one:absorb`, analytic core | `dist_le_max_of_mem_triangle`, `path_subset_triangle`, `triangle_move_far`, `triangle_move_sSup` | not the proposition, only its core: for `x'` in the closed triangle `a b x` (`convexHull {a, b, x}`), the largest distance from a fixed `y` over the path `a - x' - b` is at most that over the path `a - x - b`. The triangle move itself (`N_s`, simplicity, the inradius) is not formalised; the proposition follows from this core with `far_transfer` and the monotonicity of the inradius |
| Prop. `one:rigid`, first step of the proof | `two_mul_le_dist_of_mem_segment`, `two_mul_le_dist_of_far`, `two_mul_le_dist_of_infDist` | only the step "`c` on a closed side `[p, q]` with `p, q` at distance `≥ ρ` from `c` gives `\|p - q\| ≥ 2ρ`". The connectedness argument in `t` is not formalised |
| Lemma `act:A` (ii) | SKIPPED | the statement bounds a signed swept area by a winding bound times `π h²`. It needs the winding number of a closed curve as a function on the plane and its integral over the plane (the area formula with multiplicity). That is measure theory and degree theory, not an elementary lemma; no formulation avoiding it was found, and it was not attempted |

Auxiliary: `sqCorner`, `cross` (definitions), `hasDerivAt_sqCorner`, `hasDerivAt_sqCorner_re`,
`hasDerivAt_sqCorner_im`, `IsCyclicSquareAt.isInscribedSquare`, `exists_int_shift` (two
parameters of the same point of a Jordan curve differ by an integer).

### What formalising showed, eleventh round

* Lemma `one:grow` uses neither that the closings are arcs nor that they meet the walls only at
  the ends: the hull condition alone gives the inequality of heights. The lower bound
  `b ≤ a + 1` is not used in the pointwise form either.
* Lemma `fail:T` needs no case distinction (a point at the centre) with the centroid identity.
* In Theorem `one:transfer` (1) the cyclic order transfers by a renumbering: if the parameters
  of the corners are moved into the interval of the walls, the order `s₀ < s₁ < s₂ < s₃` becomes
  one of its four cyclic rotations. This is the paper's "up to reversal, depends only on that
  order", made explicit; the proof is a case distinction on four integers.

`Axioms.lean` now lists 579 theorems (548 before; 31 new, and 5 new definitions that carry no
proof); every one depends on at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no
`axiom`. Last run: `Build completed successfully (8973 jobs)`.
