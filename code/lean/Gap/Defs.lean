import Mathlib

/-!
# The gap of a closed curve: definitions

Formalisation of the definitions of the draft "A gap that is positive for every Jordan curve"
(`paper/gap.tex`).

The model of a closed curve (a map `ℝ → ℂ` that is continuous, has period 1 and is injective on
`[0, 1)`) and the shape of the definition of a pair with two "long" arcs follow
F. Devigili, *The bottleneck conjecture for inscribed squares* (2026),
https://github.com/fededevi/bottleneck-square-peg (CC BY 4.0), files
`InscribedSquare/Definitions/JordanCurve.lean` (`IsJordanParam`) and
`InscribedSquare/Definitions/NeckWidth.lean` (`IsNeckPair`, `neckWidth`).  The difference is the
threshold: there it is `α * diam (range φ)`, here it is an arbitrary real number `r` (in the
draft, the inradius).
-/

namespace Gap

/-- `φ` parametrises a Jordan curve: continuous, of period 1, injective on `[0, 1)`.
(Same definition as `InscribedSquare.IsJordanParam` of Devigili.) -/
def IsJordanParam (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧ Function.Periodic φ 1 ∧ Set.InjOn φ (Set.Ico 0 1)

/-- The parameters `s < t < s + 1` are a *gap pair* of `φ` for the threshold `r`: each of the two
parameter arcs `[s, t]` and `[t, s + 1]` contains a parameter `u` with `r ≤ ‖φ u - φ s‖`.
In the notation of the draft: `reach (φ s, φ t) ≥ r`. -/
def IsGapPair (r : ℝ) (φ : ℝ → ℂ) (s t : ℝ) : Prop :=
  s < t ∧ t < s + 1 ∧ (∃ u ∈ Set.Icc s t, r ≤ ‖φ u - φ s‖) ∧
    ∃ u ∈ Set.Icc t (s + 1), r ≤ ‖φ u - φ s‖

/-- The gap `g_r` of the closed curve `φ` for the threshold `r`: the infimum of `‖φ s - φ t‖`
over the gap pairs.  (Mathlib convention: the infimum of the empty set is `0`.) -/
noncomputable def gap (r : ℝ) (φ : ℝ → ℂ) : ℝ :=
  sInf {d | ∃ s t, IsGapPair r φ s t ∧ d = ‖φ s - φ t‖}

/-- The four points `z + w`, `z + i w`, `z - w`, `z - i w` (the corners of the square with centre
`z` and half-diagonal `w`, of side `√2 ‖w‖`) lie on the curve. -/
def IsInscribedSquare (φ : ℝ → ℂ) (z w : ℂ) : Prop :=
  z + w ∈ Set.range φ ∧ z + Complex.I * w ∈ Set.range φ ∧
    z - w ∈ Set.range φ ∧ z - Complex.I * w ∈ Set.range φ

end Gap
