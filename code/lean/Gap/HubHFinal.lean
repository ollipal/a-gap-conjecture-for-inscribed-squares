import Gap.HubHCurve
import Gap.StrictReach
import Gap.Hubs

/-!
# `H(m)`: the theorem of `gap_hubs.tex`, line by line

Tenth round.  For every real `m ≥ 28`:

* `hH_far_strict`: the far corners named by the paper and by the program `hubproof` (4 and 0
  from `a₀`, 9 and 0 from `a₁`, 14 and 4 from `a₃`) are at distance **more** than `7m + 9/2`,
  half the height of the polygon, from the corner of the square.
* `hH_strict`: the three pairs of neighbouring corners are strict gap pairs for the inradius:
  `reach > ρ`.
* `hH_far_norm`: the ten inequalities `3 |v - a|² > Area` of the program, for the curve.
* `hH_paper_route`: under the single hypothesis `3 ρ² < Area` the six ordered pairs of the
  program are strict gap pairs, with the program's far corners; `hH_paper_route'`: the same
  from the hypothesis that the inside of the polygon has Lebesgue measure at most its shoelace
  area.
* `hH_side`, `hH_gap_le_side`, `hH_gap_le_supSide`: the side of the square is
  `√(3988088116/2405601)` and `g ≤ side ≤ S`.
* `hH_final`: everything in one statement.
-/

set_option linter.unnecessarySeqFocus false

open Set MeasureTheory

namespace Gap

/-- The six far-corner inequalities of the paper, strictly, against half the height. -/
lemma hH_far_strict (m : ℝ) (hm : 28 ≤ m) :
    (7 * m + 9 / 2 < ‖hHv m 4 - cz hHa0‖ ∧ 7 * m + 9 / 2 < ‖hHv m 0 - cz hHa0‖) ∧
    (7 * m + 9 / 2 < ‖hHv m 9 - cz hHa1‖ ∧ 7 * m + 9 / 2 < ‖hHv m 0 - cz hHa1‖) ∧
    (7 * m + 9 / 2 < ‖hHv m 14 - cz hHa3‖ ∧ 7 * m + 9 / 2 < ‖hHv m 4 - cz hHa3‖) := by
  have ht : 0 ≤ m - 28 := by linarith
  have ht2 := mul_nonneg ht ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · apply lt_norm_of_sq_lt
    simp only [hHv, cz, hHa0, hHa1, hHa3, Complex.sub_re, Complex.sub_im, hHx0, hHy0, hHx4, hHy4,
      hHx9, hHy9, hHx14, hHy14]
    nlinarith [ht, ht2]

/-- **The square of `H(m)` is non-local, strictly**: the pairs of neighbouring corners
`(a₀, a₁)`, `(a₁, a₂)`, `(a₃, a₀)` are strict gap pairs for the inradius, `reach > ρ`, with the
far corners of the paper (4 and 0; 9 and 0; 14 and 4). -/
theorem hH_strict (m : ℝ) (hm : 28 ≤ m) :
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs1 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 hHs2 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs3 (hHs0 m + 1) := by
  have hR := hH_inradius_le m hm
  have hp := hHcurve_periodic m
  have t0p := hHt0_pos m hm
  have t0l := hHt0_lt m hm
  have e0 : hHs0 m = hHt0 m / 16 := by unfold hHs0; norm_num
  have e1 : hHs1 = (6 + 43210 / 44979) / 16 := by unfold hHs1; norm_num
  have e2 : hHs2 = (11 + 453 / 41877) / 16 := by unfold hHs2; norm_num
  have e3 : hHs3 = (11 + 14535 / 41877) / 16 := by unfold hHs3; norm_num
  obtain ⟨⟨f04, f00⟩, ⟨f19, f10⟩, ⟨f314, f34⟩⟩ := hH_far_strict m hm
  have v4 : hHcurve m (((4 : ℕ) : ℝ) / 16) = hHv m 4 := hHcurve_vertex m (by norm_num)
  have v9 : hHcurve m (((9 : ℕ) : ℝ) / 16) = hHv m 9 := hHcurve_vertex m (by norm_num)
  have v14 : hHcurve m (((14 : ℕ) : ℝ) / 16) = hHv m 14 := hHcurve_vertex m (by norm_num)
  have v4' : hHcurve m (((4 : ℕ) : ℝ) / 16 + 1) = hHv m 4 := by rw [hp, v4]
  have v0' : hHcurve m (((0 : ℕ) : ℝ) / 16 + 1) = hHv m 0 := by
    rw [hp]; exact hHcurve_vertex m (by norm_num)
  have c0 := hH_corner_0 m hm
  have c1 := hH_corner_1 m
  have c3 := hH_corner_3 m
  refine ⟨?_, ?_, ?_⟩
  · refine strictGapPair_of_far (u₁ := ((4 : ℕ) : ℝ) / 16) (u₂ := ((0 : ℕ) : ℝ) / 16 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v4, c0]; exact f04
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v0', c0]; exact f00
  · refine strictGapPair_of_far (u₁ := ((9 : ℕ) : ℝ) / 16) (u₂ := ((0 : ℕ) : ℝ) / 16 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v9, c1]; exact f19
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v0', c1]; exact f10
  · refine strictGapPair_of_far (u₁ := ((14 : ℕ) : ℝ) / 16) (u₂ := ((4 : ℕ) : ℝ) / 16 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v14, c3]; exact f314
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v4', c3]; exact f34

/-- **The ten far-corner inequalities of the paper and the program**, for the corners of the
curve: `3 |v - a|² > Area(H(m)) = hHarea2 m / 2`.  `a₀`: corners 4, 0, 14;  `a₁`: 4, 0, 9;
`a₂`: 8, 0;  `a₃`: 14, 4. -/
theorem hH_far_norm (m : ℝ) (hm : 28 ≤ m) :
    (hHarea2 m / 2 < 3 * ‖hHv m 4 - cz hHa0‖ ^ 2 ∧ hHarea2 m / 2 < 3 * ‖hHv m 0 - cz hHa0‖ ^ 2 ∧
     hHarea2 m / 2 < 3 * ‖hHv m 14 - cz hHa0‖ ^ 2) ∧
    (hHarea2 m / 2 < 3 * ‖hHv m 4 - cz hHa1‖ ^ 2 ∧ hHarea2 m / 2 < 3 * ‖hHv m 0 - cz hHa1‖ ^ 2 ∧
     hHarea2 m / 2 < 3 * ‖hHv m 9 - cz hHa1‖ ^ 2) ∧
    (hHarea2 m / 2 < 3 * ‖hHv m 8 - cz hHa2‖ ^ 2 ∧ hHarea2 m / 2 < 3 * ‖hHv m 0 - cz hHa2‖ ^ 2) ∧
    (hHarea2 m / 2 < 3 * ‖hHv m 14 - cz hHa3‖ ^ 2 ∧
     hHarea2 m / 2 < 3 * ‖hHv m 4 - cz hHa3‖ ^ 2) := by
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hH_far m hm
  simp only [e, hHv, cz, Complex.sub_re, Complex.sub_im]
  exact ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩

/-- **The paper's route for `H(m)`**: under the single hypothesis `3 ρ² < Area` (which the paper
gets from `π ρ² ≤ Area`), the six ordered pairs of neighbouring corners named by the program
are strict gap pairs for the inradius, with the program's far corners: from `a₀` towards `a₁`
(4, 0), from `a₁` towards `a₀` (0, 4), from `a₁` towards `a₂` (9, 0), from `a₂` towards `a₁`
(0, 8), from `a₃` towards `a₀` (14, 4), from `a₀` towards `a₃` (4, 14). -/
theorem hH_paper_route (m : ℝ) (hm : 28 ≤ m)
    (hA : 3 * inradius (hHcurve m) ^ 2 < hHarea2 m / 2) :
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs1 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 (hHs0 m + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 hHs2 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs2 (hHs1 + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs3 (hHs0 m + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs3 := by
  have hp := hHcurve_periodic m
  have t0p := hHt0_pos m hm
  have t0l := hHt0_lt m hm
  have e0 : hHs0 m = hHt0 m / 16 := by unfold hHs0; norm_num
  have e1 : hHs1 = (6 + 43210 / 44979) / 16 := by unfold hHs1; norm_num
  have e2 : hHs2 = (11 + 453 / 41877) / 16 := by unfold hHs2; norm_num
  have e3 : hHs3 = (11 + 14535 / 41877) / 16 := by unfold hHs3; norm_num
  obtain ⟨⟨f04, f00, f014⟩, ⟨f14, f10, f19⟩, ⟨f28, f20⟩, ⟨f314, f34⟩⟩ := hH_far_norm m hm
  have v4 : hHcurve m (((4 : ℕ) : ℝ) / 16) = hHv m 4 := hHcurve_vertex m (by norm_num)
  have v9 : hHcurve m (((9 : ℕ) : ℝ) / 16) = hHv m 9 := hHcurve_vertex m (by norm_num)
  have v14 : hHcurve m (((14 : ℕ) : ℝ) / 16) = hHv m 14 := hHcurve_vertex m (by norm_num)
  have v4' : hHcurve m (((4 : ℕ) : ℝ) / 16 + 1) = hHv m 4 := by rw [hp, v4]
  have v0' : hHcurve m (((0 : ℕ) : ℝ) / 16 + 1) = hHv m 0 := by
    rw [hp]; exact hHcurve_vertex m (by norm_num)
  have v8' : hHcurve m (((8 : ℕ) : ℝ) / 16 + 1) = hHv m 8 := by
    rw [hp]; exact hHcurve_vertex m (by norm_num)
  have c0 := hH_corner_0 m hm
  have c1 := hH_corner_1 m
  have c2 := hH_corner_2 m
  have c3 := hH_corner_3 m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine strictGapPair_of_far_area (u₁ := ((4 : ℕ) : ℝ) / 16) (u₂ := ((0 : ℕ) : ℝ) / 16 + 1) hA
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v4, c0]; exact f04
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v0', c0]; exact f00
  · refine strictGapPair_of_far_area (u₁ := ((0 : ℕ) : ℝ) / 16 + 1)
      (u₂ := ((4 : ℕ) : ℝ) / 16 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v0', c1]; exact f10
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v4', c1]; exact f14
  · refine strictGapPair_of_far_area (u₁ := ((9 : ℕ) : ℝ) / 16) (u₂ := ((0 : ℕ) : ℝ) / 16 + 1) hA
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v9, c1]; exact f19
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v0', c1]; exact f10
  · refine strictGapPair_of_far_area (u₁ := ((0 : ℕ) : ℝ) / 16 + 1)
      (u₂ := ((8 : ℕ) : ℝ) / 16 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v0', c2]; exact f20
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v8', c2]; exact f28
  · refine strictGapPair_of_far_area (u₁ := ((14 : ℕ) : ℝ) / 16)
      (u₂ := ((4 : ℕ) : ℝ) / 16 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v14, c3]; exact f314
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v4', c3]; exact f34
  · refine strictGapPair_of_far_area (u₁ := ((4 : ℕ) : ℝ) / 16) (u₂ := ((14 : ℕ) : ℝ) / 16) hA
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v4, c0]; exact f04
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v14, c0]; exact f014

/-- The paper's route from the measure of the inside: if the set of inside points of `H(m)` has
Lebesgue measure at most the shoelace area `hHarea2 m / 2`, then `π ρ² ≤ Area`, so
`3 ρ² < Area`, and the conclusion of `hH_paper_route` holds. -/
theorem hH_paper_route' (m : ℝ) (hm : 28 ≤ m)
    (hV : volume {x | IsInside (hHcurve m) x} ≤ ENNReal.ofReal (hHarea2 m / 2)) :
    Real.pi * inradius (hHcurve m) ^ 2 ≤ hHarea2 m / 2 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs1 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 (hHs0 m + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 hHs2 ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs2 (hHs1 + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) hHs3 (hHs0 m + 1) ∧
    IsStrictGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs3 := by
  have hpos : 0 < hHarea2 m / 2 := by have := hH_area_pos m; linarith
  exact ⟨pi_mul_inradius_sq_le hpos.le hV,
    hH_paper_route m hm (three_mul_inradius_sq_lt hpos hV)⟩

/-- The side of the square of `H(m)`: `√2 ‖w‖ = |a₀ - a₁| = √(3988088116/2405601)`. -/
theorem hH_side : ‖cz hHa0 - cz hHa1‖ = Real.sqrt 2 * ‖hHw‖ ∧
    Real.sqrt 2 * ‖hHw‖ = Real.sqrt (3988088116 / 2405601) := by
  obtain ⟨e0, e1, -, -⟩ := hH_corners_zw
  have h1 : ‖cz hHa0 - cz hHa1‖ = Real.sqrt 2 * ‖hHw‖ := by
    rw [e0, e1, show hHz + hHw - (hHz + Complex.I * hHw) = hHw - Complex.I * hHw by ring]
    exact (norm_side hHw).1
  refine ⟨h1, ?_⟩
  rw [← h1]
  have hsq : ‖cz hHa0 - cz hHa1‖ ^ 2 = 3988088116 / 2405601 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cz, hHa0, hHa1, Complex.sub_re, Complex.sub_im]
    norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **`g(H(m)) ≤ side`**: the gap of `H(m)` at the threshold of its inradius is at most the side
`√(3988088116/2405601)` of the printed square, for every real `m ≥ 28`. -/
theorem hH_gap_le_side (m : ℝ) (hm : 28 ≤ m) :
    gap (inradius (hHcurve m)) (hHcurve m) ≤ Real.sqrt (3988088116 / 2405601) := by
  have h := gap_le_of_isGapPair (hH_strict m hm).1.isGapPair
  rw [hH_corner_0 m hm, hH_corner_1 m, hH_side.1, hH_side.2] at h
  exact h

/-- **`S(H(m)) ≥ g(H(m))`** for every real `m ≥ 28`. -/
theorem hH_gap_le_supSide (m : ℝ) (hm : 28 ≤ m) :
    gap (inradius (hHcurve m)) (hHcurve m) ≤ supSide (hHcurve m) := by
  have h := le_supSide (hHcurve_continuous m) (hHcurve_periodic m) (hH_main m hm).2.1
  rw [hH_side.2] at h
  exact (hH_gap_le_side m hm).trans h

/-- **Theorem for `H(m)` (`gap_hubs.tex`), in one statement, for every real `m ≥ 28`.**
The polygon is a Jordan curve; the square with the four printed corners (`hHa0 … hHa3`, centre
`hHz`, half-diagonal `hHw`) is inscribed in it and has side `√(3988088116/2405601)`; its corners
lie strictly inside the sides `0, 6, 11, 11` and are met in this order along the polygon; three
of its pairs of neighbouring corners have `reach > ρ` (strict gap pairs for the inradius); and
`g ≤ side ≤ S`. -/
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
    Real.sqrt (3988088116 / 2405601) ≤ supSide (hHcurve m) := by
  obtain ⟨-, -, hord, hc, -, -, -⟩ := hH_nonlocal m hm
  obtain ⟨g01, g12, g30⟩ := hH_strict m hm
  have hS := le_supSide (hHcurve_continuous m) (hHcurve_periodic m) (hH_main m hm).2.1
  rw [hH_side.2] at hS
  exact ⟨hH_jordan m hm, (hH_main m hm).2.1, hH_side.2, hH_on_sides m hm,
    ⟨hHs0 m, hHs1, hHs2, hHs3, hord, hc, hH_corners_zw, g01, g12, g30⟩,
    hH_gap_le_side m hm, hS⟩

end Gap
