import Gap.HubH
import Gap.HubHSimple

/-!
# `H(m)` as a closed curve: its square is non-local, without the area bound

Draft: `gap_hubs.tex`, Theorem for `H(m)`.  The polygon is the closed curve
`hHcurve m = polyParam 16 (hHv m)`.  For every real `m ≥ 28`:

* `hH_inradius_le`: its inradius (`Gap.inradius`, supremum of the distances to the curve from
  the points whose component in the complement is bounded) is at most `7 m + 9/2`, half the
  height of the polygon.  This replaces the area bound `π ρ² ≤ Area` of the draft.
* `hH_corner_i`: the four printed points are the points of the curve at the parameters
  `hHs0 m < hHs1 < hHs2 < hHs3 < hHs0 m + 1`.
* `hH_nonlocal`: the pairs of neighbouring corners `(a₀, a₁)`, `(a₁, a₂)`, `(a₃, a₀)` are gap
  pairs for the inradius (`reach ≥ ρ`).  The far points are the corners 4 and 14 (from `a₀`),
  9 and 4 (from `a₁`), 14 and 4 (from `a₃`); that they lie on the two arcs is now the
  statement that their parameters `k/16` lie in the parameter intervals.

No hypothesis remains.  The corners `hHv` and the curve `hHcurve m = polyParam 16 (hHv m)` are
defined in `Gap/HubHSimple.lean` (generated), where the curve is proved injective on `[0, 1)`
from the 120 sign conditions of `Gap/HubHData.lean`; `hH_main` collects everything.
-/

set_option linter.unnecessarySeqFocus false

open Set

namespace Gap

/-- A point of the plane as a complex number. -/
def cz (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

lemma hHcurve_continuous (m : ℝ) : Continuous (hHcurve m) :=
  polyParam_continuous (by norm_num) _

lemma hHcurve_periodic (m : ℝ) : Function.Periodic (hHcurve m) 1 := polyParam_periodic _ _

/-- The corners lie in the strip `-8m - 3 ≤ y ≤ 6m + 6`. -/
lemma hHv_im (m : ℝ) (hm : 28 ≤ m) :
    ∀ i < 16, -8 * m - 3 ≤ (hHv m i).im ∧ (hHv m i).im ≤ 6 * m + 6 := by
  intro i hi
  interval_cases i <;>
    simp only [hHv, hHy0, hHy1, hHy2, hHy3, hHy4, hHy5, hHy6, hHy7, hHy8, hHy9, hHy10, hHy11,
      hHy12, hHy13, hHy14, hHy15] <;> constructor <;> linarith

/-- **The inradius of `H(m)` is at most `7m + 9/2`**, half its height. -/
theorem hH_inradius_le (m : ℝ) (hm : 28 ≤ m) : inradius (hHcurve m) ≤ 7 * m + 9 / 2 := by
  have := inradius_le_half_height (φ := hHcurve m) (lo := -8 * m - 3) (hi := 6 * m + 6)
    (polyParam_im_mem (by norm_num) _ (hHv_im m hm))
  linarith

/-- Value of the curve on side `i`. -/
lemma hHcurve_side (m : ℝ) {i : ℕ} (hi : i < 16) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    hHcurve m (((i : ℝ) + t) / 16) =
      ((1 - t : ℝ) : ℂ) * hHv m i + ((t : ℝ) : ℂ) * hHv m ((i + 1) % 16) := by
  have := polyParam_eval (n := 16) (hHv m) hi h0 h1
  rw [show ((16 : ℕ) : ℝ) = 16 by norm_num] at this
  exact this

/-- Value of the curve at corner `i`. -/
lemma hHcurve_vertex (m : ℝ) {i : ℕ} (hi : i < 16) : hHcurve m ((i : ℝ) / 16) = hHv m i := by
  have := polyParam_vertex (n := 16) (hHv m) hi
  rw [show ((16 : ℕ) : ℝ) = 16 by norm_num] at this
  exact this

/-- Parameter on side 0 of the first corner of the square. -/
noncomputable def hHt0 (m : ℝ) : ℝ := (19576 / 1551 + 8 * m + 4) / (8 * m + 19)

lemma hHt0_pos (m : ℝ) (hm : 28 ≤ m) : 0 < hHt0 m := by
  unfold hHt0; apply div_pos <;> linarith

lemma hHt0_lt (m : ℝ) (hm : 28 ≤ m) : hHt0 m < 1 := by
  unfold hHt0; rw [div_lt_one (by linarith)]; linarith

/-- Parameters of the four corners of the square. -/
noncomputable def hHs0 (m : ℝ) : ℝ := (((0 : ℕ) : ℝ) + hHt0 m) / 16
/-- Second corner. -/
noncomputable def hHs1 : ℝ := (((6 : ℕ) : ℝ) + 43210 / 44979) / 16
/-- Third corner. -/
noncomputable def hHs2 : ℝ := (((11 : ℕ) : ℝ) + 453 / 41877) / 16
/-- Fourth corner. -/
noncomputable def hHs3 : ℝ := (((11 : ℕ) : ℝ) + 14535 / 41877) / 16

theorem hH_corner_0 (m : ℝ) (hm : 28 ≤ m) : hHcurve m (hHs0 m) = cz hHa0 := by
  have hd : (8 : ℝ) * m + 19 ≠ 0 := by linarith
  unfold hHs0
  rw [hHcurve_side m (by norm_num) (hHt0_pos m hm).le (hHt0_lt m hm)]
  apply Complex.ext
  · norm_num [hHv, cz, hHa0, hHx0, hHx1]
    unfold hHt0; field_simp; ring
  · norm_num [hHv, cz, hHa0, hHy0, hHy1]
    ring

theorem hH_corner_1 (m : ℝ) : hHcurve m hHs1 = cz hHa1 := by
  unfold hHs1
  rw [hHcurve_side m (by norm_num) (by norm_num) (by norm_num)]
  apply Complex.ext <;> simp [hHv, cz, hHa1, hHx6, hHx7, hHy6, hHy7] <;> norm_num

theorem hH_corner_2 (m : ℝ) : hHcurve m hHs2 = cz hHa2 := by
  unfold hHs2
  rw [hHcurve_side m (by norm_num) (by norm_num) (by norm_num)]
  apply Complex.ext <;> simp [hHv, cz, hHa2, hHx11, hHx12, hHy11, hHy12] <;> norm_num

theorem hH_corner_3 (m : ℝ) : hHcurve m hHs3 = cz hHa3 := by
  unfold hHs3
  rw [hHcurve_side m (by norm_num) (by norm_num) (by norm_num)]
  apply Complex.ext <;> simp [hHv, cz, hHa3, hHx11, hHx12, hHy11, hHy12] <;> norm_num

/-- The six far-corner inequalities against the bound `7m + 9/2` for the inradius. -/
lemma hH_far_R (m : ℝ) (hm : 28 ≤ m) :
    (7 * m + 9 / 2 ≤ ‖hHv m 4 - cz hHa0‖ ∧ 7 * m + 9 / 2 ≤ ‖hHv m 14 - cz hHa0‖) ∧
    (7 * m + 9 / 2 ≤ ‖hHv m 9 - cz hHa1‖ ∧ 7 * m + 9 / 2 ≤ ‖hHv m 4 - cz hHa1‖) ∧
    (7 * m + 9 / 2 ≤ ‖hHv m 14 - cz hHa3‖ ∧ 7 * m + 9 / 2 ≤ ‖hHv m 4 - cz hHa3‖) := by
  have ht : 0 ≤ m - 28 := by linarith
  have ht2 := mul_nonneg ht ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · apply le_norm_of_sq_le
    simp only [hHv, cz, hHa0, hHa1, hHa3, Complex.sub_re, Complex.sub_im, hHx4, hHy4, hHx9, hHy9,
      hHx14, hHy14]
    nlinarith [ht, ht2]

/-- **The square of `H(m)` is non-local**, for every real `m ≥ 28`: the curve `hHcurve m` is
continuous of period 1, the four printed points are its points at the parameters
`s₀ < s₁ < s₂ < s₃ < s₀ + 1`, and the pairs `(a₀, a₁)`, `(a₁, a₂)`, `(a₃, a₀)` are gap pairs for
the inradius of the curve: `reach ≥ ρ`.  No hypothesis on the curve is used. -/
theorem hH_nonlocal (m : ℝ) (hm : 28 ≤ m) :
    Continuous (hHcurve m) ∧ Function.Periodic (hHcurve m) 1 ∧
    (hHs0 m < hHs1 ∧ hHs1 < hHs2 ∧ hHs2 < hHs3 ∧ hHs3 < hHs0 m + 1) ∧
    (hHcurve m (hHs0 m) = cz hHa0 ∧ hHcurve m hHs1 = cz hHa1 ∧
      hHcurve m hHs2 = cz hHa2 ∧ hHcurve m hHs3 = cz hHa3) ∧
    IsGapPair (inradius (hHcurve m)) (hHcurve m) (hHs0 m) hHs1 ∧
    IsGapPair (inradius (hHcurve m)) (hHcurve m) hHs1 hHs2 ∧
    IsGapPair (inradius (hHcurve m)) (hHcurve m) hHs3 (hHs0 m + 1) := by
  have hR := hH_inradius_le m hm
  have hp := hHcurve_periodic m
  have t0p := hHt0_pos m hm
  have t0l := hHt0_lt m hm
  have e0 : hHs0 m = hHt0 m / 16 := by unfold hHs0; norm_num
  have e1 : hHs1 = (6 + 43210 / 44979) / 16 := by unfold hHs1; norm_num
  have e2 : hHs2 = (11 + 453 / 41877) / 16 := by unfold hHs2; norm_num
  have e3 : hHs3 = (11 + 14535 / 41877) / 16 := by unfold hHs3; norm_num
  obtain ⟨⟨f04, f014⟩, ⟨f19, f14⟩, ⟨f314, f34⟩⟩ := hH_far_R m hm
  have v4 : hHcurve m (((4 : ℕ) : ℝ) / 16) = hHv m 4 := hHcurve_vertex m (by norm_num)
  have v9 : hHcurve m (((9 : ℕ) : ℝ) / 16) = hHv m 9 := hHcurve_vertex m (by norm_num)
  have v14 : hHcurve m (((14 : ℕ) : ℝ) / 16) = hHv m 14 := hHcurve_vertex m (by norm_num)
  have v4' : hHcurve m (((4 : ℕ) : ℝ) / 16 + 1) = hHv m 4 := by rw [hp, v4]
  have c0 := hH_corner_0 m hm
  have c1 := hH_corner_1 m
  have c3 := hH_corner_3 m
  refine ⟨hHcurve_continuous m, hp, ⟨?_, ?_, ?_, ?_⟩, ⟨c0, c1, hH_corner_2 m, c3⟩, ?_, ?_, ?_⟩
  · rw [e0, e1]; linarith
  · rw [e1, e2]; norm_num
  · rw [e2, e3]; norm_num
  · rw [e0, e3]; linarith
  · refine gapPair_of_far (u₁ := ((4 : ℕ) : ℝ) / 16) (u₂ := ((14 : ℕ) : ℝ) / 16) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> norm_num <;> linarith
    · rw [v4, c0]; exact f04
    · rw [e0, e1]; constructor <;> norm_num <;> linarith
    · rw [v14, c0]; exact f014
  · refine gapPair_of_far (u₁ := ((9 : ℕ) : ℝ) / 16) (u₂ := ((4 : ℕ) : ℝ) / 16 + 1) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; norm_num
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v9, c1]; exact f19
    · rw [e1, e2]; constructor <;> norm_num
    · rw [v4', c1]; exact f14
  · refine gapPair_of_far (u₁ := ((14 : ℕ) : ℝ) / 16) (u₂ := ((4 : ℕ) : ℝ) / 16 + 1) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> norm_num <;> linarith
    · rw [v14, c3]; exact f314
    · rw [e0, e3]; constructor <;> norm_num <;> linarith
    · rw [v4', c3]; exact f34

/-- `H(m)` is a Jordan curve in the sense of `Gap.IsJordanParam`: `hHcurve m` is continuous, of
period 1, and injective on `[0, 1)`, for every real `m ≥ 28`. -/
theorem hH_jordan (m : ℝ) (hm : 28 ≤ m) : IsJordanParam (hHcurve m) :=
  ⟨hHcurve_continuous m, hHcurve_periodic m, hHcurve_injOn m hm⟩

/-- Centre of the square of `H(m)`. -/
noncomputable def hHz : ℂ := (cz hHa0 + cz hHa2) / 2
/-- Half-diagonal of the square of `H(m)`. -/
noncomputable def hHw : ℂ := cz hHa0 - hHz

lemma hH_corners_zw : cz hHa0 = hHz + hHw ∧ cz hHa1 = hHz + Complex.I * hHw ∧
    cz hHa2 = hHz - hHw ∧ cz hHa3 = hHz - Complex.I * hHw := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Complex.ext <;> simp [hHz, hHw, cz, hHa0, hHa1, hHa2, hHa3] <;> norm_num

/-- **Theorem for `H(m)`, every real `m ≥ 28`, with no hypothesis.**  The polygon is a Jordan
curve; the square with centre `hHz` and half-diagonal `hHw` (side² `3988088116/2405601`,
`hH_square`) is inscribed in it; its corners `z + w`, `z + i w`, `z - w`, `z - i w` are met in
this order along the curve, at the parameters `s₀ < s₁ < s₂ < s₃ < s₀ + 1`; and the pairs of
neighbouring corners `(s₀, s₁)`, `(s₁, s₂)`, `(s₃, s₀ + 1)` are gap pairs for the inradius of
the curve (`reach ≥ ρ`): the square is non-local. -/
theorem hH_main (m : ℝ) (hm : 28 ≤ m) :
    IsJordanParam (hHcurve m) ∧ IsInscribedSquare (hHcurve m) hHz hHw ∧
    ∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hHcurve m s₀ = hHz + hHw ∧ hHcurve m s₁ = hHz + Complex.I * hHw ∧
        hHcurve m s₂ = hHz - hHw ∧ hHcurve m s₃ = hHz - Complex.I * hHw) ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₀ s₁ ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₁ s₂ ∧
      IsGapPair (inradius (hHcurve m)) (hHcurve m) s₃ (s₀ + 1) := by
  obtain ⟨-, -, hord, ⟨c0, c1, c2, c3⟩, g01, g12, g30⟩ := hH_nonlocal m hm
  obtain ⟨e0, e1, e2, e3⟩ := hH_corners_zw
  rw [e0] at c0; rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
  exact ⟨hH_jordan m hm, ⟨⟨_, c0⟩, ⟨_, c1⟩, ⟨_, c2⟩, ⟨_, c3⟩⟩,
    hHs0 m, hHs1, hHs2, hHs3, hord, ⟨c0, c1, c2, c3⟩, g01, g12, g30⟩

end Gap
