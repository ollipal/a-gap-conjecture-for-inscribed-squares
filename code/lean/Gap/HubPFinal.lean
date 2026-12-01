import Gap.HubPCurve
import Gap.HubP
import Gap.StrictReach
import Gap.Hubs

/-!
# `P(m)`: the theorem of `gap_hubs.tex`, line by line

Tenth round.  For every real `m ≥ 6` (`b_k` is the corner of the square on side
`1, 5, 8, 10`):

* `hP_nsq_k`: the squared distance from a point to `b_k`, as a quotient by `hPD m ^ 2`.
* `hP_hpoly_k_v`, `hP_sdist_k_v`: corner `v` of the polygon is at distance **more** than half the
  height `hPW m / 2` from `b_k`, for the far corners named by the paper and the program
  `hubproof`: 3 and 0 from `b₁`, 6 and 0 from `b₂`, 12 and 3 from `b₃`.
* `hP_apoly_k_v`, `hP_adist_k_v`: the eight inequalities `3 |v - b_k|² > Area` of the program
  (the six above and 12, 6 from `b₀`).
* `hP_strict`: the three pairs of neighbouring corners are strict gap pairs for the inradius
  (`reach > ρ`), with the paper's far corners, by the height bound.
* `hP_paper_route`, `hP_paper_route'`: the four ordered pairs of the program are strict gap
  pairs under the single hypothesis `3 ρ² < Area`, or under the hypothesis that the inside of
  the polygon has Lebesgue measure at most the shoelace area.
* `hP_side`, `hP_gap_le_side`, `hP_gap_le_supSide`, `hP_final`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open Set MeasureTheory

namespace Gap

/-- From `n² = Q / D²` and `W² D² < 4 Q`: `W / 2 < n`. -/
lemma half_lt_of_sq {n W Q D : ℝ} (hn0 : 0 ≤ n) (hD : D ≠ 0) (hn : n ^ 2 = Q / D ^ 2)
    (h : W ^ 2 * D ^ 2 < 4 * Q) : W / 2 < n := by
  have hD2 : 0 < D ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have h1 : n ^ 2 ≤ (W / 2) ^ 2 := by nlinarith [mul_self_le_mul_self hn0 hle]
  rw [hn, div_le_iff₀ hD2] at h1
  nlinarith

/-- From `n² = Q / D²` and `A₂ D² < 6 Q`: `A₂ / 2 < 3 n²`. -/
lemma area_lt_of_sq {n A Q D : ℝ} (hD : D ≠ 0) (hn : n ^ 2 = Q / D ^ 2)
    (h : A * D ^ 2 < 6 * Q) : A / 2 < 3 * n ^ 2 := by
  have hD2 : 0 < D ^ 2 := by positivity
  rw [hn, ← mul_div_assoc, lt_div_iff₀ hD2]
  linarith

/-- The squared distance from the point `(x, y)` to the corner `b_0` of the square. -/
lemma hP_nsq_0 (m : ℝ) (hm : 6 ≤ m) (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ) - hPb0 m‖ ^ 2 =
      ((hPD m * (x - hPx1 m) - hPN0 m * (hPx2 m - hPx1 m)) ^ 2 +
        (hPD m * (y - hPy1 m) - hPN0 m * (hPy2 m - hPy1 m)) ^ 2) / hPD m ^ 2 := by
  have hD := hPD_ne m hm
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [hPb0, hPv, hPp0, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The squared distance from the point `(x, y)` to the corner `b_1` of the square. -/
lemma hP_nsq_1 (m : ℝ) (hm : 6 ≤ m) (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ) - hPb1 m‖ ^ 2 =
      ((hPD m * (x - hPx5 m) - hPN1 m * (hPx6 m - hPx5 m)) ^ 2 +
        (hPD m * (y - hPy5 m) - hPN1 m * (hPy6 m - hPy5 m)) ^ 2) / hPD m ^ 2 := by
  have hD := hPD_ne m hm
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [hPb1, hPv, hPp1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The squared distance from the point `(x, y)` to the corner `b_2` of the square. -/
lemma hP_nsq_2 (m : ℝ) (hm : 6 ≤ m) (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ) - hPb2 m‖ ^ 2 =
      ((hPD m * (x - hPx8 m) - hPN2 m * (hPx9 m - hPx8 m)) ^ 2 +
        (hPD m * (y - hPy8 m) - hPN2 m * (hPy9 m - hPy8 m)) ^ 2) / hPD m ^ 2 := by
  have hD := hPD_ne m hm
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [hPb2, hPv, hPp2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The squared distance from the point `(x, y)` to the corner `b_3` of the square. -/
lemma hP_nsq_3 (m : ℝ) (hm : 6 ≤ m) (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ) - hPb3 m‖ ^ 2 =
      ((hPD m * (x - hPx10 m) - hPN3 m * (hPx11 m - hPx10 m)) ^ 2 +
        (hPD m * (y - hPy10 m) - hPN3 m * (hPy11 m - hPy10 m)) ^ 2) / hPD m ^ 2 := by
  have hD := hPD_ne m hm
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [hPb3, hPv, hPp3, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

theorem hP_hpoly_1_3 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx3 m - hPx5 m) - hPN1 m * (hPx6 m - hPx5 m)) ^ 2 +
      (hPD m * (hPy3 m - hPy5 m) - hPN1 m * (hPy6 m - hPy5 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN1, hPx3, hPy3, hPx5, hPy5, hPx6, hPy6]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 3 of the polygon is at distance more than half the height from corner 1 of the
square. -/
theorem hP_sdist_1_3 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 3 - hPb1 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_1 m hm (hPx3 m) (hPy3 m))
    (hP_hpoly_1_3 m hm)

theorem hP_hpoly_1_0 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx0 m - hPx5 m) - hPN1 m * (hPx6 m - hPx5 m)) ^ 2 +
      (hPD m * (hPy0 m - hPy5 m) - hPN1 m * (hPy6 m - hPy5 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN1, hPx0, hPy0, hPx5, hPy5, hPx6, hPy6]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 0 of the polygon is at distance more than half the height from corner 1 of the
square. -/
theorem hP_sdist_1_0 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 0 - hPb1 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_1 m hm (hPx0 m) (hPy0 m))
    (hP_hpoly_1_0 m hm)

theorem hP_hpoly_2_6 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx6 m - hPx8 m) - hPN2 m * (hPx9 m - hPx8 m)) ^ 2 +
      (hPD m * (hPy6 m - hPy8 m) - hPN2 m * (hPy9 m - hPy8 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN2, hPx6, hPy6, hPx8, hPy8, hPx9, hPy9]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 6 of the polygon is at distance more than half the height from corner 2 of the
square. -/
theorem hP_sdist_2_6 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 6 - hPb2 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_2 m hm (hPx6 m) (hPy6 m))
    (hP_hpoly_2_6 m hm)

theorem hP_hpoly_2_0 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx0 m - hPx8 m) - hPN2 m * (hPx9 m - hPx8 m)) ^ 2 +
      (hPD m * (hPy0 m - hPy8 m) - hPN2 m * (hPy9 m - hPy8 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN2, hPx0, hPy0, hPx8, hPy8, hPx9, hPy9]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 0 of the polygon is at distance more than half the height from corner 2 of the
square. -/
theorem hP_sdist_2_0 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 0 - hPb2 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_2 m hm (hPx0 m) (hPy0 m))
    (hP_hpoly_2_0 m hm)

theorem hP_hpoly_3_12 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx12 m - hPx10 m) - hPN3 m * (hPx11 m - hPx10 m)) ^ 2 +
      (hPD m * (hPy12 m - hPy10 m) - hPN3 m * (hPy11 m - hPy10 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN3, hPx12, hPy12, hPx10, hPy10, hPx11, hPy11]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 12 of the polygon is at distance more than half the height from corner 3 of the
square. -/
theorem hP_sdist_3_12 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 12 - hPb3 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_3 m hm (hPx12 m) (hPy12 m))
    (hP_hpoly_3_12 m hm)

theorem hP_hpoly_3_3 (m : ℝ) (hm : 6 ≤ m) :
    hPW m ^ 2 * hPD m ^ 2 < 4 * ((hPD m * (hPx3 m - hPx10 m) - hPN3 m * (hPx11 m - hPx10 m)) ^ 2 +
      (hPD m * (hPy3 m - hPy10 m) - hPN3 m * (hPy11 m - hPy10 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  simp only [hPW, hPD, hPN3, hPx3, hPy3, hPx10, hPy10, hPx11, hPy11]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- Corner 3 of the polygon is at distance more than half the height from corner 3 of the
square. -/
theorem hP_sdist_3_3 (m : ℝ) (hm : 6 ≤ m) : hPW m / 2 < ‖hPv m 3 - hPb3 m‖ :=
  half_lt_of_sq (norm_nonneg _) (hPD_ne m hm) (hP_nsq_3 m hm (hPx3 m) (hPy3 m))
    (hP_hpoly_3_3 m hm)

theorem hP_apoly_1_3 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx3 m - hPx5 m) - hPN1 m * (hPx6 m - hPx5 m)) ^ 2 +
      (hPD m * (hPy3 m - hPy5 m) - hPN1 m * (hPy6 m - hPy5 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN1, hPx3, hPy3, hPx5, hPy5, hPx6, hPy6]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 3 of the polygon and corner 1 of the square. -/
theorem hP_adist_1_3 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 3 - hPb1 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_1 m hm (hPx3 m) (hPy3 m)) (hP_apoly_1_3 m hm)

theorem hP_apoly_1_0 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx0 m - hPx5 m) - hPN1 m * (hPx6 m - hPx5 m)) ^ 2 +
      (hPD m * (hPy0 m - hPy5 m) - hPN1 m * (hPy6 m - hPy5 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN1, hPx0, hPy0, hPx5, hPy5, hPx6, hPy6]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 0 of the polygon and corner 1 of the square. -/
theorem hP_adist_1_0 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 0 - hPb1 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_1 m hm (hPx0 m) (hPy0 m)) (hP_apoly_1_0 m hm)

theorem hP_apoly_2_6 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx6 m - hPx8 m) - hPN2 m * (hPx9 m - hPx8 m)) ^ 2 +
      (hPD m * (hPy6 m - hPy8 m) - hPN2 m * (hPy9 m - hPy8 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN2, hPx6, hPy6, hPx8, hPy8, hPx9, hPy9]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 6 of the polygon and corner 2 of the square. -/
theorem hP_adist_2_6 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 6 - hPb2 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_2 m hm (hPx6 m) (hPy6 m)) (hP_apoly_2_6 m hm)

theorem hP_apoly_2_0 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx0 m - hPx8 m) - hPN2 m * (hPx9 m - hPx8 m)) ^ 2 +
      (hPD m * (hPy0 m - hPy8 m) - hPN2 m * (hPy9 m - hPy8 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN2, hPx0, hPy0, hPx8, hPy8, hPx9, hPy9]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 0 of the polygon and corner 2 of the square. -/
theorem hP_adist_2_0 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 0 - hPb2 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_2 m hm (hPx0 m) (hPy0 m)) (hP_apoly_2_0 m hm)

theorem hP_apoly_3_12 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx12 m - hPx10 m) - hPN3 m * (hPx11 m - hPx10 m)) ^ 2 +
      (hPD m * (hPy12 m - hPy10 m) - hPN3 m * (hPy11 m - hPy10 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN3, hPx12, hPy12, hPx10, hPy10, hPx11, hPy11]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 12 of the polygon and corner 3 of the square. -/
theorem hP_adist_3_12 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 12 - hPb3 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_3 m hm (hPx12 m) (hPy12 m)) (hP_apoly_3_12 m hm)

theorem hP_apoly_3_3 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx3 m - hPx10 m) - hPN3 m * (hPx11 m - hPx10 m)) ^ 2 +
      (hPD m * (hPy3 m - hPy10 m) - hPN3 m * (hPy11 m - hPy10 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN3, hPx3, hPy3, hPx10, hPy10, hPx11, hPy11]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 3 of the polygon and corner 3 of the square. -/
theorem hP_adist_3_3 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 3 - hPb3 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_3 m hm (hPx3 m) (hPy3 m)) (hP_apoly_3_3 m hm)

theorem hP_apoly_0_12 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx12 m - hPx1 m) - hPN0 m * (hPx2 m - hPx1 m)) ^ 2 +
      (hPD m * (hPy12 m - hPy1 m) - hPN0 m * (hPy2 m - hPy1 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN0, hPx12, hPy12, hPx1, hPy1, hPx2, hPy2]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 12 of the polygon and corner 0 of the square. -/
theorem hP_adist_0_12 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 12 - hPb0 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_0 m hm (hPx12 m) (hPy12 m)) (hP_apoly_0_12 m hm)

theorem hP_apoly_0_6 (m : ℝ) (hm : 6 ≤ m) :
    hParea2 m * hPD m ^ 2 < 6 * ((hPD m * (hPx6 m - hPx1 m) - hPN0 m * (hPx2 m - hPx1 m)) ^ 2 +
      (hPD m * (hPy6 m - hPy1 m) - hPN0 m * (hPy2 m - hPy1 m)) ^ 2) := by
  have ht : 0 ≤ m - 6 := by linarith
  rw [hP_area]
  simp only [hPD, hPN0, hPx6, hPy6, hPx1, hPy1, hPx2, hPy2]
  nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7, pow_nonneg ht 8]

/-- `3 |v - a|² > Area` for corner 6 of the polygon and corner 0 of the square. -/
theorem hP_adist_0_6 (m : ℝ) (hm : 6 ≤ m) : hParea2 m / 2 < 3 * ‖hPv m 6 - hPb0 m‖ ^ 2 :=
  area_lt_of_sq (hPD_ne m hm) (hP_nsq_0 m hm (hPx6 m) (hPy6 m)) (hP_apoly_0_6 m hm)

/-- **The square of `P(m)` is non-local, strictly**: the pairs of neighbouring corners named by
the paper, `(b₁, b₀)`, `(b₂, b₁)`, `(b₃, b₀)`, are strict gap pairs for the inradius,
`reach > ρ`, with the far corners of the paper (0 and 3; 0 and 6; 12 and 3), each at distance
more than half the height. -/
theorem hP_strict (m : ℝ) (hm : 6 ≤ m) :
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs1 m) (hPs0 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs2 m) (hPs1 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs3 m) (hPs0 m + 1) := by
  have hR := hP_inradius_le m hm
  have hp := hPcurve_periodic m
  obtain ⟨p0a, p0b⟩ := hPp0_mem m hm
  obtain ⟨p1a, p1b⟩ := hPp1_mem m hm
  obtain ⟨p2a, p2b⟩ := hPp2_mem m hm
  obtain ⟨p3a, p3b⟩ := hPp3_mem m hm
  have e0 : hPs0 m = (1 + hPp0 m) / 13 := by unfold hPs0; norm_num
  have e1 : hPs1 m = (5 + hPp1 m) / 13 := by unfold hPs1; norm_num
  have e2 : hPs2 m = (8 + hPp2 m) / 13 := by unfold hPs2; norm_num
  have e3 : hPs3 m = (10 + hPp3 m) / 13 := by unfold hPs3; norm_num
  have v12 : hPcurve m (((12 : ℕ) : ℝ) / 13) = hPv m 12 := hPcurve_vertex m (by norm_num)
  have v0' : hPcurve m (((0 : ℕ) : ℝ) / 13 + 1) = hPv m 0 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v3' : hPcurve m (((3 : ℕ) : ℝ) / 13 + 1) = hPv m 3 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v6' : hPcurve m (((6 : ℕ) : ℝ) / 13 + 1) = hPv m 6 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have c1 := hP_corner_1 m hm
  have c2 := hP_corner_2 m hm
  have c3 := hP_corner_3 m hm
  refine ⟨?_, ?_, ?_⟩
  · refine strictGapPair_of_far (u₁ := ((0 : ℕ) : ℝ) / 13 + 1) (u₂ := ((3 : ℕ) : ℝ) / 13 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v0', c1]; exact hP_sdist_1_0 m hm
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v3', c1]; exact hP_sdist_1_3 m hm
  · refine strictGapPair_of_far (u₁ := ((0 : ℕ) : ℝ) / 13 + 1) (u₂ := ((6 : ℕ) : ℝ) / 13 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v0', c2]; exact hP_sdist_2_0 m hm
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v6', c2]; exact hP_sdist_2_6 m hm
  · refine strictGapPair_of_far (u₁ := ((12 : ℕ) : ℝ) / 13) (u₂ := ((3 : ℕ) : ℝ) / 13 + 1) hR
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v12, c3]; exact hP_sdist_3_12 m hm
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v3', c3]; exact hP_sdist_3_3 m hm

/-- **The paper's route for `P(m)`**: under the single hypothesis `3 ρ² < Area` (which the paper
gets from `π ρ² ≤ Area`), the four ordered pairs of neighbouring corners named by the program
are strict gap pairs for the inradius, with the program's far corners: from `b₁` towards `b₀`
(0, 3), from `b₂` towards `b₁` (0, 6), from `b₃` towards `b₀` (12, 3), from `b₀` towards `b₃`
(6, 12). -/
theorem hP_paper_route (m : ℝ) (hm : 6 ≤ m)
    (hA : 3 * inradius (hPcurve m) ^ 2 < hParea2 m / 2) :
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs1 m) (hPs0 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs2 m) (hPs1 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs3 m) (hPs0 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs0 m) (hPs3 m) := by
  have hp := hPcurve_periodic m
  obtain ⟨p0a, p0b⟩ := hPp0_mem m hm
  obtain ⟨p1a, p1b⟩ := hPp1_mem m hm
  obtain ⟨p2a, p2b⟩ := hPp2_mem m hm
  obtain ⟨p3a, p3b⟩ := hPp3_mem m hm
  have e0 : hPs0 m = (1 + hPp0 m) / 13 := by unfold hPs0; norm_num
  have e1 : hPs1 m = (5 + hPp1 m) / 13 := by unfold hPs1; norm_num
  have e2 : hPs2 m = (8 + hPp2 m) / 13 := by unfold hPs2; norm_num
  have e3 : hPs3 m = (10 + hPp3 m) / 13 := by unfold hPs3; norm_num
  have v6 : hPcurve m (((6 : ℕ) : ℝ) / 13) = hPv m 6 := hPcurve_vertex m (by norm_num)
  have v12 : hPcurve m (((12 : ℕ) : ℝ) / 13) = hPv m 12 := hPcurve_vertex m (by norm_num)
  have v0' : hPcurve m (((0 : ℕ) : ℝ) / 13 + 1) = hPv m 0 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v3' : hPcurve m (((3 : ℕ) : ℝ) / 13 + 1) = hPv m 3 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v6' : hPcurve m (((6 : ℕ) : ℝ) / 13 + 1) = hPv m 6 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have c0 := hP_corner_0 m hm
  have c1 := hP_corner_1 m hm
  have c2 := hP_corner_2 m hm
  have c3 := hP_corner_3 m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine strictGapPair_of_far_area (u₁ := ((0 : ℕ) : ℝ) / 13 + 1)
      (u₂ := ((3 : ℕ) : ℝ) / 13 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v0', c1]; exact hP_adist_1_0 m hm
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v3', c1]; exact hP_adist_1_3 m hm
  · refine strictGapPair_of_far_area (u₁ := ((0 : ℕ) : ℝ) / 13 + 1)
      (u₂ := ((6 : ℕ) : ℝ) / 13 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v0', c2]; exact hP_adist_2_0 m hm
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v6', c2]; exact hP_adist_2_6 m hm
  · refine strictGapPair_of_far_area (u₁ := ((12 : ℕ) : ℝ) / 13)
      (u₂ := ((3 : ℕ) : ℝ) / 13 + 1) hA ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v12, c3]; exact hP_adist_3_12 m hm
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v3', c3]; exact hP_adist_3_3 m hm
  · refine strictGapPair_of_far_area (u₁ := ((6 : ℕ) : ℝ) / 13) (u₂ := ((12 : ℕ) : ℝ) / 13) hA
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v6, c0]; exact hP_adist_0_6 m hm
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v12, c0]; exact hP_adist_0_12 m hm

/-- The paper's route from the measure of the inside: if the set of inside points of `P(m)` has
Lebesgue measure at most the shoelace area `hParea2 m / 2`, then `π ρ² ≤ Area`, so
`3 ρ² < Area`, and the conclusion of `hP_paper_route` holds. -/
theorem hP_paper_route' (m : ℝ) (hm : 6 ≤ m)
    (hV : volume {x | IsInside (hPcurve m) x} ≤ ENNReal.ofReal (hParea2 m / 2)) :
    Real.pi * inradius (hPcurve m) ^ 2 ≤ hParea2 m / 2 ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs1 m) (hPs0 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs2 m) (hPs1 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs3 m) (hPs0 m + 1) ∧
    IsStrictGapPair (inradius (hPcurve m)) (hPcurve m) (hPs0 m) (hPs3 m) := by
  have hpos : 0 < hParea2 m / 2 := by have := hP_area_pos m (by linarith); linarith
  exact ⟨pi_mul_inradius_sq_le hpos.le hV,
    hP_paper_route m hm (three_mul_inradius_sq_lt hpos hV)⟩

/-- The side of the square of `P(m)`: `|b₁ - b₀| = √2 ‖w‖`. -/
theorem hP_side (m : ℝ) (hm : 6 ≤ m) : ‖hPb1 m - hPb0 m‖ = Real.sqrt 2 * ‖hPw m‖ := by
  obtain ⟨e0, e1, -, -⟩ := hP_corners_zw m hm
  rw [norm_sub_rev]
  have h : hPb0 m - hPb1 m = hPw m - Complex.I * hPw m := by
    calc hPb0 m - hPb1 m = (hPz m + hPw m) - (hPz m + Complex.I * hPw m) := by rw [← e0, ← e1]
      _ = hPw m - Complex.I * hPw m := by ring
  rw [h]
  exact (norm_side (hPw m)).1

/-- **`g(P(m)) ≤ side`**: the gap of `P(m)` at the threshold of its inradius is at most the side
`√2 ‖hPw m‖` of its square, for every real `m ≥ 6`. -/
theorem hP_gap_le_side (m : ℝ) (hm : 6 ≤ m) :
    gap (inradius (hPcurve m)) (hPcurve m) ≤ Real.sqrt 2 * ‖hPw m‖ := by
  have h := gap_le_of_isGapPair (hP_strict m hm).1.isGapPair
  rw [hPcurve_periodic m, hP_corner_0 m hm, hP_corner_1 m hm, hP_side m hm] at h
  exact h

/-- **`S(P(m)) ≥ g(P(m))`** for every real `m ≥ 6`. -/
theorem hP_gap_le_supSide (m : ℝ) (hm : 6 ≤ m) :
    gap (inradius (hPcurve m)) (hPcurve m) ≤ supSide (hPcurve m) :=
  (hP_gap_le_side m hm).trans
    (le_supSide (hPcurve_continuous m) (hPcurve_periodic m) (hP_main m hm).2.2.1)

/-- **Theorem for `P(m)` (`gap_hubs.tex`), in one statement, for every real `m ≥ 6`.**
The polygon is a Jordan curve; the square with centre `hPz m` and half-diagonal `hPw m ≠ 0` is
inscribed in it; its corners lie strictly inside the sides `1, 5, 8, 10` (corner `k` is
`(1 - t_k) v_e + t_k v_(e+1)` with `0 < t_k < 1`) and are met in this order along the polygon;
three of its pairs of neighbouring corners, in the order of the paper, have `reach > ρ` (strict
gap pairs for the inradius); and `g ≤ side ≤ S`. -/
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
    Real.sqrt 2 * ‖hPw m‖ ≤ supSide (hPcurve m) := by
  obtain ⟨hord, -, -, -⟩ := hP_nonlocal m hm
  obtain ⟨e0, e1, e2, e3⟩ := hP_corners_zw m hm
  obtain ⟨g10, g21, g30⟩ := hP_strict m hm
  have c0 := hP_corner_0 m hm
  have c1 := hP_corner_1 m hm
  have c2 := hP_corner_2 m hm
  have c3 := hP_corner_3 m hm
  rw [e0] at c0; rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
  have hsq := (hP_main m hm).2.2.1
  exact ⟨hP_jordan m hm, hPw_ne m hm, hsq,
    ⟨hPp0 m, hPp1 m, hPp2 m, hPp3 m, hPp0_mem m hm, hPp1_mem m hm, hPp2_mem m hm, hPp3_mem m hm,
      e0.symm, e1.symm, e2.symm, e3.symm⟩,
    ⟨hPs0 m, hPs1 m, hPs2 m, hPs3 m, hord, ⟨c0, c1, c2, c3⟩, g10, g21, g30⟩,
    hP_gap_le_side m hm,
    le_supSide (hPcurve_continuous m) (hPcurve_periodic m) hsq⟩

end Gap
