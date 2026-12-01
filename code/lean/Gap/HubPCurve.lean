import Gap.HubPSquare

/-!
# `P(m)` as a closed curve: Jordan curve, inscribed square, the square is non-local

Draft: `gap_hubs.tex`, the 13-gon `P(m)`.  The polygon is the closed curve
`hPcurve m = polyParam 13 (hPv m)` (`Gap/HubPSimple.lean`, generated, where it is proved
injective on `[0, 1)`).  The square has its corners `hPb0 … hPb3` on the sides 1, 5, 8, 10, at
the parameters `hPp k m = hPN k m / hPD m` (`Gap/HubPSquare.lean`, generated).  For every real
`m ≥ 6`:

* `hP_corner_k`: the corners of the square are the points of the curve at the parameters
  `hPs0 m < hPs1 m < hPs2 m < hPs3 m < hPs0 m + 1`;
* `hP_nonlocal`: the pairs of neighbouring corners `(b₀, b₃)`, `(b₁, b₀)`, `(b₂, b₁)` are gap
  pairs for the inradius of the curve.  The far points are the corners 7 and 12 (from `b₀`),
  12 and 3 (from `b₁`), 0 and 7 (from `b₂`), each at distance at least half the height of the
  polygon, which bounds the inradius;
* `hP_main` collects everything.  No hypothesis remains.
-/

set_option linter.unnecessarySeqFocus false

open Set

namespace Gap

lemma hPcurve_continuous (m : ℝ) : Continuous (hPcurve m) :=
  polyParam_continuous (by norm_num) _

lemma hPcurve_periodic (m : ℝ) : Function.Periodic (hPcurve m) 1 := polyParam_periodic _ _

/-- Value of the curve on side `i`. -/
lemma hPcurve_side (m : ℝ) {i : ℕ} (hi : i < 13) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    hPcurve m (((i : ℝ) + t) / 13) =
      ((1 - t : ℝ) : ℂ) * hPv m i + ((t : ℝ) : ℂ) * hPv m ((i + 1) % 13) := by
  have := polyParam_eval (n := 13) (hPv m) hi h0 h1
  rw [show ((13 : ℕ) : ℝ) = 13 by norm_num] at this
  exact this

/-- Value of the curve at corner `i`. -/
lemma hPcurve_vertex (m : ℝ) {i : ℕ} (hi : i < 13) : hPcurve m ((i : ℝ) / 13) = hPv m i := by
  have := polyParam_vertex (n := 13) (hPv m) hi
  rw [show ((13 : ℕ) : ℝ) = 13 by norm_num] at this
  exact this

/-- Parameter on the curve of corner 0 of the square (side 1). -/
noncomputable def hPs0 (m : ℝ) : ℝ := (((1 : ℕ) : ℝ) + hPp0 m) / 13
/-- Corner 1 of the square (side 5). -/
noncomputable def hPs1 (m : ℝ) : ℝ := (((5 : ℕ) : ℝ) + hPp1 m) / 13
/-- Corner 2 of the square (side 8). -/
noncomputable def hPs2 (m : ℝ) : ℝ := (((8 : ℕ) : ℝ) + hPp2 m) / 13
/-- Corner 3 of the square (side 10). -/
noncomputable def hPs3 (m : ℝ) : ℝ := (((10 : ℕ) : ℝ) + hPp3 m) / 13

theorem hP_corner_0 (m : ℝ) (hm : 6 ≤ m) : hPcurve m (hPs0 m) = hPb0 m :=
  hPcurve_side m (i := 1) (by norm_num) (hPp0_mem m hm).1.le (hPp0_mem m hm).2

theorem hP_corner_1 (m : ℝ) (hm : 6 ≤ m) : hPcurve m (hPs1 m) = hPb1 m :=
  hPcurve_side m (i := 5) (by norm_num) (hPp1_mem m hm).1.le (hPp1_mem m hm).2

theorem hP_corner_2 (m : ℝ) (hm : 6 ≤ m) : hPcurve m (hPs2 m) = hPb2 m :=
  hPcurve_side m (i := 8) (by norm_num) (hPp2_mem m hm).1.le (hPp2_mem m hm).2

theorem hP_corner_3 (m : ℝ) (hm : 6 ≤ m) : hPcurve m (hPs3 m) = hPb3 m :=
  hPcurve_side m (i := 10) (by norm_num) (hPp3_mem m hm).1.le (hPp3_mem m hm).2

/-- **The square of `P(m)` is non-local**, for every real `m ≥ 6`: the corners of the square are
the points of the curve at the parameters `s₀ < s₁ < s₂ < s₃ < s₀ + 1`, and the pairs of
neighbouring corners `(b₀, b₃)`, `(b₁, b₀)`, `(b₂, b₁)` are gap pairs for the inradius of the
curve: `reach ≥ ρ`. -/
theorem hP_nonlocal (m : ℝ) (hm : 6 ≤ m) :
    (hPs0 m < hPs1 m ∧ hPs1 m < hPs2 m ∧ hPs2 m < hPs3 m ∧ hPs3 m < hPs0 m + 1) ∧
    IsGapPair (inradius (hPcurve m)) (hPcurve m) (hPs0 m) (hPs3 m) ∧
    IsGapPair (inradius (hPcurve m)) (hPcurve m) (hPs1 m) (hPs0 m + 1) ∧
    IsGapPair (inradius (hPcurve m)) (hPcurve m) (hPs2 m) (hPs1 m + 1) := by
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
  have v7 : hPcurve m (((7 : ℕ) : ℝ) / 13) = hPv m 7 := hPcurve_vertex m (by norm_num)
  have v12 : hPcurve m (((12 : ℕ) : ℝ) / 13) = hPv m 12 := hPcurve_vertex m (by norm_num)
  have v0' : hPcurve m (((0 : ℕ) : ℝ) / 13 + 1) = hPv m 0 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v3' : hPcurve m (((3 : ℕ) : ℝ) / 13 + 1) = hPv m 3 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have v7' : hPcurve m (((7 : ℕ) : ℝ) / 13 + 1) = hPv m 7 := by
    rw [hp]; exact hPcurve_vertex m (by norm_num)
  have c0 := hP_corner_0 m hm
  have c1 := hP_corner_1 m hm
  have c2 := hP_corner_2 m hm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e0, e1]; linarith
  · rw [e1, e2]; linarith
  · rw [e2, e3]; linarith
  · rw [e0, e3]; linarith
  · refine gapPair_of_far (u₁ := ((7 : ℕ) : ℝ) / 13) (u₂ := ((12 : ℕ) : ℝ) / 13) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e3]; linarith
    · rw [e0, e3]; linarith
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v7, c0]; exact hP_dist_0_7 m hm
    · rw [e0, e3]; constructor <;> (push_cast; linarith)
    · rw [v12, c0]; exact hP_dist_0_12 m hm
  · refine gapPair_of_far (u₁ := ((12 : ℕ) : ℝ) / 13) (u₂ := ((3 : ℕ) : ℝ) / 13 + 1) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0, e1]; linarith
    · rw [e0, e1]; linarith
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v12, c1]; exact hP_dist_1_12 m hm
    · rw [e0, e1]; constructor <;> (push_cast; linarith)
    · rw [v3', c1]; exact hP_dist_1_3 m hm
  · refine gapPair_of_far (u₁ := ((0 : ℕ) : ℝ) / 13 + 1) (u₂ := ((7 : ℕ) : ℝ) / 13 + 1) hR ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v0', c2]; exact hP_dist_2_0 m hm
    · rw [e1, e2]; constructor <;> (push_cast; linarith)
    · rw [v7', c2]; exact hP_dist_2_7 m hm

/-- `P(m)` is a Jordan curve in the sense of `Gap.IsJordanParam`, for every real `m ≥ 6`. -/
theorem hP_jordan (m : ℝ) (hm : 6 ≤ m) : IsJordanParam (hPcurve m) :=
  ⟨hPcurve_continuous m, hPcurve_periodic m, hPcurve_injOn m hm⟩

/-- Centre of the square of `P(m)`. -/
noncomputable def hPz (m : ℝ) : ℂ := (hPb0 m + hPb2 m) / 2
/-- Half-diagonal of the square of `P(m)`. -/
noncomputable def hPw (m : ℝ) : ℂ := hPb0 m - hPz m

lemma hP_corners_zw (m : ℝ) (hm : 6 ≤ m) :
    hPb0 m = hPz m + hPw m ∧ hPb1 m = hPz m + Complex.I * hPw m ∧
    hPb2 m = hPz m - hPw m ∧ hPb3 m = hPz m - Complex.I * hPw m := by
  obtain ⟨h1, h2⟩ := hP_square m hm
  have hb1 : hPb1 m = hPz m + Complex.I * hPw m := by
    unfold hPw hPz
    linear_combination (-(1 - Complex.I) / 2) * h1 + (hPb1 m / 2 - hPb0 m / 2) * Complex.I_sq
  refine ⟨?_, hb1, ?_, ?_⟩
  · unfold hPw; ring
  · unfold hPw hPz; ring
  · unfold hPw hPz at hb1 ⊢
    linear_combination h2 - Complex.I * hb1 - ((hPb0 m - hPb2 m) / 2) * Complex.I_sq

/-- The half-diagonal is not zero: the square is not degenerate. -/
lemma hPw_ne (m : ℝ) (hm : 6 ≤ m) : hPw m ≠ 0 := by
  obtain ⟨e0, -, e2, -⟩ := hP_corners_zw m hm
  intro hw
  have h02 : hPb0 m = hPb2 m := by rw [e0, e2, hw]; ring
  have hinj := hPcurve_injOn m hm
  obtain ⟨hord, -⟩ := hP_nonlocal m hm
  obtain ⟨p0a, p0b⟩ := hPp0_mem m hm
  obtain ⟨p2a, p2b⟩ := hPp2_mem m hm
  have e0' : hPs0 m = (1 + hPp0 m) / 13 := by unfold hPs0; norm_num
  have e2' : hPs2 m = (8 + hPp2 m) / 13 := by unfold hPs2; norm_num
  have m0 : hPs0 m ∈ Ico (0 : ℝ) 1 := by
    rw [e0']; constructor <;> [positivity; (rw [div_lt_one (by norm_num)]; linarith)]
  have m2 : hPs2 m ∈ Ico (0 : ℝ) 1 := by
    rw [e2']; constructor <;> [positivity; (rw [div_lt_one (by norm_num)]; linarith)]
  have heq : hPcurve m (hPs0 m) = hPcurve m (hPs2 m) := by
    rw [hP_corner_0 m hm, hP_corner_2 m hm, h02]
  have := hinj m0 m2 heq
  linarith [hord.1, hord.2.1]

/-- **Theorem for `P(m)`, every real `m ≥ 6`, with no hypothesis.**  The polygon is a Jordan
curve; the square with centre `hPz m` and half-diagonal `hPw m ≠ 0` is inscribed in it; its
corners `z + w`, `z + i w`, `z - w`, `z - i w` are met in this order along the curve, at the
parameters `s₀ < s₁ < s₂ < s₃ < s₀ + 1`; and the pairs of neighbouring corners `(s₀, s₃)`,
`(s₁, s₀ + 1)`, `(s₂, s₁ + 1)` are gap pairs for the inradius of the curve (`reach ≥ ρ`): the
square is non-local. -/
theorem hP_main (m : ℝ) (hm : 6 ≤ m) :
    IsJordanParam (hPcurve m) ∧ hPw m ≠ 0 ∧ IsInscribedSquare (hPcurve m) (hPz m) (hPw m) ∧
    ∃ s₀ s₁ s₂ s₃ : ℝ, (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
      (hPcurve m s₀ = hPz m + hPw m ∧ hPcurve m s₁ = hPz m + Complex.I * hPw m ∧
        hPcurve m s₂ = hPz m - hPw m ∧ hPcurve m s₃ = hPz m - Complex.I * hPw m) ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₀ s₃ ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₁ (s₀ + 1) ∧
      IsGapPair (inradius (hPcurve m)) (hPcurve m) s₂ (s₁ + 1) := by
  obtain ⟨hord, g03, g10, g21⟩ := hP_nonlocal m hm
  obtain ⟨e0, e1, e2, e3⟩ := hP_corners_zw m hm
  have c0 := hP_corner_0 m hm
  have c1 := hP_corner_1 m hm
  have c2 := hP_corner_2 m hm
  have c3 := hP_corner_3 m hm
  rw [e0] at c0; rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
  exact ⟨hP_jordan m hm, hPw_ne m hm, ⟨⟨_, c0⟩, ⟨_, c1⟩, ⟨_, c2⟩, ⟨_, c3⟩⟩,
    hPs0 m, hPs1 m, hPs2 m, hPs3 m, hord, ⟨c0, c1, c2, c3⟩, g03, g10, g21⟩

end Gap
