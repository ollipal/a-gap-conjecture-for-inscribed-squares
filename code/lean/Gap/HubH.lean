import Gap.HubHData
import Gap.Defs

/-!
# The hub family `H(m)`: area, the inscribed square, and the far vertices

Draft: `gap_hubs.tex` (Lemma on area and two far points; Theorem for `H(m)`, every real
`m ≥ 28`).  The corners `(hHx i m, hHy i m)` and the 120 sign conditions for simplicity are in
`Gap/HubHData.lean` (generated).  Here:

* `gapPair_of_two_far`: the two-far-points lemma, for the notion of gap pair of `Gap/Defs.lean`;
* `hH_area`: twice the signed area (shoelace sum) is `7648 - 412 m + 255 m²`, positive;
* `hH_square`: the four printed points form a square of side² `3988088116/2405601`;
* `hH_on_sides`: they lie strictly inside the sides `0, 6, 11, 11`, in this order, for `m ≥ 28`;
* `hH_far`: for three of the four corners, the far-vertex inequalities `3|v - a|² > Area`.

The three statements left open here (that the separation tests make the polygon a Jordan
curve, a bound for the inradius of that curve, and that the named vertices lie on the two arcs)
are proved in `Gap/HubHSimple.lean` and `Gap/HubHCurve.lean`; the bound for the inradius used
there is half the height of the polygon, not the area bound `π ρ² ≤ Area`.  See `hH_main`.
-/

namespace Gap

/-- **Two far points.**  If `3 ρ² ≤ A` and each of the two arcs between the parameters `s`
and `t` contains a point `x` with `3 |x - φ s|² > A`, then `(s, t)` is a gap pair for the
threshold `ρ`: `reach ≥ ρ`. -/
theorem gapPair_of_two_far (φ : ℝ → ℂ) {ρ A s t : ℝ} (hA : 3 * ρ ^ 2 ≤ A)
    (hst : s < t) (hts : t < s + 1)
    (h1 : ∃ u ∈ Set.Icc s t, A < 3 * ‖φ u - φ s‖ ^ 2)
    (h2 : ∃ u ∈ Set.Icc t (s + 1), A < 3 * ‖φ u - φ s‖ ^ 2) : IsGapPair ρ φ s t := by
  have key : ∀ u, A < 3 * ‖φ u - φ s‖ ^ 2 → ρ ≤ ‖φ u - φ s‖ := by
    intro u hu
    have hn : 0 ≤ ‖φ u - φ s‖ := norm_nonneg _
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_self_le_mul_self hn hlt.le]
  obtain ⟨u, hu, hu'⟩ := h1
  obtain ⟨v, hv, hv'⟩ := h2
  exact ⟨hst, hts, ⟨u, hu, key u hu'⟩, ⟨v, hv, key v hv'⟩⟩

/-- The same with the area bound `π ρ² ≤ A` of an inscribed disc. -/
theorem gapPair_of_two_far_pi (φ : ℝ → ℂ) {ρ A s t : ℝ}
    (hA : Real.pi * ρ ^ 2 ≤ A) (hst : s < t) (hts : t < s + 1)
    (h1 : ∃ u ∈ Set.Icc s t, A < 3 * ‖φ u - φ s‖ ^ 2)
    (h2 : ∃ u ∈ Set.Icc t (s + 1), A < 3 * ‖φ u - φ s‖ ^ 2) : IsGapPair ρ φ s t := by
  apply gapPair_of_two_far φ _ hst hts h1 h2
  nlinarith [Real.pi_gt_three, sq_nonneg ρ]

/-- Twice the signed area of `H(m)` (shoelace sum over the 16 sides). -/
def hHarea2 (m : ℝ) : ℝ :=
  (hHx0 m * hHy1 m - hHx1 m * hHy0 m) + (hHx1 m * hHy2 m - hHx2 m * hHy1 m) + (hHx2 m * hHy3 m - hHx3 m * hHy2 m) + (hHx3 m * hHy4 m - hHx4 m * hHy3 m) + (hHx4 m * hHy5 m - hHx5 m * hHy4 m) + (hHx5 m * hHy6 m - hHx6 m * hHy5 m) + (hHx6 m * hHy7 m - hHx7 m * hHy6 m) + (hHx7 m * hHy8 m - hHx8 m * hHy7 m) + (hHx8 m * hHy9 m - hHx9 m * hHy8 m) + (hHx9 m * hHy10 m - hHx10 m * hHy9 m) + (hHx10 m * hHy11 m - hHx11 m * hHy10 m) + (hHx11 m * hHy12 m - hHx12 m * hHy11 m) + (hHx12 m * hHy13 m - hHx13 m * hHy12 m) + (hHx13 m * hHy14 m - hHx14 m * hHy13 m) + (hHx14 m * hHy15 m - hHx15 m * hHy14 m) + (hHx15 m * hHy0 m - hHx0 m * hHy15 m)

/-- The shoelace sum is `7648 - 412 m + 255 m²`, for every `m`. -/
theorem hH_area (m : ℝ) : hHarea2 m = 7648 - 412 * m + 255 * m ^ 2 := by
  simp only [hHarea2, hHx0, hHy0, hHx1, hHy1, hHx2, hHy2, hHx3, hHy3, hHx4, hHy4, hHx5, hHy5, hHx6, hHy6, hHx7, hHy7, hHx8, hHy8, hHx9, hHy9, hHx10, hHy10, hHx11, hHy11, hHx12, hHy12, hHx13, hHy13, hHx14, hHy14, hHx15, hHy15]
  ring

/-- The area is positive (for every real `m`). -/
theorem hH_area_pos (m : ℝ) : 0 < hHarea2 m := by
  rw [hH_area]; nlinarith [sq_nonneg (m - 1)]

/-- The four corners of the square of `H(m)`; they do not depend on `m`. -/
noncomputable def hHa0 : ℝ × ℝ := (19576 / 1551, 15)
/-- Second corner. -/
noncomputable def hHa1 : ℝ × ℝ := (61822 / 1551, -23675 / 1551)
/-- Third corner. -/
noncomputable def hHa2 : ℝ × ℝ := (36254 / 517, 18571 / 1551)
/-- Fourth corner. -/
noncomputable def hHa3 : ℝ × ℝ := (22172 / 517, 21837 / 517)

/-- **The four points form a square**, positively oriented: each side is the previous one
turned by a quarter turn; the side squared is `3988088116/2405601`. -/
theorem hH_square :
    (hHa2.1 - hHa1.1 = -(hHa1.2 - hHa0.2) ∧ hHa2.2 - hHa1.2 = hHa1.1 - hHa0.1) ∧
    (hHa3.1 - hHa2.1 = -(hHa2.2 - hHa1.2) ∧ hHa3.2 - hHa2.2 = hHa2.1 - hHa1.1) ∧
    (hHa0.1 - hHa3.1 = -(hHa3.2 - hHa2.2) ∧ hHa0.2 - hHa3.2 = hHa3.1 - hHa2.1) ∧
    (hHa1.1 - hHa0.1) ^ 2 + (hHa1.2 - hHa0.2) ^ 2 = 3988088116 / 2405601 := by
  simp only [hHa0, hHa1, hHa2, hHa3]
  norm_num

/-- **The corners lie strictly inside the sides `0, 6, 11, 11`**, the two on side `11` in the
order `hHa2`, `hHa3`, for every real `m ≥ 28` (indeed whenever `8 m + 19 > 0` and the first
parameter is positive). -/
theorem hH_on_sides (m : ℝ) (hm : 28 ≤ m) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ hHa0.1 = hHx0 m + t * (hHx1 m - hHx0 m) ∧
      hHa0.2 = hHy0 m + t * (hHy1 m - hHy0 m)) ∧
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ hHa1.1 = hHx6 m + t * (hHx7 m - hHx6 m) ∧
      hHa1.2 = hHy6 m + t * (hHy7 m - hHy6 m)) ∧
    (∃ t u : ℝ, 0 < t ∧ t < u ∧ u < 1 ∧
      hHa2.1 = hHx11 m + t * (hHx12 m - hHx11 m) ∧ hHa2.2 = hHy11 m + t * (hHy12 m - hHy11 m) ∧
      hHa3.1 = hHx11 m + u * (hHx12 m - hHx11 m) ∧
      hHa3.2 = hHy11 m + u * (hHy12 m - hHy11 m)) := by
  have hd : (0 : ℝ) < 8 * m + 19 := by linarith
  refine ⟨⟨(19576 / 1551 + 8 * m + 4) / (8 * m + 19), ?_, ?_, ?_, ?_⟩,
    ⟨43210 / 44979, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨453 / 41877, 14535 / 41877, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩⟩
  · apply div_pos _ hd; linarith
  · rw [div_lt_one hd]; linarith
  · simp only [hHa0, hHx0, hHx1]; field_simp; ring
  · simp only [hHa0, hHy0, hHy1]; ring
  all_goals
    simp only [hHa1, hHa2, hHa3, hHx6, hHx7, hHy6, hHy7, hHx11, hHx12, hHy11, hHy12]
    norm_num

/-- **Far vertices.**  For every real `m ≥ 28` and `a` one of the corners `hHa0`, `hHa1`,
`hHa2`, `hHa3`, the vertices named by the program satisfy `3 |v - a|² > Area = hHarea2 / 2`:
`a0`: vertices 4, 0, 14;  `a1`: 4, 0, 9;  `a2`: 8, 0;  `a3`: 14, 4. -/
theorem hH_far (m : ℝ) (hm : 28 ≤ m) :
    (hHarea2 m / 2 < 3 * ((hHx4 m - hHa0.1) ^ 2 + (hHy4 m - hHa0.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx0 m - hHa0.1) ^ 2 + (hHy0 m - hHa0.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx14 m - hHa0.1) ^ 2 + (hHy14 m - hHa0.2) ^ 2)) ∧
    (hHarea2 m / 2 < 3 * ((hHx4 m - hHa1.1) ^ 2 + (hHy4 m - hHa1.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx0 m - hHa1.1) ^ 2 + (hHy0 m - hHa1.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx9 m - hHa1.1) ^ 2 + (hHy9 m - hHa1.2) ^ 2)) ∧
    (hHarea2 m / 2 < 3 * ((hHx8 m - hHa2.1) ^ 2 + (hHy8 m - hHa2.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx0 m - hHa2.1) ^ 2 + (hHy0 m - hHa2.2) ^ 2)) ∧
    (hHarea2 m / 2 < 3 * ((hHx14 m - hHa3.1) ^ 2 + (hHy14 m - hHa3.2) ^ 2) ∧
     hHarea2 m / 2 < 3 * ((hHx4 m - hHa3.1) ^ 2 + (hHy4 m - hHa3.2) ^ 2)) := by
  have ht : 0 ≤ m - 28 := by linarith
  have ht2 := mul_nonneg ht ht
  rw [hH_area]
  simp only [hHa0, hHa1, hHa2, hHa3, hHx0, hHy0, hHx4, hHy4, hHx8, hHy8, hHx9, hHy9, hHx14,
    hHy14]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [ht, ht2]

end Gap
