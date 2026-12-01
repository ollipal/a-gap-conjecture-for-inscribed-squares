import Mathlib

/-!
# Arcs that avoid the opposite ray (draft `gap_nobottle.tex`, Lemma `nb:W`), in terms of a
continuous angle

The curve is parametrised by `ℝ` with period `1`; `θ u` is a continuous choice of the angle of
the direction from the inside point `c` to the point with parameter `u`, so that
`θ (u + 1) = θ u + 2π` (the curve runs once around `c`).  The direction at `u` is opposite to the
direction at `p` exactly when `cos (θ u - θ p) = -1`.

Not formalised here: the existence of the continuous angle for a Jordan curve and an inside
point, and that its total change is `2π`.
-/

open Set

namespace Gap

/-- The arithmetic core: two changes of angle, each of absolute value less than `π`, do not add
up to `2π`. -/
theorem angle_sum_ne_two_pi {a a' : ℝ} (ha : |a| < Real.pi) (ha' : |a'| < Real.pi) :
    a + a' ≠ 2 * Real.pi := by
  intro h
  have := (abs_lt.1 ha).2
  have := (abs_lt.1 ha').2
  linarith

/-- A continuous function on `[s, t]` that starts at `0` and never takes the values `π`, `-π`
stays strictly between them. -/
theorem abs_lt_pi_of_avoid {f : ℝ → ℝ} {s t : ℝ} (hf : ContinuousOn f (Icc s t)) (h0 : f s = 0)
    (hne : ∀ u ∈ Icc s t, f u ≠ Real.pi ∧ f u ≠ -Real.pi) :
    ∀ u ∈ Icc s t, |f u| < Real.pi := by
  intro u hu
  have hsu : s ≤ u := hu.1
  have hsub : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
  have hfu : ContinuousOn f (Icc s u) := hf.mono hsub
  rw [abs_lt]
  constructor
  · by_contra hcon
    have hle : f u ≤ -Real.pi := not_lt.1 hcon
    have hmem : -Real.pi ∈ Icc (f u) (f s) := ⟨hle, by rw [h0]; linarith [Real.pi_pos]⟩
    obtain ⟨v, hv, hvv⟩ := intermediate_value_Icc' hsu hfu hmem
    exact (hne v (hsub hv)).2 hvv
  · by_contra hcon
    have hle : Real.pi ≤ f u := not_lt.1 hcon
    have hmem : Real.pi ∈ Icc (f s) (f u) := ⟨by rw [h0]; exact Real.pi_pos.le, hle⟩
    obtain ⟨v, hv, hvv⟩ := intermediate_value_Icc hsu hfu hmem
    exact (hne v (hsub hv)).1 hvv

/-- Along an arc that starts at the parameter `s` and on which the direction is never opposite
to the direction at `s`, the angle stays within less than `π` of its initial value. -/
theorem abs_angle_lt_pi {θ : ℝ → ℝ} (hθ : Continuous θ) {s t : ℝ}
    (hne : ∀ u ∈ Icc s t, Real.cos (θ u - θ s) ≠ -1) :
    ∀ u ∈ Icc s t, |θ u - θ s| < Real.pi := by
  apply abs_lt_pi_of_avoid (f := fun u => θ u - θ s)
  · exact (hθ.sub continuous_const).continuousOn
  · simp
  · intro u hu
    refine ⟨fun h => hne u hu ?_, fun h => hne u hu ?_⟩
    · rw [h, Real.cos_pi]
    · rw [h, Real.cos_neg, Real.cos_pi]

/-- If two closed arcs `[s, s + ls]`, `[t, t + lt]` of the circle `ℝ/ℤ` (`s ≤ t < s + 1`,
lengths in `[0, 1)`) cover the circle, then the first contains the arc from `s` to `t` and the
second the arc from `t` to `s + 1`. -/
theorem arcs_of_cover {s t ls lt : ℝ} (hst : s ≤ t) (ht1 : t < s + 1) (hls0 : 0 ≤ ls)
    (hls1 : ls < 1)
    (hlt1 : lt < 1)
    (hcov : ∀ u : ℝ, ∃ n : ℤ, (s + n ≤ u ∧ u ≤ s + ls + n) ∨ (t + n ≤ u ∧ u ≤ t + lt + n)) :
    t ≤ s + ls ∧ s + 1 ≤ t + lt := by
  have key : t ≤ s + ls := by
    by_contra hcon
    have hcon : s + ls < t := not_le.1 hcon
    -- a point just before `t`, after both `s + ls` and `t + lt - 1`
    set u := (max (s + ls) (t + lt - 1) + t) / 2 with hu
    have hm : max (s + ls) (t + lt - 1) < t := max_lt hcon (by linarith)
    have hu1 : max (s + ls) (t + lt - 1) < u := by rw [hu]; linarith
    have hu2 : u < t := by rw [hu]; linarith
    have hu3 : s + ls < u := lt_of_le_of_lt (le_max_left _ _) hu1
    have hu4 : t + lt - 1 < u := lt_of_le_of_lt (le_max_right _ _) hu1
    obtain ⟨n, h | h⟩ := hcov u
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        linarith [h.2]
      · subst hn; simp at h; linarith [h.2]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [h.1]
    · rcases lt_or_ge n 0 with hn | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        linarith [h.2]
      · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [h.1]
  refine ⟨key, ?_⟩
  by_contra hcon
  have hcon : t + lt < s + 1 := not_le.1 hcon
  -- a point just before `s + 1`, after both `t + lt` and `s + ls`
  set u := (max (t + lt) (s + ls) + (s + 1)) / 2 with hu
  have hm : max (t + lt) (s + ls) < s + 1 := max_lt hcon (by linarith)
  have hu1 : max (t + lt) (s + ls) < u := by rw [hu]; linarith
  have hu2 : u < s + 1 := by rw [hu]; linarith
  have hu3 : t + lt < u := lt_of_le_of_lt (le_max_left _ _) hu1
  have hu4 : s + ls < u := lt_of_le_of_lt (le_max_right _ _) hu1
  obtain ⟨n, h | h⟩ := hcov u
  · rcases lt_or_ge n 1 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hn
      linarith [h.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [h.1]
  · rcases lt_or_ge n 1 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hn
      linarith [h.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [h.1]

/-- **Lemma `nb:W`, given the continuous angle.**  Let `θ` be a continuous angle with
`θ (s + 1) = θ s + 2π`.  Let two closed arcs start at the parameters `s ≤ t < s + 1`, with
lengths `ls, lt ∈ [0, 1)`, and suppose that on each arc the direction is never opposite to the
direction at its starting point.  Then the two arcs do not cover the circle. -/
theorem no_pair_cover_of_angle {θ : ℝ → ℝ} (hθ : Continuous θ) {s t ls lt : ℝ}
    (hper : θ (s + 1) = θ s + 2 * Real.pi)
    (hst : s ≤ t) (ht1 : t < s + 1) (hls0 : 0 ≤ ls) (hls1 : ls < 1) (hlt1 : lt < 1)
    (h1 : ∀ u ∈ Icc s (s + ls), Real.cos (θ u - θ s) ≠ -1)
    (h2 : ∀ u ∈ Icc t (t + lt), Real.cos (θ u - θ t) ≠ -1) :
    ¬ ∀ u : ℝ, ∃ n : ℤ, (s + n ≤ u ∧ u ≤ s + ls + n) ∨ (t + n ≤ u ∧ u ≤ t + lt + n) := by
  intro hcov
  obtain ⟨hA, hB⟩ := arcs_of_cover hst ht1 hls0 hls1 hlt1 hcov
  have ha := abs_angle_lt_pi hθ h1 t ⟨hst, hA⟩
  have hb := abs_angle_lt_pi hθ h2 (s + 1) ⟨by linarith, hB⟩
  exact angle_sum_ne_two_pi ha hb (by rw [hper]; ring)

end Gap
