import Gap.Defs

/-!
# The reach, as in the draft, and its relation to gap pairs

The draft defines `reach(a, b)` as the minimum over the two arcs from `a` to `b` of the largest
distance from `a`, and `g` through the condition `reach(a, b) ≥ ρ`.  Here that definition is
written down for parameters `s ≤ t ≤ s + 1` and shown to be equivalent to the condition used in
`IsGapPair`.
-/

open Set

namespace Gap

/-- The largest distance from `φ s` on the parameter arc `[a, b]`. -/
noncomputable def arcMax (φ : ℝ → ℂ) (s a b : ℝ) : ℝ :=
  sSup ((fun u => ‖φ u - φ s‖) '' Icc a b)

/-- `reach (φ s, φ t)`: the smaller of the largest distances from `φ s` on the two arcs. -/
noncomputable def reach (φ : ℝ → ℂ) (s t : ℝ) : ℝ :=
  min (arcMax φ s s t) (arcMax φ s t (s + 1))

lemma le_arcMax_iff {φ : ℝ → ℂ} (hc : Continuous φ) {s a b r : ℝ} (hab : a ≤ b) :
    r ≤ arcMax φ s a b ↔ ∃ u ∈ Icc a b, r ≤ ‖φ u - φ s‖ := by
  have hcont : ContinuousOn (fun u => ‖φ u - φ s‖) (Icc a b) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hcont
  have hbdd : BddAbove ((fun u => ‖φ u - φ s‖) '' Icc a b) :=
    ⟨‖φ m - φ s‖, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have heq : arcMax φ s a b = ‖φ m - φ s‖ :=
    le_antisymm (csSup_le ⟨_, mem_image_of_mem _ hm⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
      (le_csSup hbdd (mem_image_of_mem _ hm))
  rw [heq]
  constructor
  · intro h
    exact ⟨m, hm, h⟩
  · rintro ⟨u, hu, h⟩
    exact h.trans (hmax hu)

/-- For a continuous curve, `(s, t)` is a gap pair for `r` exactly when `s < t < s + 1` and
`r ≤ reach (φ s, φ t)`. -/
theorem isGapPair_iff_le_reach {φ : ℝ → ℂ} (hc : Continuous φ) {r s t : ℝ} :
    IsGapPair r φ s t ↔ s < t ∧ t < s + 1 ∧ r ≤ reach φ s t := by
  unfold IsGapPair reach
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, le_min ((le_arcMax_iff hc h1.le).2 h3) ((le_arcMax_iff hc h2.le).2 h4)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (le_arcMax_iff hc h1.le).1 (h3.trans (min_le_left _ _)),
      (le_arcMax_iff hc h2.le).1 (h3.trans (min_le_right _ _))⟩

end Gap
