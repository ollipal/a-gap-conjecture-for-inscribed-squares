import Gap.Strong

/-!
# The gap as a function of the threshold (draft `gap_thresholds.tex`, Proposition `str:profile`)

For a continuous closed curve `φ`:
* `gap_mono`: `r ↦ g_r` is nondecreasing (as long as a pair exists at the larger threshold);
* `gap_leftContinuous`, `continuousWithinAt_gap`: `r ↦ g_r` is continuous from the left;
* `gap_eq_of_realising_pair`, `exists_realising_pair_of_gap_eq`, `plateau_iff`: some pair that
  realises `g_r` is a gap pair for a larger threshold `r'` if and only if `g_{r'} = g_r`
  (part (3): plateaus and ramps).
-/

open Set

namespace Gap

/-- A gap pair for a threshold is a gap pair for every smaller threshold. -/
lemma isGapPair_mono {φ : ℝ → ℂ} {r r' s t : ℝ} (h : r ≤ r') (hp : IsGapPair r' φ s t) :
    IsGapPair r φ s t := by
  obtain ⟨h1, h2, ⟨u, hu, hur⟩, ⟨v, hv, hvr⟩⟩ := hp
  exact ⟨h1, h2, ⟨u, hu, h.trans hur⟩, ⟨v, hv, h.trans hvr⟩⟩

/-- **Proposition `str:profile` (1), monotonicity.** -/
theorem gap_mono {φ : ℝ → ℂ} {r r' : ℝ} (h : r ≤ r') (hne : ∃ s t, IsGapPair r' φ s t) :
    gap r φ ≤ gap r' φ :=
  le_gap hne fun _ _ h' => gap_le_of_isGapPair (isGapPair_mono h h')

/-- Monotonicity in the form of the draft: thresholds up to the diameter. -/
theorem gap_mono_of_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (hfar : ∃ s u, r' ≤ ‖φ u - φ s‖) :
    gap r φ ≤ gap r' φ :=
  gap_mono h ((exists_isGapPair_iff_far hc hp (hr.trans_le h)).2 hfar)

/-- **Proposition `str:profile` (2), continuity from the left**, `ε`–`η` form. -/
theorem gap_leftContinuous {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r ε : ℝ} (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) (hε : 0 < ε) :
    ∃ η > 0, ∀ r', r - η ≤ r' → r' ≤ r → gap r φ - ε ≤ gap r' φ ∧ gap r' φ ≤ gap r φ := by
  obtain ⟨η, hη, h⟩ := gap_lowerSemicontinuous hc hp hr hε
  have hne : ∃ s t, IsGapPair r φ s t := (exists_isGapPair_iff_far hc hp hr).2 hfar
  refine ⟨η, hη, fun r' h1 h2 => ⟨?_, gap_mono h2 hne⟩⟩
  obtain ⟨s, t, hst⟩ := hne
  exact h φ hp (fun t => by simp [hη.le]) r' h1 ⟨s, t, isGapPair_mono h2 hst⟩

/-- Continuity from the left as a statement of Mathlib. -/
theorem continuousWithinAt_gap {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) :
    ContinuousWithinAt (fun x => gap x φ) (Iic r) r := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := gap_leftContinuous hc hp hr hfar (half_pos hε)
  refine ⟨η, hη, fun x hx hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hx' : x ≤ r := hx
  obtain ⟨h1, h2⟩ := h x (by have := abs_lt.1 hd; linarith) hx'
  rw [abs_lt]; constructor <;> linarith

/-- **Proposition `str:profile` (3), (a) ⇒ (b).**  If a pair that realises `g_r` is also a gap
pair for a threshold `r' ≥ r` (its reach is at least `r'`), then `g_{r'} = g_r`. -/
theorem gap_eq_of_realising_pair {φ : ℝ → ℂ} {r r' s t : ℝ} (h : r ≤ r')
    (hreal : ‖φ s - φ t‖ = gap r φ) (hst' : IsGapPair r' φ s t) : gap r' φ = gap r φ :=
  le_antisymm ((gap_le_of_isGapPair hst').trans hreal.le) (gap_mono h ⟨s, t, hst'⟩)

/-- **Proposition `str:profile` (3), (b) ⇒ (a).**  If `g_{r'} = g_r` with `r ≤ r'`, some pair that
realises `g_r` is a gap pair for `r'`. -/
theorem exists_realising_pair_of_gap_eq {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r')
    (hfar : ∃ s u, r' ≤ ‖φ u - φ s‖) (heq : gap r' φ = gap r φ) :
    ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = gap r φ ∧ IsGapPair r' φ s t := by
  obtain ⟨s, t, hst, hd⟩ := exists_isGapPair_eq_gap_of_far hc hp (hr.trans_le h) hfar
  exact ⟨s, t, isGapPair_mono h hst, hd.trans heq, hst⟩

/-- **Proposition `str:profile` (3)**: plateau if and only if some realising pair has larger
reach. -/
theorem plateau_iff {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r r' : ℝ}
    (hr : 0 < r) (h : r ≤ r') (hfar : ∃ s u, r' ≤ ‖φ u - φ s‖) :
    gap r' φ = gap r φ ↔
      ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = gap r φ ∧ IsGapPair r' φ s t :=
  ⟨exists_realising_pair_of_gap_eq hc hp hr h hfar,
    fun ⟨_, _, _, hd, hst'⟩ => gap_eq_of_realising_pair h hd hst'⟩

end Gap
