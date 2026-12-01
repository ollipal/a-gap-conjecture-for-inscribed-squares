import Gap.Inradius
import Gap.Reach

/-!
# Lemma (basic) 3, 4, 5 of the draft: similarities, the three-point bound, the circle

* `gap_smul_add`: `g_{|a| r}(a φ + b) = |a| g_r(φ)` for `a ≠ 0` (similarities that preserve
  orientation; Lemma (basic) 3).
* `le_mul_gap`: if `reach(a, b) ≤ T |a - b|` for all pairs, then `r ≤ T g_r` (Lemma (basic) 4:
  `g ≥ ρ / T`, in the form that needs no convention for `T = ∞`).
* `gap_circle`: for the circle of radius `R` and `0 < r ≤ 2R`, `g_r = r` (Lemma (basic) 5 is the
  case `r = R`, the inradius of the circle; that the inradius of the circle is `R` is not
  formalised).
-/

open Set
open scoped Pointwise

namespace Gap

/-! ### Similarities -/

lemma isGapPair_smul_add {φ : ℝ → ℂ} {a b : ℂ} (ha : a ≠ 0) {r s t : ℝ} :
    IsGapPair (‖a‖ * r) (fun x => a * φ x + b) s t ↔ IsGapPair r φ s t := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have key : ∀ u, ‖a‖ * r ≤ ‖(a * φ u + b) - (a * φ s + b)‖ ↔ r ≤ ‖φ u - φ s‖ := by
    intro u
    have : (a * φ u + b) - (a * φ s + b) = a * (φ u - φ s) := by ring
    rw [this, norm_mul]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hpos
    · intro h; exact mul_le_mul_of_nonneg_left h hpos.le
  unfold IsGapPair
  simp only [key]

/-- Lemma (basic) 3: the gap is covariant under `z ↦ a z + b`. -/
theorem gap_smul_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (r : ℝ) :
    gap (‖a‖ * r) (fun x => a * φ x + b) = ‖a‖ * gap r φ := by
  unfold gap
  have hset : {d | ∃ s t, IsGapPair (‖a‖ * r) (fun x => a * φ x + b) s t ∧
      d = ‖(a * φ s + b) - (a * φ t + b)‖} =
      ‖a‖ • {d | ∃ s t, IsGapPair r φ s t ∧ d = ‖φ s - φ t‖} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨s, t, h, rfl⟩
      refine ⟨‖φ s - φ t‖, ⟨s, t, (isGapPair_smul_add ha).1 h, rfl⟩, ?_⟩
      rw [← norm_mul]; congr 1; ring
    · rintro ⟨_, ⟨s, t, h, rfl⟩, rfl⟩
      refine ⟨s, t, (isGapPair_smul_add ha).2 h, ?_⟩
      rw [← norm_mul]; congr 1; ring
  rw [hset, Real.sInf_smul_of_nonneg (norm_nonneg a), smul_eq_mul]

/-! ### The three-point bound -/

/-- Lemma (basic) 4: if `T` bounds `reach / distance` over all pairs, then `r ≤ T * g_r`.
(With `r = ρ` this is `g ≥ ρ / T`.) -/
theorem le_mul_gap {φ : ℝ → ℂ} (hc : Continuous φ) {r T : ℝ}
    (hbound : ∀ s t, s < t → t < s + 1 → reach φ s t ≤ T * ‖φ s - φ t‖)
    (hne : ∃ s t, IsGapPair r φ s t) (hT : 0 ≤ T) : r ≤ T * gap r φ := by
  have hpair : ∀ s t, IsGapPair r φ s t → r ≤ T * ‖φ s - φ t‖ := by
    intro s t h
    obtain ⟨h1, h2, h3⟩ := (isGapPair_iff_le_reach hc).1 h
    exact h3.trans (hbound s t h1 h2)
  rcases hT.eq_or_lt with h0 | hpos
  · obtain ⟨s, t, h⟩ := hne
    have := hpair s t h
    rw [← h0] at this ⊢
    simpa using this
  · have : r / T ≤ gap r φ := by
      refine le_gap hne fun s t h => ?_
      rw [div_le_iff₀ hpos]
      have := hpair s t h
      linarith
    rw [div_le_iff₀ hpos] at this
    linarith

/-! ### The circle -/

/-- The circle of radius `R`, traversed once on `[0, 1]`. -/
noncomputable def circ (R : ℝ) (t : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

lemma continuous_circ (R : ℝ) : Continuous (circ R) := by
  unfold circ; fun_prop

lemma periodic_circ (R : ℝ) : Function.Periodic (circ R) 1 := by
  intro t
  unfold circ
  congr 1
  have : Complex.I * ((2 * Real.pi * (t + 1) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The chord of the circle between the parameters `s` and `u`. -/
lemma norm_circ_sub {R : ℝ} (hR : 0 ≤ R) (u s : ℝ) :
    ‖circ R u - circ R s‖ = 2 * R * |Real.sin (Real.pi * (u - s))| := by
  unfold circ
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (u - s) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) -
      (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) =
      (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (u - s) : ℝ) : ℂ)) - 1) := by
    rw [h1]; ring
  have h3 : ‖Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [h2, norm_mul, norm_mul, h3, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, Real.norm_eq_abs, abs_mul]
  have : 2 * Real.pi * (u - s) / 2 = Real.pi * (u - s) := by ring
  rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- On the circle, every gap pair for the threshold `r` is at distance at least `r`: one of the
two arcs is the shorter one, and on it the distance from the first point is largest at the
second point. -/
lemma le_norm_of_isGapPair_circ {R : ℝ} (hR : 0 ≤ R) {r s t : ℝ} (h : IsGapPair r (circ R) s t) :
    r ≤ ‖circ R s - circ R t‖ := by
  obtain ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have hpi := Real.pi_pos
  rw [norm_sub_rev, norm_circ_sub hR]
  rw [norm_circ_sub hR] at hu' hv'
  have hxpos : 0 ≤ Real.sin (Real.pi * (t - s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  rw [abs_of_nonneg hxpos]
  rcases le_total (t - s) (1 / 2) with hx | hx
  · -- the arc `[s, t]` is the shorter one
    have hy0 : 0 ≤ Real.sin (Real.pi * (u - s)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1]) (by nlinarith [hu.2])
    rw [abs_of_nonneg hy0] at hu'
    have hmono : Real.sin (Real.pi * (u - s)) ≤ Real.sin (Real.pi * (t - s)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hu.1]) (by nlinarith)
        (by nlinarith [hu.2])
    nlinarith
  · -- the arc `[t, s + 1]` is the shorter one
    have hy0 : 0 ≤ Real.sin (Real.pi * (v - s)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hv.1]) (by nlinarith [hv.2])
    rw [abs_of_nonneg hy0] at hv'
    have e1 : Real.sin (Real.pi * (v - s)) = Real.sin (Real.pi - Real.pi * (v - s)) :=
      (Real.sin_pi_sub _).symm
    have e2 : Real.sin (Real.pi * (t - s)) = Real.sin (Real.pi - Real.pi * (t - s)) :=
      (Real.sin_pi_sub _).symm
    have hmono : Real.sin (Real.pi - Real.pi * (v - s)) ≤ Real.sin (Real.pi - Real.pi * (t - s)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hv.2]) (by nlinarith)
        (by nlinarith [hv.1])
    rw [e1] at hv'
    rw [e2]
    nlinarith

/-- **The circle** (Lemma (basic) 5 of the draft, for any threshold): for the circle of radius
`R` and `0 < r ≤ 2 R`, the gap for the threshold `r` is `r`. -/
theorem gap_circle {R r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) : gap r (circ R) = r := by
  have hR : 0 ≤ R := by linarith
  have hfar : ∃ s u, r ≤ ‖circ R u - circ R s‖ := by
    refine ⟨0, 1 / 2, ?_⟩
    rw [norm_circ_sub hR]
    have : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
    simpa using hrR
  obtain ⟨s, t, hpair, -⟩ := exists_isGapPair_of_far (continuous_circ R) (periodic_circ R) hr hfar
  exact le_antisymm (gap_le (continuous_circ R) (periodic_circ R) hr hfar)
    (le_gap ⟨s, t, hpair⟩ fun s t h => le_norm_of_isGapPair_circ hR h)

end Gap
