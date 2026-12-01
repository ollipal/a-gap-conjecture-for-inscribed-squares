import Gap.Basic

/-!
# Corners: the ramp (draft `gap_structure.tex`, Lemma `str:corner`; `gap_thresholds.tex`,
Lemma `str:ramp` and Proposition `str:triangle`)

Coordinates: the corner is at the origin, one side along the positive real axis, the other in
the direction `c + s i`, `c = cos φ`, `s = sin φ`.  The pair is `a = r (c + s i)` on the second
side and `b = r c`, the foot of the perpendicular from `a` to the first side.
-/

open Set

namespace Gap

/-- `|a - b| = r sin φ`. -/
lemma ramp_dist {c s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ‖(⟨r * c, r * s⟩ : ℂ) - ⟨r * c, 0⟩‖ = r * s := by
  have e : (⟨r * c, r * s⟩ : ℂ) - ⟨r * c, 0⟩ = ⟨0, r * s⟩ := by
    apply Complex.ext <;> simp
  have hsq : ‖(⟨0, r * s⟩ : ℂ)‖ ^ 2 = (r * s) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  rw [e, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (mul_nonneg hr hs)]

/-- A point `τ (c + s i)`, `0 ≤ τ ≤ r`, of the side through `a` at distance at least `r` from
`a` is the corner. -/
lemma ramp_side_a {c s r τ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hτ : 0 ≤ τ) (hτr : τ ≤ r)
    (h : r ≤ ‖(⟨τ * c, τ * s⟩ : ℂ) - ⟨r * c, r * s⟩‖) : τ = 0 := by
  have hsq : ‖(⟨τ * c, τ * s⟩ : ℂ) - ⟨r * c, r * s⟩‖ ^ 2 = (r - τ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    linear_combination (r - τ) ^ 2 * hcs
  have hr : 0 ≤ r := hτ.trans hτr
  have h2 : r ^ 2 ≤ (r - τ) ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ hr h 2
  nlinarith

/-- A point `τ`, `0 ≤ τ ≤ r c`, of the other side at distance at least `r` from `a` is the
corner. -/
lemma ramp_side_b {c s r τ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hr : 0 ≤ r) (hτ : 0 ≤ τ)
    (hτr : τ ≤ r * c) (h : r ≤ ‖(⟨τ, 0⟩ : ℂ) - ⟨r * c, r * s⟩‖) : τ = 0 := by
  have hsq : ‖(⟨τ, 0⟩ : ℂ) - ⟨r * c, r * s⟩‖ ^ 2 = (τ - r * c) ^ 2 + (r * s) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have h2 : r ^ 2 ≤ (τ - r * c) ^ 2 + (r * s) ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ hr h 2
  have h3 : (r * c) ^ 2 ≤ (τ - r * c) ^ 2 := by nlinarith
  nlinarith

/-- **The reach argument of Lemma `str:corner`.**  `φ` has period 1, `s < t < s + 1`, and on the
parameter arc `[s, t]` there is a parameter `u₀` with `‖φ u₀ - φ s‖ = r` such that every point
of the arc at distance at least `r` from `φ s` equals `φ u₀` (the arc runs from `a = φ s` to the
corner `φ u₀` and on to `b = φ t`, inside the closed disc of radius `r` about `a`, touching the
circle only at the corner).  If the curve has two points at distance at least `2 r`, then
`(s, t)` is a gap pair for `r`: `reach (a, b) ≥ r`. -/
theorem isGapPair_of_corner {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r : ℝ} (hr : 0 < r)
    {s t u₀ : ℝ} (hst : s < t) (hts : t < s + 1) (hu₀ : u₀ ∈ Icc s t)
    (h0 : ‖φ u₀ - φ s‖ = r)
    (hon : ∀ u ∈ Icc s t, r ≤ ‖φ u - φ s‖ → φ u = φ u₀)
    (hfar : ∃ x y, 2 * r ≤ ‖φ x - φ y‖) : IsGapPair r φ s t := by
  refine ⟨hst, hts, ⟨u₀, hu₀, h0.ge⟩, ?_⟩
  -- every point of the curve has a parameter in `[s, s + 1)`
  have red : ∀ x : ℝ, ∃ x' ∈ Ico s (s + 1), φ x' = φ x := by
    intro x
    refine ⟨x - ⌊x - s⌋, ⟨?_, ?_⟩, periodic_sub_int hp x _⟩
    · have := Int.floor_le (x - s); linarith
    · have := Int.lt_floor_add_one (x - s); linarith
  -- if `x` is far from `φ s` and `y` is at distance `≥ 2 r` from `x`, the second arc is long
  have step : ∀ x ∈ Ico s (s + 1), ∀ y ∈ Ico s (s + 1), 2 * r ≤ ‖φ x - φ y‖ →
      r ≤ ‖φ x - φ s‖ → ∃ u ∈ Icc t (s + 1), r ≤ ‖φ u - φ s‖ := by
    intro x hx y hy hxy hxs
    by_cases hxt : t ≤ x
    · exact ⟨x, ⟨hxt, hx.2.le⟩, hxs⟩
    · have hxv : φ x = φ u₀ := hon x ⟨hx.1, (not_le.1 hxt).le⟩ hxs
      have hys : r ≤ ‖φ y - φ s‖ := by
        have h1 : ‖φ x - φ y‖ ≤ ‖φ x - φ s‖ + ‖φ y - φ s‖ := by
          calc ‖φ x - φ y‖ = ‖(φ x - φ s) - (φ y - φ s)‖ := by ring_nf
            _ ≤ ‖φ x - φ s‖ + ‖φ y - φ s‖ := norm_sub_le _ _
        rw [hxv, h0] at h1
        rw [hxv] at hxy
        linarith
      by_cases hyt : t ≤ y
      · exact ⟨y, ⟨hyt, hy.2.le⟩, hys⟩
      · have hyv : φ y = φ u₀ := hon y ⟨hy.1, (not_le.1 hyt).le⟩ hys
        rw [hxv, hyv, sub_self, norm_zero] at hxy
        linarith
  obtain ⟨x, y, hxy⟩ := hfar
  obtain ⟨x', hx', ex⟩ := red x
  obtain ⟨y', hy', ey⟩ := red y
  rw [← ex, ← ey] at hxy
  have htri : ‖φ x' - φ y'‖ ≤ ‖φ x' - φ s‖ + ‖φ y' - φ s‖ := by
    calc ‖φ x' - φ y'‖ = ‖(φ x' - φ s) - (φ y' - φ s)‖ := by ring_nf
      _ ≤ ‖φ x' - φ s‖ + ‖φ y' - φ s‖ := norm_sub_le _ _
  by_cases hxs : r ≤ ‖φ x' - φ s‖
  · exact step x' hx' y' hy' hxy hxs
  · have hys : r ≤ ‖φ y' - φ s‖ := by linarith [not_le.1 hxs]
    exact step y' hy' x' hx' (by rwa [norm_sub_rev]) hys

/-- **Lemma `str:ramp`** (and Lemma `str:corner`, the case `r = ρ`).  The closed curve `φ` runs,
on the parameter arc `[s, t]`, from `a = r (c + s i)` along the segment to the corner `0` and
then along the real axis to `b = r c`, where `c² + s² = 1`, `s ≥ 0`, `r > 0`; and it has two
points at distance at least `2 r`.  Then `g_r ≤ r s`, that is, `g_r ≤ r sin φ`.
(The hypotheses `r ≤ |v - p|` and `r ≤ |v - q| / cos φ` of the draft say that `a` and `b` lie on
the two segments.) -/
theorem gap_le_ramp {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r c sn : ℝ} (hr : 0 < r)
    (hsn : 0 ≤ sn) (hcs : c ^ 2 + sn ^ 2 = 1)
    {s t u₀ : ℝ} (hst : s < t) (hts : t < s + 1) (hu₀ : u₀ ∈ Icc s t)
    (ha : φ s = ⟨r * c, r * sn⟩) (hb : φ t = ⟨r * c, 0⟩) (hv : φ u₀ = 0)
    (hon : ∀ u ∈ Icc s t, (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ r ∧ φ u = ⟨τ * c, τ * sn⟩) ∨
      (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ r * c ∧ φ u = ⟨τ, 0⟩))
    (hfar : ∃ x y, 2 * r ≤ ‖φ x - φ y‖) : gap r φ ≤ r * sn := by
  have h0 : ‖φ u₀ - φ s‖ = r := by
    have hsq : ‖(0 : ℂ) - ⟨r * c, r * sn⟩‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]
      linear_combination r ^ 2 * hcs
    rw [hv, ha, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr.le]
  have hpair : IsGapPair r φ s t := by
    refine isGapPair_of_corner hp hr hst hts hu₀ h0 ?_ hfar
    intro u hu hfar'
    rw [hv]
    rcases hon u hu with ⟨τ, hτ, hτr, e⟩ | ⟨τ, hτ, hτr, e⟩
    · rw [e, ha] at hfar'
      have := ramp_side_a hcs hτ hτr hfar'
      rw [e, this]; apply Complex.ext <;> simp
    · rw [e, ha] at hfar'
      have := ramp_side_b hcs hr.le hτ hτr hfar'
      rw [e, this]; rfl
  calc gap r φ ≤ ‖φ s - φ t‖ := gap_le_of_isGapPair hpair
    _ = r * sn := by rw [ha, hb]; exact ramp_dist hsn hr.le

/-- **Proposition `str:triangle`, the inequalities.**  For an isosceles triangle with apex angle
`0 < φ ≤ 30°` and equal sides `ℓ`: the third side `2 ℓ sin (φ/2)` is shorter than `ℓ`; twice the
inradius, `2ρ = ℓ sin φ / (1 + sin (φ/2))` (area `ℓ² sin φ / 2` over half the perimeter
`ℓ (1 + sin (φ/2))`), is at most `ℓ sin φ ≤ ℓ / 2`; so every `r = λ ρ` with `0 ≤ λ ≤ 2`
satisfies `r ≤ ℓ / 2`, which is at most `ℓ` and at most `ℓ / cos φ`: the hypothesis of
Lemma `str:ramp` at the apex.  And `sin φ < 1`. -/
theorem triangle_key {φ ℓ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ Real.pi / 6) (hℓ : 0 < ℓ) :
    2 * ℓ * Real.sin (φ / 2) < ℓ ∧
    ℓ * Real.sin φ / (1 + Real.sin (φ / 2)) ≤ ℓ * Real.sin φ ∧
    ℓ * Real.sin φ ≤ ℓ / 2 ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 2 →
      lam * (ℓ * Real.sin φ / (2 * (1 + Real.sin (φ / 2)))) ≤ ℓ / 2) ∧
    ℓ / 2 ≤ ℓ ∧ ℓ ≤ ℓ / Real.cos φ ∧ Real.sin φ < 1 := by
  have hpi := Real.pi_pos
  have hsin_le : Real.sin φ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hφ'
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hhalf_pos : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hhalf_le : Real.sin (φ / 2) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hhalf_lt : Real.sin (φ / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hden : 0 < 1 + Real.sin (φ / 2) := by linarith
  have h2 : ℓ * Real.sin φ / (1 + Real.sin (φ / 2)) ≤ ℓ * Real.sin φ := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_pos hℓ hsin_pos, mul_pos (mul_pos hℓ hsin_pos) hhalf_pos]
  have h3 : ℓ * Real.sin φ ≤ ℓ / 2 := by nlinarith
  refine ⟨by nlinarith, h2, h3, ?_, by linarith, ?_, by linarith⟩
  · intro lam h0 h2'
    have e : lam * (ℓ * Real.sin φ / (2 * (1 + Real.sin (φ / 2)))) =
        lam / 2 * (ℓ * Real.sin φ / (1 + Real.sin (φ / 2))) := by
      field_simp
    rw [e]
    have hq : 0 ≤ ℓ * Real.sin φ / (1 + Real.sin (φ / 2)) :=
      div_nonneg (mul_pos hℓ hsin_pos).le hden.le
    nlinarith
  · rw [le_div_iff₀ hcos_pos]; nlinarith

end Gap
