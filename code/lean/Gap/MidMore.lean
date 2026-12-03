import Gap.Mid
import Gap.Similarity
import Gap.Large

/-!
# The midpoint gap: similarities, the circle, and `g_mid ≥ g`

Papers: `papers/gap/gap_c2_midgap.tex`, Lemma `mid:basic` (3), (4);
`papers/trapezoids/gap_prelim_mid.tex`, Lemma `mid:basic` (3);
`papers/trapezoids/gap_midneck.tex`, Lemma `mid:ge`.
-/

open Set Metric
open scoped ComplexConjugate Pointwise

namespace Gap

/-! ### Similarities (Lemma `mid:basic` (3) of paper B) -/

section general

variable {f : ℂ → ℂ} {lam : ℝ}

/-- A map of the plane that multiplies all distances by `lam > 0` maps midpoints to midpoints
(strict convexity of the plane: no surjectivity, no Mazur–Ulam needed; `lam ≥ 0` arbitrary). -/
lemma similarity_map_mid (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖) (z w : ℂ) :
    f ((z + w) / 2) = (f z + f w) / 2 := by
  have h := eq_midpoint_of_dist_eq_half (x := f z) (y := f ((z + w) / 2)) (z := f w)
    (by rw [dist_eq_norm, dist_eq_norm, hf, hf, norm_sub_rev z, norm_mid_sub_left]; ring)
    (by rw [dist_eq_norm, dist_eq_norm, hf, hf, norm_mid_sub_right]; ring)
  rw [h, midpoint_eq_smul_add]
  apply Complex.ext <;> simp <;> ring

lemma isMidPair_comp_similarity (hlam : 0 < lam) (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖)
    {φ : ℝ → ℂ} {r s t : ℝ} :
    IsMidPair (lam * r) (fun x => f (φ x)) s t ↔ IsMidPair r φ s t := by
  have key : ∀ u, lam * r ≤ ‖f (φ u) - (f (φ s) + f (φ t)) / 2‖ ↔
      r ≤ ‖φ u - (φ s + φ t) / 2‖ := by
    intro u
    rw [← similarity_map_mid hf, hf]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hlam
    · intro h; exact mul_le_mul_of_nonneg_left h hlam.le
  unfold IsMidPair
  simp only [key]

/-- **Lemma `mid:basic` (3), general form**: if `f` multiplies distances by `lam > 0`, then
`g_mid,lam r (f ∘ φ) = lam · g_mid,r (φ)`. -/
theorem gapMid_comp_similarity (hlam : 0 < lam) (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖)
    (φ : ℝ → ℂ) (r : ℝ) :
    gapMid (lam * r) (fun x => f (φ x)) = lam * gapMid r φ := by
  unfold gapMid
  have hset : {d | ∃ s t, IsMidPair (lam * r) (fun x => f (φ x)) s t ∧
      d = ‖f (φ s) - f (φ t)‖} =
      lam • {d | ∃ s t, IsMidPair r φ s t ∧ d = ‖φ s - φ t‖} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨s, t, h, rfl⟩
      exact ⟨‖φ s - φ t‖, ⟨s, t, (isMidPair_comp_similarity hlam hf).1 h, rfl⟩, (hf _ _).symm⟩
    · rintro ⟨_, ⟨s, t, h, rfl⟩, rfl⟩
      exact ⟨s, t, (isMidPair_comp_similarity hlam hf).2 h, (hf _ _).symm⟩
  rw [hset, Real.sInf_smul_of_nonneg hlam.le, smul_eq_mul]

end general

/-- **Lemma `mid:basic` (3) at the radius of the inradius**, `z ↦ a z + b`:
`g_mid(a φ + b) = |a| g_mid(φ)`. -/
theorem gapMid_inradius_smul_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    gapMid (inradius fun x => a * φ x + b) (fun x => a * φ x + b) =
      ‖a‖ * gapMid (inradius φ) φ := by
  rw [inradius_smul_add φ b ha]
  exact gapMid_comp_similarity (f := fun z => a * z + b) (norm_pos_iff.2 ha)
    (norm_smul_add_sub a b) φ _

/-- **Lemma `mid:basic` (3) at the radius of the inradius**, `z ↦ a conj z + b`. -/
theorem gapMid_inradius_smul_conj_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    gapMid (inradius fun x => a * conj (φ x) + b) (fun x => a * conj (φ x) + b) =
      ‖a‖ * gapMid (inradius φ) φ := by
  rw [inradius_smul_conj_add φ b ha]
  exact gapMid_comp_similarity (f := fun z => a * conj z + b) (norm_pos_iff.2 ha)
    (norm_smul_conj_add_sub a b) φ _

/-! ### The circle (Lemma `mid:basic` (3) of paper C, (4) of paper B) -/

/-- The median formula (Apollonius): `|x - m|² = (|x - a|² + |x - b|²)/2 - |a - b|²/4`. -/
lemma norm_sub_mid_sq (x a b : ℂ) :
    ‖x - (a + b) / 2‖ ^ 2 = (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

lemma trig_thales {α β : ℝ} (ha : 0 ≤ Real.sin α) (hb : 0 ≤ Real.sin β)
    (hc : 0 ≤ Real.cos (α + β)) :
    Real.sin α ^ 2 + Real.sin β ^ 2 ≤ Real.sin (α + β) ^ 2 := by
  have key : Real.sin (α + β) ^ 2 - Real.sin α ^ 2 - Real.sin β ^ 2 =
      2 * Real.sin α * Real.sin β * Real.cos (α + β) := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination Real.sin α ^ 2 * Real.sin_sq_add_cos_sq β +
      Real.sin β ^ 2 * Real.sin_sq_add_cos_sq α
  have : 0 ≤ 2 * Real.sin α * Real.sin β * Real.cos (α + β) := by positivity
  linarith

/-- **Thales**: a point of an arc of the circle of length at most half the circle lies in the
closed disc with the chord as diameter. -/
lemma thales_circ {R : ℝ} (hR : 0 ≤ R) {a u b : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    (hab : b - a ≤ 1 / 2) :
    ‖circ R u - (circ R a + circ R b) / 2‖ ≤ ‖circ R a - circ R b‖ / 2 := by
  have hpi := Real.pi_pos
  set α := Real.pi * (u - a) with hα
  set β := Real.pi * (b - u) with hβ
  have hαβ : Real.pi * (b - a) = α + β := by rw [hα, hβ]; ring
  have h1 : ‖circ R u - circ R a‖ ^ 2 = (2 * R) ^ 2 * Real.sin α ^ 2 := by
    rw [norm_circ_sub hR, mul_pow, sq_abs]
  have h2 : ‖circ R u - circ R b‖ ^ 2 = (2 * R) ^ 2 * Real.sin β ^ 2 := by
    rw [norm_circ_sub hR, mul_pow, sq_abs,
      show Real.pi * (u - b) = -β by rw [hβ]; ring, Real.sin_neg, neg_sq]
  have h3 : ‖circ R a - circ R b‖ ^ 2 = (2 * R) ^ 2 * Real.sin (α + β) ^ 2 := by
    rw [norm_sub_rev, norm_circ_sub hR, mul_pow, sq_abs, hαβ]
  have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [hα]; nlinarith)
  have hsb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [hβ]; nlinarith)
  have hcab : 0 ≤ Real.cos (α + β) := Real.cos_nonneg_of_mem_Icc
    ⟨by rw [← hαβ]; nlinarith, by rw [← hαβ]; nlinarith⟩
  have ht := trig_thales hsa hsb hcab
  have hsq : ‖circ R u - (circ R a + circ R b) / 2‖ ^ 2 ≤ (‖circ R a - circ R b‖ / 2) ^ 2 := by
    rw [norm_sub_mid_sq, h1, h2, div_pow, h3]
    have : 0 ≤ (2 * R) ^ 2 := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The midpoint gap of the circle**: for the circle of radius `R` and `0 < r ≤ R`,
`g_mid,r = 2 r`.  (With `ρ = R`, which is not formalised here, this is `g_mid = 2ρ`.) -/
theorem gapMid_circle {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : gapMid r (circ R) = 2 * r := by
  have hR : 0 ≤ R := by linarith
  have hfar : ∃ s u, 2 * r ≤ ‖circ R u - circ R s‖ := by
    refine ⟨0, 1 / 2, ?_⟩
    rw [norm_circ_sub hR]
    have : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two, abs_one]
    linarith
  refine le_antisymm (gapMid_le (continuous_circ R) (periodic_circ R) hr hfar) ?_
  obtain ⟨s₀, t₀, h₀, -⟩ := exists_isMidPair_of_far (continuous_circ R) (periodic_circ R) hr hfar
  refine le_gapMid ⟨s₀, t₀, h₀⟩ fun s t h => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  rcases le_or_gt (t - s) (1 / 2) with hcase | hcase
  · have := thales_circ hR hu.1 hu.2 hcase
    linarith
  · have := thales_circ hR (a := t) (b := s + 1) hv.1 hv.2 (by linarith)
    rw [periodic_circ R s, add_comm (circ R t), norm_sub_rev (circ R t)] at this
    linarith

/-! ### The midpoint gap is at least the endpoint gap (Lemma `mid:ge` of paper C) -/

/-- The covering step of Lemma `mid:ge`: if `0 < σ ≤ ρ`, `|φ s - φ t| < σ`, the curve is not
covered by the two open discs of radius `σ` about `φ s` and `φ t`.  The proof needs an inside
point at distance `> ρ'` from the curve for some `ρ' < σ` that still works for the covering,
which exists by compactness (the inradius as defined here need not be attained). -/
lemma not_cover_two_discs {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {σ : ℝ}
    (hσρ : σ ≤ inradius φ) {s t : ℝ} (hd : ‖φ s - φ t‖ < σ)
    (hcov : ∀ u ∈ Icc s (s + 1), ‖φ u - φ s‖ < σ ∨ ‖φ u - φ t‖ < σ) : False := by
  set F : ℝ → ℝ := fun u => min ‖φ u - φ s‖ ‖φ u - φ t‖ with hF
  have hFc : ContinuousOn F (Icc s (s + 1)) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : s ≤ s + 1))
    hFc
  have hM : F m < σ := by
    simp only [hF, min_lt_iff]
    exact hcov m hm
  have hM0 : 0 ≤ F m := le_min (norm_nonneg _) (norm_nonneg _)
  set ρ' := (max (F m) ‖φ s - φ t‖ + σ) / 2 with hρ'
  have hmx : max (F m) ‖φ s - φ t‖ < σ := max_lt hM hd
  have hρ1 : F m < ρ' := by have := le_max_left (F m) ‖φ s - φ t‖; rw [hρ']; linarith
  have hρ2 : ‖φ s - φ t‖ < ρ' := by
    have := le_max_right (F m) ‖φ s - φ t‖; rw [hρ']; linarith
  have hρ3 : ρ' < σ := by rw [hρ']; linarith
  have hρ0 : 0 < ρ' := by linarith
  -- an inside point at distance more than `ρ'` from the curve
  have hne : {d | ∃ c, IsInside φ c ∧ d = infDist c (range φ)}.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : inradius φ = 0 := by unfold inradius; rw [hem, Real.sSup_empty]
    linarith
  obtain ⟨_, ⟨c, hin, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
    (show ρ' < inradius φ by linarith)
  have hdc : ∀ u, ρ' ≤ ‖φ u - c‖ := fun u => by
    have := infDist_le_dist_of_mem (x := c) (mem_range_self (f := φ) u)
    rw [dist_eq_norm, norm_sub_rev] at this
    linarith
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_lt_sqrt_two.le
  refine not_two_small hin hρ0 hdc (r := ρ') (by nlinarith) (a := s) (b := t)
    (by rw [norm_sub_rev]; nlinarith) fun u => ?_
  set u' := u - ⌊u - s⌋ with hu'
  have h0 : (⌊u - s⌋ : ℝ) ≤ u - s := Int.floor_le _
  have h1 : u - s < ⌊u - s⌋ + 1 := Int.lt_floor_add_one _
  have hφu : φ u' = φ u := periodic_sub_int hp u _
  have hmem : u' ∈ Icc s (s + 1) := ⟨by linarith, by linarith⟩
  have hle : F u' ≤ F m := hmax hmem
  have hFu : F u' = min ‖φ u - φ s‖ ‖φ u - φ t‖ := by simp only [hF]; rw [hφu]
  rw [← min_lt_iff]
  linarith

/-- **Lemma `mid:ge`, at the level of pairs.**  Let `φ` be a continuous closed curve and
`0 < σ ≤ ρ`.  If `(s, t)` is a midpoint pair at radius `σ`, then `(φ s, φ t)` or `(φ t, φ s)` is an
endpoint pair at radius `σ`, or `|φ s - φ t| ≥ σ`.  (No injectivity is needed.) -/
theorem isGapPair_or_of_isMidPair {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ inradius φ) {s t : ℝ} (h : IsMidPair σ φ s t) :
    IsGapPair σ φ s t ∨ IsGapPair σ φ t (s + 1) ∨ σ ≤ ‖φ s - φ t‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnA, hnB, hd⟩ := hcon
  obtain ⟨hst, hts, ⟨u₁, hu₁, hu₁'⟩, ⟨u₂, hu₂, hu₂'⟩⟩ := h
  have hA : (∀ u ∈ Icc s t, ‖φ u - φ s‖ < σ) ∨ (∀ u ∈ Icc t (s + 1), ‖φ u - φ s‖ < σ) := by
    by_contra hh
    push Not at hh
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hh
    exact hnA ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
  have hB : (∀ u ∈ Icc t (s + 1), ‖φ u - φ t‖ < σ) ∨ (∀ u ∈ Icc s t, ‖φ u - φ t‖ < σ) := by
    by_contra hh
    push Not at hh
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hh
    refine hnB ⟨hts, by linarith, ⟨u, hu, hu'⟩, ⟨v + 1, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      ?_⟩⟩
    rw [hp v]; exact hv'
  -- a point near both ends is near the midpoint (median formula)
  have hmid : ∀ u, ‖φ u - φ s‖ < σ → ‖φ u - φ t‖ < σ → ‖φ u - (φ s + φ t) / 2‖ < σ := by
    intro u h1 h2
    have e := norm_sub_mid_sq (φ u) (φ s) (φ t)
    have : ‖φ u - (φ s + φ t) / 2‖ ^ 2 < σ ^ 2 := by
      have a1 : ‖φ u - φ s‖ ^ 2 < σ ^ 2 := by
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hσ.le two_ne_zero).2 h1
      have a2 : ‖φ u - φ t‖ ^ 2 < σ ^ 2 := by
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hσ.le two_ne_zero).2 h2
      nlinarith [sq_nonneg ‖φ s - φ t‖]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hσ.le two_ne_zero).1 this
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · -- `[s, t]` near `φ s`, `[t, s + 1]` near `φ t`: the two discs cover the curve
    refine not_cover_two_discs hc hp hσρ hd fun u hu => ?_
    rcases le_total u t with h | h
    · exact Or.inl (hA u ⟨hu.1, h⟩)
    · exact Or.inr (hB u ⟨h, hu.2⟩)
  · exact absurd hu₁' (not_le.2 (hmid u₁ (hA u₁ hu₁) (hB u₁ hu₁)))
  · exact absurd hu₂' (not_le.2 (hmid u₂ (hA u₂ hu₂) (hB u₂ hu₂)))
  · refine not_cover_two_discs hc hp hσρ hd fun u hu => ?_
    rcases le_total u t with h | h
    · exact Or.inr (hB u ⟨hu.1, h⟩)
    · exact Or.inl (hA u ⟨h, hu.2⟩)

/-- **Lemma `mid:ge`**: for a continuous closed curve and `0 < σ ≤ ρ`, `g_mid,σ ≥ g_σ`. -/
theorem gap_le_gapMid {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {σ : ℝ}
    (hσ : 0 < σ) (hσρ : σ ≤ inradius φ) : gap σ φ ≤ gapMid σ φ := by
  obtain ⟨s₀, t₀, h₀, -⟩ := exists_isMidPair_of_le_inradius hc hp hσ hσρ
  have hfar : ∃ s u, σ ≤ ‖φ u - φ s‖ := by
    obtain ⟨s, u, h⟩ := far_of_le_inradius hc hp hσρ
    exact ⟨s, u, by linarith⟩
  refine le_gapMid ⟨s₀, t₀, h₀⟩ fun s t h => ?_
  rcases isGapPair_or_of_isMidPair hc hp hσ hσρ h with h1 | h1 | h1
  · exact gap_le_of_isGapPair h1
  · have := gap_le_of_isGapPair h1
    rwa [hp s, norm_sub_rev] at this
  · exact (gap_le hc hp hσ hfar).trans h1

/-- **Lemma `mid:ge`, `g_mid ≥ g`** at the radius of the inradius. -/
theorem gap_inradius_le_gapMid {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hρ : 0 < inradius φ) : gap (inradius φ) φ ≤ gapMid (inradius φ) φ :=
  gap_le_gapMid hc hp hρ le_rfl

end Gap
