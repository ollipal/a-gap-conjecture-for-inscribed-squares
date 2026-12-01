import Gap.Strong

/-!
# Squares at the scale of the inradius: the elementary steps of Section 9 of the draft

Machine-checked here (draft `gap_nobottle.tex`):
* Lemma `nb:angle` (angles seen from a point at distance at least `ρ`), parts (1) and (2), in
  terms of the real inner product `dot`;
* the "150 degrees" step of Lemma `nb:S` and the "120 degrees" step of Lemma `nb:Sprime`, as one
  covering statement `exists_far_from_corners`: a closed curve around an inside point `c` at
  distance at least `ρ` from the curve is not covered by the open discs of radius `√2 ρ` about
  points that are within `√2 ρ` of one of them;
* Lemma `nb:S` in parameters: `isGapPair_of_large`, `side_ge_or_isGapPair`, `gap_le_side_of_large`;
* Lemma `nb:Sprime`: `not_two_small`;
* Lemma `cls:trivial` (a pair at distance at least `r` is a gap pair): `isGapPair_of_le_dist`.

The topological theorem `loc:Mprime` is not formalised and is not used here.
-/

open Set

namespace Gap

/-- The real inner product of two complex numbers. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_sub_sq_dot (x p : ℂ) : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 + ‖p‖ ^ 2 - 2 * dot x p := by
  simp only [norm_sq_eq, dot, Complex.sub_re, Complex.sub_im]; ring

/-- **Lemma `nb:angle` (1)**, centre at the origin: `cos θ ≥ 1/2`. -/
theorem half_le_dot {x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x‖) (hp : ρ ≤ ‖p‖)
    (hxp : ‖x - p‖ ≤ ρ) : ‖x‖ * ‖p‖ ≤ 2 * dot x p := by
  have h1 := norm_sub_sq_dot x p
  have h2 : ‖x - p‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxp 2
  have h3 : ρ ^ 2 ≤ ‖x‖ * ‖p‖ := by nlinarith
  nlinarith [sq_nonneg (‖x‖ - ‖p‖)]

/-- **Lemma `nb:angle` (1)**, strict form: `cos θ > 1/2`. -/
theorem half_lt_dot {x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x‖) (hp : ρ ≤ ‖p‖)
    (hxp : ‖x - p‖ < ρ) : ‖x‖ * ‖p‖ < 2 * dot x p := by
  have h1 := norm_sub_sq_dot x p
  have h2 : ‖x - p‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hxp (norm_nonneg _) (by norm_num)
  have h3 : ρ ^ 2 ≤ ‖x‖ * ‖p‖ := by nlinarith
  nlinarith [sq_nonneg (‖x‖ - ‖p‖)]

/-- **Lemma `nb:angle` (2)**, centre at the origin: `cos θ > 0`. -/
theorem dot_pos {x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x‖) (hp : ρ ≤ ‖p‖)
    (hxp : ‖x - p‖ < Real.sqrt 2 * ρ) : 0 < dot x p := by
  have h1 := norm_sub_sq_dot x p
  have h2 : ‖x - p‖ ^ 2 < (Real.sqrt 2 * ρ) ^ 2 :=
    pow_lt_pow_left₀ hxp (norm_nonneg _) (by norm_num)
  have h3 : (Real.sqrt 2 * ρ) ^ 2 = 2 * ρ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h4 : ρ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hρ hx 2
  have h5 : ρ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hρ hp 2
  linarith

/-- Lemma `nb:angle` (1) and (2) with an arbitrary centre `c`. -/
theorem half_le_dot_sub {c x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x - c‖) (hp : ρ ≤ ‖p - c‖)
    (hxp : ‖x - p‖ ≤ ρ) : ‖x - c‖ * ‖p - c‖ ≤ 2 * dot (x - c) (p - c) :=
  half_le_dot hρ hx hp (by simpa using hxp)

theorem half_lt_dot_sub {c x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x - c‖) (hp : ρ ≤ ‖p - c‖)
    (hxp : ‖x - p‖ < ρ) : ‖x - c‖ * ‖p - c‖ < 2 * dot (x - c) (p - c) :=
  half_lt_dot hρ hx hp (by simpa using hxp)

theorem dot_pos_sub {c x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x - c‖) (hp : ρ ≤ ‖p - c‖)
    (hxp : ‖x - p‖ < Real.sqrt 2 * ρ) : 0 < dot (x - c) (p - c) :=
  dot_pos hρ hx hp (by simpa using hxp)

/-- **The covering step of Lemmas `nb:S` and `nb:Sprime`.**  Let `c` be an inside point of the
closed curve `φ` at distance at least `ρ > 0` from the curve, and `q` a point at distance at
least `ρ` from `c`.  Let `P` be a set of points at distance at least `ρ` from `c` and less than
`√2 ρ` from `q`.  Then some point of the curve is at distance at least `√2 ρ` from every point
of `P`: the open discs of radius `√2 ρ` about the points of `P` do not cover the curve.
(The point is found on the ray from `c` opposite to `q`.) -/
theorem exists_far_from_corners {φ : ℝ → ℂ} {c : ℂ} (hin : IsInside φ c) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ u, ρ ≤ ‖φ u - c‖) {q : ℂ} (hq : ρ ≤ ‖q - c‖) (P : Set ℂ)
    (hP : ∀ p ∈ P, ρ ≤ ‖p - c‖ ∧ ‖p - q‖ < Real.sqrt 2 * ρ) :
    ∃ u, ∀ p ∈ P, Real.sqrt 2 * ρ ≤ ‖φ u - p‖ := by
  have hqpos : 0 < ‖q - c‖ := lt_of_lt_of_le hρ hq
  set v : ℂ := -((q - c) / (‖q - c‖ : ℂ)) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos,
      div_self hqpos.ne']
  obtain ⟨t, ht, u, hu⟩ := exists_mem_ray hin v hvn
  refine ⟨u, fun p hp => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hpc, hpq⟩ := hP p hp
  have h1 : 0 < dot (φ u - c) (p - c) := dot_pos_sub hρ.le (hd u) hpc hlt
  have h2 : 0 < dot (p - c) (q - c) := dot_pos_sub hρ.le hpc hq hpq
  have h3 : φ u - c = (t : ℂ) * v := by rw [hu]; ring
  have h4 : dot (φ u - c) (p - c) = -(t / ‖q - c‖) * dot (p - c) (q - c) := by
    rw [h3, hv]
    have e : (t : ℂ) * -((q - c) / (‖q - c‖ : ℂ)) = ((-(t / ‖q - c‖) : ℝ) : ℂ) * (q - c) := by
      push_cast; field_simp
    rw [e]
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h5 : 0 ≤ t / ‖q - c‖ := div_nonneg ht hqpos.le
  nlinarith

/-- **Lemma `cls:trivial`.**  Two parameters `s < t < s + 1` whose points are at distance at
least `r` are a gap pair: `reach(a, b) ≥ |a - b|`. -/
theorem isGapPair_of_le_dist {φ : ℝ → ℂ} {r s t : ℝ} (hst : s < t) (hts : t < s + 1)
    (h : r ≤ ‖φ t - φ s‖) : IsGapPair r φ s t :=
  ⟨hst, hts, ⟨t, ⟨hst.le, le_rfl⟩, h⟩, ⟨t, ⟨le_rfl, hts.le⟩, h⟩⟩

/-- If `s < t < s + 1` is not a gap pair although the arc `[s, t]` reaches distance `r` from
`φ s`, then the other arc `[t, s + 1]` stays in the open disc of radius `r` about `φ s`. -/
lemma lt_of_not_isGapPair {φ : ℝ → ℂ} {r s t : ℝ} (hst : s < t) (hts : t < s + 1)
    (hT : ∃ u ∈ Icc s t, r ≤ ‖φ u - φ s‖) (hn : ¬ IsGapPair r φ s t) :
    ∀ u ∈ Icc t (s + 1), ‖φ u - φ s‖ < r := by
  intro u hu
  by_contra h
  exact hn ⟨hst, hts, hT, ⟨u, hu, not_lt.1 h⟩⟩

/-- **Lemma `nb:S`, the main step, in parameters.**  `φ` is a closed curve, `c` an inside point
at distance at least `ρ > 0` from the curve, and `r ≤ √2 ρ`.  Four points of the curve with
parameters `s₁ < s₂ < s₃ < s₄ < s₁ + 1` are pairwise at distance less than `√2 ρ`, and the
configuration is `r`-large: for each `i` the arc from `pᵢ` through the other three points
contains a point at distance at least `r` from `pᵢ`.  Then for some `i` the pair
`(pᵢ, pᵢ₋₁)` is a gap pair for the threshold `r`, that is, `reach(pᵢ, pᵢ₋₁) ≥ r`. -/
theorem isGapPair_of_large {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {c : ℂ} (hin : IsInside φ c)
    {ρ r : ℝ} (hρ : 0 < ρ) (hd : ∀ u, ρ ≤ ‖φ u - c‖) (hr : r ≤ Real.sqrt 2 * ρ)
    {s₁ s₂ s₃ s₄ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h34 : s₃ < s₄) (h41 : s₄ < s₁ + 1)
    (hD : ∀ a ∈ ({s₁, s₂, s₃, s₄} : Set ℝ), ‖φ a - φ s₁‖ < Real.sqrt 2 * ρ)
    (hT1 : ∃ u ∈ Icc s₁ s₄, r ≤ ‖φ u - φ s₁‖)
    (hT2 : ∃ u ∈ Icc s₂ (s₁ + 1), r ≤ ‖φ u - φ s₂‖)
    (hT3 : ∃ u ∈ Icc s₃ (s₂ + 1), r ≤ ‖φ u - φ s₃‖)
    (hT4 : ∃ u ∈ Icc s₄ (s₃ + 1), r ≤ ‖φ u - φ s₄‖) :
    IsGapPair r φ s₁ s₄ ∨ IsGapPair r φ s₂ (s₁ + 1) ∨ IsGapPair r φ s₃ (s₂ + 1) ∨
      IsGapPair r φ s₄ (s₃ + 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  have g1 := lt_of_not_isGapPair (by linarith) h41 hT1 n1
  have g2 := lt_of_not_isGapPair (by linarith) (by linarith) hT2 n2
  have g3 := lt_of_not_isGapPair (by linarith) (by linarith) hT3 n3
  have g4 := lt_of_not_isGapPair (by linarith) (by linarith) hT4 n4
  obtain ⟨u, hu⟩ := exists_far_from_corners hin hρ hd (hd s₁)
    (φ '' ({s₁, s₂, s₃, s₄} : Set ℝ)) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨hd a, hD a ha⟩)
  -- move `u` into `[s₄, s₄ + 1)`
  set u' := u - ⌊u - s₄⌋ with hu'
  have hφu : φ u' = φ u := periodic_sub_int hp u _
  have hlo : s₄ ≤ u' := by have := Int.floor_le (u - s₄); linarith
  have hhi : u' < s₄ + 1 := by have := Int.lt_floor_add_one (u - s₄); linarith
  have key : ∀ a ∈ ({s₁, s₂, s₃, s₄} : Set ℝ), r ≤ ‖φ u' - φ a‖ := fun a ha => by
    rw [hφu]; exact hr.trans (hu _ ⟨a, ha, rfl⟩)
  rcases le_or_gt u' (s₁ + 1) with h | h
  · exact absurd (g1 u' ⟨hlo, h⟩) (not_lt.2 (key s₁ (by simp)))
  rcases le_or_gt u' (s₂ + 1) with h' | h'
  · exact absurd (g2 u' ⟨h.le, h'⟩) (not_lt.2 (key s₂ (by simp)))
  rcases le_or_gt u' (s₃ + 1) with h'' | h''
  · exact absurd (g3 u' ⟨h'.le, h''⟩) (not_lt.2 (key s₃ (by simp)))
  · exact absurd (g4 u' ⟨h''.le, hhi.le⟩) (not_lt.2 (key s₄ (by simp)))

/-- **Lemma `nb:S`** in the form of the draft: for `0 < r ≤ ρ` and an `r`-large configuration
of four points whose pairwise distances are at most `√2 s` (a square of side `s`), either
`s ≥ r` or some pair `(pᵢ, pᵢ₋₁)` has reach at least `r`. -/
theorem side_ge_or_isGapPair {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {c : ℂ}
    (hin : IsInside φ c) {ρ r s : ℝ} (hd : ∀ u, ρ ≤ ‖φ u - c‖) (hr0 : 0 < r) (hr : r ≤ ρ)
    {s₁ s₂ s₃ s₄ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h34 : s₃ < s₄) (h41 : s₄ < s₁ + 1)
    (hD : ∀ a ∈ ({s₁, s₂, s₃, s₄} : Set ℝ), ‖φ a - φ s₁‖ ≤ Real.sqrt 2 * s)
    (hT1 : ∃ u ∈ Icc s₁ s₄, r ≤ ‖φ u - φ s₁‖)
    (hT2 : ∃ u ∈ Icc s₂ (s₁ + 1), r ≤ ‖φ u - φ s₂‖)
    (hT3 : ∃ u ∈ Icc s₃ (s₂ + 1), r ≤ ‖φ u - φ s₃‖)
    (hT4 : ∃ u ∈ Icc s₄ (s₃ + 1), r ≤ ‖φ u - φ s₄‖) :
    r ≤ s ∨ IsGapPair r φ s₁ s₄ ∨ IsGapPair r φ s₂ (s₁ + 1) ∨ IsGapPair r φ s₃ (s₂ + 1) ∨
      IsGapPair r φ s₄ (s₃ + 1) := by
  rcases le_or_gt r s with h | h
  · exact Or.inl h
  right
  have hρ : 0 < ρ := lt_of_lt_of_le hr0 hr
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  refine isGapPair_of_large hp hin hρ hd (by nlinarith) h12 h23 h34 h41 (fun a ha => ?_)
    hT1 hT2 hT3 hT4
  have := hD a ha
  nlinarith

/-- **Lemma `nb:S`, conclusion `s ≥ g_r`.**  If moreover the four sides have length at most
`s`, then `g_r ≤ s`.  (`φ` continuous is used for `g_r ≤ r`.) -/
theorem gap_le_side_of_large {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {c : ℂ}
    (hin : IsInside φ c) {ρ r s : ℝ} (hd : ∀ u, ρ ≤ ‖φ u - c‖) (hr0 : 0 < r) (hr : r ≤ ρ)
    {s₁ s₂ s₃ s₄ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h34 : s₃ < s₄) (h41 : s₄ < s₁ + 1)
    (hD : ∀ a ∈ ({s₁, s₂, s₃, s₄} : Set ℝ), ‖φ a - φ s₁‖ ≤ Real.sqrt 2 * s)
    (hs1 : ‖φ s₁ - φ s₄‖ ≤ s) (hs2 : ‖φ s₂ - φ s₁‖ ≤ s) (hs3 : ‖φ s₃ - φ s₂‖ ≤ s)
    (hs4 : ‖φ s₄ - φ s₃‖ ≤ s)
    (hT1 : ∃ u ∈ Icc s₁ s₄, r ≤ ‖φ u - φ s₁‖)
    (hT2 : ∃ u ∈ Icc s₂ (s₁ + 1), r ≤ ‖φ u - φ s₂‖)
    (hT3 : ∃ u ∈ Icc s₃ (s₂ + 1), r ≤ ‖φ u - φ s₃‖)
    (hT4 : ∃ u ∈ Icc s₄ (s₃ + 1), r ≤ ‖φ u - φ s₄‖) : gap r φ ≤ s := by
  rcases side_ge_or_isGapPair hp hin hd hr0 hr h12 h23 h34 h41 hD hT1 hT2 hT3 hT4 with
    h | h | h | h | h
  · -- `g_r ≤ r ≤ s`; two points at distance `≥ 2ρ ≥ r` come from the inside point
    obtain ⟨a, b, hab⟩ := exists_far_of_isInside hin
    have hinf : ρ ≤ Metric.infDist c (range φ) := by
      refine (Metric.le_infDist (range_nonempty φ)).2 ?_
      rintro _ ⟨u, rfl⟩
      rw [dist_comm, Complex.dist_eq]; exact hd u
    have hρ : 0 < ρ := lt_of_lt_of_le hr0 hr
    exact (gap_le hc hp hr0 ⟨a, b, by linarith⟩).trans h
  · exact (gap_le_of_isGapPair h).trans hs1
  · refine (gap_le_of_isGapPair h).trans ?_
    rw [hp s₁]; exact hs2
  · refine (gap_le_of_isGapPair h).trans ?_
    rw [hp s₂]; exact hs3
  · refine (gap_le_of_isGapPair h).trans ?_
    rw [hp s₃]; exact hs4

/-- **Lemma `nb:Sprime`**, the geometric step.  With `c` an inside point at distance at least
`ρ > 0` from the curve and `r ≤ √2 ρ`: the curve is not the union of two parts, one inside the
open disc of radius `r` about a point `p` of it and one inside the open disc of radius `r`
about a point `q` of it, if `‖p - q‖ < √2 ρ`.  (In the draft: two small labelings `Tᵢ ⊂ B(pᵢ, r)`,
`Tⱼ ⊂ B(pⱼ, r)` with `J = Tᵢ ∪ Tⱼ` and `|pᵢ - pⱼ| < r ≤ ρ`.) -/
theorem not_two_small {φ : ℝ → ℂ} {c : ℂ} (hin : IsInside φ c) {ρ r : ℝ} (hρ : 0 < ρ)
    (hd : ∀ u, ρ ≤ ‖φ u - c‖) (hr : r ≤ Real.sqrt 2 * ρ) {a b : ℝ}
    (hab : ‖φ b - φ a‖ < Real.sqrt 2 * ρ) :
    ¬ ∀ u, ‖φ u - φ a‖ < r ∨ ‖φ u - φ b‖ < r := by
  intro hcov
  obtain ⟨u, hu⟩ := exists_far_from_corners hin hρ hd (hd a) {φ a, φ b} (by
    rintro p (rfl | rfl)
    · exact ⟨hd a, by simpa using mul_pos (by positivity : (0:ℝ) < Real.sqrt 2) hρ⟩
    · exact ⟨hd b, hab⟩)
  rcases hcov u with h | h
  · exact absurd (hr.trans (hu _ (by simp))) (not_le.2 h)
  · exact absurd (hr.trans (hu _ (by simp))) (not_le.2 h)

end Gap
