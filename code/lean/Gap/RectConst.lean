import Mathlib

/-!
# The constants of Theorem MR and Proposition WR (rectangles on monotone spirals)

Notes: `drafts/monotone-spirals-rectangles.md`, Sections 4 and 6 ("Which q", "The case c = 1"),
confirmed in `referee-spiral-extensions.md` 1.4; Theorem TR (Section 7.2) for `Q = cot²(φ/4)`.

`C = cos(φ/2)`, `S = sin(φ/2)`, `τ(φ) = 2 sin φ/(3 - cos φ)`, `q_max(τ) = ((τ + √(τ²+4))/2)²`.
Admissible `(q, h, δ₀)`: (P1) `(S - C q^(-1/2))² < δ₀`, (P2) `1 + δ₀ < 2/q`, (P3) `h + δ₀ > 2`.
-/

open Real

namespace Gap

/-- `τ(φ) = 2 sin φ / (3 - cos φ)`. -/
noncomputable def rectTau (φ : ℝ) : ℝ := 2 * sin φ / (3 - cos φ)

/-- `q_max(τ) = ((τ + √(τ² + 4))/2)²`. -/
noncomputable def rectQmax (τ : ℝ) : ℝ := ((τ + √(τ ^ 2 + 4)) / 2) ^ 2

lemma three_sub_cos_pos (φ : ℝ) : 0 < 3 - cos φ := by linarith [cos_le_one φ]

/-- `τ(φ) = 2CS/(1 + S²)` with `C = cos(φ/2)`, `S = sin(φ/2)`. -/
theorem rectTau_eq_half (φ : ℝ) :
    rectTau φ = 2 * cos (φ / 2) * sin (φ / 2) / (1 + sin (φ / 2) ^ 2) := by
  have h1 : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : cos φ = 1 - 2 * sin (φ / 2) ^ 2 := by
    have hc : cos φ = 2 * cos (φ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    nlinarith [sin_sq_add_cos_sq (φ / 2)]
  have hp : (0 : ℝ) < 1 + sin (φ / 2) ^ 2 := by positivity
  unfold rectTau
  rw [h1, h2, div_eq_div_iff (by nlinarith) hp.ne']
  ring

/-- The polynomial identity behind "(P1) and (P2) are compatible iff `x² + τx - 1 > 0`":
`(S - Cx)² - (2x² - 1) = (1 + S²)(1 - τx - x²)` with `τ = 2CS/(1+S²)`, `C² + S² = 1`. -/
theorem cliff_compat_identity (C S x : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    (S - C * x) ^ 2 - (2 * x ^ 2 - 1) =
      (1 + S ^ 2) * (1 - 2 * C * S / (1 + S ^ 2) * x - x ^ 2) := by
  have hp : (1 + S ^ 2) ≠ 0 := by positivity
  field_simp
  linear_combination x ^ 2 * hCS

/-- For `x > 0`: `x² + τx - 1 > 0` iff `1/x² < q_max(τ)` (the root `x_τ = (√(τ²+4) - τ)/2`
is `1/P` with `P = (τ + √(τ²+4))/2`). -/
theorem quad_pos_iff (τ x : ℝ) (hx : 0 < x) :
    0 < x ^ 2 + τ * x - 1 ↔ 1 / x ^ 2 < rectQmax τ := by
  set D := √(τ ^ 2 + 4) with hD
  have hD2 : D ^ 2 = τ ^ 2 + 4 := sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := sqrt_nonneg _
  have hDτ : |τ| < D := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set P := (τ + D) / 2 with hP
  have hP0 : 0 < P := by rw [hP]; linarith [neg_abs_le τ]
  have hPP : P ^ 2 - τ * P - 1 = 0 := by rw [hP]; nlinarith
  have hfac : x ^ 2 + τ * x - 1 = (x - (P - τ)) * (x + P) := by nlinarith
  have hinv : (P - τ) * P = 1 := by nlinarith
  unfold rectQmax
  rw [← hP, hfac, div_lt_iff₀ (by positivity)]
  have hxP : 0 < x + P := by linarith
  have key : (x - (P - τ)) * P = x * P - 1 := by linear_combination -hinv
  have hxp : 0 < x * P := by positivity
  constructor
  · intro h
    have h1 : 0 < x - (P - τ) := pos_of_mul_pos_left h hxP.le
    have h2 : 1 < x * P := by nlinarith
    nlinarith
  · intro h
    have h1 : 1 < x * P := by nlinarith [sq_nonneg (x * P - 1)]
    have h2 : 0 < x - (P - τ) := by
      by_contra hc; push Not at hc; nlinarith
    exact mul_pos h2 hxP

/-- **The interval for `δ₀` is non-empty iff `q < q_max(φ)`**: for `q > 0`,
`(S - C q^(-1/2))² < 2/q - 1 ↔ q < q_max(τ(φ))`, any real `φ`. -/
theorem rect_interval_nonempty_iff (φ q : ℝ) (hq : 0 < q) :
    (sin (φ / 2) - cos (φ / 2) * (√q)⁻¹) ^ 2 < 2 / q - 1 ↔ q < rectQmax (rectTau φ) := by
  set x := (√q)⁻¹ with hx
  have hsq : 0 < √q := sqrt_pos.2 hq
  have hx0 : 0 < x := inv_pos.2 hsq
  have hx2 : x ^ 2 = 1 / q := by rw [hx, inv_pow, sq_sqrt hq.le, one_div]
  have hq' : 1 / x ^ 2 = q := by rw [hx2, one_div_one_div]
  have hid := cliff_compat_identity (cos (φ / 2)) (sin (φ / 2)) x (by
    rw [add_comm]; exact sin_sq_add_cos_sq _)
  have hp : (0 : ℝ) < 1 + sin (φ / 2) ^ 2 := by positivity
  have e : 2 / q - 1 = 2 * x ^ 2 - 1 := by rw [hx2]; ring
  rw [e, ← hq', ← quad_pos_iff _ _ hx0, rectTau_eq_half]
  constructor
  · intro h
    have : (1 + sin (φ / 2) ^ 2) * (1 - 2 * cos (φ / 2) * sin (φ / 2) / (1 + sin (φ / 2) ^ 2) * x
      - x ^ 2) < 0 := by linarith
    have := (mul_neg_iff.1 this).resolve_right (fun h' => by linarith [h'.1])
    linarith [this.2]
  · intro h
    have : (1 + sin (φ / 2) ^ 2) * (1 - 2 * cos (φ / 2) * sin (φ / 2) / (1 + sin (φ / 2) ^ 2) * x
      - x ^ 2) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
    linarith

/-- The Fubini condition at `c = 1` with `h` just above `3 - 2/q`:
`q + q/(3q - 2) > 2 ↔ q > 4/3` for `q > 1` (`(3q - 4)(q - 1) > 0`). -/
theorem c1_condition_iff (q : ℝ) (hq : 1 < q) : 2 < q + q / (3 * q - 2) ↔ 4 / 3 < q := by
  have h0 : 0 < 3 * q - 2 := by linarith
  have h0' : 3 * q - 2 ≠ 0 := h0.ne'
  have hi : (3 * q - 2) * (3 * q - 2)⁻¹ = 1 := mul_inv_cancel₀ h0'
  rw [← sub_pos, show q + q / (3 * q - 2) - 2 = (3 * q - 4) * (q - 1) / (3 * q - 2) by
    rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (-(q - 2)) * hi]
  rw [div_pos_iff_of_pos_right h0]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Compatibility of (P1)–(P3) with the Fubini condition at `c = 1`**
(`monotone-spirals-rectangles.md` Section 6 (i) and "The case c = 1"): there are
`q, h > 1` and `δ₀` with (P1), (P2), (P3) and `q + 1/h > 2` iff `q_max(φ) > 4/3`. -/
theorem rect_c1_compat_iff (φ : ℝ) :
    (∃ q h δ : ℝ, 1 < q ∧ 1 < h ∧ (sin (φ / 2) - cos (φ / 2) * (√q)⁻¹) ^ 2 < δ ∧
      1 + δ < 2 / q ∧ 2 < h + δ ∧ 2 < q + 1 / h) ↔ 4 / 3 < rectQmax (rectTau φ) := by
  constructor
  · rintro ⟨q, h, δ, hq, hh, h1, h2, h3, h4⟩
    have hqm : q < rectQmax (rectTau φ) :=
      (rect_interval_nonempty_iff φ q (by linarith)).1 (by linarith)
    have hq0 : 0 < q := by linarith
    -- `h > 3 - 2/q > 0`, so `1/h < q/(3q-2)`
    have hh' : 3 - 2 / q < h := by linarith
    have h3q : 0 < 3 * q - 2 := by linarith
    have e : 3 - 2 / q = (3 * q - 2) / q := by field_simp
    rw [e] at hh'
    have hpos : 0 < (3 * q - 2) / q := div_pos h3q hq0
    have hinv : 1 / h < q / (3 * q - 2) := by
      rw [div_lt_div_iff₀ (by linarith) h3q]
      rw [div_lt_iff₀ hq0] at hh'
      nlinarith
    have := (c1_condition_iff q hq).1 (by linarith)
    linarith
  · intro hm
    set Q := rectQmax (rectTau φ)
    set q := (4 / 3 + min Q 2) / 2 with hqdef
    have hmin : 4 / 3 < min Q 2 := lt_min hm (by norm_num)
    have hq43 : 4 / 3 < q := by rw [hqdef]; linarith
    have hqQ : q < Q := by rw [hqdef]; linarith [min_le_left Q 2]
    have hq2 : q < 2 := by rw [hqdef]; linarith [min_le_right Q 2]
    have hq0 : 0 < q := by linarith
    have hA := (rect_interval_nonempty_iff φ q hq0).2 hqQ
    set A := (sin (φ / 2) - cos (φ / 2) * (√q)⁻¹) ^ 2
    set B := 2 / q - 1
    set E := 2 - 1 / (2 - q)
    have h2q : 0 < 2 - q := by linarith
    have hEB : E < B := by
      have : B - E = (3 * q - 4) * (q - 1) / (q * (2 - q)) := by
        simp only [B, E]; field_simp; ring
      have : 0 < B - E := by rw [this]; apply div_pos <;> nlinarith
      linarith
    set δ := (max A E + B) / 2 with hδ
    have hAd : A < δ := by rw [hδ]; linarith [le_max_left A E, max_lt hA hEB]
    have hEd : E < δ := by rw [hδ]; linarith [le_max_right A E, max_lt hA hEB]
    have hdB : δ < B := by rw [hδ]; linarith [max_lt hA hEB]
    set h := ((2 - δ) + 1 / (2 - q)) / 2 with hhdef
    have hlow : 2 - δ < 1 / (2 - q) := by simp only [E] at hEd; linarith
    refine ⟨q, h, δ, by linarith, ?_, hAd, by simp only [B] at hdB; linarith, ?_, ?_⟩
    · have : 2 - B = 3 - 2 / q := by simp only [B]; ring
      have h3 : 1 < 3 - 2 / q := by
        have : 2 / q < 2 := by rw [div_lt_iff₀ hq0]; linarith
        linarith
      rw [hhdef]; linarith
    · rw [hhdef]; linarith
    · have hh0 : 0 < h := by
        have h3 : 0 < 2 - δ := by
          have : 2 / q < 2 := by rw [div_lt_iff₀ hq0]; linarith
          simp only [B] at hdB; linarith
        rw [hhdef]; linarith
      have hhl : h < 1 / (2 - q) := by rw [hhdef]; linarith
      have : 2 - q < 1 / h := by
        rw [lt_div_iff₀ hh0]
        rw [lt_div_iff₀ h2q] at hhl
        linarith
      linarith

/-- `q_max(τ) > 4/3 ↔ τ > √3/6`. -/
theorem rectQmax_gt_iff (τ : ℝ) : 4 / 3 < rectQmax τ ↔ √3 / 6 < τ := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hx : (0 : ℝ) < √3 / 2 := by positivity
  have e : 1 / (√3 / 2) ^ 2 = 4 / 3 := by rw [div_pow, h3]; norm_num
  rw [← e, ← quad_pos_iff τ _ hx]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `τ(π - ε) = 2u/(2 + u²)` with `u = tan(ε/2)`, for `0 < ε < π`. -/
theorem rectTau_pi_sub (ε : ℝ) (h0 : 0 < ε) (h1 : ε < π) :
    rectTau (π - ε) = 2 * tan (ε / 2) / (2 + tan (ε / 2) ^ 2) := by
  have hc : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs1 : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by rw [← sin_two_mul]; ring_nf
  have hc1 : cos ε = 2 * cos (ε / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have hsc := sin_sq_add_cos_sq (ε / 2)
  unfold rectTau
  rw [sin_pi_sub, cos_pi_sub, tan_eq_sin_div_cos, hs1, hc1]
  have hden : (0 : ℝ) < 3 - -(2 * cos (ε / 2) ^ 2 - 1) := by nlinarith
  rw [div_eq_div_iff hden.ne' (by positivity)]
  field_simp
  linear_combination 2 * sin (ε / 2) * hsc

/-- `√3/6 < 2u/(2+u²) ↔ 2√3 - √10 < u < 2√3 + √10` (`u > 0`): the roots of
`√3 u² - 12u + 2√3`. -/
theorem tau_gt_iff_u (u : ℝ) (hu : 0 < u) :
    √3 / 6 < 2 * u / (2 + u ^ 2) ↔ 2 * √3 - √10 < u ∧ u < 2 * √3 + √10 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h10 : √10 ^ 2 = 10 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have h100 : 0 < √10 := by positivity
  have hfac : √3 * (u - (2 * √3 - √10)) * (u - (2 * √3 + √10)) =
      √3 * u ^ 2 - 12 * u + 2 * √3 := by
    have : √3 * (2 * √3) = 6 := by nlinarith
    nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor
  · intro h
    have hneg : √3 * (u - (2 * √3 - √10)) * (u - (2 * √3 + √10)) < 0 := by nlinarith
    have hneg' : (u - (2 * √3 - √10)) * (u - (2 * √3 + √10)) < 0 := by
      by_contra hc; push Not at hc; nlinarith
    rcases mul_neg_iff.1 hneg' with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨a, b⟩
    have : (u - (2 * √3 - √10)) * (u - (2 * √3 + √10)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have : √3 * ((u - (2 * √3 - √10)) * (u - (2 * √3 + √10))) < 0 :=
      mul_neg_of_pos_of_neg h30 this
    nlinarith

/-- **The threshold of Theorem MR at `c = 1`**: for an acute diagonal angle `0 < ε ≤ π/2`
(diagonal angle `φ = π - ε`), `q_max(φ) > 4/3` iff `tan(ε/2) > 2√3 - √10`, iff
`ε > ε₀ = 2 arctan(2√3 - √10)`. -/
theorem rect_threshold (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ π / 2) :
    (4 / 3 < rectQmax (rectTau (π - ε)) ↔ 2 * √3 - √10 < tan (ε / 2)) ∧
    (2 * √3 - √10 < tan (ε / 2) ↔ 2 * arctan (2 * √3 - √10) < ε) := by
  have hpi := pi_pos
  have hu0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu1 : tan (ε / 2) ≤ 1 := by
    rw [← tan_pi_div_four]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have h3 : (1 : ℝ) < 2 * √3 + √10 := by
    have : (1 : ℝ) ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
    have : (0 : ℝ) ≤ √10 := sqrt_nonneg _
    linarith
  refine ⟨?_, ?_⟩
  · rw [rectQmax_gt_iff, rectTau_pi_sub ε h0 (by linarith), tau_gt_iff_u _ hu0]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  · have ht : arctan (tan (ε / 2)) = ε / 2 := arctan_tan (by linarith) (by linarith)
    constructor
    · intro h
      have := arctan_strictMono h
      rw [ht] at this; linarith
    · intro h
      have : arctan (2 * √3 - √10) < arctan (tan (ε / 2)) := by rw [ht]; linarith
      exact arctan_strictMono.lt_iff_lt.1 this

/-- `(√3 + √10/2)(2√3 - √10) = 1`, so `π - 2 arctan(√3 + √10/2) = 2 arctan(2√3 - √10)`. -/
theorem threshold_reciprocal : (√3 + √10 / 2) * (2 * √3 - √10) = 1 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h10 : √10 ^ 2 = 10 := sq_sqrt (by norm_num)
  nlinarith

/-- `2√3 - √10 ∈ (0.3018, 0.3019)` (side ratio `1 : 3.313`). -/
theorem threshold_bounds : (0.3018 : ℝ) < 2 * √3 - √10 ∧ 2 * √3 - √10 < 0.3019 := by
  have a1 : (1.7320508 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have a2 : √3 < (1.7320509 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have b1 : (3.1622776 : ℝ) < √10 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have b2 : √10 < (3.1622777 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- `q_max(π/2) = (11 + 2√10)/9` (the bound of Remark `sp:Wrem` of the paper). -/
theorem rectQmax_pi_div_two : rectQmax (rectTau (π / 2)) = (11 + 2 * √10) / 9 := by
  have ht : rectTau (π / 2) = 2 / 3 := by
    unfold rectTau; rw [sin_pi_div_two, cos_pi_div_two]; norm_num
  have h10 : √10 ^ 2 = 10 := sq_sqrt (by norm_num)
  have hs : √((2 / 3 : ℝ) ^ 2 + 4) = 2 * √10 / 3 := by
    rw [show ((2 / 3 : ℝ) ^ 2 + 4) = (2 * √10 / 3) ^ 2 by nlinarith]
    exact sqrt_sq (by positivity)
  unfold rectQmax
  rw [ht, hs]
  nlinarith

/-- Theorem TR: with `√Q = (1 + C)/S` (`C = cos(φ/2)`, `S = sin(φ/2) > 0`), `S√Q - C = 1`, and
`(1 + C)/S = cot(φ/4)`. -/
theorem thmTR_Q (φ : ℝ) (hS : sin (φ / 2) ≠ 0) (hs4 : sin (φ / 4) ≠ 0) :
    sin (φ / 2) * ((1 + cos (φ / 2)) / sin (φ / 2)) - cos (φ / 2) = 1 ∧
    (1 + cos (φ / 2)) / sin (φ / 2) = cos (φ / 4) / sin (φ / 4) := by
  refine ⟨by field_simp; ring, ?_⟩
  have e1 : sin (φ / 2) = 2 * sin (φ / 4) * cos (φ / 4) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : cos (φ / 2) = 2 * cos (φ / 4) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have hc4 : cos (φ / 4) ≠ 0 := by
    intro h; apply hS; rw [e1, h]; ring
  rw [div_eq_div_iff hS hs4, e1, e2]
  ring

/-- Theorem TR for squares: `Q = cot²(π/8) = 3 + 2√2`. -/
theorem cot_sq_pi_div_eight : (cos (π / 8) / sin (π / 8)) ^ 2 = 3 + 2 * √2 := by
  rw [cos_pi_div_eight, sin_pi_div_eight]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2' : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have ha : √(2 + √2) ^ 2 = 2 + √2 := sq_sqrt (by positivity)
  have hb : √(2 - √2) ^ 2 = 2 - √2 := sq_sqrt (by linarith)
  have hb0 : 0 < √(2 - √2) := sqrt_pos.2 (by linarith)
  rw [div_pow, div_pow, div_pow, ha, hb, div_div_div_cancel_right₀ (by norm_num)]
  rw [div_eq_iff (by linarith)]
  nlinarith

/-- The triple `(3/2, 9/5, 27/100)` at `φ = 2π/3` (`C = 1/2`, `S = √3/2`): (P1), (P2), (P3)
and `q + 1/h > 2`. -/
theorem admissible_triple_two_pi_three :
    (sin (2 * π / 3 / 2) - cos (2 * π / 3 / 2) * (√(3 / 2))⁻¹) ^ 2 < (27 / 100 : ℝ) ∧
    (1 : ℝ) + 27 / 100 < 2 / (3 / 2) ∧ (2 : ℝ) < 9 / 5 + 27 / 100 ∧ (2 : ℝ) < 3 / 2 + 1 / (9 / 5) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [show 2 * π / 3 / 2 = π / 3 by ring, sin_pi_div_three, cos_pi_div_three]
  have a1 : (1.7320508 : ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have a2 : √3 < (1.7320509 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.2247448 : ℝ) < √(3 / 2) := by rw [lt_sqrt (by norm_num)]; norm_num
  have b2 : √(3 / 2) < (1.2247449 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have c1 : (√(3 / 2))⁻¹ < 1 / 1.2247448 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) b1
  have c2 : 1 / 1.2247449 < (√(3 / 2))⁻¹ := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by positivity) b2
  have hlo : (0 : ℝ) < √3 / 2 - 1 / 2 * (√(3 / 2))⁻¹ := by norm_num at c1 c2 ⊢; nlinarith
  have hhi : √3 / 2 - 1 / 2 * (√(3 / 2))⁻¹ < 0.4578 := by norm_num at c1 c2 ⊢; nlinarith
  nlinarith

/-- The triple `(27/20, 153/100, 19/40)` at `φ = 4π/5` (144°, `C = cos(2π/5) = (√5-1)/4`):
(P1), (P2), (P3) and `q + 1/h > 2`. -/
theorem admissible_triple_four_pi_five :
    (sin (4 * π / 5 / 2) - cos (4 * π / 5 / 2) * (√(27 / 20))⁻¹) ^ 2 < (19 / 40 : ℝ) ∧
    (1 : ℝ) + 19 / 40 < 2 / (27 / 20) ∧ (2 : ℝ) < 153 / 100 + 19 / 40 ∧
    (2 : ℝ) < 27 / 20 + 1 / (153 / 100) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [show 4 * π / 5 / 2 = 2 * (π / 5) by ring]
  have hc : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, cos_pi_div_five]
    have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    nlinarith
  have hs0 : 0 < sin (2 * (π / 5)) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsc := sin_sq_add_cos_sq (2 * (π / 5))
  rw [hc] at hsc ⊢
  have a1 : (2.2360679 : ℝ) < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have a2 : √5 < (2.236068 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have b1 : (1.1618950 : ℝ) < √(27 / 20) := by rw [lt_sqrt (by norm_num)]; norm_num
  have b2 : √(27 / 20) < (1.1618951 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have c1 : (√(27 / 20))⁻¹ < 1 / 1.1618950 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) b1
  have c2 : 1 / 1.1618951 < (√(27 / 20))⁻¹ := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by positivity) b2
  -- `sin(2π/5) ∈ (0.95105, 0.95106)`
  have s1 : sin (2 * (π / 5)) < 0.95106 := by nlinarith
  have s2 : 0.95105 < sin (2 * (π / 5)) := by nlinarith
  have hlo : (0 : ℝ) < sin (2 * (π / 5)) - (√5 - 1) / 4 * (√(27 / 20))⁻¹ := by
    norm_num at c1 c2 ⊢; nlinarith
  have hhi : sin (2 * (π / 5)) - (√5 - 1) / 4 * (√(27 / 20))⁻¹ < 0.6852 := by
    norm_num at c1 c2 ⊢; nlinarith
  nlinarith

end Gap
