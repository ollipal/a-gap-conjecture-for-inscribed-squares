import Gap.Large

/-!
# Angles seen from an inside point, radius up to `√2 ρ` (draft `gap_nobottle.tex`,
Lemma `nb:angle2`)

In terms of the inner product: with `θ` the angle at the centre between `x` and `p`,
`dot x p = ‖x‖ ‖p‖ cos θ`.
-/

namespace Gap

/-- **Lemma `nb:angle2` (1)**, centre at the origin: if `‖x‖, ‖p‖ ≥ ρ` and `‖x - p‖ ≤ κ ρ`, then
`cos θ ≥ 1 - κ²/2`.  (No upper bound on `κ` is needed for this inequality; for `κ < √2` the
right-hand side is positive, and it equals `cos (2 arcsin (κ/2))`, see `cos_two_arcsin_half`.)
The proof is the identity
`‖x‖² + ‖p‖² - κ²ρ² - (2 - κ²) ‖x‖ ‖p‖ = (‖x‖ - ‖p‖)² + κ² (‖x‖ ‖p‖ - ρ²)`. -/
theorem kappa_dot {x p : ℂ} {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x‖) (hp : ρ ≤ ‖p‖)
    (hxp : ‖x - p‖ ≤ κ * ρ) : (1 - κ ^ 2 / 2) * (‖x‖ * ‖p‖) ≤ dot x p := by
  have h1 := norm_sub_sq_dot x p
  have h2 : ‖x - p‖ ^ 2 ≤ (κ * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxp 2
  have h3 : ρ ^ 2 ≤ ‖x‖ * ‖p‖ := by nlinarith
  have h4 : 0 ≤ κ ^ 2 * (‖x‖ * ‖p‖ - ρ ^ 2) := mul_nonneg (sq_nonneg κ) (by linarith)
  nlinarith [sq_nonneg (‖x‖ - ‖p‖)]

theorem kappa_dot_sub {c x p : ℂ} {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x - c‖)
    (hp : ρ ≤ ‖p - c‖) (hxp : ‖x - p‖ ≤ κ * ρ) :
    (1 - κ ^ 2 / 2) * (‖x - c‖ * ‖p - c‖) ≤ dot (x - c) (p - c) :=
  kappa_dot hρ hx hp (by simpa using hxp)

/-- `cos θ_κ = 1 - κ²/2` for `θ_κ = 2 arcsin (κ/2)`, `0 ≤ κ ≤ 2`. -/
lemma cos_two_arcsin_half {κ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) :
    Real.cos (2 * Real.arcsin (κ / 2)) = 1 - κ ^ 2 / 2 := by
  rw [Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- `θ_κ = 2 arcsin (κ/2) < 90°` for `0 ≤ κ < √2`. -/
lemma two_arcsin_half_lt {κ : ℝ} (h0 : 0 ≤ κ) (h2 : κ < Real.sqrt 2) :
    2 * Real.arcsin (κ / 2) < Real.pi / 2 := by
  have hs : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hlt : Real.arcsin (κ / 2) < Real.arcsin (Real.sqrt 2 / 2) :=
    Real.arcsin_lt_arcsin (by linarith) (by linarith) hs
  have h4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [h4] at hlt
  linarith

/-- **Lemma `nb:angle2` (2)**, centre at the origin, without division: if `cos θ ≤ 0`, then
`‖x - p‖² ≥ 2 ρ² (1 - cos θ)` (`= 4 ρ² sin² (θ/2)`), written as
`‖x - p‖² ‖x‖ ‖p‖ ≥ 2 ρ² (‖x‖ ‖p‖ - dot x p)`. -/
theorem obtuse_dist {x p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ ‖x‖) (hp : ρ ≤ ‖p‖)
    (hobt : dot x p ≤ 0) :
    2 * ρ ^ 2 * (‖x‖ * ‖p‖ - dot x p) ≤ ‖x - p‖ ^ 2 * (‖x‖ * ‖p‖) := by
  have h1 := norm_sub_sq_dot x p
  have h3 : ρ ^ 2 ≤ ‖x‖ * ‖p‖ := by nlinarith
  have h4 : 0 ≤ ‖x‖ * ‖p‖ - dot x p := by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg p)]
  have h5 : 2 * (‖x‖ * ‖p‖ - dot x p) ≤ ‖x - p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  calc 2 * ρ ^ 2 * (‖x‖ * ‖p‖ - dot x p) ≤ 2 * (‖x‖ * ‖p‖) * (‖x‖ * ‖p‖ - dot x p) := by
        nlinarith
    _ ≤ ‖x - p‖ ^ 2 * (‖x‖ * ‖p‖) := by
        nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg p)]

end Gap
