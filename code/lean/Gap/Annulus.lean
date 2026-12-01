import Mathlib

/-!
# The elementary lemma of the annulus paper

If two neighbouring corners `p`, `q` of a square lie on the unit circle, the other two corners are
at distance at most `1 + √2` from the origin.  The other two corners are `q + i (q - p)` and
`p + i (q - p)` (or the same with `-i`, which is the same statement with `p` and `q` exchanged).
-/

namespace Gap

private lemma key_ineq {a b c d : ℝ} (hp : a ^ 2 + b ^ 2 = 1) (hq : c ^ 2 + d ^ 2 = 1) :
    b * (c - d) - a * (c + d) ≤ Real.sqrt 2 := by
  have hid : (b * (c - d) - a * (c + d)) ^ 2 + (a * (c - d) + b * (c + d)) ^ 2 = 2 := by
    have : (b * (c - d) - a * (c + d)) ^ 2 + (a * (c - d) + b * (c + d)) ^ 2 =
        (a ^ 2 + b ^ 2) * (2 * (c ^ 2 + d ^ 2)) := by ring
    rw [this, hp, hq]; norm_num
  have hsq : (b * (c - d) - a * (c + d)) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a * (c - d) + b * (c + d))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

private lemma norm_le_of_sq_le {z : ℂ} {X : ℝ} (hX : X ≤ Real.sqrt 2)
    (h : ‖z‖ ^ 2 = 3 + 2 * X) : ‖z‖ ≤ 1 + Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg z]

/-- **Lemma of the annulus paper**, first far corner. -/
theorem norm_far_corner_le {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q + Complex.I * (q - p)‖ ≤ 1 + Real.sqrt 2 := by
  have hp' : p.re ^ 2 + p.im ^ 2 = 1 := by
    have := Complex.sq_norm p; rw [hp, Complex.normSq_apply] at this; nlinarith
  have hq' : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.sq_norm q; rw [hq, Complex.normSq_apply] at this; nlinarith
  refine norm_le_of_sq_le (key_ineq hp' hq') ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- **Lemma of the annulus paper**, second far corner (it is at the same distance from the
origin as the first). -/
theorem norm_far_corner_le' {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p + Complex.I * (q - p)‖ ≤ 1 + Real.sqrt 2 := by
  have hp' : p.re ^ 2 + p.im ^ 2 = 1 := by
    have := Complex.sq_norm p; rw [hp, Complex.normSq_apply] at this; nlinarith
  have hq' : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.sq_norm q; rw [hq, Complex.normSq_apply] at this; nlinarith
  refine norm_le_of_sq_le (key_ineq hp' hq') ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- **Equality case of the lemma.**  If the far corner is at distance exactly `1 + √2`, then the
side of the square is `√(2 + √2)`: `‖q - p‖ ^ 2 = 2 + √2`. -/
theorem norm_sub_sq_of_far_corner_eq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : ‖q + Complex.I * (q - p)‖ = 1 + Real.sqrt 2) : ‖q - p‖ ^ 2 = 2 + Real.sqrt 2 := by
  have hp' : p.re ^ 2 + p.im ^ 2 = 1 := by
    have := Complex.sq_norm p; rw [hp, Complex.normSq_apply] at this; nlinarith
  have hq' : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.sq_norm q; rw [hq, Complex.normSq_apply] at this; nlinarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set a := p.re; set b := p.im; set c := q.re; set d := q.im
  have hz : ‖q + Complex.I * (q - p)‖ ^ 2 = 3 + 2 * (b * (c - d) - a * (c + d)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hX : b * (c - d) - a * (c + d) = Real.sqrt 2 := by
    rw [h] at hz; nlinarith
  have hid : (b * (c - d) - a * (c + d)) ^ 2 + (a * (c - d) + b * (c + d)) ^ 2 = 2 := by
    have : (b * (c - d) - a * (c + d)) ^ 2 + (a * (c - d) + b * (c + d)) ^ 2 =
        (a ^ 2 + b ^ 2) * (2 * (c ^ 2 + d ^ 2)) := by ring
    rw [this, hp', hq']; norm_num
  have hY : a * (c - d) + b * (c + d) = 0 := by
    rw [hX, h2] at hid
    have : (a * (c - d) + b * (c + d)) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hdot : a * c + b * d = -(Real.sqrt 2) / 2 := by
    have : a * c + b * d = ((a * (c - d) + b * (c + d)) - (b * (c - d) - a * (c + d))) / 2 := by
      ring
    rw [this, hX, hY]; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

end Gap
