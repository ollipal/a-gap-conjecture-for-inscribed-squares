import Mathlib

/-!
# The area identity for a path of squares

`gap_action.tex`, Proposition `area:lobe`, part (1): on the space of all squares, with corners
`p_k = z + i^k w` and `λ = (x dy - y dx) / 2`, the alternating sum `∑ (-1)^k p_k^* λ` vanishes.
Also the form of Tao (his Lemma 3.5, as quoted before the proposition): the alternating sum of
`y dx` over the four corner paths is the differential of a function of the side vector,
namely of `2 w_x w_y`.

No geometry: the identities are algebraic in `z, w` and the velocities `z', w'`.
-/

namespace Gap

open Finset

/-- The corner `p_k = z + i^k w` of the square with centre `z` and half-diagonal `w`. -/
def sqCorner (z w : ℂ) (k : ℕ) : ℂ := z + Complex.I ^ k * w

/-- The cross product `p × v = p_x v_y - p_y v_x`; the form `λ = (x dy - y dx)/2` at `p` along
`v` is `cross p v / 2`. -/
def cross (p v : ℂ) : ℝ := p.re * v.im - p.im * v.re

private lemma I_sq' : Complex.I ^ 2 = -1 := Complex.I_sq
private lemma I_cube' : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

/-- **Proposition `area:lobe` (1), algebraic form.** For a square `(z, w)` moving with velocity
`(z', w')` the corner `p_k` has velocity `z' + i^k w'`, and
`∑_{k=0}^{3} (-1)^k (p_k × p_k') / 2 = 0`. -/
theorem lobe_alternating (z w z' w' : ℂ) :
    ∑ k ∈ range 4, (-1 : ℝ) ^ k * (cross (sqCorner z w k) (sqCorner z' w' k) / 2) = 0 := by
  simp only [sum_range_succ, sum_range_zero, sqCorner, cross, I_sq', I_cube', pow_zero, pow_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

/-- **Tao's form, algebraic.** `∑_{k=0}^{3} (-1)^k y_k x_k' = 2 (w_x w_y' + w_x' w_y)`, the
derivative of `2 w_x w_y`. -/
theorem tao_alternating (z w z' w' : ℂ) :
    ∑ k ∈ range 4, (-1 : ℝ) ^ k * ((sqCorner z w k).im * (sqCorner z' w' k).re) =
      2 * (w.re * w'.im + w'.re * w.im) := by
  simp only [sum_range_succ, sum_range_zero, sqCorner, I_sq', I_cube', pow_zero, pow_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

/-- The corner path `t ↦ z t + i^k w t` has derivative `z' + i^k w'`. -/
lemma hasDerivAt_sqCorner {z w : ℝ → ℂ} {z' w' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t)
    (hw : HasDerivAt w w' t) (k : ℕ) :
    HasDerivAt (fun u => sqCorner (z u) (w u) k) (sqCorner z' w' k) t := by
  unfold sqCorner
  exact hz.add (hw.const_mul _)

/-- The `x`-coordinate of the corner path has derivative the `x`-coordinate of `z' + i^k w'`. -/
lemma hasDerivAt_sqCorner_re {z w : ℝ → ℂ} {z' w' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t)
    (hw : HasDerivAt w w' t) (k : ℕ) :
    HasDerivAt (fun u => (sqCorner (z u) (w u) k).re) (sqCorner z' w' k).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sqCorner hz hw k)

/-- The `y`-coordinate of the corner path has derivative the `y`-coordinate of `z' + i^k w'`. -/
lemma hasDerivAt_sqCorner_im {z w : ℝ → ℂ} {z' w' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t)
    (hw : HasDerivAt w w' t) (k : ℕ) :
    HasDerivAt (fun u => (sqCorner (z u) (w u) k).im) (sqCorner z' w' k).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sqCorner hz hw k)

/-- **Proposition `area:lobe` (1)** (`gap_action.tex`). For `z, w : ℝ → ℂ` differentiable at
`t` and the corners `p_k = z + i^k w = (x_k, y_k)`:
`∑_{k=0}^{3} (-1)^k (x_k y_k' - y_k x_k') / 2 = 0` at `t`. -/
theorem lobe_identity {z w : ℝ → ℂ} {t : ℝ} (hz : DifferentiableAt ℝ z t)
    (hw : DifferentiableAt ℝ w t) :
    ∑ k ∈ range 4, (-1 : ℝ) ^ k *
      (((sqCorner (z t) (w t) k).re * deriv (fun u => (sqCorner (z u) (w u) k).im) t -
        (sqCorner (z t) (w t) k).im * deriv (fun u => (sqCorner (z u) (w u) k).re) t) / 2) = 0 := by
  have h := lobe_alternating (z t) (w t) (deriv z t) (deriv w t)
  simp only [cross] at h
  simpa only [(hasDerivAt_sqCorner_re hz.hasDerivAt hw.hasDerivAt _).deriv,
    (hasDerivAt_sqCorner_im hz.hasDerivAt hw.hasDerivAt _).deriv] using h

/-- **Tao's form** (the conserved integral quoted before Proposition `area:lobe`): for
`z, w : ℝ → ℂ` differentiable at `t`, `∑_{k=0}^{3} (-1)^k y_k x_k' = 2 (w_x w_y)'` at `t`. -/
theorem tao_identity {z w : ℝ → ℂ} {t : ℝ} (hz : DifferentiableAt ℝ z t)
    (hw : DifferentiableAt ℝ w t) :
    ∑ k ∈ range 4, (-1 : ℝ) ^ k *
      ((sqCorner (z t) (w t) k).im * deriv (fun u => (sqCorner (z u) (w u) k).re) t) =
      2 * deriv (fun u => (w u).re * (w u).im) t := by
  have h := tao_alternating (z t) (w t) (deriv z t) (deriv w t)
  have hre : HasDerivAt (fun u => (w u).re) (deriv w t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have him : HasDerivAt (fun u => (w u).im) (deriv w t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have hprod := (hre.mul him).deriv
  have hprod' : deriv (fun u => (w u).re * (w u).im) t =
      (deriv w t).re * (w t).im + (w t).re * (deriv w t).im := hprod
  rw [hprod']
  simp only [(hasDerivAt_sqCorner_re hz.hasDerivAt hw.hasDerivAt _).deriv]
  rw [h]; ring

end Gap
