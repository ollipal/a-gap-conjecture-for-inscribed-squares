import Gap.Hubs

/-!
# A rhombus with equal diagonals is a square
(draft `gap_nobottle.tex`, end of the proof of Theorem `nb:U`, Case (ii); the same step ends the
proof of Lemma `nb:limit`)

Four points `q₁, q₂, q₃, q₄` with `|q₁q₂| = |q₂q₃| = |q₃q₄| = |q₄q₁| = b`, `|q₁q₃| = |q₂q₄|`,
`q₁ ≠ q₃` and `q₂ ≠ q₄` are the corners, in this order, of a square of side `b`.
-/

namespace Gap

/-- In the plane, a vector orthogonal to two non-zero orthogonal vectors is zero. -/
lemma eq_zero_of_orthogonal {sx sy ux uy wx wy : ℝ} (hSu : sx * ux + sy * uy = 0)
    (hSw : sx * wx + sy * wy = 0) (huw : ux * wx + uy * wy = 0)
    (hu : ux ^ 2 + uy ^ 2 ≠ 0) (hw : wx ^ 2 + wy ^ 2 ≠ 0) : sx = 0 ∧ sy = 0 := by
  have hgram : (ux * wy - uy * wx) ^ 2 = (ux ^ 2 + uy ^ 2) * (wx ^ 2 + wy ^ 2) := by
    linear_combination -(ux * wx + uy * wy) * huw
  have hne : (ux * wy - uy * wx) ^ 2 ≠ 0 := by rw [hgram]; exact mul_ne_zero hu hw
  have kx : (ux * wy - uy * wx) ^ 2 * sx = 0 := by
    linear_combination ((wx ^ 2 + wy ^ 2) * ux - (ux * wx + uy * wy) * wx) * hSu +
      ((ux ^ 2 + uy ^ 2) * wx - (ux * wx + uy * wy) * ux) * hSw
  have ky : (ux * wy - uy * wx) ^ 2 * sy = 0 := by
    linear_combination ((wx ^ 2 + wy ^ 2) * uy - (ux * wx + uy * wy) * wy) * hSu +
      ((ux ^ 2 + uy ^ 2) * wy - (ux * wx + uy * wy) * uy) * hSw
  exact ⟨(mul_eq_zero.1 kx).resolve_left hne, (mul_eq_zero.1 ky).resolve_left hne⟩

/-- Two orthogonal vectors of the same non-zero length: one is the other turned by `±90°`. -/
lemma rot_of_orthogonal_eq {ux uy wx wy : ℝ} (huw : ux * wx + uy * wy = 0)
    (hn : wx ^ 2 + wy ^ 2 = ux ^ 2 + uy ^ 2) (hu : ux ^ 2 + uy ^ 2 ≠ 0) :
    (wx = -uy ∧ wy = ux) ∨ (wx = uy ∧ wy = -ux) := by
  have hgram : (ux * wy - uy * wx) ^ 2 = (ux ^ 2 + uy ^ 2) ^ 2 := by
    linear_combination -(ux * wx + uy * wy) * huw + (ux ^ 2 + uy ^ 2) * hn
  have ix : (ux ^ 2 + uy ^ 2) * wx = (ux * wx + uy * wy) * ux - (ux * wy - uy * wx) * uy := by
    ring
  have iy : (ux ^ 2 + uy ^ 2) * wy = (ux * wx + uy * wy) * uy + (ux * wy - uy * wx) * ux := by
    ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hgram with hc | hc
  · left
    rw [huw, hc] at ix iy
    constructor
    · apply mul_left_cancel₀ hu; linarith
    · apply mul_left_cancel₀ hu; linarith
  · right
    rw [huw, hc] at ix iy
    constructor
    · apply mul_left_cancel₀ hu; linarith
    · apply mul_left_cancel₀ hu; linarith

lemma sq_dist_eq {p q : ℂ} {b : ℝ} (h : ‖p - q‖ = b) :
    (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 = b ^ 2 := by
  have := Complex.sq_norm (p - q)
  rw [h, Complex.normSq_apply] at this
  simp only [Complex.sub_re, Complex.sub_im] at this
  linarith

/-- The statement in real coordinates. -/
lemma rhombus_real {x1 y1 x2 y2 x3 y3 x4 y4 b d : ℝ}
    (E12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = b ^ 2) (E23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = b ^ 2)
    (E34 : (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = b ^ 2) (E41 : (x4 - x1) ^ 2 + (y4 - y1) ^ 2 = b ^ 2)
    (Ed : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = d ^ 2) (Ed' : (x2 - x4) ^ 2 + (y2 - y4) ^ 2 = d ^ 2)
    (hu : (x3 - x1) ^ 2 + (y3 - y1) ^ 2 ≠ 0) (hw : (x4 - x2) ^ 2 + (y4 - y2) ^ 2 ≠ 0) :
    x1 + x3 - x2 - x4 = 0 ∧ y1 + y3 - y2 - y4 = 0 ∧
      ((x4 - x2 = -(y3 - y1) ∧ y4 - y2 = x3 - x1) ∨
        (x4 - x2 = y3 - y1 ∧ y4 - y2 = -(x3 - x1))) := by
  have hSu : (x1 + x3 - x2 - x4) * (x3 - x1) + (y1 + y3 - y2 - y4) * (y3 - y1) = 0 := by
    linear_combination (-(1 : ℝ) / 2) * E12 + (1 / 2) * E23 - (1 / 2) * E41 + (1 / 2) * E34
  have hSw : (x1 + x3 - x2 - x4) * (x4 - x2) + (y1 + y3 - y2 - y4) * (y4 - y2) = 0 := by
    linear_combination ((1 : ℝ) / 2) * E12 - (1 / 2) * E41 + (1 / 2) * E23 - (1 / 2) * E34
  have huw : (x3 - x1) * (x4 - x2) + (y3 - y1) * (y4 - y2) = 0 := by
    linear_combination (-(1 : ℝ) / 2) * E12 + (1 / 2) * E41 + (1 / 2) * E23 - (1 / 2) * E34
  obtain ⟨sx0, sy0⟩ := eq_zero_of_orthogonal hSu hSw huw hu hw
  have hn : (x4 - x2) ^ 2 + (y4 - y2) ^ 2 = (x3 - x1) ^ 2 + (y3 - y1) ^ 2 := by
    linear_combination Ed' - Ed
  exact ⟨sx0, sy0, rot_of_orthogonal_eq huw hn hu⟩

/-- **A rhombus with equal diagonals is a square.**  The square has centre `z = (q₁ + q₃)/2` and
half-diagonal `v = (q₁ - q₃)/2`; `q₂` and `q₄` are `z ± i v`, and the side is `b = √2 ‖v‖`. -/
theorem square_of_rhombus {q1 q2 q3 q4 : ℂ} {b : ℝ}
    (h12 : ‖q1 - q2‖ = b) (h23 : ‖q2 - q3‖ = b) (h34 : ‖q3 - q4‖ = b) (h41 : ‖q4 - q1‖ = b)
    (hd : ‖q1 - q3‖ = ‖q2 - q4‖) (h13 : q1 ≠ q3) (h24 : q2 ≠ q4) :
    ∃ z v : ℂ, v ≠ 0 ∧ q1 = z + v ∧ q3 = z - v ∧
      ((q2 = z + Complex.I * v ∧ q4 = z - Complex.I * v) ∨
        (q2 = z - Complex.I * v ∧ q4 = z + Complex.I * v)) ∧ b = Real.sqrt 2 * ‖v‖ := by
  have hu : (q3.re - q1.re) ^ 2 + (q3.im - q1.im) ^ 2 ≠ 0 := by
    intro h0
    apply h13
    have hx : q3.re - q1.re = 0 := by
      nlinarith [sq_nonneg (q3.re - q1.re), sq_nonneg (q3.im - q1.im)]
    have hy : q3.im - q1.im = 0 := by
      nlinarith [sq_nonneg (q3.re - q1.re), sq_nonneg (q3.im - q1.im)]
    exact Complex.ext (by linarith) (by linarith)
  have hw : (q4.re - q2.re) ^ 2 + (q4.im - q2.im) ^ 2 ≠ 0 := by
    intro h0
    apply h24
    have hx : q4.re - q2.re = 0 := by
      nlinarith [sq_nonneg (q4.re - q2.re), sq_nonneg (q4.im - q2.im)]
    have hy : q4.im - q2.im = 0 := by
      nlinarith [sq_nonneg (q4.re - q2.re), sq_nonneg (q4.im - q2.im)]
    exact Complex.ext (by linarith) (by linarith)
  obtain ⟨sx0, sy0, hrot⟩ := rhombus_real (sq_dist_eq h12) (sq_dist_eq h23) (sq_dist_eq h34)
    (sq_dist_eq h41) (sq_dist_eq hd) (sq_dist_eq (rfl : ‖q2 - q4‖ = ‖q2 - q4‖)) hu hw
  have hv : (q1 - q3) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 h13) two_ne_zero
  have e1 : q1 = (q1 + q3) / 2 + (q1 - q3) / 2 := by ring
  have e3 : q3 = (q1 + q3) / 2 - (q1 - q3) / 2 := by ring
  have re2 : ((q1 + q3) / 2).re = (q1.re + q3.re) / 2 := by simp
  have im2 : ((q1 + q3) / 2).im = (q1.im + q3.im) / 2 := by simp
  have rev : (Complex.I * ((q1 - q3) / 2)).re = -((q1.im - q3.im) / 2) := by simp
  have imv : (Complex.I * ((q1 - q3) / 2)).im = (q1.re - q3.re) / 2 := by simp
  rcases hrot with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have e2 : q2 = (q1 + q3) / 2 + Complex.I * ((q1 - q3) / 2) := by
      apply Complex.ext
      · rw [Complex.add_re, re2, rev]; linarith
      · rw [Complex.add_im, im2, imv]; linarith
    have e4 : q4 = (q1 + q3) / 2 - Complex.I * ((q1 - q3) / 2) := by
      apply Complex.ext
      · rw [Complex.sub_re, re2, rev]; linarith
      · rw [Complex.sub_im, im2, imv]; linarith
    refine ⟨(q1 + q3) / 2, (q1 - q3) / 2, hv, e1, e3, Or.inl ⟨e2, e4⟩, ?_⟩
    have : q1 - q2 = (q1 - q3) / 2 - Complex.I * ((q1 - q3) / 2) := by
      rw [e2]; ring
    rw [← h12, this, (norm_side _).1]
  · have e2 : q2 = (q1 + q3) / 2 - Complex.I * ((q1 - q3) / 2) := by
      apply Complex.ext
      · rw [Complex.sub_re, re2, rev]; linarith
      · rw [Complex.sub_im, im2, imv]; linarith
    have e4 : q4 = (q1 + q3) / 2 + Complex.I * ((q1 - q3) / 2) := by
      apply Complex.ext
      · rw [Complex.add_re, re2, rev]; linarith
      · rw [Complex.add_im, im2, imv]; linarith
    refine ⟨(q1 + q3) / 2, (q1 - q3) / 2, hv, e1, e3, Or.inr ⟨e2, e4⟩, ?_⟩
    have : q1 - q2 = (q1 - q3) / 2 + Complex.I * ((q1 - q3) / 2) := by
      rw [e2]; ring
    rw [← h12, this, (norm_side _).2]

end Gap
