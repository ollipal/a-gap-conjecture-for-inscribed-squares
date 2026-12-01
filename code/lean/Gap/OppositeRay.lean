import Mathlib

/-!
# The ray opposite to a point (draft `gap_nobottle.tex`, Corollary `nb:W1` (1))

"A point `x` of `J` on the ray from an incentre `c` opposite to `p` has
`|x - p| = |x - c| + |c - p| ≥ 2ρ > r`, so it is not in `A(p)`."
-/

namespace Gap

/-- A point `x` on the ray from `c` opposite to `p` (`x - c = -t (p - c)`, `t ≥ 0`) satisfies
`|x - p| = |x - c| + |p - c|`. -/
theorem dist_of_opposite_ray {c p x : ℂ} {t : ℝ} (ht : 0 ≤ t) (hx : x - c = -(t : ℂ) * (p - c)) :
    ‖x - p‖ = ‖x - c‖ + ‖p - c‖ := by
  have h1 : x - p = -((t : ℂ) + 1) * (p - c) := by
    have : x - p = (x - c) - (p - c) := by ring
    rw [this, hx]; ring
  have h2 : ‖-((t : ℂ) + 1)‖ = t + 1 := by
    rw [norm_neg]
    have : ((t : ℂ) + 1) = ((t + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 : ‖-(t : ℂ)‖ = t := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
  rw [h1, hx, norm_mul, norm_mul, h2, h3]; ring

/-- **Corollary `nb:W1` (1), the inequality.** If `p` and `x` are at distance at least `ρ` from
`c` and `x` lies on the ray from `c` opposite to `p`, then `|x - p| ≥ 2ρ`. -/
theorem two_rho_le_dist_of_opposite_ray {c p x : ℂ} {t ρ : ℝ} (ht : 0 ≤ t)
    (hx : x - c = -(t : ℂ) * (p - c)) (hp : ρ ≤ ‖p - c‖) (hxc : ρ ≤ ‖x - c‖) :
    2 * ρ ≤ ‖x - p‖ := by
  rw [dist_of_opposite_ray ht hx]; linarith

/-- **Corollary `nb:W1` (1), as used.** Let every point of `A` be at distance at least `ρ` from
`c` (as for a subset of `J` and an incentre `c`), let `|p - c| ≥ ρ`, and let `A` lie in the closed
disc of radius `r < 2ρ` about `p`. Then `A` does not meet the ray from `c` opposite to `p`
(not even at its origin `c`, which is the case `t = 0`). -/
theorem misses_opposite_ray {c p : ℂ} {ρ r : ℝ} {A : Set ℂ} (hr : r < 2 * ρ)
    (hp : ρ ≤ ‖p - c‖) (hA : ∀ x ∈ A, ρ ≤ ‖x - c‖) (hAr : A ⊆ Metric.closedBall p r) :
    ∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → x - c ≠ -(t : ℂ) * (p - c) := by
  intro x hxA t ht hx
  have h1 := two_rho_le_dist_of_opposite_ray ht hx hp (hA x hxA)
  have h2 : ‖x - p‖ ≤ r := by
    have := hAr hxA
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  linarith

end Gap
