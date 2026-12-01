import Mathlib

/-!
# Small metric facts used in the later sections of the draft

* `tangentDisc_lt`: for a special trapezoid with long side `a`, short base `b = q a`,
  `0 < q < 1`, the radius `r_T = (a/2) √((1+q)/(3-q))` of the disc it contains satisfies
  `b < 2 r_T` (draft: the tangent-disc lemma).
* `not_mem_two_discs`: a point at distance at least `ρ` from two centres lies in neither open
  disc of radius at most `ρ` about them (metric step of the two-disc lemma for centrally
  symmetric curves).
* `collapse_line`: four points on a line at positions `0 < a < 2a < 3a`: the base is `3a`
  (the computation "`b = 3a` on a line" in the proof that the curve of special trapezoids has
  no end where the loop arc shrinks).
-/

namespace Gap

/-- `q² (3 - q) < 1 + q` for `0 < q < 1`: the polynomial inequality behind `b < 2 r_T`. -/
theorem tangent_poly {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : q ^ 2 * (3 - q) < 1 + q := by
  nlinarith [mul_pos h0 (sub_pos.2 h1), mul_pos (mul_pos h0 h0) (sub_pos.2 h1)]

/-- **The tangent disc is wider than the base**: `b < 2 r_T`. -/
theorem tangentDisc_lt {a q : ℝ} (ha : 0 < a) (h0 : 0 < q) (h1 : q < 1) :
    q * a < 2 * (a / 2 * Real.sqrt ((1 + q) / (3 - q))) := by
  have h3 : 0 < 3 - q := by linarith
  have hq : q < Real.sqrt ((1 + q) / (3 - q)) := by
    rw [Real.lt_sqrt h0.le, lt_div_iff₀ h3]
    exact tangent_poly h0 h1
  nlinarith [mul_lt_mul_of_pos_left hq ha]

/-- A point at distance at least `ρ` from `p` and from `q` lies in neither open ball of radius
at most `ρ` about them. -/
theorem not_mem_two_discs {X : Type*} [PseudoMetricSpace X] {c p q : X} {ρ r1 r2 : ℝ}
    (h1 : r1 ≤ ρ) (h2 : r2 ≤ ρ) (hp : ρ ≤ dist c p) (hq : ρ ≤ dist c q) :
    c ∉ Metric.ball p r1 ∪ Metric.ball q r2 := by
  intro h
  rcases h with h | h
  · rw [Metric.mem_ball] at h; linarith
  · rw [Metric.mem_ball] at h; linarith

/-- Four points of a line with three equal consecutive distances `a`: the fourth distance is
`3a`, so it is not smaller than `a`. -/
theorem collapse_line {x1 x2 x3 x4 a : ℝ} (ha : 0 < a) (h12 : x2 - x1 = a) (h23 : x3 - x2 = a)
    (h34 : x4 - x3 = a) : x4 - x1 = 3 * a ∧ ¬ (x4 - x1 < a) := by
  constructor
  · linarith
  · intro h; linarith

end Gap
