import Gap.HubPData

/-!
# The hub family `P(m)`: the area

The corners and the 78 sign conditions for simplicity (every real `m ≥ 6`) are in
`Gap/HubPData.lean` (generated).  Here only the shoelace sum.  The inscribed square of `P(m)`
has corners that are rational functions of `m`; it is not formalised.
-/

namespace Gap

/-- Twice the signed area of `P(m)` (shoelace sum over the 13 sides). -/
def hParea2 (m : ℝ) : ℝ :=
  (hPx0 m * hPy1 m - hPx1 m * hPy0 m) + (hPx1 m * hPy2 m - hPx2 m * hPy1 m) + (hPx2 m * hPy3 m - hPx3 m * hPy2 m) + (hPx3 m * hPy4 m - hPx4 m * hPy3 m) + (hPx4 m * hPy5 m - hPx5 m * hPy4 m) + (hPx5 m * hPy6 m - hPx6 m * hPy5 m) + (hPx6 m * hPy7 m - hPx7 m * hPy6 m) + (hPx7 m * hPy8 m - hPx8 m * hPy7 m) + (hPx8 m * hPy9 m - hPx9 m * hPy8 m) + (hPx9 m * hPy10 m - hPx10 m * hPy9 m) + (hPx10 m * hPy11 m - hPx11 m * hPy10 m) + (hPx11 m * hPy12 m - hPx12 m * hPy11 m) + (hPx12 m * hPy0 m - hPx0 m * hPy12 m)

/-- The shoelace sum is `117 + 127 m + 252 m²`, for every `m`. -/
theorem hP_area (m : ℝ) : hParea2 m = 117 + 127 * m + 252 * m ^ 2 := by
  simp only [hParea2, hPx0, hPy0, hPx1, hPy1, hPx2, hPy2, hPx3, hPy3, hPx4, hPy4, hPx5, hPy5, hPx6, hPy6, hPx7, hPy7, hPx8, hPy8, hPx9, hPy9, hPx10, hPy10, hPx11, hPy11, hPx12, hPy12]
  ring

/-- The area is positive for `m ≥ 0`. -/
theorem hP_area_pos (m : ℝ) (hm : 0 ≤ m) : 0 < hParea2 m := by
  rw [hP_area]; nlinarith [sq_nonneg m]

end Gap
