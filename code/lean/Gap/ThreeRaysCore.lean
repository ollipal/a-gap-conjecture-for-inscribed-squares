import Mathlib

/-!
# A hub without a square: the linear-arithmetic core

See `Gap/ThreeRays.lean` for the statement (draft `gap_structure.tex`, Proposition
`str:threerays`).

Three closed rays from the origin at mutual angles of 120 degrees carry no square: there is no
square (with non-zero side) all four of whose corners lie on the union of the rays
`{t : t ≥ 0}`, `{t ω : t ≥ 0}`, `{t ω² : t ≥ 0}`, `ω = -1/2 + (√3/2) i`.  The corners may be at
the origin and several corners may lie on one ray.  The statement of the draft, with rays that
start at distance `r ≥ 0` from the origin, is the special case `no_square_on_three_rays_from`.

Proof.  Write the corners as `z`, `z + w`, `z + w + i w`, `z + i w`, the `j`-th on the ray of
direction `(cⱼ.1, cⱼ.2 √3)` at parameter `tⱼ ≥ 0`.  The corner conditions are four linear
equations in `tⱼ` and `uⱼ = √3 tⱼ` with rational coefficients; multiplied by `√3` they give four
more.  For each of the 81 assignments of corners to rays these eight equations and the sixteen
inequalities `tⱼ, uⱼ ≥ 0` imply `w = 0` by linear arithmetic.
-/

namespace Gap

/-- The three directions `1`, `ω`, `ω²` as (real part, imaginary part divided by `√3`). -/
def IsDir (c : ℝ × ℝ) : Prop := c = (1, 0) ∨ c = (-1/2, 1/2) ∨ c = (-1/2, -1/2)

set_option maxHeartbeats 4000000 in
/-- The linear-arithmetic core: 81 cases. -/
lemma threeRays_core {c1 c2 c3 c4 : ℝ × ℝ} (h1 : IsDir c1) (h2 : IsDir c2) (h3 : IsDir c3)
    (h4 : IsDir c4) {t1 t2 t3 t4 u1 u2 u3 u4 : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (_hu4 : 0 ≤ u4)
    (E1 : c3.1 * t3 = c2.1 * t2 - (c2.2 * u2 - c1.2 * u1))
    (E2 : c3.2 * u3 = c2.2 * u2 + (c2.1 * t2 - c1.1 * t1))
    (E3 : c4.1 * t4 = c1.1 * t1 - (c2.2 * u2 - c1.2 * u1))
    (E4 : c4.2 * u4 = c1.2 * u1 + (c2.1 * t2 - c1.1 * t1))
    (E1' : c3.1 * u3 = c2.1 * u2 - 3 * (c2.2 * t2 - c1.2 * t1))
    (E2' : 3 * (c3.2 * t3) = 3 * (c2.2 * t2) + (c2.1 * u2 - c1.1 * u1))
    (E3' : c4.1 * u4 = c1.1 * u1 - 3 * (c2.2 * t2 - c1.2 * t1))
    (E4' : 3 * (c4.2 * t4) = 3 * (c1.2 * t1) + (c2.1 * u2 - c1.1 * u1)) :
    c2.1 * t2 - c1.1 * t1 = 0 ∧ c2.2 * u2 - c1.2 * u1 = 0 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;>
    simp only at E1 E2 E3 E4 E1' E2' E3' E4' ⊢ <;> constructor <;> linarith

end Gap
