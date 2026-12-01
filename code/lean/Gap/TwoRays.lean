import Mathlib

/-!
# Two rays from a point carry no square

Used in the draft in the proof of Lemma `str:hubwall` (`gap_structure.tex`) and after
Proposition `str:triangle` (`gap_thresholds.tex`); it is also the simplest case of the horn
lemma (`Gap/Horn.lean`).

No hypothesis on the two rays is needed: they may make any angle, coincide, or be opposite.

A square is given by its four corners `P₁, P₂, P₃, P₄` in order; the relations `Sq` say that
`P₁ + P₃ = P₂ + P₄` and that `P₂ - P₄` is `P₁ - P₃` turned by 90 degrees.  They are invariant
under the cyclic shift of the corners.
-/

namespace Gap

/-- The corners `(x₁,y₁), …, (x₄,y₄)`, in order, of a (possibly degenerate) square. -/
structure Sq (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) : Prop where
  mx : x1 + x3 = x2 + x4
  my : y1 + y3 = y2 + y4
  rx : x2 - x4 = -(y1 - y3)
  ry : y2 - y4 = x1 - x3

lemma Sq.rot {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ} (h : Sq x1 y1 x2 y2 x3 y3 x4 y4) :
    Sq x2 y2 x3 y3 x4 y4 x1 y1 :=
  ⟨by linarith [h.mx], by linarith [h.my], by linarith [h.ry], by linarith [h.rx]⟩

/-- The square is degenerate. -/
def Degen (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) : Prop :=
  x1 = x3 ∧ y1 = y3 ∧ x2 = x4 ∧ y2 = y4

lemma Degen.unrot {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ} (h : Degen x2 y2 x3 y3 x4 y4 x1 y1) :
    Degen x1 y1 x2 y2 x3 y3 x4 y4 := ⟨h.2.2.1.symm, h.2.2.2.symm, h.1, h.2.1⟩

/-- Three consecutive corners on a line through the origin: the square is degenerate. -/
lemma degen_of_three {x1 y1 x2 y2 x3 y3 x4 y4 p q s1 s2 s3 : ℝ}
    (h : Sq x1 y1 x2 y2 x3 y3 x4 y4)
    (hx1 : x1 = s1 * p) (hy1 : y1 = s1 * q) (hx2 : x2 = s2 * p) (hy2 : y2 = s2 * q)
    (hx3 : x3 = s3 * p) (hy3 : y3 = s3 * q) : Degen x1 y1 x2 y2 x3 y3 x4 y4 := by
  obtain ⟨mx, my, rx, ry⟩ := h
  have E1 : (2 * s2 - s1 - s3) * p + (s1 - s3) * q = 0 := by
    subst hx1 hy1 hx2 hy2 hx3 hy3; linarith
  have E2 : (2 * s2 - s1 - s3) * q - (s1 - s3) * p = 0 := by
    subst hx1 hy1 hx2 hy2 hx3 hy3; linarith
  have key : (s1 - s3) * (p ^ 2 + q ^ 2) = 0 := by linear_combination q * E1 - p * E2
  have h13 : x1 = x3 ∧ y1 = y3 := by
    rcases mul_eq_zero.1 key with h0 | h0
    · have : s1 = s3 := by linarith
      subst hx1 hy1 hx3 hy3; rw [this]; exact ⟨rfl, rfl⟩
    · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      subst hx1 hy1 hx3 hy3; simp [hp, hq]
  exact ⟨h13.1, h13.2, by linarith [h13.2], by linarith [h13.1]⟩

/-- Two consecutive corners on a line through the origin and the other two on a second line
through the origin: degenerate. -/
lemma degen_of_side {x1 y1 x2 y2 x3 y3 x4 y4 p q p' q' s1 s2 t3 t4 : ℝ}
    (h : Sq x1 y1 x2 y2 x3 y3 x4 y4)
    (hx1 : x1 = s1 * p) (hy1 : y1 = s1 * q) (hx2 : x2 = s2 * p) (hy2 : y2 = s2 * q)
    (hx3 : x3 = t3 * p') (hy3 : y3 = t3 * q') (hx4 : x4 = t4 * p') (hy4 : y4 = t4 * q') :
    Degen x1 y1 x2 y2 x3 y3 x4 y4 := by
  by_cases ht : t4 = t3
  · have e34x : x3 = x4 := by rw [hx3, hx4, ht]
    have e34y : y3 = y4 := by rw [hy3, hy4, ht]
    obtain ⟨mx, my, rx, ry⟩ := h
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hne : t4 - t3 ≠ 0 := sub_ne_zero.2 ht
    have hp' : p' = (s1 - s2) / (t4 - t3) * p := by
      field_simp
      have := h.mx; subst hx1 hx2 hx3 hx4; linarith
    have hq' : q' = (s1 - s2) / (t4 - t3) * q := by
      field_simp
      have := h.my; subst hy1 hy2 hy3 hy4; linarith
    exact degen_of_three (s3 := t3 * ((s1 - s2) / (t4 - t3))) h hx1 hy1 hx2 hy2
      (by rw [hx3, hp']; ring) (by rw [hy3, hq']; ring)

/-- Two opposite corners on a ray from the origin and the other two on a second ray from the
origin: degenerate.  (Here the parameters must be non-negative: the two diagonals of a square
centred at the origin lie on two lines through the origin.) -/
lemma degen_of_diag {x1 y1 x2 y2 x3 y3 x4 y4 p q p' q' t1 t2 t3 t4 : ℝ}
    (h : Sq x1 y1 x2 y2 x3 y3 x4 y4) (ht2 : 0 ≤ t2) (ht4 : 0 ≤ t4)
    (hx1 : x1 = t1 * p) (hy1 : y1 = t1 * q) (hx3 : x3 = t3 * p) (hy3 : y3 = t3 * q)
    (hx2 : x2 = t2 * p') (hy2 : y2 = t2 * q') (hx4 : x4 = t4 * p') (hy4 : y4 = t4 * q') :
    Degen x1 y1 x2 y2 x3 y3 x4 y4 := by
  by_cases ht : t2 + t4 = 0
  · have h2 : t2 = 0 := by linarith
    have h4 : t4 = 0 := by linarith
    have e2x : x2 = 0 := by rw [hx2, h2]; ring
    have e2y : y2 = 0 := by rw [hy2, h2]; ring
    have e4x : x4 = 0 := by rw [hx4, h4]; ring
    have e4y : y4 = 0 := by rw [hy4, h4]; ring
    obtain ⟨mx, my, rx, ry⟩ := h
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hp' : p' = (t1 + t3) / (t2 + t4) * p := by
      field_simp
      have := h.mx; subst hx1 hx2 hx3 hx4; linarith
    have hq' : q' = (t1 + t3) / (t2 + t4) * q := by
      field_simp
      have := h.my; subst hy1 hy2 hy3 hy4; linarith
    exact degen_of_three (s2 := t2 * ((t1 + t3) / (t2 + t4))) h hx1 hy1
      (by rw [hx2, hp']; ring) (by rw [hy2, hq']; ring) hx3 hy3

/-- `(x, y)` lies on the closed ray from the origin in the direction `(p, q)`. -/
def OnRay (p q x y : ℝ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ x = t * p ∧ y = t * q

/-- **Two rays from the origin carry no square** (real coordinates): a square all four of whose
corners lie on the union of two closed rays from the origin is degenerate. -/
theorem degen_of_two_rays {x1 y1 x2 y2 x3 y3 x4 y4 p q p' q' : ℝ}
    (h : Sq x1 y1 x2 y2 x3 y3 x4 y4)
    (h1 : OnRay p q x1 y1 ∨ OnRay p' q' x1 y1) (h2 : OnRay p q x2 y2 ∨ OnRay p' q' x2 y2)
    (h3 : OnRay p q x3 y3 ∨ OnRay p' q' x3 y3) (h4 : OnRay p q x4 y4 ∨ OnRay p' q' x4 y4) :
    Degen x1 y1 x2 y2 x3 y3 x4 y4 := by
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  rcases h1 with ⟨t1, n1, a1, b1⟩ | ⟨t1, n1, a1, b1⟩ <;>
    rcases h2 with ⟨t2, n2, a2, b2⟩ | ⟨t2, n2, a2, b2⟩ <;>
    rcases h3 with ⟨t3, n3, a3, b3⟩ | ⟨t3, n3, a3, b3⟩ <;>
    rcases h4 with ⟨t4, n4, a4, b4⟩ | ⟨t4, n4, a4, b4⟩
  -- u u u u
  · exact degen_of_three h a1 b1 a2 b2 a3 b3
  -- u u u u'
  · exact degen_of_three h a1 b1 a2 b2 a3 b3
  -- u u u' u
  · exact (degen_of_three r3 a4 b4 a1 b1 a2 b2).unrot.unrot.unrot
  -- u u u' u'
  · exact degen_of_side h a1 b1 a2 b2 a3 b3 a4 b4
  -- u u' u u
  · exact (degen_of_three r2 a3 b3 a4 b4 a1 b1).unrot.unrot
  -- u u' u u'
  · exact degen_of_diag h n2 n4 a1 b1 a3 b3 a2 b2 a4 b4
  -- u u' u' u
  · exact (degen_of_side r3 a4 b4 a1 b1 a2 b2 a3 b3).unrot.unrot.unrot
  -- u u' u' u'
  · exact (degen_of_three r1 a2 b2 a3 b3 a4 b4).unrot
  -- u' u u u
  · exact (degen_of_three r1 a2 b2 a3 b3 a4 b4).unrot
  -- u' u u u'
  · exact (degen_of_side r1 a2 b2 a3 b3 a4 b4 a1 b1).unrot
  -- u' u u' u
  · exact (degen_of_diag r1 n3 n1 a2 b2 a4 b4 a3 b3 a1 b1).unrot
  -- u' u u' u'
  · exact (degen_of_three r2 a3 b3 a4 b4 a1 b1).unrot.unrot
  -- u' u' u u
  · exact (degen_of_side r2 a3 b3 a4 b4 a1 b1 a2 b2).unrot.unrot
  -- u' u' u u'
  · exact (degen_of_three r3 a4 b4 a1 b1 a2 b2).unrot.unrot.unrot
  -- u' u' u' u
  · exact degen_of_three h a1 b1 a2 b2 a3 b3
  -- u' u' u' u'
  · exact degen_of_three h a1 b1 a2 b2 a3 b3

/-- The corners `z + v`, `z + i v`, `z - v`, `z - i v` satisfy the relations `Sq`. -/
lemma sq_of_complex (z v : ℂ) :
    Sq (z + v).re (z + v).im (z + Complex.I * v).re (z + Complex.I * v).im
      (z - v).re (z - v).im (z - Complex.I * v).re (z - Complex.I * v).im :=
  ⟨by simp; ring, by simp, by simp; ring, by simp⟩

/-- **Two rays from a point carry no square.**  For any point `V` and any two directions
`u`, `u'`, no square `z + v, z + i v, z - v, z - i v` with `v ≠ 0` has its four corners on the
union of the closed rays `{V + t u : t ≥ 0}` and `{V + t u' : t ≥ 0}`. -/
theorem no_square_on_two_rays (V u u' z v : ℂ) (hv : v ≠ 0)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      ∃ t : ℝ, 0 ≤ t ∧ (P = V + t * u ∨ P = V + t * u')) : False := by
  have conv : ∀ P : ℂ, (∃ t : ℝ, 0 ≤ t ∧ (P = V + t * u ∨ P = V + t * u')) →
      OnRay u.re u.im (P - V).re (P - V).im ∨ OnRay u'.re u'.im (P - V).re (P - V).im := by
    rintro P ⟨t, ht, h | h⟩
    · left; exact ⟨t, ht, by simp [h], by simp [h]⟩
    · right; exact ⟨t, ht, by simp [h], by simp [h]⟩
  have hsq := sq_of_complex (z - V) v
  have e1 : z - V + v = z + v - V := by ring
  have e2 : z - V + Complex.I * v = z + Complex.I * v - V := by ring
  have e3 : z - V - v = z - v - V := by ring
  have e4 : z - V - Complex.I * v = z - Complex.I * v - V := by ring
  rw [e1, e2, e3, e4] at hsq
  obtain ⟨hx, hy, -, -⟩ := degen_of_two_rays hsq (conv _ (hc _ (by simp)))
    (conv _ (hc _ (by simp))) (conv _ (hc _ (by simp))) (conv _ (hc _ (by simp)))
  apply hv
  apply Complex.ext
  · simp at hx; simp; linarith
  · simp at hy; simp; linarith

end Gap
