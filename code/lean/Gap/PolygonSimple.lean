import Gap.Polygon
import Gap.HubHData

/-!
# A polygon whose sides pass the separation tests is a simple closed curve

* `polyParam_injOn`: if consecutive corners are distinct and no two different half-open sides
  `[v i, v (i+1))` meet, then `polyParam n v` is injective on `[0, 1)`.
* `seg_ne_of_sepTest`: two segments that pass the separation test `Gap.SepTest` are disjoint.
* `seg_ne_of_turn`: two consecutive sides at a corner that is not straight meet only at the
  corner.
* `ne_of_turn`: the two ends of a side at a corner that is not straight are distinct.
-/

open Set

namespace Gap

/-- Every parameter lies on a side, with the position on the side made explicit. -/
lemma polyParam_exists' {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) (u : ℝ) :
    ∃ i, i < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (n : ℝ) * Int.fract u = i + t ∧
      polyParam n v u = ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := n * Int.fract u with hx
  have hx0 : 0 ≤ x := mul_nonneg hn'.le (Int.fract_nonneg u)
  have hxn : x < n := by
    have := Int.fract_lt_one u
    calc x = n * Int.fract u := rfl
      _ < n * 1 := by exact mul_lt_mul_of_pos_left this hn'
      _ = n := mul_one _
  have hi : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr hxn
  refine ⟨⌊x⌋₊, hi, x - ⌊x⌋₊, by linarith [Nat.floor_le hx0],
    by linarith [Nat.lt_floor_add_one x], by ring, ?_⟩
  have := polyLin_eval v hi (t := x - ⌊x⌋₊) (by linarith [Nat.floor_le hx0])
    (by linarith [Nat.lt_floor_add_one x])
  unfold polyParam
  rw [← hx]
  rw [show ((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊)) = x by ring] at this
  exact this

/-- **A polygon with disjoint sides is a simple closed curve.** -/
theorem polyParam_injOn {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ)
    (hne : ∀ i < n, v i ≠ v ((i + 1) % n))
    (hdis : ∀ i < n, ∀ j < n, i < j → ∀ t t' : ℝ, 0 ≤ t → t < 1 → 0 ≤ t' → t' < 1 →
      ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) ≠
        ((1 - t' : ℝ) : ℂ) * v j + ((t' : ℝ) : ℂ) * v ((j + 1) % n)) :
    InjOn (polyParam n v) (Ico 0 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro u hu u' hu' he
  obtain ⟨i, hi, t, t0, t1, ex, ev⟩ := polyParam_exists' hn v u
  obtain ⟨j, hj, t', t0', t1', ex', ev'⟩ := polyParam_exists' hn v u'
  rw [ev, ev'] at he
  have fu : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1, hu.2⟩
  have fu' : Int.fract u' = u' := Int.fract_eq_self.mpr ⟨hu'.1, hu'.2⟩
  rw [fu] at ex; rw [fu'] at ex'
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (hdis i hi j hj h t t' t0 t1 t0' t1')
  · subst h
    have hd : ((t - t' : ℝ) : ℂ) * (v ((i + 1) % n) - v i) = 0 := by
      have : ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) -
          (((1 - t' : ℝ) : ℂ) * v i + ((t' : ℝ) : ℂ) * v ((i + 1) % n)) = 0 := by
        rw [he]; ring
      rw [← this]; push_cast; ring
    rcases mul_eq_zero.mp hd with h0 | h0
    · have htt : t = t' := by
        have : (t - t' : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have : (n : ℝ) * u = n * u' := by rw [ex, ex', htt]
      exact mul_left_cancel₀ hn'.ne' this
    · exact absurd (sub_eq_zero.mp h0).symm (hne i hi)
  · exact absurd he.symm (hdis j hj i hi h t' t t0' t1' t0 t1)

/-- A point of a segment, in coordinates. -/
lemma seg_point (a px py rx ry : ℝ) :
    ((1 - a : ℝ) : ℂ) * (⟨px, py⟩ : ℂ) + ((a : ℝ) : ℂ) * (⟨rx, ry⟩ : ℂ) =
      ⟨(1 - a) * px + a * rx, (1 - a) * py + a * ry⟩ := by
  apply Complex.ext <;> simp

/-- **Two segments that pass the separation test are disjoint.** -/
theorem seg_ne_of_sepTest {px py rx ry sx sy tx ty : ℝ}
    (h : SepTest px py rx ry sx sy tx ty) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    ((1 - a : ℝ) : ℂ) * (⟨px, py⟩ : ℂ) + ((a : ℝ) : ℂ) * (⟨rx, ry⟩ : ℂ) ≠
      ((1 - b : ℝ) : ℂ) * (⟨sx, sy⟩ : ℂ) + ((b : ℝ) : ℂ) * (⟨tx, ty⟩ : ℂ) := by
  rw [seg_point, seg_point]
  intro he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only at h1 h2
  rcases h with h | h
  · -- the common point is on the line `pr`; the points of `st` are strictly on one side
    have key : (1 - b) * orient2 px py rx ry sx sy + b * orient2 px py rx ry tx ty = 0 := by
      have e : (1 - b) * orient2 px py rx ry sx sy + b * orient2 px py rx ry tx ty =
          orient2 px py rx ry ((1 - b) * sx + b * tx) ((1 - b) * sy + b * ty) := by
        unfold orient2; ring
      rw [e, ← h1, ← h2]; unfold orient2; ring
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb1) p1.le, mul_nonneg hb0 p2.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (neg_nonneg.mpr p1.le),
        mul_nonneg hb0 (neg_nonneg.mpr p2.le)]
  · have key : (1 - a) * orient2 sx sy tx ty px py + a * orient2 sx sy tx ty rx ry = 0 := by
      have e : (1 - a) * orient2 sx sy tx ty px py + a * orient2 sx sy tx ty rx ry =
          orient2 sx sy tx ty ((1 - a) * px + a * rx) ((1 - a) * py + a * ry) := by
        unfold orient2; ring
      rw [e, h1, h2]; unfold orient2; ring
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) p1.le, mul_nonneg ha0 p2.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (neg_nonneg.mpr p1.le),
        mul_nonneg ha0 (neg_nonneg.mpr p2.le)]

/-- **Consecutive sides at a corner that is not straight meet only at the corner**: the side
`[p, q)` without its end and the side `[q, r]` are disjoint. -/
theorem seg_ne_of_turn {px py qx qy rx ry : ℝ} (h : orient2 px py qx qy rx ry ≠ 0) {a b : ℝ}
    (ha1 : a < 1) :
    ((1 - a : ℝ) : ℂ) * (⟨px, py⟩ : ℂ) + ((a : ℝ) : ℂ) * (⟨qx, qy⟩ : ℂ) ≠
      ((1 - b : ℝ) : ℂ) * (⟨qx, qy⟩ : ℂ) + ((b : ℝ) : ℂ) * (⟨rx, ry⟩ : ℂ) := by
  rw [seg_point, seg_point]
  intro he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only at h1 h2
  -- the common point is on the line `pq`, so `b * orient = 0`
  have key : b * orient2 px py qx qy rx ry = 0 := by
    have e : b * orient2 px py qx qy rx ry =
        orient2 px py qx qy ((1 - b) * qx + b * rx) ((1 - b) * qy + b * ry) := by
      unfold orient2; ring
    rw [e, ← h1, ← h2]; unfold orient2; ring
  have hb : b = 0 := by
    rcases mul_eq_zero.mp key with hb | hb
    · exact hb
    · exact absurd hb h
  subst hb
  have hx : px = qx := by
    have : (1 - a) * (px - qx) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hy : py = qy := by
    have : (1 - a) * (py - qy) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  apply h; subst hx; subst hy; unfold orient2; ring

/-- The corner and the next one are distinct when the corner is not straight. -/
theorem ne_of_turn {px py qx qy rx ry : ℝ} (h : orient2 px py qx qy rx ry ≠ 0) :
    (⟨qx, qy⟩ : ℂ) ≠ ⟨rx, ry⟩ := by
  intro he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only at h1 h2
  apply h; subst h1; subst h2; unfold orient2; ring

end Gap
