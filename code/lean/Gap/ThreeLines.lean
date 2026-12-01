import Mathlib

/-!
# Three lines (draft `gap_structure.tex`, Lemma `str:threelines`)

Coordinates: `X = (0, 0)`, `Y = (L, 0)`, `Z = (p, h)` with `L > 0`, `h > 0`.  The line `A`
through `X, Z` is `{(x, y) : h x = p y}`, the line `B` through `Y, Z` is
`{(x, y) : h (x - L) = (p - L) y}`, and `C` is the axis `y = 0`.  A square with a side on `C` has
corners `(x, 0)`, `(x + s, 0)`, `(x, y)`, `(x + s, y)` with `s > 0` and `y = s` or `y = -s`.

The lemma: such a square with one upper corner on `A` and the other on `B` has side
`L h / (L + h)`, or `L h / |L - h|` (and then `L ≠ h`); and both occur.
-/

namespace Gap

/-- `(x, y)` is on the line through `(0, 0)` and `(p, h)`. -/
def OnA (p h x y : ℝ) : Prop := h * x = p * y

/-- `(x, y)` is on the line through `(L, 0)` and `(p, h)`. -/
def OnB (L p h x y : ℝ) : Prop := h * (x - L) = (p - L) * y

/-- Left corner on `A`, right corner on `B`, square on the side of `Z`: side `L h / (L + h)`. -/
theorem threeLines_AB_up {L p h x s : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hA : OnA p h x s) (hB : OnB L p h (x + s) s) : s = L * h / (L + h) := by
  unfold OnA OnB at *
  rw [eq_div_iff (by positivity)]
  nlinarith

/-- Left corner on `A`, right corner on `B`, square on the other side of `C`: then `L < h` and
the side is `L h / (h - L)`. -/
theorem threeLines_AB_down {L p h x s : ℝ} (hL : 0 < L) (hh : 0 < h) (hs : 0 < s)
    (hA : OnA p h x (-s)) (hB : OnB L p h (x + s) (-s)) : L < h ∧ s = L * h / (h - L) := by
  unfold OnA OnB at *
  have key : s * (h - L) = L * h := by nlinarith
  have hlt : L < h := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hL hh, mul_nonneg hs.le (sub_nonneg.2 hcon)]
  exact ⟨hlt, by rw [eq_div_iff (by linarith)]; exact key⟩

/-- Left corner on `B`, right corner on `A`, square on the side of `Z`: then `h < L`, the side
is `L h / (L - h)`, and the square reaches beyond `Z` (`s > h`). -/
theorem threeLines_BA_up {L p h x s : ℝ} (hL : 0 < L) (hh : 0 < h) (hs : 0 < s)
    (hB : OnB L p h x s) (hA : OnA p h (x + s) s) : h < L ∧ s = L * h / (L - h) ∧ h < s := by
  unfold OnA OnB at *
  have key : s * (L - h) = L * h := by nlinarith
  have hlt : h < L := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hL hh, mul_nonneg hs.le (sub_nonneg.2 hcon)]
  refine ⟨hlt, by rw [eq_div_iff (by linarith)]; exact key, ?_⟩
  nlinarith [mul_pos hs hh]

/-- Left corner on `B`, right corner on `A`, square on the other side of `C`: impossible. -/
theorem threeLines_BA_down {L p h x s : ℝ} (hL : 0 < L) (hh : 0 < h) (hs : 0 < s)
    (hB : OnB L p h x (-s)) (hA : OnA p h (x + s) (-s)) : False := by
  unfold OnA OnB at *
  nlinarith [mul_pos hL hh, mul_pos hs hh, mul_pos hs hL]

/-- The first square exists: side `L h / (L + h)`, left corner on `A`, right corner on `B`. -/
theorem threeLines_exists_small {L p h : ℝ} (hL : 0 < L) (hh : 0 < h) :
    ∃ x s, 0 < s ∧ s = L * h / (L + h) ∧ OnA p h x s ∧ OnB L p h (x + s) s := by
  have hLh : L + h ≠ 0 := by positivity
  refine ⟨p * L / (L + h), L * h / (L + h), by positivity, rfl, ?_, ?_⟩
  · unfold OnA; field_simp
  · unfold OnB; field_simp; ring

/-- The second square exists when `h < L`: side `L h / (L - h)`. -/
theorem threeLines_exists_large_of_lt {L p h : ℝ} (hL : 0 < L) (hh : 0 < h) (hlt : h < L) :
    ∃ x s, 0 < s ∧ s = L * h / (L - h) ∧ OnB L p h x s ∧ OnA p h (x + s) s := by
  have hLh : L - h ≠ 0 := by linarith
  have hpos : 0 < L - h := by linarith
  refine ⟨p * L / (L - h) - L * h / (L - h), L * h / (L - h), by positivity, rfl, ?_, ?_⟩
  · unfold OnB; field_simp; ring
  · unfold OnA; field_simp; ring

/-- The second square exists when `L < h`: side `L h / (h - L)`, on the other side of `C`. -/
theorem threeLines_exists_large_of_gt {L p h : ℝ} (hL : 0 < L) (hh : 0 < h) (hlt : L < h) :
    ∃ x s, 0 < s ∧ s = L * h / (h - L) ∧ OnA p h x (-s) ∧ OnB L p h (x + s) (-s) := by
  have hLh : h - L ≠ 0 := by linarith
  have hpos : 0 < h - L := by linarith
  refine ⟨-(p * L / (h - L)), L * h / (h - L), by positivity, rfl, ?_, ?_⟩
  · unfold OnA; field_simp
  · unfold OnB; field_simp; ring

/-- **Lemma `str:threelines`**, the list is complete: a square with a side on `C` (lower corners
`(x, 0)`, `(x + s, 0)`, upper corners at height `y = ± s`) and one upper corner on each of `A`
and `B` has side `L h / (L + h)` or `L h / |L - h|`, the latter only if `L ≠ h`. -/
theorem threeLines_side {L p h x s y : ℝ} (hL : 0 < L) (hh : 0 < h) (hs : 0 < s)
    (hy : y = s ∨ y = -s)
    (hc : (OnA p h x y ∧ OnB L p h (x + s) y) ∨ (OnB L p h x y ∧ OnA p h (x + s) y)) :
    s = L * h / (L + h) ∨ (L ≠ h ∧ s = L * h / |L - h|) := by
  rcases hy with rfl | rfl <;> rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (threeLines_AB_up hL hh h1 h2)
  · obtain ⟨hlt, he, -⟩ := threeLines_BA_up hL hh hs h1 h2
    exact Or.inr ⟨hlt.ne', by rw [abs_of_pos (by linarith)]; exact he⟩
  · obtain ⟨hlt, he⟩ := threeLines_AB_down hL hh hs h1 h2
    exact Or.inr ⟨hlt.ne, by rw [abs_of_neg (by linarith), neg_sub]; exact he⟩
  · exact (threeLines_BA_down hL hh hs h1 h2).elim

end Gap
