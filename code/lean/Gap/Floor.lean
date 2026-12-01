import Gap.Defs

/-!
# The floor lemma (draft `gap_floor.tex`, Lemma `str:floorlem`)

`J` is a set in the plane that contains the segment `[x₀, x₁] × {0}`; `α, β : [w, H] → [x₀, x₁]`
are continuous with `(α y, y) ∈ J` and `(β y, y) ∈ J`.  If `|α w - β w| ≤ w` and
`|α H - β H| ≥ H`, there is `y ∈ [w, H]` such that the four points `(α y, y)`, `(β y, y)`,
`(β y, 0)`, `(α y, 0)` are the corners of a square of side `y`, all in `J`.
-/

open Set

namespace Gap

/-- The intermediate-value step. -/
theorem exists_sep_eq_height {α β : ℝ → ℝ} {w H : ℝ} (hwH : w ≤ H)
    (hα : ContinuousOn α (Icc w H)) (hβ : ContinuousOn β (Icc w H))
    (hw : |α w - β w| ≤ w) (hH : H ≤ |α H - β H|) :
    ∃ y ∈ Icc w H, |α y - β y| = y := by
  have hcont : ContinuousOn (fun y => |α y - β y| - y) (Icc w H) :=
    ((hα.sub hβ).abs).sub continuousOn_id
  have h0 : (0 : ℝ) ∈ Icc (|α w - β w| - w) (|α H - β H| - H) := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hwH hcont h0
  exact ⟨y, hy, by simpa [sub_eq_zero] using hy0⟩

/-- Four points `(a, y)`, `(b, y)`, `(b, 0)`, `(a, 0)` with `|a - b| = y` are the corners
`z + v`, `z ± i v`, `z - v` of the square with centre `z = ((a + b)/2, y/2)` and half-diagonal
`v = ((a - b)/2, y/2)`; its side is `y`: `‖v‖² = y²/2`. -/
lemma square_of_abs_eq {a b y : ℝ} (h : |a - b| = y) :
    ∃ z v : ℂ, ‖v‖ ^ 2 = y ^ 2 / 2 ∧
      ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ) =
        {(⟨a, y⟩ : ℂ), ⟨b, y⟩, ⟨b, 0⟩, ⟨a, 0⟩} := by
  refine ⟨⟨(a + b) / 2, y / 2⟩, ⟨(a - b) / 2, y / 2⟩, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_mk]
    have : (a - b) ^ 2 = y ^ 2 := by rw [← h, sq_abs]
    nlinarith
  · have e1 : (⟨(a + b) / 2, y / 2⟩ : ℂ) + ⟨(a - b) / 2, y / 2⟩ = ⟨a, y⟩ := by
      apply Complex.ext
      · simp only [Complex.add_re]; ring
      · simp only [Complex.add_im]; ring
    have e3 : (⟨(a + b) / 2, y / 2⟩ : ℂ) - ⟨(a - b) / 2, y / 2⟩ = ⟨b, 0⟩ := by
      apply Complex.ext
      · simp only [Complex.sub_re]; ring
      · simp only [Complex.sub_im]; ring
    rcases abs_eq_abs.1 (h.trans (abs_of_nonneg (h ▸ abs_nonneg _)).symm) with h' | h'
    · -- `a - b = y`
      have e2 : (⟨(a + b) / 2, y / 2⟩ : ℂ) + Complex.I * ⟨(a - b) / 2, y / 2⟩ = ⟨b, y⟩ := by
        apply Complex.ext <;> simp <;> linarith
      have e4 : (⟨(a + b) / 2, y / 2⟩ : ℂ) - Complex.I * ⟨(a - b) / 2, y / 2⟩ = ⟨a, 0⟩ := by
        apply Complex.ext <;> simp <;> linarith
      rw [e1, e2, e3, e4]
    · -- `a - b = -y`
      have e2 : (⟨(a + b) / 2, y / 2⟩ : ℂ) + Complex.I * ⟨(a - b) / 2, y / 2⟩ = ⟨a, 0⟩ := by
        apply Complex.ext <;> simp <;> linarith
      have e4 : (⟨(a + b) / 2, y / 2⟩ : ℂ) - Complex.I * ⟨(a - b) / 2, y / 2⟩ = ⟨b, y⟩ := by
        apply Complex.ext <;> simp <;> linarith
      rw [e1, e2, e3, e4]
      ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **Floor lemma** (`str:floorlem`).  The square has centre `z` and half-diagonal `v`; its four
corners are in `J`, its side is `y ∈ [w, H]` (`‖v‖² = y²/2`), and its corners are the four
points `(α y, y)`, `(β y, y)`, `(β y, 0)`, `(α y, 0)`. -/
theorem floor_lemma {J : Set ℂ} {x₀ x₁ w H : ℝ} {α β : ℝ → ℝ} (hwH : w ≤ H)
    (hE : ∀ x ∈ Icc x₀ x₁, (⟨x, 0⟩ : ℂ) ∈ J)
    (hα : ContinuousOn α (Icc w H)) (hβ : ContinuousOn β (Icc w H))
    (hαE : ∀ y ∈ Icc w H, α y ∈ Icc x₀ x₁) (hβE : ∀ y ∈ Icc w H, β y ∈ Icc x₀ x₁)
    (hαJ : ∀ y ∈ Icc w H, (⟨α y, y⟩ : ℂ) ∈ J) (hβJ : ∀ y ∈ Icc w H, (⟨β y, y⟩ : ℂ) ∈ J)
    (hw : |α w - β w| ≤ w) (hH : H ≤ |α H - β H|) :
    ∃ y ∈ Icc w H, ∃ z v : ℂ, ‖v‖ ^ 2 = y ^ 2 / 2 ∧
      ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ) =
        {(⟨α y, y⟩ : ℂ), ⟨β y, y⟩, ⟨β y, 0⟩, ⟨α y, 0⟩} ∧
      z + v ∈ J ∧ z + Complex.I * v ∈ J ∧ z - v ∈ J ∧ z - Complex.I * v ∈ J := by
  obtain ⟨y, hy, hyy⟩ := exists_sep_eq_height hwH hα hβ hw hH
  obtain ⟨z, v, hv, hset⟩ := square_of_abs_eq hyy
  have hsub : ({(⟨α y, y⟩ : ℂ), ⟨β y, y⟩, ⟨β y, 0⟩, ⟨α y, 0⟩} : Set ℂ) ⊆ J := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact hαJ y hy
    · exact hβJ y hy
    · exact hE _ (hβE y hy)
    · exact hE _ (hαE y hy)
  have hin : ∀ p ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), p ∈ J :=
    fun p hp => hsub (hset ▸ hp)
  exact ⟨y, hy, z, v, hv, hset, hin _ (by simp), hin _ (by simp), hin _ (by simp),
    hin _ (by simp)⟩

/-- The floor lemma for a closed curve `φ` with `J = range φ`: an inscribed square in the sense
of `IsInscribedSquare`, of side `y ≥ w`. -/
theorem floor_lemma_curve {φ : ℝ → ℂ} {x₀ x₁ w H : ℝ} {α β : ℝ → ℝ} (hwH : w ≤ H)
    (hE : ∀ x ∈ Icc x₀ x₁, (⟨x, 0⟩ : ℂ) ∈ range φ)
    (hα : ContinuousOn α (Icc w H)) (hβ : ContinuousOn β (Icc w H))
    (hαE : ∀ y ∈ Icc w H, α y ∈ Icc x₀ x₁) (hβE : ∀ y ∈ Icc w H, β y ∈ Icc x₀ x₁)
    (hαJ : ∀ y ∈ Icc w H, (⟨α y, y⟩ : ℂ) ∈ range φ)
    (hβJ : ∀ y ∈ Icc w H, (⟨β y, y⟩ : ℂ) ∈ range φ)
    (hw : |α w - β w| ≤ w) (hH : H ≤ |α H - β H|) :
    ∃ y ∈ Icc w H, ∃ z v : ℂ, ‖v‖ ^ 2 = y ^ 2 / 2 ∧ IsInscribedSquare φ z v := by
  obtain ⟨y, hy, z, v, hv, -, h1, h2, h3, h4⟩ :=
    floor_lemma hwH hE hα hβ hαE hβE hαJ hβJ hw hH
  exact ⟨y, hy, z, v, hv, h1, h2, h3, h4⟩

end Gap
