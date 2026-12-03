import Mathlib

/-!
# The Poincaré–Miranda theorem in dimension 2 (strict signs)

Used by the window criterion `sp:H` (`papers/spirals/sp_monotone.tex`), which applies it to
`(S₀, E_in)` on a rectangle with strict signs on all four sides.

Proof: if `F = (F₁, F₂)` had no zero on the rectangle, the map `G = F₁ + i F₂` (extended to all
of `ℂ` by clamping to the rectangle) is a continuous map `ℂ → ℂ \ {0}`, so it has a continuous
logarithm `L` (`Complex.isCoveringMapOn_exp` and the lifting theorem for simply connected,
locally path-connected domains).  Let `θ = Im L`: `sign F₁ = sign cos θ`, `sign F₂ = sign sin θ`.
Along each side one of `cos θ`, `sin θ` keeps a strict sign, and the signs at the two corners
force `θ` to increase along the side (intermediate value theorem, `side_increment`).  Going
round the boundary counter-clockwise `θ` increases four times and returns to its start value:
contradiction.  No degree theory, no homotopy of loops.
-/

open Set Complex

namespace Gap

/-- Along a path on which `sin φ < 0`, starting where `cos φ < 0` and ending where `cos φ > 0`,
the continuous angle `φ` increases. -/
lemma side_increment {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Real.sin (φ t) < 0) (h0 : Real.cos (φ 0) < 0)
    (h1 : 0 < Real.cos (φ 1)) : φ 0 < φ 1 := by
  have hpi := Real.pi_pos
  set k : ℤ := ⌈φ 0 / (2 * Real.pi)⌉
  set ψ : ℝ → ℝ := fun t => φ t - k * (2 * Real.pi) with hψ
  have hsin : ∀ t, Real.sin (ψ t) = Real.sin (φ t) := fun t => Real.sin_sub_int_mul_two_pi _ _
  have hcos : ∀ t, Real.cos (ψ t) = Real.cos (φ t) := fun t => Real.cos_sub_int_mul_two_pi _ _
  have hψc : ContinuousOn ψ (Icc 0 1) := hc.sub continuousOn_const
  suffices ψ 0 < ψ 1 by simp only [ψ] at this; linarith
  -- `ψ 0 ∈ (-2π, 0]`
  have hk1 : φ 0 / (2 * Real.pi) ≤ k := Int.le_ceil _
  have hk2 : (k : ℝ) < φ 0 / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hψ0le : ψ 0 ≤ 0 := by
    simp only [ψ]; rw [div_le_iff₀ h2pi] at hk1; linarith
  have hψ0gt : -(2 * Real.pi) < ψ 0 := by
    simp only [ψ]
    have : (k : ℝ) * (2 * Real.pi) < φ 0 + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right hk2 h2pi
      rw [add_mul, div_mul_cancel₀ _ h2pi.ne'] at this; linarith
    linarith
  have hs0 : Real.sin (ψ 0) < 0 := by rw [hsin]; exact hs 0 ⟨le_rfl, zero_le_one⟩
  have hψ0lo : -Real.pi < ψ 0 := by
    by_contra hcon; push Not at hcon
    have : 0 ≤ Real.sin (ψ 0 + 2 * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_add_two_pi] at this; linarith
  have hψ0hi : ψ 0 < 0 := by
    rcases hψ0le.lt_or_eq with h | h
    · exact h
    · rw [h, Real.sin_zero] at hs0; exact absurd hs0 (lt_irrefl 0)
  -- `ψ 1` stays in `(-π, 0)`
  have hsψ : ∀ t ∈ Icc (0 : ℝ) 1, Real.sin (ψ t) ≠ 0 := fun t ht => by
    rw [hsin]; exact (hs t ht).ne
  have hψ1hi : ψ 1 < 0 := by
    by_contra hcon; push Not at hcon
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hψc ⟨hψ0hi.le, hcon⟩
    exact hsψ t ht (by rw [hte, Real.sin_zero])
  have hψ1lo : -Real.pi < ψ 1 := by
    by_contra hcon; push Not at hcon
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' zero_le_one hψc ⟨hcon, hψ0lo.le⟩
    exact hsψ t ht (by rw [hte, Real.sin_neg, Real.sin_pi, neg_zero])
  -- the cosine signs
  have hc0 : ψ 0 < -(Real.pi / 2) := by
    by_contra hcon; push Not at hcon
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hcon (by linarith)
    rw [hcos] at this; linarith
  have hc1 : -(Real.pi / 2) < ψ 1 := by
    by_contra hcon; push Not at hcon
    have : Real.cos (-ψ 1) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_neg, hcos] at this; linarith
  linarith

/-- **Poincaré–Miranda in dimension 2, strict signs.**  `F₁ < 0` on the left side, `> 0` on the
right side, `F₂ < 0` on the bottom side, `> 0` on the top side: `F` has a zero in the closed
rectangle. -/
theorem poincare_miranda_strict {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hL : ∀ y ∈ Icc a₂ b₂, F₁ a₁ y < 0) (hR : ∀ y ∈ Icc a₂ b₂, 0 < F₁ b₁ y)
    (hB : ∀ x ∈ Icc a₁ b₁, F₂ x a₂ < 0) (hT : ∀ x ∈ Icc a₁ b₁, 0 < F₂ x b₂) :
    ∃ x ∈ Icc a₁ b₁, ∃ y ∈ Icc a₂ b₂, F₁ x y = 0 ∧ F₂ x y = 0 := by
  by_contra hne
  push Not at hne
  -- clamping to the rectangle
  let cl : ℂ → ℝ × ℝ := fun z => (max a₁ (min b₁ z.re), max a₂ (min b₂ z.im))
  have hcl : Continuous cl := by
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  have hclm : ∀ z, cl z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun z =>
    ⟨⟨le_max_left _ _, max_le h₁ (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le h₂ (min_le_left _ _)⟩⟩
  have hclid : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, cl ((x : ℂ) + (y : ℂ) * I) = (x, y) := by
    intro x hx y hy
    simp only [cl, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    rw [min_eq_right hx.2, max_eq_right hx.1, min_eq_right hy.2, max_eq_right hy.1]
  let G : ℂ → ℂ := fun z => (F₁ (cl z).1 (cl z).2 : ℂ) + (F₂ (cl z).1 (cl z).2 : ℂ) * I
  have hG1 : Continuous fun z => F₁ (cl z).1 (cl z).2 :=
    hc₁.comp_continuous hcl hclm
  have hG2 : Continuous fun z => F₂ (cl z).1 (cl z).2 :=
    hc₂.comp_continuous hcl hclm
  have hGc : Continuous G := by
    simp only [G]
    exact (continuous_ofReal.comp hG1).add ((continuous_ofReal.comp hG2).mul continuous_const)
  have hG0 : ∀ z, G z ≠ 0 := by
    intro z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [G] at hre him
    exact hne _ (hclm z).1 _ (hclm z).2 hre him
  -- a continuous logarithm of `G`
  obtain ⟨L, ⟨-, hLift⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨G, hGc⟩ (a₀ := (0 : ℂ)) (e₀ := Complex.log (G 0)) (Complex.exp_log (hG0 0))
    (fun z => hG0 z)
  have hLz : ∀ z, Complex.exp (L z) = G z := fun z => congrFun hLift z
  set θ : ℂ → ℝ := fun z => (L z).im with hθ
  have hθc : Continuous θ := continuous_im.comp L.continuous
  -- signs
  have hF₁ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      F₁ x y = Real.exp (L ((x : ℂ) + (y : ℂ) * I)).re * Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hx y hy
    have := congrArg Complex.re (hLz ((x : ℂ) + (y : ℂ) * I))
    rw [Complex.exp_re] at this
    rw [this]; simp [G, hclid x hx y hy]
  have hF₂ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      F₂ x y = Real.exp (L ((x : ℂ) + (y : ℂ) * I)).re * Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hx y hy
    have := congrArg Complex.im (hLz ((x : ℂ) + (y : ℂ) * I))
    rw [Complex.exp_im] at this
    rw [this]; simp [G, hclid x hx y hy]
  have cneg : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, F₁ x y < 0 →
      Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) < 0 := fun x hx y hy h => by
    rw [hF₁ x hx y hy] at h; exact neg_of_mul_neg_right h (Real.exp_pos _).le
  have cpos : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, 0 < F₁ x y →
      0 < Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) := fun x hx y hy h => by
    rw [hF₁ x hx y hy] at h; exact pos_of_mul_pos_right h (Real.exp_pos _).le
  have sneg : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, F₂ x y < 0 →
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) < 0 := fun x hx y hy h => by
    rw [hF₂ x hx y hy] at h; exact neg_of_mul_neg_right h (Real.exp_pos _).le
  have spos : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, 0 < F₂ x y →
      0 < Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) := fun x hx y hy h => by
    rw [hF₂ x hx y hy] at h; exact pos_of_mul_pos_right h (Real.exp_pos _).le
  have ha₁ : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl, h₁⟩
  have hb₁ : b₁ ∈ Icc a₁ b₁ := ⟨h₁, le_rfl⟩
  have ha₂ : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl, h₂⟩
  have hb₂ : b₂ ∈ Icc a₂ b₂ := ⟨h₂, le_rfl⟩
  -- points of the sides
  have mem1 : ∀ t ∈ Icc (0 : ℝ) 1, a₁ + t * (b₁ - a₁) ∈ Icc a₁ b₁ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have mem1' : ∀ t ∈ Icc (0 : ℝ) 1, b₁ + t * (a₁ - b₁) ∈ Icc a₁ b₁ := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have mem2 : ∀ t ∈ Icc (0 : ℝ) 1, a₂ + t * (b₂ - a₂) ∈ Icc a₂ b₂ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have mem2' : ∀ t ∈ Icc (0 : ℝ) 1, b₂ + t * (a₂ - b₂) ∈ Icc a₂ b₂ := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have pc : ∀ (p : ℝ → ℂ), Continuous p → ∀ c : ℝ,
      ContinuousOn (fun t => θ (p t) + c) (Icc 0 1) := fun p hp c =>
    ((hθc.comp hp).add continuous_const).continuousOn
  -- bottom side, from `(a₁, a₂)` to `(b₁, a₂)`
  have bot := side_increment (φ := fun t => θ (((a₁ + t * (b₁ - a₁) : ℝ) : ℂ) + (a₂ : ℂ) * I) + 0)
    (pc _ (by fun_prop) 0)
    (fun t ht => by simpa using sneg _ (mem1 t ht) _ ha₂ (hB _ (mem1 t ht)))
    (by simpa using cneg _ ha₁ _ ha₂ (hL _ ha₂))
    (by simpa using cpos _ hb₁ _ ha₂ (hR _ ha₂))
  -- right side, from `(b₁, a₂)` to `(b₁, b₂)`
  have rgt := side_increment
    (φ := fun t => θ ((b₁ : ℂ) + ((a₂ + t * (b₂ - a₂) : ℝ) : ℂ) * I) + (-(Real.pi / 2)))
    (pc _ (by fun_prop) _)
    (fun t ht => by
      have := cpos _ hb₁ _ (mem2 t ht) (hR _ (mem2 t ht))
      rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two]; linarith)
    (by
      have := sneg _ hb₁ _ ha₂ (hB _ hb₁)
      rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]; simpa using this)
    (by
      have := spos _ hb₁ _ hb₂ (hT _ hb₁)
      rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]; simpa using this)
  -- top side, from `(b₁, b₂)` to `(a₁, b₂)`
  have top := side_increment
    (φ := fun t => θ (((b₁ + t * (a₁ - b₁) : ℝ) : ℂ) + (b₂ : ℂ) * I) + (-Real.pi))
    (pc _ (by fun_prop) _)
    (fun t ht => by
      have := spos _ (mem1' t ht) _ hb₂ (hT _ (mem1' t ht))
      rw [← sub_eq_add_neg, Real.sin_sub_pi]; linarith)
    (by
      have := cpos _ hb₁ _ hb₂ (hR _ hb₂)
      rw [← sub_eq_add_neg, Real.cos_sub_pi]; simp at this ⊢; linarith)
    (by
      have := cneg _ ha₁ _ hb₂ (hL _ hb₂)
      rw [← sub_eq_add_neg, Real.cos_sub_pi]; simp at this ⊢; linarith)
  -- left side, from `(a₁, b₂)` to `(a₁, a₂)`
  have lft := side_increment
    (φ := fun t => θ ((a₁ : ℂ) + ((b₂ + t * (a₂ - b₂) : ℝ) : ℂ) * I) + Real.pi / 2)
    (pc _ (by fun_prop) _)
    (fun t ht => by
      have := cneg _ ha₁ _ (mem2' t ht) (hL _ (mem2' t ht))
      rw [Real.sin_add_pi_div_two]; exact this)
    (by
      have := spos _ ha₁ _ hb₂ (hT _ ha₁)
      rw [Real.cos_add_pi_div_two]; simp at this ⊢; linarith)
    (by
      have := sneg _ ha₁ _ ha₂ (hB _ ha₁)
      rw [Real.cos_add_pi_div_two]; simp at this ⊢; linarith)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at bot rgt top lft
  linarith

end Gap
