import Gap.ThreeRaysCore

/-!
# A hub without a square (draft `gap_structure.tex`, Proposition `str:threerays`)

The statement and its reduction to the linear-arithmetic core of `Gap/ThreeRaysCore.lean`.
-/

namespace Gap

/-- `P` lies on one of the three closed rays from the origin. -/
def OnThreeRays (P : ℂ) : Prop :=
  ∃ c : ℝ × ℝ, IsDir c ∧ ∃ t : ℝ, 0 ≤ t ∧ P.re = c.1 * t ∧ P.im = c.2 * (Real.sqrt 3 * t)

/-- **Proposition `str:threerays`** (rays from the origin, which contains the case of rays
starting at distance `r ≥ 0`).  No square with non-zero side `w` has its four corners
`z`, `z + w`, `z + w + i w`, `z + i w` on the three rays. -/
theorem no_square_on_three_rays {z w : ℂ} (hw : w ≠ 0) :
    ¬ (OnThreeRays z ∧ OnThreeRays (z + w) ∧ OnThreeRays (z + w + Complex.I * w) ∧
      OnThreeRays (z + Complex.I * w)) := by
  rintro ⟨⟨c1, h1, t1, ht1, x1, y1⟩, ⟨c2, h2, t2, ht2, x2, y2⟩, ⟨c3, h3, t3, ht3, x3, y3⟩,
    ⟨c4, h4, t4, ht4, x4, y4⟩⟩
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at x2 y2 x3 y3 x4 y4
  set σ := Real.sqrt 3 with hσdef
  have hσ : σ * σ = 3 := Real.mul_self_sqrt (by norm_num)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg 3
  have E1 : c3.1 * t3 = c2.1 * t2 - (c2.2 * (σ * t2) - c1.2 * (σ * t1)) := by linarith
  have E2 : c3.2 * (σ * t3) = c2.2 * (σ * t2) + (c2.1 * t2 - c1.1 * t1) := by linarith
  have E3 : c4.1 * t4 = c1.1 * t1 - (c2.2 * (σ * t2) - c1.2 * (σ * t1)) := by linarith
  have E4 : c4.2 * (σ * t4) = c1.2 * (σ * t1) + (c2.1 * t2 - c1.1 * t1) := by linarith
  have E1' : c3.1 * (σ * t3) = c2.1 * (σ * t2) - 3 * (c2.2 * t2 - c1.2 * t1) := by
    linear_combination σ * E1 - (c2.2 * t2 - c1.2 * t1) * hσ
  have E2' : 3 * (c3.2 * t3) = 3 * (c2.2 * t2) + (c2.1 * (σ * t2) - c1.1 * (σ * t1)) := by
    linear_combination σ * E2 - (c3.2 * t3 - c2.2 * t2) * hσ
  have E3' : c4.1 * (σ * t4) = c1.1 * (σ * t1) - 3 * (c2.2 * t2 - c1.2 * t1) := by
    linear_combination σ * E3 - (c2.2 * t2 - c1.2 * t1) * hσ
  have E4' : 3 * (c4.2 * t4) = 3 * (c1.2 * t1) + (c2.1 * (σ * t2) - c1.1 * (σ * t1)) := by
    linear_combination σ * E4 - (c4.2 * t4 - c1.2 * t1) * hσ
  obtain ⟨ha, hb⟩ := threeRays_core h1 h2 h3 h4 ht1 ht2 ht3 ht4 (mul_nonneg hσ0 ht1)
    (mul_nonneg hσ0 ht2) (mul_nonneg hσ0 ht3) (mul_nonneg hσ0 ht4) E1 E2 E3 E4 E1' E2' E3' E4'
  exact hw (Complex.ext (by simp; linarith) (by simp; linarith))

/-- The cube root of unity `ω = -1/2 + (√3/2) i`. -/
noncomputable def omega : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

lemma omega_sq : omega ^ 2 = ⟨-1/2, -(Real.sqrt 3 / 2)⟩ := by
  have hσ : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, pow_two] <;> nlinarith

lemma omega_cube : omega ^ 3 = 1 := by
  have hσ : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, omega_sq]
  apply Complex.ext <;> simp [omega] <;> nlinarith

/-- A point `t ω^k` with `t ≥ 0` and `k = 0, 1, 2` lies on the three rays. -/
lemma onThreeRays_of_eq {P : ℂ} {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k < 3)
    (hP : P = (t : ℂ) * omega ^ k) : OnThreeRays P := by
  interval_cases k
  · exact ⟨(1, 0), Or.inl rfl, t, ht, by simp [hP], by simp [hP]⟩
  · exact ⟨(-1/2, 1/2), Or.inr (Or.inl rfl), t, ht, by simp [hP, omega]; ring,
      by simp [hP, omega]; ring⟩
  · exact ⟨(-1/2, -1/2), Or.inr (Or.inr rfl), t, ht, by simp [hP, omega_sq]; ring,
      by simp [hP, omega_sq]; ring⟩

/-- **Proposition `str:threerays`** as in the draft: the rays `Rₖ = {(r + s) ωᵏ : s ≥ 0}`,
`r ≥ 0`, `k = 0, 1, 2`, carry no square. -/
theorem no_square_on_three_rays_from {r : ℝ} (hr : 0 ≤ r) {z w : ℂ} (hw : w ≠ 0)
    (hcorner : ∀ P ∈ ({z, z + w, z + w + Complex.I * w, z + Complex.I * w} : Set ℂ),
      ∃ s : ℝ, 0 ≤ s ∧ ∃ k : ℕ, k < 3 ∧ P = ((r + s : ℝ) : ℂ) * omega ^ k) : False := by
  have key : ∀ P ∈ ({z, z + w, z + w + Complex.I * w, z + Complex.I * w} : Set ℂ),
      OnThreeRays P := fun P hP => by
    obtain ⟨s, hs, k, hk, h⟩ := hcorner P hP
    exact onThreeRays_of_eq (add_nonneg hr hs) hk h
  exact no_square_on_three_rays hw ⟨key z (by simp), key (z + w) (by simp),
    key (z + w + Complex.I * w) (by simp), key (z + Complex.I * w) (by simp)⟩

end Gap
