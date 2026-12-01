import Gap.Horn

/-!
# Hubs (draft `gap_structure.tex`, Lemma `str:hubwall`, Theorem `str:equihub`)
-/

namespace Gap

lemma norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  have hsq : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) - Complex.I)), hsq]

lemma norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + Complex.I)), hsq]

/-- The four sides of the square with half-diagonal `v` have length `√2 ‖v‖`. -/
lemma norm_side (v : ℂ) : ‖v - Complex.I * v‖ = Real.sqrt 2 * ‖v‖ ∧
    ‖v + Complex.I * v‖ = Real.sqrt 2 * ‖v‖ := by
  constructor
  · have : v - Complex.I * v = (1 - Complex.I) * v := by ring
    rw [this, norm_mul, norm_one_sub_I]
  · have : v + Complex.I * v = (1 + Complex.I) * v := by ring
    rw [this, norm_mul, norm_one_add_I]

/-- **Lemma `str:hubwall`**, general form.  `B i` are sets none of which carries a square, any
two of them at distance at least `w` from each other.  A square with its four corners on the
union of the `B i` has side `√2 ‖v‖ ≥ w`. -/
theorem side_ge_of_separated {ι : Type*} {B : ι → Set ℂ} {w : ℝ} {z v : ℂ}
    (hno : ∀ i, ¬ ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      P ∈ B i)
    (hsep : ∀ i j, i ≠ j → ∀ P ∈ B i, ∀ Q ∈ B j, w ≤ ‖P - Q‖)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      ∃ i, P ∈ B i) : w ≤ Real.sqrt 2 * ‖v‖ := by
  obtain ⟨i1, h1⟩ := hc (z + v) (by simp)
  obtain ⟨i2, h2⟩ := hc (z + Complex.I * v) (by simp)
  obtain ⟨i3, h3⟩ := hc (z - v) (by simp)
  obtain ⟨i4, h4⟩ := hc (z - Complex.I * v) (by simp)
  obtain ⟨hm, hpl⟩ := norm_side v
  by_cases e12 : i1 = i2
  · by_cases e23 : i2 = i3
    · by_cases e34 : i3 = i4
      · exfalso
        apply hno i1
        intro P hP
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact h1
        · rw [e12]; exact h2
        · rw [e12, e23]; exact h3
        · rw [e12, e23, e34]; exact h4
      · have := hsep i3 i4 e34 _ h3 _ h4
        have e : z - v - (z - Complex.I * v) = -(v - Complex.I * v) := by ring
        rw [e, norm_neg, hm] at this
        exact this
    · have := hsep i2 i3 e23 _ h2 _ h3
      have e : z + Complex.I * v - (z - v) = v + Complex.I * v := by ring
      rw [e, hpl] at this
      exact this
  · have := hsep i1 i2 e12 _ h1 _ h2
    have e : z + v - (z + Complex.I * v) = v - Complex.I * v := by ring
    rw [e, hm] at this
    exact this

/-- **Lemma `str:hubwall`**: wedges with tips `V i` and boundary rays in the directions `u i`,
`u' i`.  If the boundary rays of different wedges are at distance at least `w` from each
other, a square with its four corners on the boundary rays has side `√2 ‖v‖ ≥ w`.  (No
hypothesis on the angles of the wedges is needed.) -/
theorem hubwall {ι : Type*} (V u u' : ι → ℂ) {w : ℝ} {z v : ℂ} (hv : v ≠ 0)
    (hsep : ∀ i j, i ≠ j →
      ∀ P, (∃ t : ℝ, 0 ≤ t ∧ (P = V i + t * u i ∨ P = V i + t * u' i)) →
      ∀ Q, (∃ t : ℝ, 0 ≤ t ∧ (Q = V j + t * u j ∨ Q = V j + t * u' j)) → w ≤ ‖P - Q‖)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      ∃ i, ∃ t : ℝ, 0 ≤ t ∧ (P = V i + t * u i ∨ P = V i + t * u' i)) :
    w ≤ Real.sqrt 2 * ‖v‖ :=
  side_ge_of_separated
    (B := fun i => {P | ∃ t : ℝ, 0 ≤ t ∧ (P = V i + t * u i ∨ P = V i + t * u' i)})
    (fun i h => no_square_on_two_rays (V i) (u i) (u' i) z v hv h)
    (fun i j hij P hP Q hQ => hsep i j hij P hP Q hQ) hc

/-- **Theorem `str:equihub`**, existence.  `T` is the equilateral triangle with corners
`(0,0)`, `(L,0)`, `(L/2, √3 L/2)`; its corners are cut off by chords perpendicular to the
bisectors, of lengths `wa`, `wb` at the base and `wc` at the apex, so that the remaining pieces
of the sides are the base from `x = wa` to `x = L - wb` and the parts of the other two sides
between distance `wa` (resp. `wb`) of the base corner and distance `wc` of the apex.  If
`wa, wb ≤ (2 - √3) L` and `wc ≤ (2√3 - 3) L`, the square with corners
`(x₀, 0)`, `(x₀ + s, 0)`, `(x₀ + s, s)`, `(x₀, s)`, `s = (2√3 - 3) L`, `x₀ = (2 - √3) L`, has its
corners on the three pieces, and `s ≥ wc`, `s ≥ √3 wa`, `s ≥ √3 wb`. -/
theorem equihub_square {L wa wb wc : ℝ} (hL : 0 < L)
    (hwa : wa ≤ (2 - Real.sqrt 3) * L) (hwb : wb ≤ (2 - Real.sqrt 3) * L)
    (hwc : wc ≤ (2 * Real.sqrt 3 - 3) * L) :
    let σ := Real.sqrt 3
    let s := (2 * σ - 3) * L
    let x0 := (2 - σ) * L
    0 < s ∧
    -- the two base corners lie on the remaining piece of the base
    (wa ≤ x0 ∧ x0 ≤ L - wb) ∧ (wa ≤ x0 + s ∧ x0 + s ≤ L - wb) ∧
    -- the corner `(x₀, s)` is the point at distance `τ = 2 x₀` from `(0,0)` on the left side
    (x0 = (2 * x0) * (1 / 2) ∧ s = (2 * x0) * (σ / 2) ∧ wa ≤ 2 * x0 ∧ 2 * x0 ≤ L - wc) ∧
    -- the corner `(x₀ + s, s)` is the point at distance `τ = 2 x₀` from `(L,0)` on the right
    (x0 + s = L + (2 * x0) * (-(1 / 2)) ∧ s = (2 * x0) * (σ / 2) ∧ wb ≤ 2 * x0 ∧
      2 * x0 ≤ L - wc) ∧
    -- size
    wc ≤ s ∧ σ * wa ≤ s ∧ σ * wb ≤ s := by
  intro σ s x0
  have hσ : σ * σ = 3 := Real.mul_self_sqrt (by norm_num)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg 3
  have hσlo : (17 : ℝ) / 10 < σ := by nlinarith
  have hσhi : σ < 2 := by nlinarith
  have hs : s = (2 * σ - 3) * L := rfl
  have hx : x0 = (2 - σ) * L := rfl
  have hσL : σ * (σ * L) = 3 * L := by rw [← mul_assoc, hσ]
  have h1 : 0 < (2 * σ - 3) * L := mul_pos (by linarith) hL
  have h2 : 0 < (2 - σ) * L := mul_pos (by linarith) hL
  have e1 : σ * ((2 - σ) * L) = (2 * σ - 3) * L := by linear_combination -hσL
  refine ⟨h1, ⟨by linarith, by rw [hx]; nlinarith⟩, ⟨by rw [hx, hs]; nlinarith,
    by rw [hx, hs]; nlinarith⟩, ⟨by ring, by rw [hx, hs]; linear_combination -e1,
    by linarith, by rw [hx]; nlinarith⟩, ⟨by rw [hx, hs]; ring,
    by rw [hx, hs]; linear_combination -e1, by linarith, by rw [hx]; nlinarith⟩,
    hwc, ?_, ?_⟩
  · rw [hs, ← e1]; exact mul_le_mul_of_nonneg_left hwa hσ0
  · rw [hs, ← e1]; exact mul_le_mul_of_nonneg_left hwb hσ0

end Gap
