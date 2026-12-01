import Gap.Skeleton

/-!
# Signs and states in the counting skeleton; abstract models

Continuation of `Gap/Skeleton.lean`.

* Signs: the curve of special trapezoids is oriented, so each end has a sign; the two ends of an
  arc have opposite signs, and the sign alternates round a square.  `signed_region`,
  `sum_sign_eq_zero`, `sum_sign_square`, `sum_sign_top`.
* States: `large_iff_free` ("a large square exists iff some labelled-square end is free") and
  `state_law` (one parity law for each state).
* Models: `countermodel_small`, `countermodel_top` are finite instances in which every property
  of the skeleton holds (winding parities, signs, states) and no square is large;
  `model_fifteen` is an instance shaped like the 15-gon with a bad arc.
-/

namespace Gap

section Signs

variable {E Sq : Type*} [DecidableEq E]

/-- **Signed region law.**  The signs of the ends in `A` add up to the signs of those ends of
`A` whose partner is outside `A`. -/
theorem signed_region (p : E → E) (sign : E → ℤ) (p_invol : ∀ e, p (p e) = e)
    (sign_p : ∀ e, sign (p e) = - sign e) (A : Finset E) :
    ∑ e ∈ A, sign e = ∑ e ∈ A.filter (fun e => p e ∉ A), sign e := by
  have h0 : ∑ e ∈ A.filter (fun e => p e ∈ A), sign e = 0 := by
    refine Finset.sum_involution (fun e _ => p e) ?_ ?_ ?_ ?_
    · intro a _; rw [sign_p]; ring
    · intro a _ hne heq
      apply hne
      have := sign_p a
      rw [heq] at this
      omega
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.2, by rw [p_invol]; exact ha.1⟩
    · intro a _; exact p_invol a
  rw [← Finset.sum_filter_add_sum_filter_not A (fun e => p e ∈ A), h0, zero_add]

/-- The signs of all ends add up to zero. -/
theorem sum_sign_eq_zero [Fintype E] (p : E → E) (sign : E → ℤ) (p_invol : ∀ e, p (p e) = e)
    (sign_p : ∀ e, sign (p e) = - sign e) : ∑ e, sign e = 0 := by
  rw [signed_region p sign p_invol sign_p Finset.univ]
  simp

/-- The four labellings of a square have signs adding up to zero, if the sign alternates. -/
theorem sum_sign_square (lab : Sq → Fin 4 → E) (sign : E → ℤ)
    (sign_alt : ∀ Q j, sign (lab Q (j + 1)) = - sign (lab Q j)) (Q : Sq) :
    ∑ j : Fin 4, sign (lab Q j) = 0 := by
  rw [Fin.sum_univ_four]
  have h1 := sign_alt Q 0
  have h2 := sign_alt Q 1
  have h3 := sign_alt Q 2
  have e1 : (0 : Fin 4) + 1 = 1 := by decide
  have e2 : (1 : Fin 4) + 1 = 2 := by decide
  have e3 : (2 : Fin 4) + 1 = 3 := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  omega

/-- **The signed number of top ends is zero.** -/
theorem sum_sign_top [Fintype E] [Fintype Sq] (p : E → E) (lab : Sq → Fin 4 → E)
    (sign : E → ℤ) (p_invol : ∀ e, p (p e) = e) (sign_p : ∀ e, sign (p e) = - sign e)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (sign_alt : ∀ Q j, sign (lab Q (j + 1)) = - sign (lab Q j)) :
    ∑ e ∈ (Finset.univ : Finset E).filter (fun e => ∀ x : Sq × Fin 4, lab x.1 x.2 ≠ e),
      sign e = 0 := by
  have htot := sum_sign_eq_zero p sign p_invol sign_p
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E)
    (fun e => ∀ x : Sq × Fin 4, lab x.1 x.2 ≠ e) sign
  have himg : (Finset.univ : Finset E).filter (fun e => ¬ ∀ x : Sq × Fin 4, lab x.1 x.2 ≠ e)
      = (Finset.univ : Finset (Sq × Fin 4)).image (fun x => lab x.1 x.2) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_forall,
      not_not]
  have hlab : ∑ e ∈ (Finset.univ : Finset (Sq × Fin 4)).image (fun x => lab x.1 x.2), sign e
      = 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_eq_zero
      intro Q _
      exact sum_sign_square lab sign sign_alt Q
    · intro x _ y _ hxy
      obtain ⟨h1, h2⟩ := lab_inj _ _ _ _ hxy
      exact Prod.ext h1 h2
  rw [himg, hlab, add_zero] at hsplit
  rw [hsplit]; exact htot

end Signs

section States

variable {E Sq : Type*}

/-- **A large square exists iff some labelled-square end is free.**  The only hypothesis: the
end `(Q, j)` is in state `k` exactly when the labelling `j - k` of `Q` is small. -/
theorem large_iff_free (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (state : E → Option (Fin 4))
    (hstate : ∀ Q j k, state (lab Q j) = some k ↔ small Q (j - k) = true) :
    (∃ Q, IsLarge small Q) ↔ ∃ Q j, state (lab Q j) = none := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, 0, ?_⟩
    cases h : state (lab Q 0) with
    | none => rfl
    | some k =>
      have := (hstate Q 0 k).1 h
      rw [hQ (0 - k)] at this
      exact absurd this (by simp)
  · rintro ⟨Q, j, hfree⟩
    refine ⟨Q, fun i => ?_⟩
    by_contra hi
    have hi' : small Q i = true := by simpa using hi
    have hsubAll : ∀ a b : Fin 4, a - (a - b) = b := by decide
    have hsub : j - (j - i) = i := hsubAll j i
    have := (hstate Q j (j - i)).2 (by rw [hsub]; exact hi')
    rw [hfree] at this
    exact absurd this (by simp)

/-- **The law of state `k`**, modulo 2: the number of ends in state `k` is the number of arcs
that leave the state (the events of kind `k`). -/
theorem state_law [Fintype E] [DecidableEq E] (p : E → E) (p_invol : ∀ e, p (p e) = e)
    (p_ne : ∀ e, p e ≠ e) (state : E → Option (Fin 4)) (k : Fin 4) :
    (((Finset.univ : Finset E).filter (fun e => state e = some k)).card : ZMod 2) =
      (((Finset.univ : Finset E).filter
        (fun e => state e = some k ∧ state (p e) ≠ some k)).card : ZMod 2) := by
  rw [region_parity_zmod p p_invol p_ne]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end States

/-! ## Abstract models -/

section Models

/-- The partner map of the smallest model: `0 ↔ 1`, `2 ↔ 3`. -/
def cm0p : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- **The smallest counter-model**: one square, four ends (its four labellings), two arcs, no
top end.  The small labelling is `0`; its arc ends at labelling `1` of the same square and
sweeps.  Every hypothesis of the skeleton holds, with signs and states, and the square is not
large. -/
theorem countermodel_small :
    let p : Fin 4 → Fin 4 := cm0p
    let lab : Unit → Fin 4 → Fin 4 := fun _ i => i
    let small : Unit → Fin 4 → Bool := fun _ i => decide (i = 0)
    let W : Fin 4 → Bool := fun e => !decide (e = 0)
    let sweeps : Fin 4 → Bool := fun e => decide (e = 0 ∨ e = 1)
    let sign : Fin 4 → ℤ := fun e => if e.val % 2 = 0 then 1 else -1
    let state : Fin 4 → Option (Fin 4) := fun e => some e
    (∀ e, p (p e) = e) ∧ (∀ e, p e ≠ e) ∧
    (∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j) ∧
    (∀ Q i, small Q i = true → W (lab Q i) = false) ∧
    (∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true) ∧
    (∀ e, (∀ Q i, lab Q i ≠ e) → W e = true) ∧
    (∀ e, sweeps e = false → W (p e) = W e) ∧
    (∀ e, sweeps (p e) = sweeps e) ∧
    (∀ e, sign (p e) = - sign e) ∧
    (∀ Q j, sign (lab Q (j + 1)) = - sign (lab Q j)) ∧
    (∀ Q j k, state (lab Q j) = some k ↔ small Q (j - k) = true) ∧
    (∀ e, (∀ Q i, lab Q i ≠ e) → state e ≠ some 0) ∧
    (∀ e, W e = false ↔ state e = some 0) ∧
    Odd (Fintype.card Unit) ∧ ¬ ∃ Q, IsLarge small Q := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨Q, hQ⟩
  have := hQ 0
  simp at this

/-- **A counter-model with top ends** (the minimal picture of the failure case): one square,
eight ends (four labellings, four top ends), four arcs, each from a labelling to a top end; the
small labelling is `0` and its arc sweeps.  All hypotheses hold, top ends are free, and the
square is not large. -/
theorem countermodel_top :
    let p : Fin 4 × Bool → Fin 4 × Bool := fun e => (e.1, !e.2)
    let lab : Unit → Fin 4 → Fin 4 × Bool := fun _ i => (i, false)
    let small : Unit → Fin 4 → Bool := fun _ i => decide (i = 0)
    let W : Fin 4 × Bool → Bool := fun e => !(decide (e.1 = 0) && !e.2)
    let sweeps : Fin 4 × Bool → Bool := fun e => decide (e.1 = 0)
    let sign : Fin 4 × Bool → ℤ :=
      fun e => (if e.1.val % 2 = 0 then 1 else -1) * (if e.2 then -1 else 1)
    let state : Fin 4 × Bool → Option (Fin 4) := fun e => if e.2 then none else some e.1
    (∀ e, p (p e) = e) ∧ (∀ e, p e ≠ e) ∧
    (∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j) ∧
    (∀ Q i, small Q i = true → W (lab Q i) = false) ∧
    (∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true) ∧
    (∀ e, (∀ Q i, lab Q i ≠ e) → W e = true) ∧
    (∀ e, sweeps e = false → W (p e) = W e) ∧
    (∀ e, sweeps (p e) = sweeps e) ∧
    (∀ e, sign (p e) = - sign e) ∧
    (∀ Q j, sign (lab Q (j + 1)) = - sign (lab Q j)) ∧
    (∀ Q j k, state (lab Q j) = some k ↔ small Q (j - k) = true) ∧
    (∀ e, (∀ Q i, lab Q i ≠ e) → state e ≠ some 0) ∧
    (∀ e, W e = false ↔ state e = some 0) ∧
    Odd (Fintype.card Unit) ∧ ¬ ∃ Q, IsLarge small Q := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨Q, hQ⟩
  have := hQ 0
  simp at this

/-- The partner map of the model shaped like the 15-gon: the labellings `(1,0)` and `(2,1)`
are the two ends of one arc, the corresponding top ends likewise, and every other labelling is
joined to its own top end. -/
def m15p : Fin 3 × Fin 4 × Bool → Fin 3 × Fin 4 × Bool := fun e =>
  if e.1 = 1 ∧ e.2.1 = 0 then (2, 1, e.2.2)
  else if e.1 = 2 ∧ e.2.1 = 1 then (1, 0, e.2.2)
  else (e.1, e.2.1, !e.2.2)

/-- **A model shaped like the 15-gon**: three squares; square `0` has the small labelling `0`,
whose arc runs to a top end and sweeps (a bad arc); squares `1` and `2` are large.  All
hypotheses hold; the count is `1 = 2·0 + 1 + 0`. -/
theorem model_fifteen :
    let p := m15p
    let lab : Fin 3 → Fin 4 → Fin 3 × Fin 4 × Bool := fun Q i => (Q, i, false)
    let small : Fin 3 → Fin 4 → Bool := fun Q i => decide (Q = 0 ∧ i = 0)
    let W : Fin 3 × Fin 4 × Bool → Bool :=
      fun e => !(decide (e.1 = 0) && decide (e.2.1 = 0) && !e.2.2)
    let sweeps : Fin 3 × Fin 4 × Bool → Bool := fun e => decide (e.1 = 0 ∧ e.2.1 = 0)
    let sign : Fin 3 × Fin 4 × Bool → ℤ :=
      fun e => (if e.2.1.val % 2 = 0 then 1 else -1) * (if e.2.2 then -1 else 1)
    (∀ e, p (p e) = e) ∧ (∀ e, p e ≠ e) ∧
    (∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j) ∧
    (∀ Q i, small Q i = true → W (lab Q i) = false) ∧
    (∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true) ∧
    (∀ e, (∀ Q i, lab Q i ≠ e) → W e = true) ∧
    (∀ e, sweeps e = false → W (p e) = W e) ∧
    (∀ e, sign (p e) = - sign e) ∧
    (∀ Q j, sign (lab Q (j + 1)) = - sign (lab Q j)) ∧
    IsLarge small 1 ∧ IsLarge small 2 ∧ ¬ IsLarge small 0 ∧
    (∀ Q j, lab Q j ≠ p (lab 0 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end Models

end Gap
