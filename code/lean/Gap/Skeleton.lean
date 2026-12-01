import Mathlib

/-!
# The counting skeleton of the arguments on arcs of special trapezoids

Draft: `gap_winding.tex` (theorem on arcs from small labellings, its corollary, the exact form,
the counting step of the point law), `gap_counter.tex`, and the notes on four laws and marked
families.  No geometry enters here.  The model:

* `E`: the ends of the curve of special trapezoids; `p : E → E` sends an end to the other end
  of its arc (an involution without fixed points);
* `Sq`: the cyclic inscribed squares; `lab Q i` is the end at the labelled square `(Q, i)`;
  ends not of this form are top ends;
* `small Q i`: the labelling `i` of `Q` is small; `Q` is *large* if no labelling is small;
* `W e`: the parity of the winding number at the end `e` (`false` = even);
* `sweeps e`: some trapezoid of the arc through `e` has the point on its short base.

Each theorem takes exactly the hypotheses it uses.
-/

namespace Gap

section Skeleton

variable {E Sq : Type*}

/-- `Q` is large: no labelling is small. -/
def IsLarge (small : Sq → Fin 4 → Bool) (Q : Sq) : Prop := ∀ i, small Q i = false

instance (small : Sq → Fin 4 → Bool) (Q : Sq) : Decidable (IsLarge small Q) := by
  unfold IsLarge; infer_instance

/-- **Theorem on arcs from small labellings, combinatorial form.**  If `(Q, i)` is small and
its arc does not sweep, the other end is a labelled square `(Q', j)` with `Q' ≠ Q`, and either
`(Q', j)` is small or `Q'` is large.  Not used: that `p` is an involution, injectivity of
`lab`, uniqueness of the small labelling. -/
theorem partner_of_small_noSweep (p : E → E) (lab : Sq → Fin 4 → E)
    (small : Sq → Fin 4 → Bool) (W : E → Bool) (sweeps : E → Bool)
    (p_ne : ∀ e, p e ≠ e)
    (W_small : ∀ Q i, small Q i = true → W (lab Q i) = false)
    (W_other : ∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true)
    (W_top : ∀ e, (∀ Q i, lab Q i ≠ e) → W e = true)
    (W_inv : ∀ e, sweeps e = false → W (p e) = W e)
    {Q : Sq} {i : Fin 4} (hs : small Q i = true) (hn : sweeps (lab Q i) = false) :
    ∃ Q' j, p (lab Q i) = lab Q' j ∧ Q' ≠ Q ∧ (small Q' j = true ∨ IsLarge small Q') := by
  have hW : W (p (lab Q i)) = false := by rw [W_inv _ hn]; exact W_small Q i hs
  by_cases htop : ∀ Q' j, lab Q' j ≠ p (lab Q i)
  · rw [W_top _ htop] at hW; exact absurd hW (by simp)
  · push_neg at htop
    obtain ⟨Q', j, hj⟩ := htop
    refine ⟨Q', j, hj.symm, ?_, ?_⟩
    · intro hQ
      subst hQ
      by_cases hji : j = i
      · subst hji; exact p_ne _ hj.symm
      · have h1 := W_other Q' i j hs hji
        rw [hj, hW] at h1; exact absurd h1 (by simp)
    · by_contra hcon
      push_neg at hcon
      obtain ⟨hnj, hnl⟩ := hcon
      unfold IsLarge at hnl
      push_neg at hnl
      obtain ⟨k, hk⟩ := hnl
      have hk' : small Q' k = true := by simpa using hk
      by_cases hjk : j = k
      · subst hjk; exact hnj hk'
      · have h1 := W_other Q' k j hk' hjk
        rw [hj, hW] at h1; exact absurd h1 (by simp)

/-- The small labelling is unique as soon as the winding parities are as stated: the
hypothesis "at most one small labelling per square" follows from `W_small` and `W_other`. -/
theorem small_unique_of_W (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) (W : E → Bool)
    (W_small : ∀ Q i, small Q i = true → W (lab Q i) = false)
    (W_other : ∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true)
    (Q : Sq) (i j : Fin 4) (hi : small Q i = true) (hj : small Q j = true) : i = j := by
  by_contra h
  have h1 := W_other Q i j hi (fun e => h e.symm)
  rw [W_small Q j hj] at h1
  exact absurd h1 (by simp)

/-- A subset closed under a fixed-point-free involution has an even number of elements. -/
theorem even_card_of_invol [DecidableEq E] (p : E → E) (p_invol : ∀ e, p (p e) = e)
    (p_ne : ∀ e, p e ≠ e) (A : Finset E) (hA : ∀ e ∈ A, p e ∈ A) : Even A.card := by
  have h : ((A.card : ℕ) : ZMod 2) = 0 := by
    have h1 : (∑ _e ∈ A, (1 : ZMod 2)) = 0 := by
      refine Finset.sum_involution (fun e _ => p e) ?_ ?_ ?_ ?_
      · intro a _; decide
      · intro a _ _; exact p_ne a
      · intro a ha; exact hA a ha
      · intro a _; exact p_invol a
    simpa using h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- **Region parity.**  For any set `A` of ends, `|A|` is the number of ends of `A` whose
partner is in `A`, which is even, plus the number whose partner is outside `A` (the arcs
leaving `A`). -/
theorem region_parity [DecidableEq E] (p : E → E) (p_invol : ∀ e, p (p e) = e)
    (p_ne : ∀ e, p e ≠ e) (A : Finset E) :
    A.card = (A.filter (fun e => p e ∈ A)).card + (A.filter (fun e => p e ∉ A)).card ∧
      Even (A.filter (fun e => p e ∈ A)).card := by
  refine ⟨(Finset.card_filter_add_card_filter_not _).symm, ?_⟩
  apply even_card_of_invol p p_invol p_ne
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.2, by rw [p_invol]; exact he.1⟩

/-- Region parity in `ZMod 2`. -/
theorem region_parity_zmod [DecidableEq E] (p : E → E) (p_invol : ∀ e, p (p e) = e)
    (p_ne : ∀ e, p e ≠ e) (A : Finset E) :
    (A.card : ZMod 2) = ((A.filter (fun e => p e ∉ A)).card : ZMod 2) := by
  obtain ⟨h1, h2⟩ := region_parity p p_invol p_ne A
  have h3 : (((A.filter (fun e => p e ∈ A)).card : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff_even).2 h2
  rw [h1, Nat.cast_add, h3, zero_add]

end Skeleton

section Counting

variable {E Sq : Type*} [DecidableEq E] [Fintype Sq] [DecidableEq Sq]

/-- The ends at small labelled squares. -/
def smallEnds (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) : Finset E :=
  ((Finset.univ : Finset (Sq × Fin 4)).filter (fun x => small x.1 x.2 = true)).image
    (fun x => lab x.1 x.2)

/-- The number of small ends is the number of squares that are not large.  Uses injectivity
of `lab` and uniqueness of the small labelling. -/
theorem card_smallEnds (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (small_unique : ∀ Q i j, small Q i = true → small Q j = true → i = j) :
    (smallEnds lab small).card =
      ((Finset.univ : Finset Sq).filter (fun Q => ¬ IsLarge small Q)).card := by
  unfold smallEnds
  rw [Finset.card_image_of_injOn]
  · apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hl
      have := hl x.2
      rw [hx.2] at this; exact absurd this (by simp)
    · intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      have h2 : x.2 = y.2 := by
        apply small_unique x.1 x.2 y.2 hx.2
        rw [hxy]; exact hy.2
      exact Prod.ext hxy h2
    · intro Q hQ
      rw [Finset.mem_filter] at hQ
      have hl := hQ.2
      unfold IsLarge at hl
      push_neg at hl
      obtain ⟨i, hi⟩ := hl
      refine ⟨(Q, i), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hi⟩
  · intro x _ y _ hxy
    obtain ⟨h1, h2⟩ := lab_inj _ _ _ _ hxy
    exact Prod.ext h1 h2

/-- The partner of `e` is a labelling of a large square. -/
def ToLarge (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) (e : E) : Prop :=
  ∃ Q j, p e = lab Q j ∧ IsLarge small Q

instance (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) (e : E) :
    Decidable (ToLarge p lab small e) := by
  unfold ToLarge; infer_instance

/-- The small ends whose arc is *bad*: the partner is neither a small end nor a labelling of a
large square. -/
def badEnds (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) : Finset E :=
  (smallEnds lab small).filter
    (fun e => p e ∉ smallEnds lab small ∧ ¬ ToLarge p lab small e)

/-- The small ends whose arc ends at a labelling of a large square. -/
def toLargeEnds (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool) : Finset E :=
  (smallEnds lab small).filter
    (fun e => p e ∉ smallEnds lab small ∧ ToLarge p lab small e)

/-- What a bad end is: the partner is a top end, or a labelling that is not small of a square
that has a small labelling. -/
theorem bad_iff (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j) (e : E)
    (he : e ∈ smallEnds lab small) :
    e ∈ badEnds p lab small ↔
      ((∀ Q j, lab Q j ≠ p e) ∨
        ∃ Q j, p e = lab Q j ∧ small Q j = false ∧ ¬ IsLarge small Q) := by
  unfold badEnds
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hns, hnl⟩
    by_cases htop : ∀ Q j, lab Q j ≠ p e
    · exact Or.inl htop
    · right
      push_neg at htop
      obtain ⟨Q, j, hj⟩ := htop
      refine ⟨Q, j, hj.symm, ?_, ?_⟩
      · by_contra hsm
        apply hns
        unfold smallEnds
        rw [Finset.mem_image]
        refine ⟨(Q, j), ?_, hj⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hsm⟩
      · intro hl; exact hnl ⟨Q, j, hj.symm, hl⟩
  · intro h
    refine ⟨he, ?_, ?_⟩
    · intro hmem
      unfold smallEnds at hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      rw [Finset.mem_filter] at hx
      rcases h with h | ⟨Q, j, hj, hsm, _⟩
      · exact h x.1 x.2 hxe
      · obtain ⟨h1, h2⟩ := lab_inj _ _ _ _ (hxe.trans hj)
        rw [h1, h2] at hx
        rw [hx.2] at hsm; exact absurd hsm (by simp)
    · rintro ⟨Q', j', hj', hl⟩
      rcases h with h | ⟨Q, j, hj, _, hnl⟩
      · exact h Q' j' hj'.symm
      · obtain ⟨h1, _⟩ := lab_inj _ _ _ _ (hj'.symm.trans hj)
        rw [h1] at hl; exact hnl hl

/-- **The count.**  The small ends are: those paired among themselves (an even number), the
bad ones, and those whose arc ends at a large square.  Only the involution is used. -/
theorem card_smallEnds_split (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (p_invol : ∀ e, p (p e) = e) (p_ne : ∀ e, p e ≠ e) :
    (smallEnds lab small).card =
        ((smallEnds lab small).filter (fun e => p e ∈ smallEnds lab small)).card
          + (badEnds p lab small).card + (toLargeEnds p lab small).card ∧
      Even ((smallEnds lab small).filter (fun e => p e ∈ smallEnds lab small)).card := by
  obtain ⟨h1, h2⟩ := region_parity p p_invol p_ne (smallEnds lab small)
  refine ⟨?_, h2⟩
  have h3 : ((smallEnds lab small).filter (fun e => p e ∉ smallEnds lab small)).card =
      (badEnds p lab small).card + (toLargeEnds p lab small).card := by
    unfold badEnds toLargeEnds
    rw [← Finset.card_filter_add_card_filter_not
      (s := (smallEnds lab small).filter (fun e => p e ∉ smallEnds lab small))
      (fun e => ¬ ToLarge p lab small e)]
    congr 1
    · congr 1
      ext e
      simp only [Finset.mem_filter]
      tauto
    · congr 1
      ext e
      simp only [Finset.mem_filter]
      tauto
  omega

/-- **The number of large squares, modulo 2**: it is `N + β + ℓ`, where `N` is the number of
squares, `β` the number of bad arcs and `ℓ` the number of arcs from small labellings to large
squares.  No winding number and no sweeping enters. -/
theorem card_large_parity (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (p_invol : ∀ e, p (p e) = e) (p_ne : ∀ e, p e ≠ e)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (small_unique : ∀ Q i j, small Q i = true → small Q j = true → i = j) :
    ((((Finset.univ : Finset Sq).filter (fun Q => IsLarge small Q)).card : ℕ) : ZMod 2) =
      (Fintype.card Sq : ZMod 2) + ((badEnds p lab small).card : ZMod 2)
        + ((toLargeEnds p lab small).card : ZMod 2) := by
  obtain ⟨h1, h2⟩ := card_smallEnds_split p lab small p_invol p_ne
  have h3 := card_smallEnds lab small lab_inj small_unique
  have h4 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Sq)) (fun Q => IsLarge small Q)
  rw [Finset.card_univ] at h4
  have h5 : (((smallEnds lab small).filter (fun e => p e ∈ smallEnds lab small)).card : ZMod 2)
      = 0 := (ZMod.natCast_eq_zero_iff_even).2 h2
  have h6 : (Fintype.card Sq : ZMod 2) =
      (((Finset.univ : Finset Sq).filter (fun Q => IsLarge small Q)).card : ZMod 2)
        + ((smallEnds lab small).card : ZMod 2) := by
    rw [h3, ← h4]; push_cast; ring
  have h7 : ((smallEnds lab small).card : ZMod 2) =
      ((badEnds p lab small).card : ZMod 2) + ((toLargeEnds p lab small).card : ZMod 2) := by
    rw [h1]; push_cast; rw [h5]; ring
  rw [h6, h7]
  have key : ∀ a b c : ZMod 2, a = a + (b + c) + b + c := by decide
  exact key _ _ _

/-- **Exact form.**  If no square is large and the number of squares is odd, the number of bad
arcs is odd. -/
theorem odd_bad_of_no_large (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (p_invol : ∀ e, p (p e) = e) (p_ne : ∀ e, p e ≠ e)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (small_unique : ∀ Q i j, small Q i = true → small Q j = true → i = j)
    (hodd : Odd (Fintype.card Sq)) (hno : ∀ Q, ¬ IsLarge small Q) :
    Odd (badEnds p lab small).card := by
  have h := card_large_parity p lab small p_invol p_ne lab_inj small_unique
  have h0 : (Finset.univ : Finset Sq).filter (fun Q => IsLarge small Q) = ∅ := by
    ext Q; simp [hno Q]
  have h1 : toLargeEnds p lab small = ∅ := by
    unfold toLargeEnds
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, Q, _, _, hl⟩
    exact hno Q hl
  rw [h0, h1] at h
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h
  have hN : (Fintype.card Sq : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hodd
  rw [hN] at h
  apply (ZMod.natCast_eq_one_iff_odd).1
  have key : ∀ b : ZMod 2, (0 : ZMod 2) = 1 + b → b = 1 := by decide
  exact key _ h

/-- **What suffices.**  If the number of squares is odd and `β + ℓ` is even, there is a large
square (indeed an odd number of them). -/
theorem exists_large_of_even (p : E → E) (lab : Sq → Fin 4 → E) (small : Sq → Fin 4 → Bool)
    (p_invol : ∀ e, p (p e) = e) (p_ne : ∀ e, p e ≠ e)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (small_unique : ∀ Q i j, small Q i = true → small Q j = true → i = j)
    (hodd : Odd (Fintype.card Sq))
    (heven : Even ((badEnds p lab small).card + (toLargeEnds p lab small).card)) :
    ∃ Q, IsLarge small Q := by
  have h := card_large_parity p lab small p_invol p_ne lab_inj small_unique
  have hN : (Fintype.card Sq : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hodd
  have he : (((badEnds p lab small).card + (toLargeEnds p lab small).card : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff_even).2 heven
  push_cast at he
  rw [hN, add_assoc, he, add_zero] at h
  have hodd' : Odd ((Finset.univ : Finset Sq).filter (fun Q => IsLarge small Q)).card :=
    (ZMod.natCast_eq_one_iff_odd).1 h
  have hpos : 0 < ((Finset.univ : Finset Sq).filter (fun Q => IsLarge small Q)).card :=
    hodd'.pos
  obtain ⟨Q, hQ⟩ := Finset.card_pos.1 hpos
  exact ⟨Q, (Finset.mem_filter.1 hQ).2⟩

/-- **Corollary (arcs from small labellings).**  If no arc from a small labelling sweeps and
the number of squares is odd, some square is large. -/
theorem exists_large_of_noSweep (p : E → E) (lab : Sq → Fin 4 → E)
    (small : Sq → Fin 4 → Bool) (W : E → Bool) (sweeps : E → Bool)
    (p_invol : ∀ e, p (p e) = e) (p_ne : ∀ e, p e ≠ e)
    (lab_inj : ∀ Q i Q' j, lab Q i = lab Q' j → Q = Q' ∧ i = j)
    (W_small : ∀ Q i, small Q i = true → W (lab Q i) = false)
    (W_other : ∀ Q i j, small Q i = true → j ≠ i → W (lab Q j) = true)
    (W_top : ∀ e, (∀ Q i, lab Q i ≠ e) → W e = true)
    (W_inv : ∀ e, sweeps e = false → W (p e) = W e)
    (hodd : Odd (Fintype.card Sq))
    (hns : ∀ Q i, small Q i = true → sweeps (lab Q i) = false) :
    ∃ Q, IsLarge small Q := by
  have small_unique := small_unique_of_W lab small W W_small W_other
  by_contra hno
  push_neg at hno
  have hbad := odd_bad_of_no_large p lab small p_invol p_ne lab_inj small_unique hodd hno
  have hempty : badEnds p lab small = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have he' := he
    unfold badEnds at he'
    rw [Finset.mem_filter] at he'
    obtain ⟨hs, hnp, hnl⟩ := he'
    unfold smallEnds at hs
    rw [Finset.mem_image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    rw [Finset.mem_filter] at hx
    obtain ⟨Q', j, hj, _, h⟩ := partner_of_small_noSweep p lab small W sweeps p_ne W_small
      W_other W_top W_inv hx.2 (hns _ _ hx.2)
    rcases h with h | h
    · apply hnp
      unfold smallEnds
      rw [Finset.mem_image]
      exact ⟨(Q', j), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩, hj.symm⟩
    · exact hno Q' h
  rw [hempty] at hbad
  simp at hbad

end Counting

end Gap
