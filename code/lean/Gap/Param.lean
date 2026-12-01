import Mathlib

/-!
# The count behind the parametrisation lemmas (draft `gap_nobottle.tex`, Lemma `nb:param`
and Lemma `nb:paramk`)

The proofs choose `N` points `z_k` of the curve on `N` equally spaced rays from an incentre,
disjoint open arcs `U_k ∋ z_k`, and a measure with mass `(1/N)(1 - 1/N)` on each `U_k` and `1/N`
on the rest.  Four steps are checked here; none of them needs a measure:

1. `card_directions_le`, `card_cos_le`, `card_dirs_le_nine`: an arc of half-width `δ` on the
   circle of directions contains at most `δ N / π + 1` of `N` equally spaced directions; for
   `N = 24` and `δ = 60°` that is nine.
2. `inter_frontier_nonempty_of_preconnected`, `card_meet_le`: an arc `I` whose frontier has at
   most two points meets at most two of the pairwise disjoint connected sets `U_k` without
   containing the corresponding `z_k`.
3. `mass_le_of_meets`: a monotone, subadditive set function with mass at most `a` on each `U_k`
   and at most `b` on the complement of their union gives a set that meets at most `M` of the
   `U_k` mass at most `M a + b`.
4. `mass_arc_le`, `param_const`, `param_const_kappa`: the constants `277/576 < 1/2` and
   `θ/180° + 4/N`.

Not checked: that the curve has such points, arcs and measure, and that the measure
parametrises it.
-/

open Set
open scoped Classical

namespace Gap

/-! ### 1. Equally spaced directions in an arc -/

/-- Among `N` points `0, 1, …, N-1` of the circle `ℝ / N ℤ`, at most `2 h + 1` lie within `h` of
a given point `α`. -/
theorem card_directions_le (N : ℕ) (α h : ℝ) (hh : 0 ≤ h) :
    ((Finset.univ.filter fun k : Fin N => ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h).card : ℝ) ≤
      2 * h + 1 := by
  let f : Fin N → ℤ := fun k =>
    if hk : ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h then (k : ℤ) + N * hk.choose else 0
  have hmaps : Set.MapsTo f
      (Finset.univ.filter fun k : Fin N => ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h : Finset (Fin N))
      (Finset.Icc ⌈α - h⌉ ⌊α + h⌋ : Finset ℤ) := by
    intro k hk
    have hk' : ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h := by simpa using hk
    have hspec := hk'.choose_spec
    simp only [f, hk', ↓reduceDIte, Finset.coe_Icc, Set.mem_Icc]
    have hb := abs_le.1 hspec
    constructor
    · rw [Int.ceil_le]; push_cast; linarith [hb.1]
    · rw [Int.le_floor]; push_cast; linarith [hb.2]
  have hinj : Set.InjOn f
      (Finset.univ.filter fun k : Fin N => ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h : Finset (Fin N)) := by
    intro k hk k' hk' hff
    have h1 : ∃ n : ℤ, |(k : ℝ) + N * n - α| ≤ h := by simpa using hk
    have h2 : ∃ n : ℤ, |(k' : ℝ) + N * n - α| ≤ h := by simpa using hk'
    simp only [f, h1, h2, ↓reduceDIte] at hff
    have hmod := congrArg (fun m : ℤ => m % (N : ℤ)) hff
    simp only [Int.add_mul_emod_self_left] at hmod
    have hkN : ((k : ℕ) : ℤ) % (N : ℤ) = (k : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)
    have hk'N : ((k' : ℕ) : ℤ) % (N : ℤ) = (k' : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k'.2)
    rw [hkN, hk'N] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Icc] at hcard
  have hreal : (((⌊α + h⌋ + 1 - ⌈α - h⌉).toNat : ℕ) : ℝ) ≤ 2 * h + 1 := by
    rcases le_or_gt (⌊α + h⌋ + 1 - ⌈α - h⌉) 0 with hneg | hpos
    · rw [Int.toNat_of_nonpos hneg]
      have : (0 : ℝ) ≤ 2 * h + 1 := by linarith
      simpa using this
    · have e : (((⌊α + h⌋ + 1 - ⌈α - h⌉).toNat : ℕ) : ℤ) = ⌊α + h⌋ + 1 - ⌈α - h⌉ :=
        Int.toNat_of_nonneg hpos.le
      have e' : (((⌊α + h⌋ + 1 - ⌈α - h⌉).toNat : ℕ) : ℝ) =
          ((⌊α + h⌋ + 1 - ⌈α - h⌉ : ℤ) : ℝ) := by exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) e
      rw [e']; push_cast
      linarith [Int.floor_le (α + h), Int.le_ceil (α - h)]
  exact (Nat.cast_le.2 hcard).trans hreal

/-- If `cos θ ≥ cos δ` with `0 ≤ δ ≤ π`, then `θ` is within `δ` of a multiple of `2π`. -/
lemma exists_int_abs_le_of_cos {θ δ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (h : Real.cos δ ≤ Real.cos θ) : ∃ n : ℤ, |θ - n * (2 * Real.pi)| ≤ δ := by
  have hpi := Real.pi_pos
  refine ⟨round (θ / (2 * Real.pi)), ?_⟩
  set n := round (θ / (2 * Real.pi)) with hn
  have hround := abs_sub_round (θ / (2 * Real.pi))
  have hθ' : |θ - n * (2 * Real.pi)| ≤ Real.pi := by
    have e : θ - n * (2 * Real.pi) = (θ / (2 * Real.pi) - n) * (2 * Real.pi) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  by_contra hcon
  have hlt : δ < |θ - n * (2 * Real.pi)| := not_le.1 hcon
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hδ hθ' hlt
  rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at this
  linarith

/-- At most `δ N / π + 1` of the `N` directions `2π k / N` make an angle of at most `δ ≤ π`
with a given direction `α` (angle measured by the cosine). -/
theorem card_cos_le (N : ℕ) (hN : 0 < N) (α δ : ℝ) (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi) :
    ((Finset.univ.filter fun k : Fin N =>
      Real.cos δ ≤ Real.cos (2 * Real.pi * k / N - α)).card : ℝ) ≤ δ * N / Real.pi + 1 := by
  have hpi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : (Finset.univ.filter fun k : Fin N =>
      Real.cos δ ≤ Real.cos (2 * Real.pi * k / N - α)) ⊆
      (Finset.univ.filter fun k : Fin N =>
        ∃ n : ℤ, |(k : ℝ) + N * n - α * N / (2 * Real.pi)| ≤ δ * N / (2 * Real.pi)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨m, hm⟩ := exists_int_abs_le_of_cos hδ hδπ hk
    refine ⟨-m, ?_⟩
    have e : (k : ℝ) + N * ((-m : ℤ) : ℝ) - α * N / (2 * Real.pi) =
        (2 * Real.pi * k / N - α - m * (2 * Real.pi)) * (N / (2 * Real.pi)) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N / (2 * Real.pi))]
    calc |2 * Real.pi * k / N - α - m * (2 * Real.pi)| * (N / (2 * Real.pi))
        ≤ δ * (N / (2 * Real.pi)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = δ * N / (2 * Real.pi) := by ring
  have h1 := card_directions_le N (α * N / (2 * Real.pi)) (δ * N / (2 * Real.pi))
    (by positivity)
  have h2 : ((Finset.univ.filter fun k : Fin N =>
      Real.cos δ ≤ Real.cos (2 * Real.pi * k / N - α)).card : ℝ) ≤
      ((Finset.univ.filter fun k : Fin N =>
        ∃ n : ℤ, |(k : ℝ) + N * n - α * N / (2 * Real.pi)| ≤ δ * N / (2 * Real.pi)).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  have e : 2 * (δ * N / (2 * Real.pi)) + 1 = δ * N / Real.pi + 1 := by field_simp
  linarith

/-- **Lemma `nb:param`, the count of directions**: at most nine of the `24` directions
`15° · k` make an angle of at most `60°` with a given direction. -/
theorem card_dirs_le_nine (α : ℝ) :
    (Finset.univ.filter fun k : Fin 24 =>
      (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * k / 24 - α)).card ≤ 9 := by
  have hpi := Real.pi_pos
  have h := card_cos_le 24 (by norm_num) α (Real.pi / 3) (by positivity) (by linarith)
  rw [Real.cos_pi_div_three] at h
  have e : Real.pi / 3 * ((24 : ℕ) : ℝ) / Real.pi + 1 = 9 := by
    push_cast; field_simp; norm_num
  rw [e] at h
  have h' : ((Finset.univ.filter fun k : Fin 24 =>
      (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * k / 24 - α)).card : ℝ) ≤ 9 := by
    simpa using h
  exact_mod_cast h'

/-! ### 2. An arc meets at most two of the `U_k` without containing `z_k` -/

/-- A preconnected set that meets `I` and its complement meets the frontier of `I`. -/
lemma inter_frontier_nonempty_of_preconnected {X : Type*} [TopologicalSpace X] {U I : Set X}
    (hU : IsPreconnected U) (h1 : (U ∩ I).Nonempty) (h2 : (U ∩ Iᶜ).Nonempty) :
    (U ∩ frontier I).Nonempty := by
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxU, hxI⟩ := h1
  obtain ⟨y, hyU, hyI⟩ := h2
  have hcover : U ⊆ interior I ∪ (closure I)ᶜ := by
    intro p hp
    by_cases hpc : p ∈ closure I
    · left
      by_contra hpi
      have : p ∈ U ∩ frontier I := ⟨hp, hpc, hpi⟩
      rw [hcon] at this; exact this
    · right; exact hpc
  have hx : x ∈ interior I := by
    rcases hcover hxU with h | h
    · exact h
    · exact absurd (subset_closure hxI) h
  have hy : y ∈ (closure I)ᶜ := by
    rcases hcover hyU with h | h
    · exact absurd (interior_subset h) hyI
    · exact h
  obtain ⟨p, -, hp1, hp2⟩ := hU _ _ isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨x, hxU, hx⟩ ⟨y, hyU, hy⟩
  exact hp2 (subset_closure (interior_subset hp1))

/-- **The step "an arc has two end points"** of Lemma `nb:param`.  `U k` are pairwise disjoint
preconnected sets with `z k ∈ U k`; `I` is a set whose frontier has at most two points.  Then
the number of `U k` that `I` meets is at most the number of `z k` in `I`, plus two. -/
theorem card_meet_le {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {U : ι → Set X} {z : ι → X} {I : Set X}
    (hU : ∀ k, IsPreconnected (U k)) (hz : ∀ k, z k ∈ U k)
    (hdisj : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (hfin : (frontier I).Finite) (hfr : (frontier I).ncard ≤ 2) :
    (Finset.univ.filter fun k => (I ∩ U k).Nonempty).card ≤
      (Finset.univ.filter fun k => z k ∈ I).card + 2 := by
  set A := Finset.univ.filter fun k => (I ∩ U k).Nonempty ∧ z k ∉ I with hA
  have hsub : (Finset.univ.filter fun k => (I ∩ U k).Nonempty) ⊆
      (Finset.univ.filter fun k => z k ∈ I) ∪ A := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hA] at hk ⊢
    by_cases hzk : z k ∈ I
    · exact Or.inl hzk
    · exact Or.inr ⟨hk, hzk⟩
  have hpt : ∀ k ∈ A, (U k ∩ frontier I).Nonempty := by
    intro k hk
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨⟨x, hxI, hxU⟩, hzk⟩ := hk
    exact inter_frontier_nonempty_of_preconnected (hU k) ⟨x, hxU, hxI⟩ ⟨z k, hz k, hzk⟩
  let g : ι → X := fun k => if hk : (U k ∩ frontier I).Nonempty then hk.choose else z k
  have hg : ∀ k ∈ A, g k ∈ U k ∩ frontier I := by
    intro k hk
    have hk' := hpt k hk
    simp only [g, hk', ↓reduceDIte]
    exact (hpt k hk).choose_spec
  have hAcard : A.card ≤ 2 := by
    have hmaps : Set.MapsTo g (A : Set ι) (hfin.toFinset : Set X) := by
      intro k hk
      simpa using (hg k hk).2
    have hinj : Set.InjOn g (A : Set ι) := by
      intro k hk l hl hkl
      by_contra hne
      have h1 := (hg k hk).1
      have h2 := (hg l hl).1
      rw [hkl] at h1
      exact Set.disjoint_left.1 (hdisj k l hne) h1 h2
    have := Finset.card_le_card_of_injOn g hmaps hinj
    rw [← Set.ncard_eq_toFinset_card (frontier I) hfin] at this
    exact this.trans hfr
  calc (Finset.univ.filter fun k => (I ∩ U k).Nonempty).card
      ≤ ((Finset.univ.filter fun k => z k ∈ I) ∪ A).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun k => z k ∈ I).card + A.card := Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter fun k => z k ∈ I).card + 2 := by omega

/-! ### 3. The mass of a set that meets few of the `U_k` -/

/-- A monotone, subadditive set function `m` with `m ∅ = 0` (for instance a finite measure):
if `m (U k) ≤ a` for every `k`, `m` of the complement of the union is at most `b`, and `I`
meets at most `M` of the `U k`, then `m I ≤ M a + b`. -/
theorem mass_le_of_meets {X : Type*} {ι : Type*} [Fintype ι] {U : ι → Set X} {I : Set X}
    {m : Set X → ℝ} (hmono : ∀ A B, A ⊆ B → m A ≤ m B)
    (hsub : ∀ A B, m (A ∪ B) ≤ m A + m B) (hempty : m ∅ = 0)
    {a b : ℝ} (ha : ∀ k, m (U k) ≤ a) (hb : m (⋃ k, U k)ᶜ ≤ b)
    {M : ℕ}
    (hM : (Finset.univ.filter fun k => (I ∩ U k).Nonempty).card ≤ M) (ha0 : 0 ≤ a) :
    m I ≤ M * a + b := by
  have hfs : ∀ K : Finset ι, m (⋃ k ∈ K, U k) ≤ K.card * a := by
    intro K
    induction K using Finset.induction_on with
    | empty => simp [hempty]
    | insert k K hk ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hk]
      push_cast
      linarith [hsub (U k) (⋃ l ∈ K, U l), ha k]
  set K := Finset.univ.filter fun k => (I ∩ U k).Nonempty with hK
  have hcover : I ⊆ (⋃ k ∈ K, U k) ∪ (⋃ k, U k)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ ⋃ k, U k
    · left
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hxU
      exact Set.mem_biUnion (by simp [hK]; exact ⟨x, hx, hk⟩) hk
    · right; exact hxU
  have h1 := hmono _ _ hcover
  have h2 := hsub (⋃ k ∈ K, U k) (⋃ k, U k)ᶜ
  have h3 := hfs K
  have h4 : (K.card : ℝ) * a ≤ M * a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hM) ha0
  linarith

/-! ### 4. The constants -/

/-- **Lemma `nb:param`, the bound.**  With the notation above for `24` sets `U k` of mass at
most `23/576` and complement of mass at most `24/576`: a set `I` whose frontier has at most two
points and which contains at most nine of the `z k` has mass at most `277/576 < 1/2`. -/
theorem mass_arc_le {X : Type*} [TopologicalSpace X] {U : Fin 24 → Set X} {z : Fin 24 → X}
    {I : Set X} {m : Set X → ℝ} (hmono : ∀ A B, A ⊆ B → m A ≤ m B)
    (hsub : ∀ A B, m (A ∪ B) ≤ m A + m B) (hempty : m ∅ = 0)
    (hU : ∀ k, IsPreconnected (U k)) (hz : ∀ k, z k ∈ U k)
    (hdisj : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (hfin : (frontier I).Finite) (hfr : (frontier I).ncard ≤ 2)
    (ha : ∀ k, m (U k) ≤ 23 / 576) (hb : m (⋃ k, U k)ᶜ ≤ 24 / 576)
    (hnine : (Finset.univ.filter fun k => z k ∈ I).card ≤ 9) :
    m I ≤ 277 / 576 ∧ (277 : ℝ) / 576 < 1 / 2 := by
  have hmeet := card_meet_le hU hz hdisj hfin hfr
  have hM : (Finset.univ.filter fun k => (I ∩ U k).Nonempty).card ≤ 11 := by omega
  have := mass_le_of_meets hmono hsub hempty ha hb hM (by norm_num)
  constructor
  · norm_num at this ⊢; linarith
  · norm_num

/-- The arithmetic of Lemma `nb:param`: `11 · 23/576 + 24/576 = 277/576 < 1/2`, and the masses
add up to one. -/
lemma param_const : (11 : ℝ) * (23 / 576) + 24 / 576 = 277 / 576 ∧ (277 : ℝ) / 576 < 1 / 2 ∧
    (24 : ℝ) * (23 / 576) + 24 / 576 = 1 := by norm_num

/-- The arithmetic of Lemma `nb:paramk`: with `N` directions, half-width `θ` (in radians),
at most `θ N / π + 1` directions in an arc, two more sets `U_k` met at the ends, mass
`(1/N)(1 - 1/N) ≤ 1/N` on each `U_k` and `1/N` on the rest, the bound is at most
`θ/π + 4/N` (in degrees: `θ/180° + 4/N`). -/
lemma param_const_kappa {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    (θ * N / Real.pi + 1 + 2) * (1 / N * (1 - 1 / N)) + 1 / N ≤ θ / Real.pi + 4 / N := by
  have hpi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) / N * (1 - 1 / N) ≤ 1 / N := by
    have : 0 ≤ (1 : ℝ) / N := by positivity
    nlinarith
  have h2 : 0 ≤ θ * N / Real.pi + 1 + 2 := by positivity
  calc (θ * N / Real.pi + 1 + 2) * (1 / N * (1 - 1 / N)) + 1 / N
      ≤ (θ * N / Real.pi + 1 + 2) * (1 / N) + 1 / N := by
        have := mul_le_mul_of_nonneg_left h1 h2; linarith
    _ = θ / Real.pi + 4 / N := by field_simp; ring

end Gap
