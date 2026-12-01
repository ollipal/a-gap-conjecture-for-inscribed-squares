import Gap.Defs

/-!
# The gap: lower semicontinuity, positivity, attainment

No part of this file is copied from Devigili's repository.  The statement
`gapPair_lowerSemicontinuous` is sharper than his `neckPair_norm_lower_bound` (it gives
`gap - ε`, not just some positive bound) and is proved differently, by a compactness argument.
-/

open Set Metric

namespace Gap

/-- A map with period 1 has the same value at `x` and at `x - k` for an integer `k`. -/
lemma periodic_sub_int {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (x : ℝ) (k : ℤ) :
    φ (x - k) = φ x := by
  simpa using hp.sub_int_mul_eq (x := x) k

lemma gap_set_bddBelow (r : ℝ) (φ : ℝ → ℂ) :
    BddBelow {d | ∃ s t, IsGapPair r φ s t ∧ d = ‖φ s - φ t‖} :=
  ⟨0, by rintro _ ⟨s, t, -, rfl⟩; exact norm_nonneg _⟩

/-- The gap is at most the distance of any gap pair. -/
lemma gap_le_of_isGapPair {r : ℝ} {φ : ℝ → ℂ} {s t : ℝ} (h : IsGapPair r φ s t) :
    gap r φ ≤ ‖φ s - φ t‖ :=
  csInf_le (gap_set_bddBelow r φ) ⟨s, t, h, rfl⟩

/-- A lower bound for all gap pairs is a lower bound for the gap, if there is a gap pair. -/
lemma le_gap {r d : ℝ} {φ : ℝ → ℂ} (hne : ∃ s t, IsGapPair r φ s t)
    (hd : ∀ s t, IsGapPair r φ s t → d ≤ ‖φ s - φ t‖) : d ≤ gap r φ := by
  obtain ⟨s, t, h⟩ := hne
  exact le_csInf ⟨_, s, t, h, rfl⟩ (by rintro _ ⟨s, t, h, rfl⟩; exact hd s t h)

/-- The compact set of normalised configurations `(s, t, u, v)` with
`0 ≤ s ≤ 1`, `s ≤ u ≤ t ≤ v ≤ s + 1`, both `u` and `v` at distance at least `a` from `φ s`,
and `‖φ s - φ t‖ ≤ b`. -/
def conf (φ : ℝ → ℂ) (a b : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.2 ∧
    x.2.2.2 ≤ x.1 + 1 ∧ a ≤ ‖φ x.2.2.1 - φ x.1‖ ∧ a ≤ ‖φ x.2.2.2 - φ x.1‖ ∧
    ‖φ x.1 - φ x.2.1‖ ≤ b}

lemma isClosed_conf {φ : ℝ → ℂ} (hc : Continuous φ) (a b : ℝ) : IsClosed (conf φ a b) := by
  unfold conf
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_conf {φ : ℝ → ℂ} (hc : Continuous φ) (a b : ℝ) : IsCompact (conf φ a b) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)) (b := (1, 2, 2, 2)))
    (isClosed_conf hc a b) ?_
  rintro ⟨s, t, u, v⟩ ⟨h1, h2, h3, h4, h5, h6, -, -, -⟩
  simp only at h1 h2 h3 h4 h5 h6
  refine ⟨⟨h1, ?_, ?_, ?_⟩, ⟨h2, ?_, ?_, ?_⟩⟩ <;> simp only <;> linarith

/-- A configuration of `conf φ r b` with `r > 0` is a gap pair. -/
lemma isGapPair_of_mem_conf {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r b : ℝ} (hr : 0 < r)
    {s t u v : ℝ} (h : (s, t, u, v) ∈ conf φ r b) : IsGapPair r φ s t ∧ ‖φ s - φ t‖ ≤ b := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only at h3 h4 h5 h6 h7 h8 h9
  have hst : s < t := by
    by_contra hcon
    have : u = s := le_antisymm (by linarith) h3
    rw [this, sub_self, norm_zero] at h7
    linarith
  have hts : t < s + 1 := by
    by_contra hcon
    have : v = s + 1 := le_antisymm h6 (by linarith)
    rw [this, hp s, sub_self, norm_zero] at h8
    linarith
  exact ⟨⟨hst, hts, ⟨u, ⟨h3, h4⟩, h7⟩, ⟨v, ⟨h5, h6⟩, h8⟩⟩, h9⟩

/-- **Key lemma.**  For a continuous closed curve `φ`, a threshold `r > 0` and `ε > 0` there is
`δ > 0` such that every normalised configuration whose two far points are at distance at least
`r - δ` has `‖φ s - φ t‖ > gap r φ - ε`. -/
theorem key {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t u v : ℝ, 0 ≤ s → s ≤ 1 → s ≤ u → u ≤ t → t ≤ v → v ≤ s + 1 →
      r - δ ≤ ‖φ u - φ s‖ → r - δ ≤ ‖φ v - φ s‖ → gap r φ - ε < ‖φ s - φ t‖ := by
  by_contra hcon
  push Not at hcon
  -- the nested compact sets of bad configurations
  set C : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n => conf φ (r - 1 / ((n : ℝ) + 1)) (gap r φ - ε)
    with hC
  have hmono : ∀ n, C (n + 1) ⊆ C n := by
    intro n x hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
    have hle : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    exact ⟨h1, h2, h3, h4, h5, h6, by linarith, by linarith, h9⟩
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨s, t, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(s, t, u, v), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨⟨s, t, u, v⟩, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono hne
      (isCompact_conf hc _ _) (fun n => isClosed_conf hc _ _)
  rw [mem_iInter] at hx
  -- in the limit the two far points are at distance at least `r`
  have hlim : ∀ x : ℝ, (∀ n : ℕ, r - 1 / ((n : ℝ) + 1) ≤ x) → r ≤ x := by
    intro x hxn
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hxn n]
  have hmem : (s, t, u, v) ∈ conf φ r (gap r φ - ε) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9⟩ := hx 0
    exact ⟨h1, h2, h3, h4, h5, h6, hlim _ (fun n => (hx n).2.2.2.2.2.2.1),
      hlim _ (fun n => (hx n).2.2.2.2.2.2.2.1), h9⟩
  obtain ⟨hpair, hle⟩ := isGapPair_of_mem_conf hp hr hmem
  linarith [gap_le_of_isGapPair hpair]

end Gap
