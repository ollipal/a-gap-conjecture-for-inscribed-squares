import Gap.Semicont
import Gap.Extras

/-!
# Statements in the paper's own form

Three strengthenings that close the differences found by the statement audit between the
formalisation and the draft `gap.tex`:

* `exists_isGapPair_iff_far`: a gap pair for the threshold `r` exists if and only if the curve has
  two points at distance at least `r`.  So `gap r φ = 0` "by convention" happens exactly when the
  diameter of the curve is less than `r`, and positivity, attainment and the three-point bound can
  be stated with the hypothesis "two points at distance at least `r`".
* `exists_isGapPair_of_tendsto`: the limit pair.  If maps `γ n : ℝ → ℂ` converge uniformly to a
  continuous closed curve `φ`, thresholds `ρ n` converge to `r > 0`, and `(s n, t n)` are gap pairs
  of `γ n` for `ρ n` whose distances converge to `l`, then `φ` has a gap pair for `r` at distance
  exactly `l`.  (No dichotomy "or `l = 0`" is needed: the limit configuration is a gap pair in
  any case; for a Jordan curve this forces `l > 0`.)

Nothing in this file is taken from Devigili's repository.
-/

open Set Metric Filter Topology

namespace Gap

/-! ### When does a gap pair exist? -/

/-- A gap pair for the threshold `r > 0` exists if and only if the curve has two points at
distance at least `r`. -/
theorem exists_isGapPair_iff_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) :
    (∃ s t, IsGapPair r φ s t) ↔ ∃ s u, r ≤ ‖φ u - φ s‖ := by
  constructor
  · rintro ⟨s, t, -, -, ⟨u, -, hu⟩, -⟩
    exact ⟨s, u, hu⟩
  · intro h
    obtain ⟨s, t, hpair, -⟩ := exists_isGapPair_of_far hc hp hr h
    exact ⟨s, t, hpair⟩

/-- If no two points of the curve are at distance at least `r`, there is no gap pair and the gap
is `0` by the convention for the infimum of the empty set. -/
theorem gap_eq_zero_of_not_far {φ : ℝ → ℂ} {r : ℝ} (h : ¬ ∃ s u, r ≤ ‖φ u - φ s‖) :
    gap r φ = 0 := by
  have hempty : {d | ∃ s t, IsGapPair r φ s t ∧ d = ‖φ s - φ t‖} = ∅ := by
    ext d
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨s, t, ⟨-, -, ⟨u, -, hu⟩, -⟩, -⟩
    exact h ⟨s, u, hu⟩
  unfold gap
  rw [hempty, Real.sInf_empty]

/-- **Attainment, in the paper's form**: if a continuous closed curve has two points at distance
at least `r > 0`, some gap pair for `r` has distance exactly `gap r φ`. -/
theorem exists_isGapPair_eq_gap_of_far {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r : ℝ} (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) :
    ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = gap r φ :=
  exists_isGapPair_eq_gap hc hp hr ((exists_isGapPair_iff_far hc hp hr).2 hfar)

/-- **Positivity, in the paper's form**: for a Jordan curve with two points at distance at least
`r > 0`, the gap for `r` is positive. -/
theorem gap_pos_of_far {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r : ℝ} (hr : 0 < r)
    (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) : 0 < gap r φ :=
  gap_pos hφ hr ((exists_isGapPair_iff_far hφ.1 hφ.2.1 hr).2 hfar)

/-- For a Jordan curve and `r > 0`: the gap for `r` is positive if and only if the curve has two
points at distance at least `r`. -/
theorem gap_pos_iff_far {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r : ℝ} (hr : 0 < r) :
    0 < gap r φ ↔ ∃ s u, r ≤ ‖φ u - φ s‖ := by
  constructor
  · intro h
    by_contra hcon
    rw [gap_eq_zero_of_not_far hcon] at h
    exact lt_irrefl _ h
  · exact gap_pos_of_far hφ hr

/-- **The three-point bound, in the paper's form**: if `T ≥ 0` bounds `reach / distance` over all
pairs and the curve has two points at distance at least `r > 0`, then `r ≤ T * g_r`. -/
theorem le_mul_gap_of_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r T : ℝ} (hr : 0 < r)
    (hbound : ∀ s t, s < t → t < s + 1 → reach φ s t ≤ T * ‖φ s - φ t‖)
    (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) (hT : 0 ≤ T) : r ≤ T * gap r φ :=
  le_mul_gap hc hbound ((exists_isGapPair_iff_far hc hp hr).2 hfar) hT

/-! ### The limit pair -/

/-- **Lower semicontinuity with existence of the limit pair** (draft, Remark "What the proofs
use", second item).  Let `φ` be a continuous closed curve and `r > 0`.  Let `γ n` be arbitrary
maps `ℝ → ℂ` converging uniformly to `φ` (they need not be continuous, injective or periodic), `ρ n → r`, and
let `(s n, t n)` be a gap pair of `γ n` for the threshold `ρ n`, with
`‖γ n (s n) - γ n (t n)‖ → l`.  Then `φ` has a gap pair for the threshold `r` at distance
exactly `l`. -/
theorem exists_isGapPair_of_tendsto {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsGapPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    ∃ s₀ t₀, IsGapPair r φ s₀ t₀ ∧ ‖φ s₀ - φ t₀‖ = l := by
  -- the far points of the pairs
  choose u hu hu' using fun n => (hpair n).2.2.1
  choose v hv hv' using fun n => (hpair n).2.2.2
  -- normalised configurations
  set x : ℕ → ℝ × ℝ × ℝ × ℝ := fun n =>
    (s n - ⌊s n⌋, t n - ⌊s n⌋, u n - ⌊s n⌋, v n - ⌊s n⌋) with hx
  have hbox : ∀ n, x n ∈ Icc ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) (1, 2, 2, 2) := by
    intro n
    have hs0 : (⌊s n⌋ : ℝ) ≤ s n := Int.floor_le _
    have hs1 : s n < ⌊s n⌋ + 1 := Int.lt_floor_add_one _
    have h1 := (hpair n).1
    have h2 := (hpair n).2.1
    have h3 := (hu n).1
    have h4 := (hu n).2
    have h5 := (hv n).1
    have h6 := (hv n).2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [hx] <;> linarith
  obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_Icc.tendsto_subseq hbox
  -- for every `ε`, the configurations eventually lie in a closed set
  have hev : ∀ ε > 0, ∀ᶠ n in atTop,
      x n ∈ conf φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ (x n).1 - φ (x n).2.1‖ := by
    intro ε hε
    have e1 := hunif (ε / 4) (by positivity)
    have e2 : ∀ᶠ n in atTop, r - ε / 2 < ρ n :=
      hρ.eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ n in atTop, ‖γ n (s n) - γ n (t n)‖ < l + ε / 2 :=
      hl.eventually (gt_mem_nhds (by linarith))
    have e4 : ∀ᶠ n in atTop, l - ε / 2 < ‖γ n (s n) - γ n (t n)‖ :=
      hl.eventually (lt_mem_nhds (by linarith))
    filter_upwards [e1, e2, e3, e4] with n h1 h2 h3 h4
    -- comparison of distances along `γ n` and along `φ`
    have tri : ∀ a b, ‖γ n a - γ n b‖ ≤ ‖φ a - φ b‖ + ε / 2 := fun a b => by
      calc ‖γ n a - γ n b‖ = ‖(φ a - φ b) + (γ n a - φ a) - (γ n b - φ b)‖ := by congr 1; ring
        _ ≤ ‖(φ a - φ b) + (γ n a - φ a)‖ + ‖γ n b - φ b‖ := norm_sub_le _ _
        _ ≤ ‖φ a - φ b‖ + ‖γ n a - φ a‖ + ‖γ n b - φ b‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖φ a - φ b‖ + ε / 2 := by linarith [h1 a, h1 b]
    have tri' : ∀ a b, ‖φ a - φ b‖ ≤ ‖γ n a - γ n b‖ + ε / 2 := fun a b => by
      calc ‖φ a - φ b‖ = ‖(γ n a - γ n b) - (γ n a - φ a) + (γ n b - φ b)‖ := by congr 1; ring
        _ ≤ ‖(γ n a - γ n b) - (γ n a - φ a)‖ + ‖γ n b - φ b‖ := norm_add_le _ _
        _ ≤ ‖γ n a - γ n b‖ + ‖γ n a - φ a‖ + ‖γ n b - φ b‖ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ ‖γ n a - γ n b‖ + ε / 2 := by linarith [h1 a, h1 b]
    have hs0 : (⌊s n⌋ : ℝ) ≤ s n := Int.floor_le _
    have hs1 : s n < ⌊s n⌋ + 1 := Int.lt_floor_add_one _
    have p1 := (hpair n).1
    have p2 := (hpair n).2.1
    have p3 := (hu n).1
    have p4 := (hu n).2
    have p5 := (hv n).1
    have p6 := (hv n).2
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [hx]; linarith
    · simp only [hx]; linarith
    · simp only [hx]; linarith
    · simp only [hx]; linarith
    · simp only [hx]; linarith
    · simp only [hx]; linarith
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri (u n) (s n), hu' n]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri (v n) (s n), hv' n]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri' (s n) (t n)]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri (s n) (t n)]
  -- so the limit configuration lies in all of them
  have hmemε : ∀ ε > 0, a ∈ conf φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ a.1 - φ a.2.1‖ := by
    intro ε hε
    have hcont : Continuous fun y : ℝ × ℝ × ℝ × ℝ => ‖φ y.1 - φ y.2.1‖ := by fun_prop
    have hclosed : IsClosed {y : ℝ × ℝ × ℝ × ℝ |
        y ∈ conf φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ y.1 - φ y.2.1‖} :=
      (isClosed_conf hc (r - ε) (l + ε)).inter (isClosed_le continuous_const hcont)
    exact hclosed.mem_of_tendsto ha (hψ.tendsto_atTop.eventually (hev ε hε))
  obtain ⟨s₀, t₀, u₀, v₀⟩ := a
  have hmem : (s₀, t₀, u₀, v₀) ∈ conf φ r l := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, -, -, -⟩, -⟩ := hmemε 1 one_pos
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := (hmemε (ε / 2) (by positivity)).1.2.2.2.2.2.2.1
      simp only at this ⊢
      linarith
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := (hmemε (ε / 2) (by positivity)).1.2.2.2.2.2.2.2.1
      simp only at this ⊢
      linarith
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := (hmemε (ε / 2) (by positivity)).1.2.2.2.2.2.2.2.2
      simp only at this ⊢
      linarith
  obtain ⟨hgp, hle⟩ := isGapPair_of_mem_conf hp hr hmem
  refine ⟨s₀, t₀, hgp, le_antisymm hle ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have := (hmemε (ε / 2) (by positivity)).2
  simp only at this
  linarith

/-- Consequence: the limit `l` of the distances is at least the gap of the limit curve. -/
theorem gap_le_of_tendsto {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsGapPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    gap r φ ≤ l := by
  obtain ⟨s₀, t₀, hgp, heq⟩ := exists_isGapPair_of_tendsto hc hp hr hunif hρ hpair hl
  exact heq ▸ gap_le_of_isGapPair hgp

/-- Consequence for a Jordan limit curve: the distances of the pairs cannot tend to `0`. -/
theorem pos_of_tendsto {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsGapPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    0 < l := by
  obtain ⟨s₀, t₀, hgp, heq⟩ :=
    exists_isGapPair_of_tendsto hφ.1 hφ.2.1 hr hunif hρ hpair hl
  rw [← heq]
  exact norm_pos_iff.2 (sub_ne_zero.2 (ne_of_isJordanParam hφ hgp.1 hgp.2.1))

end Gap
