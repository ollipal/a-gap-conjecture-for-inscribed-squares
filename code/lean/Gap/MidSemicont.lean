import Gap.Mid
import Gap.Squares

/-!
# The midpoint gap: lower semicontinuity, the limit pair, and the reduction

Papers: `papers/gap/gap_c2_midgap.tex`, Lemma `mid:semi` (2), Lemma `mid:Msemi`, Theorem
`mid:reduction`.  The proofs mirror `Gap/Basic.lean`, `Gap/Semicont.lean`, `Gap/Strong.lean`,
`Gap/Squares.lean`, `Gap/Inradius.lean` for the endpoint gap; the only new estimate is
`norm_sub_mid_le` (moving three points by at most `η` moves the distance from the first to the
midpoint of the other two by at most `2 η`, the same constant as for the endpoint gap).
-/

open Set Metric Filter Topology

namespace Gap

/-- Moving `a, b, c` by at most `η` each changes `‖a - (b + c) / 2‖` by at most `2 η`. -/
lemma norm_sub_mid_le {a b c a' b' c' : ℂ} {η : ℝ} (ha : ‖a' - a‖ ≤ η) (hb : ‖b' - b‖ ≤ η)
    (hc : ‖c' - c‖ ≤ η) : ‖a' - (b' + c') / 2‖ ≤ ‖a - (b + c) / 2‖ + 2 * η := by
  have e : a' - (b' + c') / 2 = (a - (b + c) / 2) + ((a' - a) - ((b' - b) + (c' - c)) / 2) := by
    ring
  rw [e]
  have h1 : ‖(a' - a) - ((b' - b) + (c' - c)) / 2‖ ≤ ‖a' - a‖ + (‖b' - b‖ + ‖c' - c‖) / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div]
    have := norm_add_le (b' - b) (c' - c)
    norm_num
    linarith
  linarith [norm_add_le (a - (b + c) / 2) ((a' - a) - ((b' - b) + (c' - c)) / 2)]

/-- **Key lemma** for the midpoint gap (analogue of `key`). -/
theorem keyMid {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t u v : ℝ, 0 ≤ s → s ≤ 1 → s ≤ u → u ≤ t → t ≤ v → v ≤ s + 1 →
      r - δ ≤ ‖φ u - (φ s + φ t) / 2‖ → r - δ ≤ ‖φ v - (φ s + φ t) / 2‖ →
        gapMid r φ - ε < ‖φ s - φ t‖ := by
  by_contra hcon
  push Not at hcon
  set C : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n =>
    confMid φ (r - 1 / ((n : ℝ) + 1)) (gapMid r φ - ε) with hC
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
      (isCompact_confMid hc _ _) (fun n => isClosed_confMid hc _ _)
  rw [mem_iInter] at hx
  have hlim : ∀ x : ℝ, (∀ n : ℕ, r - 1 / ((n : ℝ) + 1) ≤ x) → r ≤ x := by
    intro x hxn
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hxn n]
  have hmem : (s, t, u, v) ∈ confMid φ r (gapMid r φ - ε) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9⟩ := hx 0
    exact ⟨h1, h2, h3, h4, h5, h6, hlim _ (fun n => (hx n).2.2.2.2.2.2.1),
      hlim _ (fun n => (hx n).2.2.2.2.2.2.2.1), h9⟩
  obtain ⟨hpair, hle⟩ := isMidPair_of_mem_confMid hp hr hmem
  linarith [gapMid_le_of_isMidPair hpair]

/-- **Lemma `mid:semi` (2) at the level of pairs** (`ε`–`η` form).  Let `φ` be a continuous closed
curve, `r > 0`, `ε > 0`.  There is `η > 0` such that for every map `γ` of period 1 that is
`η`-close to `φ` and every radius `r' ≥ r - η`, every midpoint pair of `γ` for `r'` is at
distance at least `g_mid,r(φ) - ε`.  (`γ` need not be continuous or injective.) -/
theorem midPair_lowerSemicontinuous {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η > 0, ∀ γ : ℝ → ℂ, Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∀ r' : ℝ, r - η ≤ r' → ∀ s t, IsMidPair r' γ s t → gapMid r φ - ε ≤ ‖γ s - γ t‖ := by
  obtain ⟨δ, hδ, hkey⟩ := keyMid hc hp hr (half_pos hε)
  refine ⟨min (δ / 3) (ε / 4), by positivity, ?_⟩
  intro γ hγp hγ r' hr' s t ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
  set η := min (δ / 3) (ε / 4) with hη
  have hη1 : η ≤ δ / 3 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  have hγ' : ∀ x, ‖φ x - γ x‖ ≤ η := fun x => by rw [norm_sub_rev]; exact hγ x
  have tri : ∀ x y z, ‖γ x - (γ y + γ z) / 2‖ ≤ ‖φ x - (φ y + φ z) / 2‖ + 2 * η :=
    fun x y z => norm_sub_mid_le (hγ x) (hγ y) (hγ z)
  have tri' : ∀ x y, ‖φ x - φ y‖ ≤ ‖γ x - γ y‖ + 2 * η := fun x y => by
    calc ‖φ x - φ y‖ = ‖(γ x - γ y) - (γ x - φ x) + (γ y - φ y)‖ := by congr 1; ring
      _ ≤ ‖(γ x - γ y) - (γ x - φ x)‖ + ‖γ y - φ y‖ := norm_add_le _ _
      _ ≤ ‖γ x - γ y‖ + ‖γ x - φ x‖ + ‖γ y - φ y‖ := by
        gcongr; exact norm_sub_le _ _
      _ ≤ ‖γ x - γ y‖ + 2 * η := by linarith [hγ x, hγ y]
  have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have h := hkey (s - ⌊s⌋) (t - ⌊s⌋) (u - ⌊s⌋) (v - ⌊s⌋) (by linarith) (by linarith)
    (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hv.1]) (by linarith [hv.2])
    (by rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
        linarith [tri u s t])
    (by rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
        linarith [tri v s t])
  rw [periodic_sub_int hp, periodic_sub_int hp] at h
  linarith [tri' s t]

/-- **Lemma `mid:semi` (2)** for `g_mid` itself (`ε`–`η` form). -/
theorem gapMid_lowerSemicontinuous {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η > 0, ∀ γ : ℝ → ℂ, Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∀ r' : ℝ, r - η ≤ r' → (∃ s t, IsMidPair r' γ s t) → gapMid r φ - ε ≤ gapMid r' γ := by
  obtain ⟨η, hη, h⟩ := midPair_lowerSemicontinuous hc hp hr hε
  exact ⟨η, hη, fun γ hγp hγ r' hr' hne => le_gapMid hne (h γ hγp hγ r' hr')⟩

/-- **Lemma `mid:semi` (2) with the limit pair** (sequential form, analogue of
`exists_isGapPair_of_tendsto`).  Let `φ` be a continuous closed curve and `r > 0`; `γ n`
arbitrary maps (not assumed continuous, injective or periodic) converging uniformly to `φ`;
`ρ n → r`; `(s n, t n)` a midpoint pair of `γ n` for `ρ n` with `‖γ n (s n) - γ n (t n)‖ → l`.
Then `φ` has a midpoint pair for `r` at distance exactly `l`. -/
theorem exists_isMidPair_of_tendsto {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsMidPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    ∃ s₀ t₀, IsMidPair r φ s₀ t₀ ∧ ‖φ s₀ - φ t₀‖ = l := by
  choose u hu hu' using fun n => (hpair n).2.2.1
  choose v hv hv' using fun n => (hpair n).2.2.2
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
  have hev : ∀ ε > 0, ∀ᶠ n in atTop,
      x n ∈ confMid φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ (x n).1 - φ (x n).2.1‖ := by
    intro ε hε
    have e1 := hunif (ε / 4) (by positivity)
    have e2 : ∀ᶠ n in atTop, r - ε / 2 < ρ n :=
      hρ.eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ n in atTop, ‖γ n (s n) - γ n (t n)‖ < l + ε / 2 :=
      hl.eventually (gt_mem_nhds (by linarith))
    have e4 : ∀ᶠ n in atTop, l - ε / 2 < ‖γ n (s n) - γ n (t n)‖ :=
      hl.eventually (lt_mem_nhds (by linarith))
    filter_upwards [e1, e2, e3, e4] with n h1 h2 h3 h4
    have tri : ∀ a b c, ‖γ n a - (γ n b + γ n c) / 2‖ ≤ ‖φ a - (φ b + φ c) / 2‖ + ε / 2 :=
      fun a b c => by
        have := norm_sub_mid_le (h1 a) (h1 b) (h1 c)
        linarith
    have tri1 : ∀ a b, ‖γ n a - γ n b‖ ≤ ‖φ a - φ b‖ + ε / 2 := fun a b => by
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
      rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri (u n) (s n) (t n), hu' n]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri (v n) (s n) (t n), hv' n]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri' (s n) (t n)]
    · simp only [hx]
      rw [periodic_sub_int hp, periodic_sub_int hp]
      linarith [tri1 (s n) (t n)]
  have hmemε : ∀ ε > 0, a ∈ confMid φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ a.1 - φ a.2.1‖ := by
    intro ε hε
    have hcont : Continuous fun y : ℝ × ℝ × ℝ × ℝ => ‖φ y.1 - φ y.2.1‖ := by fun_prop
    have hclosed : IsClosed {y : ℝ × ℝ × ℝ × ℝ |
        y ∈ confMid φ (r - ε) (l + ε) ∧ l - ε ≤ ‖φ y.1 - φ y.2.1‖} :=
      (isClosed_confMid hc (r - ε) (l + ε)).inter (isClosed_le continuous_const hcont)
    exact hclosed.mem_of_tendsto ha (hψ.tendsto_atTop.eventually (hev ε hε))
  obtain ⟨s₀, t₀, u₀, v₀⟩ := a
  have hmem : (s₀, t₀, u₀, v₀) ∈ confMid φ r l := by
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
  obtain ⟨hgp, hle⟩ := isMidPair_of_mem_confMid hp hr hmem
  refine ⟨s₀, t₀, hgp, le_antisymm hle ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have := (hmemε (ε / 2) (by positivity)).2
  simp only at this
  linarith

/-- Consequence: `g_mid,r(φ) ≤ l` (the `liminf` inequality of Lemma `mid:semi` (2)). -/
theorem gapMid_le_of_tendsto {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsMidPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    gapMid r φ ≤ l := by
  obtain ⟨s₀, t₀, hgp, heq⟩ := exists_isMidPair_of_tendsto hc hp hr hunif hρ hpair hl
  exact heq ▸ gapMid_le_of_isMidPair hgp

/-- Consequence: `l > 0` if the limit is a Jordan parametrisation (Lemma `mid:semi` (2), the
case `s = u` excluded). -/
theorem pos_of_tendsto_mid {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r l : ℝ} (hr : 0 < r)
    {γ : ℕ → ℝ → ℂ}
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖γ n x - φ x‖ ≤ ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 r))
    {s t : ℕ → ℝ} (hpair : ∀ n, IsMidPair (ρ n) (γ n) (s n) (t n))
    (hl : Tendsto (fun n => ‖γ n (s n) - γ n (t n)‖) atTop (𝓝 l)) :
    0 < l := by
  obtain ⟨s₀, t₀, hgp, heq⟩ :=
    exists_isMidPair_of_tendsto hφ.1 hφ.2.1 hr hunif hρ hpair hl
  rw [← heq]
  exact norm_pos_iff.2 (sub_ne_zero.2 (ne_of_isJordanParam hφ hgp.1 hgp.2.1))

/-! ### The reduction (Theorem `mid:reduction`) -/

/-- **Theorem `mid:reduction`, abstract form** (exactly parallel to `reduction`).  Let `φ` be a
continuous closed curve, `ρ` a real functional on curves with `ρ φ > 0`, `Nice` a class of
curves, `c ≥ 0`, such that `ρ` is lower semicontinuous at `φ` along nice curves; `φ` is a
uniform limit of nice maps of period 1; every nice curve has a midpoint pair for the radius
`ρ γ`; every nice curve has an inscribed square with half-diagonal at least
`c * gapMid (ρ γ) γ`.  Then `φ` has an inscribed square with half-diagonal at least
`c * gapMid (ρ φ) φ`. -/
theorem reductionMid {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (Nice : (ℝ → ℂ) → Prop) (ρ : (ℝ → ℂ) → ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hρpos : 0 < ρ φ)
    (hρ : ∀ δ > 0, ∃ η > 0, ∀ γ, Nice γ → (∀ t, ‖γ t - φ t‖ ≤ η) → ρ φ - δ ≤ ρ γ)
    (happrox : ∀ η > 0, ∃ γ, Nice γ ∧ Function.Periodic γ 1 ∧ ∀ t, ‖γ t - φ t‖ ≤ η)
    (hpair : ∀ γ, Nice γ → ∃ s t, IsMidPair (ρ γ) γ s t)
    (hsq : ∀ γ, Nice γ → ∃ z w, c * gapMid (ρ γ) γ ≤ ‖w‖ ∧ IsInscribedSquare γ z w) :
    ∃ z w, c * gapMid (ρ φ) φ ≤ ‖w‖ ∧ IsInscribedSquare φ z w := by
  refine inscribedSquare_of_approx hc hp _ ?_
  intro η hη
  set ε : ℝ := η / (c + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hcε : c * ε ≤ η := by
    rw [hε, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η₁, hη₁, hlsc⟩ := gapMid_lowerSemicontinuous hc hp hρpos hεpos
  obtain ⟨η₂, hη₂, hρ'⟩ := hρ η₁ hη₁
  obtain ⟨γ, hnice, hγp, hγ⟩ := happrox (min η (min η₁ η₂)) (by positivity)
  have hclose : ∀ t, ‖γ t - φ t‖ ≤ η := fun t => (hγ t).trans (min_le_left _ _)
  have hclose₁ : ∀ t, ‖γ t - φ t‖ ≤ η₁ := fun t =>
    (hγ t).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hclose₂ : ∀ t, ‖γ t - φ t‖ ≤ η₂ := fun t =>
    (hγ t).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgap := hlsc γ hγp hclose₁ (ρ γ) (hρ' γ hnice hclose₂) (hpair γ hnice)
  obtain ⟨z, w, hw, hsquare⟩ := hsq γ hnice
  refine ⟨γ, hγp, hclose, z, w, ?_, hsquare⟩
  nlinarith

/-- **Theorem `mid:reduction` for the inradius** (exactly parallel to `reduction_inradius`; the
same remaining topological hypothesis `InsideStable φ`). -/
theorem reductionMid_inradius {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hst : InsideStable φ) (hρpos : 0 < inradius φ) (Nice : (ℝ → ℂ) → Prop) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hnice : ∀ γ, Nice γ → Continuous γ ∧ Function.Periodic γ 1)
    (happrox : ∀ η > 0, ∃ γ, Nice γ ∧ ∀ t, ‖γ t - φ t‖ ≤ η)
    (hsq : ∀ γ, Nice γ → ∃ z w, c * gapMid (inradius γ) γ ≤ ‖w‖ ∧ IsInscribedSquare γ z w) :
    ∃ z w, c * gapMid (inradius φ) φ ≤ ‖w‖ ∧ IsInscribedSquare φ z w := by
  refine reductionMid hc hp Nice inradius hc0 hρpos ?_ ?_ ?_ hsq
  · intro δ hδ
    obtain ⟨η, hη, h⟩ := inradius_lowerSemicontinuous hst hδ
    exact ⟨η, hη, fun γ hγ hclose => h γ (hnice γ hγ).1 (hnice γ hγ).2 hclose⟩
  · intro η hη
    obtain ⟨γ, hγ, hclose⟩ := happrox η hη
    exact ⟨γ, hγ, (hnice γ hγ).2, hclose⟩
  · intro γ hγ
    exact exists_isMidPair_inradius' (hnice γ hγ).1 (hnice γ hγ).2

/-- **Theorem `mid:reduction` with the bound `Φ = min(k ρ, g_mid)`** (Lemma `mid:Msemi`;
`k = √2` is `M`, `k = 1` is `min(ρ, g_mid)`; `Φ = g_mid` is `reductionMid_inradius`), for the
inradius, with the same topological hypothesis `InsideStable φ`.  Half-diagonals: a square of
side `S` has half-diagonal `S / √2`. -/
theorem reductionMid_min_inradius {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hst : InsideStable φ) (hρpos : 0 < inradius φ) (Nice : (ℝ → ℂ) → Prop) {c k : ℝ}
    (hc0 : 0 ≤ c) (hk : 0 ≤ k)
    (hnice : ∀ γ, Nice γ → Continuous γ ∧ Function.Periodic γ 1)
    (happrox : ∀ η > 0, ∃ γ, Nice γ ∧ ∀ t, ‖γ t - φ t‖ ≤ η)
    (hsq : ∀ γ, Nice γ → ∃ z w, c * min (k * inradius γ) (gapMid (inradius γ) γ) ≤ ‖w‖ ∧
      IsInscribedSquare γ z w) :
    ∃ z w, c * min (k * inradius φ) (gapMid (inradius φ) φ) ≤ ‖w‖ ∧
      IsInscribedSquare φ z w := by
  refine inscribedSquare_of_approx hc hp _ ?_
  intro η hη
  set ε : ℝ := η / ((c + 1) * (k + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hkε : k * ε ≤ ε * (k + 1) := by nlinarith
  have hcε : c * (ε * (k + 1)) ≤ η := by
    have : ε * (k + 1) * (c + 1) = η := by
      rw [hε]; field_simp
    nlinarith
  obtain ⟨η₁, hη₁, hlsc⟩ := gapMid_lowerSemicontinuous hc hp hρpos hεpos
  obtain ⟨η₂, hη₂, hρ'⟩ := inradius_lowerSemicontinuous hst (δ := min η₁ ε) (by positivity)
  obtain ⟨γ, hN, hγ⟩ := happrox (min η (min η₁ η₂)) (by positivity)
  have hclose : ∀ t, ‖γ t - φ t‖ ≤ η := fun t => (hγ t).trans (min_le_left _ _)
  have hclose₁ : ∀ t, ‖γ t - φ t‖ ≤ η₁ := fun t =>
    (hγ t).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hclose₂ : ∀ t, ‖γ t - φ t‖ ≤ η₂ := fun t =>
    (hγ t).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγc := (hnice γ hN).1
  have hγp := (hnice γ hN).2
  have hργ := hρ' γ hγc hγp hclose₂
  have hm1 : min η₁ ε ≤ η₁ := min_le_left _ _
  have hm2 : min η₁ ε ≤ ε := min_le_right _ _
  have hgap := hlsc γ hγp hclose₁ (inradius γ) (by linarith)
    (exists_isMidPair_inradius' hγc hγp)
  have hmin : min (k * inradius φ) (gapMid (inradius φ) φ) - ε * (k + 1) ≤
      min (k * inradius γ) (gapMid (inradius γ) γ) := by
    refine le_min ?_ ?_
    · have : k * (inradius φ - ε) ≤ k * inradius γ :=
        mul_le_mul_of_nonneg_left (by linarith) hk
      linarith [min_le_left (k * inradius φ) (gapMid (inradius φ) φ)]
    · have : ε ≤ ε * (k + 1) := by nlinarith
      linarith [min_le_right (k * inradius φ) (gapMid (inradius φ) φ)]
  obtain ⟨z, w, hw, hsquare⟩ := hsq γ hN
  refine ⟨γ, hγp, hclose, z, w, ?_, hsquare⟩
  have : c * (min (k * inradius φ) (gapMid (inradius φ) φ) - ε * (k + 1)) ≤
      c * min (k * inradius γ) (gapMid (inradius γ) γ) :=
    mul_le_mul_of_nonneg_left hmin hc0
  nlinarith

end Gap
