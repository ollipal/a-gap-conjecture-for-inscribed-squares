import Gap.Basic

/-!
# Lower semicontinuity, existence, attainment and positivity of the gap
-/

open Set Metric

namespace Gap

/-- **Lower semicontinuity at the level of pairs** (draft, Lemma "semicontinuity", part 2).
Let `φ` be a continuous closed curve, `r > 0` and `ε > 0`.  There is `η > 0` such that for every
map `γ` of period 1 that is `η`-close to `φ`, and every threshold `r' ≥ r - η`, every gap pair
of `γ` for `r'` is at distance at least `gap r φ - ε`.  (`γ` need not be continuous or
injective; `φ` need not be injective.) -/
theorem gapPair_lowerSemicontinuous {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η > 0, ∀ γ : ℝ → ℂ, Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∀ r' : ℝ, r - η ≤ r' → ∀ s t, IsGapPair r' γ s t → gap r φ - ε ≤ ‖γ s - γ t‖ := by
  obtain ⟨δ, hδ, hkey⟩ := key hc hp hr (half_pos hε)
  refine ⟨min (δ / 3) (ε / 4), by positivity, ?_⟩
  intro γ hγp hγ r' hr' s t ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
  set η := min (δ / 3) (ε / 4) with hη
  have hη1 : η ≤ δ / 3 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  -- comparison of distances along `γ` and along `φ`
  have tri : ∀ x y, ‖γ x - γ y‖ ≤ ‖φ x - φ y‖ + 2 * η := fun x y => by
    calc ‖γ x - γ y‖ = ‖(φ x - φ y) + (γ x - φ x) - (γ y - φ y)‖ := by congr 1; ring
      _ ≤ ‖(φ x - φ y) + (γ x - φ x)‖ + ‖γ y - φ y‖ := norm_sub_le _ _
      _ ≤ ‖φ x - φ y‖ + ‖γ x - φ x‖ + ‖γ y - φ y‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖φ x - φ y‖ + 2 * η := by linarith [hγ x, hγ y]
  have tri' : ∀ x y, ‖φ x - φ y‖ ≤ ‖γ x - γ y‖ + 2 * η := fun x y => by
    calc ‖φ x - φ y‖ = ‖(γ x - γ y) - (γ x - φ x) + (γ y - φ y)‖ := by congr 1; ring
      _ ≤ ‖(γ x - γ y) - (γ x - φ x)‖ + ‖γ y - φ y‖ := norm_add_le _ _
      _ ≤ ‖γ x - γ y‖ + ‖γ x - φ x‖ + ‖γ y - φ y‖ := by
        gcongr; exact norm_sub_le _ _
      _ ≤ ‖γ x - γ y‖ + 2 * η := by linarith [hγ x, hγ y]
  -- normalise the parameters by an integer translation
  have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have h := hkey (s - ⌊s⌋) (t - ⌊s⌋) (u - ⌊s⌋) (v - ⌊s⌋) (by linarith) (by linarith)
    (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hv.1]) (by linarith [hv.2])
    (by rw [periodic_sub_int hp, periodic_sub_int hp]; linarith [tri u s])
    (by rw [periodic_sub_int hp, periodic_sub_int hp]; linarith [tri v s])
  rw [periodic_sub_int hp, periodic_sub_int hp] at h
  linarith [tri' s t]

/-- **Existence of gap pairs, and `g ≤ r`** (draft, Lemma "basic properties", part 2, upper
bound).  If a continuous closed curve has two points at distance at least `r > 0`, it has a gap
pair for `r` at distance exactly `r`. -/
theorem exists_isGapPair_of_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) :
    ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = r := by
  obtain ⟨s, u, hu⟩ := hfar
  -- move `u` into `[s, s + 1)`
  set u' := u - ⌊u - s⌋ with hu'
  have h0 : (⌊u - s⌋ : ℝ) ≤ u - s := Int.floor_le _
  have h1 : u - s < ⌊u - s⌋ + 1 := Int.lt_floor_add_one _
  have hφu : φ u' = φ u := periodic_sub_int hp u _
  have hsu : s ≤ u' := by linarith
  have hus : u' < s + 1 := by linarith
  -- intermediate value theorem for the distance from `φ s`
  have hcont : ContinuousOn (fun x => ‖φ x - φ s‖) (Icc s u') := by fun_prop
  have hmem : r ∈ Icc (‖φ s - φ s‖) (‖φ u' - φ s‖) := by
    rw [sub_self, norm_zero, hφu]
    exact ⟨hr.le, hu⟩
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc hsu hcont hmem
  have ht' : ‖φ t - φ s‖ = r := ht
  have hst : s < t := by
    rcases ht1.eq_or_lt with h | h
    · rw [← h, sub_self, norm_zero] at ht'
      linarith
    · exact h
  refine ⟨s, t, ⟨hst, by linarith, ⟨t, ⟨hst.le, le_rfl⟩, ht'.ge⟩,
    ⟨t, ⟨le_rfl, by linarith⟩, ht'.ge⟩⟩, ?_⟩
  rw [norm_sub_rev]
  exact ht'

/-- `g_r ≤ r` when the curve has two points at distance at least `r`. -/
theorem gap_le {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r : ℝ}
    (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) : gap r φ ≤ r := by
  obtain ⟨s, t, h, heq⟩ := exists_isGapPair_of_far hc hp hr hfar
  exact (gap_le_of_isGapPair h).trans heq.le

/-- Every gap pair gives a normalised configuration. -/
lemma mem_conf_of_isGapPair {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r : ℝ} {s t : ℝ}
    (h : IsGapPair r φ s t) :
    ∃ u v, (s - ⌊s⌋, t - ⌊s⌋, u, v) ∈ conf φ r ‖φ s - φ t‖ := by
  obtain ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  refine ⟨u - ⌊s⌋, v - ⌊s⌋, ?_⟩
  refine ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith [hu.1],
    by simp only; linarith [hu.2], by simp only; linarith [hv.1], by simp only; linarith [hv.2],
    ?_, ?_, ?_⟩
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp]
    exact hu'
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp]
    exact hv'
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp]

/-- **The gap is attained** (draft, Lemma "basic properties", part 2): if a continuous closed
curve has a gap pair for `r > 0`, some gap pair has distance exactly `gap r φ`. -/
theorem exists_isGapPair_eq_gap {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hne : ∃ s t, IsGapPair r φ s t) :
    ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = gap r φ := by
  obtain ⟨s₀, t₀, h₀⟩ := hne
  obtain ⟨u₀, v₀, hmem₀⟩ := mem_conf_of_isGapPair hp h₀
  set b := ‖φ s₀ - φ t₀‖ with hb
  obtain ⟨⟨s, t, u, v⟩, hx, hmin⟩ := (isCompact_conf hc r b).exists_isMinOn ⟨_, hmem₀⟩
    (f := fun x : ℝ × ℝ × ℝ × ℝ => ‖φ x.1 - φ x.2.1‖) (by fun_prop)
  obtain ⟨hpair, hle⟩ := isGapPair_of_mem_conf hp hr hx
  refine ⟨s, t, hpair, le_antisymm ?_ (gap_le_of_isGapPair hpair)⟩
  refine le_gap ⟨s, t, hpair⟩ ?_
  intro s' t' h'
  obtain ⟨u', v', hmem'⟩ := mem_conf_of_isGapPair hp h'
  rcases le_or_gt ‖φ s' - φ t'‖ b with hcase | hcase
  · have hmem'' : (s' - ⌊s'⌋, t' - ⌊s'⌋, u', v') ∈ conf φ r b := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmem'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.trans hcase⟩
    have := hmin hmem''
    simp only [mem_ofPred_eq] at this
    rw [periodic_sub_int hp, periodic_sub_int hp] at this
    exact this
  · exact hle.trans hcase.le

/-- A Jordan curve does not have `φ s = φ t` for `s < t < s + 1`. -/
lemma ne_of_isJordanParam {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {s t : ℝ} (hst : s < t)
    (hts : t < s + 1) : φ s ≠ φ t := by
  obtain ⟨-, hp, hinj⟩ := hφ
  intro h
  have hfr : ∀ x, φ (Int.fract x) = φ x := fun x => by
    rw [← Int.self_sub_floor, periodic_sub_int hp]
  rw [← hfr s, ← hfr t] at h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h)
  have h3 : (z : ℝ) < 0 := by linarith
  have h4 : (-1 : ℝ) < z := by linarith
  have h5 : z < 0 := by exact_mod_cast h3
  have h6 : -1 < z := by exact_mod_cast h4
  omega

/-- **The gap of a Jordan curve is positive** (draft, Lemma "basic properties", part 2,
positivity), for every threshold `r > 0` for which a gap pair exists. -/
theorem gap_pos {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r : ℝ} (hr : 0 < r)
    (hne : ∃ s t, IsGapPair r φ s t) : 0 < gap r φ := by
  obtain ⟨s, t, hpair, heq⟩ := exists_isGapPair_eq_gap hφ.1 hφ.2.1 hr hne
  rw [← heq]
  exact norm_pos_iff.2 (sub_ne_zero.2 (ne_of_isJordanParam hφ hpair.1 hpair.2.1))

/-- Lower semicontinuity of the gap itself: maps of period 1 close to `φ`, with thresholds close
to `r`, that have a gap pair, have gap at least `gap r φ - ε`. -/
theorem gap_lowerSemicontinuous {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η > 0, ∀ γ : ℝ → ℂ, Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      ∀ r' : ℝ, r - η ≤ r' → (∃ s t, IsGapPair r' γ s t) → gap r φ - ε ≤ gap r' γ := by
  obtain ⟨η, hη, h⟩ := gapPair_lowerSemicontinuous hc hp hr hε
  exact ⟨η, hη, fun γ hγp hγ r' hr' hne => le_gap hne (h γ hγp hγ r' hr')⟩

end Gap
