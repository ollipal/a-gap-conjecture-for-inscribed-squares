import Gap.Strong
import Gap.Inradius

/-!
# The midpoint gap: definitions, comparison with the reach, existence, attainment, positivity

Papers: `papers/trapezoids/gap_prelim_mid.tex` (Definition `def:mid`, Lemma `mid:basic`) and
`papers/gap/gap_c2_midgap.tex` (Definition `def:mid`, Lemmas `mid:comp`, `mid:reach`,
`mid:basic`).

For `a ≠ b` on the curve with midpoint `m = (a + b) / 2`, `reachm(a, b)` is the smaller of the
largest distances from `m` on the two arcs from `a` to `b`.  The pair is midpoint-admissible at
radius `r` iff `reachm(a, b) ≥ r`, and `g_mid,r` is the infimum of `|a - b|` over such pairs.
The model is that of `Gap/Defs.lean`: `IsMidPair r φ s t` is `IsGapPair r φ s t` with the
distance measured from `(φ s + φ t) / 2` instead of from `φ s`.
-/

open Set Metric Filter Topology

namespace Gap

/-- The parameters `s < t < s + 1` are a *midpoint pair* (midpoint-admissible pair) of `φ` for
the radius `r`: each of the parameter arcs `[s, t]` and `[t, s + 1]` contains a parameter `u`
with `r ≤ ‖φ u - (φ s + φ t) / 2‖`.  (`reachm(φ s, φ t) ≥ r`, see `isMidPair_iff_le_reachMid`.) -/
def IsMidPair (r : ℝ) (φ : ℝ → ℂ) (s t : ℝ) : Prop :=
  s < t ∧ t < s + 1 ∧ (∃ u ∈ Icc s t, r ≤ ‖φ u - (φ s + φ t) / 2‖) ∧
    ∃ u ∈ Icc t (s + 1), r ≤ ‖φ u - (φ s + φ t) / 2‖

/-- The midpoint gap `g_mid,r` of `φ` at radius `r`: the infimum of `‖φ s - φ t‖` over the
midpoint pairs.  (Mathlib convention: the infimum of the empty set is `0`; the papers use
`+∞`.) -/
noncomputable def gapMid (r : ℝ) (φ : ℝ → ℂ) : ℝ :=
  sInf {d | ∃ s t, IsMidPair r φ s t ∧ d = ‖φ s - φ t‖}

/-- The largest distance from the point `z` on the parameter arc `[a, b]`. -/
noncomputable def arcMaxC (φ : ℝ → ℂ) (z : ℂ) (a b : ℝ) : ℝ :=
  sSup ((fun u => ‖φ u - z‖) '' Icc a b)

/-- The midpoint reach `reachm(φ s, φ t)`. -/
noncomputable def reachMid (φ : ℝ → ℂ) (s t : ℝ) : ℝ :=
  min (arcMaxC φ ((φ s + φ t) / 2) s t) (arcMaxC φ ((φ s + φ t) / 2) t (s + 1))

lemma arcMax_eq_arcMaxC (φ : ℝ → ℂ) (s a b : ℝ) : arcMax φ s a b = arcMaxC φ (φ s) a b := rfl

lemma reach_eq_arcMaxC (φ : ℝ → ℂ) (s t : ℝ) :
    reach φ s t = min (arcMaxC φ (φ s) s t) (arcMaxC φ (φ s) t (s + 1)) := rfl

/-- On a nonempty parameter interval the largest distance is attained and bounds every
distance. -/
lemma arcMaxC_spec {φ : ℝ → ℂ} (hc : Continuous φ) (z : ℂ) {a b : ℝ} (hab : a ≤ b) :
    (∃ m ∈ Icc a b, arcMaxC φ z a b = ‖φ m - z‖) ∧ ∀ u ∈ Icc a b, ‖φ u - z‖ ≤ arcMaxC φ z a b := by
  have hcont : ContinuousOn (fun u => ‖φ u - z‖) (Icc a b) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hcont
  have hbdd : BddAbove ((fun u => ‖φ u - z‖) '' Icc a b) :=
    ⟨‖φ m - z‖, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have heq : arcMaxC φ z a b = ‖φ m - z‖ :=
    le_antisymm (csSup_le ⟨_, mem_image_of_mem _ hm⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
      (le_csSup hbdd (mem_image_of_mem _ hm))
  exact ⟨⟨m, hm, heq⟩, fun u hu => heq ▸ hmax hu⟩

lemma le_arcMaxC_iff {φ : ℝ → ℂ} (hc : Continuous φ) (z : ℂ) {a b r : ℝ} (hab : a ≤ b) :
    r ≤ arcMaxC φ z a b ↔ ∃ u ∈ Icc a b, r ≤ ‖φ u - z‖ := by
  obtain ⟨⟨m, hm, heq⟩, hle⟩ := arcMaxC_spec hc z hab
  constructor
  · intro h; exact ⟨m, hm, heq ▸ h⟩
  · rintro ⟨u, hu, h⟩; exact h.trans (hle u hu)

/-- For a continuous curve, `(s, t)` is a midpoint pair for `r` exactly when `s < t < s + 1` and
`r ≤ reachm(φ s, φ t)`. -/
theorem isMidPair_iff_le_reachMid {φ : ℝ → ℂ} (hc : Continuous φ) {r s t : ℝ} :
    IsMidPair r φ s t ↔ s < t ∧ t < s + 1 ∧ r ≤ reachMid φ s t := by
  unfold IsMidPair reachMid
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, le_min ((le_arcMaxC_iff hc _ h1.le).2 h3) ((le_arcMaxC_iff hc _ h2.le).2 h4)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (le_arcMaxC_iff hc _ h1.le).1 (h3.trans (min_le_left _ _)),
      (le_arcMaxC_iff hc _ h2.le).1 (h3.trans (min_le_right _ _))⟩

/-! ### Comparison with the reach (Lemma `mid:reach`; Lemma `mid:basic` (1) of paper C) -/

lemma abs_arcMaxC_sub_le {φ : ℝ → ℂ} (hc : Continuous φ) (z z' : ℂ) {a b : ℝ} (hab : a ≤ b) :
    |arcMaxC φ z a b - arcMaxC φ z' a b| ≤ ‖z - z'‖ := by
  obtain ⟨⟨m, hm, heq⟩, hle⟩ := arcMaxC_spec hc z hab
  obtain ⟨⟨m', hm', heq'⟩, hle'⟩ := arcMaxC_spec hc z' hab
  have t1 : ‖φ m - z‖ ≤ ‖φ m - z'‖ + ‖z - z'‖ := by
    calc ‖φ m - z‖ = ‖(φ m - z') - (z - z')‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have t2 : ‖φ m' - z'‖ ≤ ‖φ m' - z‖ + ‖z - z'‖ := by
    calc ‖φ m' - z'‖ = ‖(φ m' - z) + (z - z')‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [abs_sub_le_iff]
  constructor
  · rw [heq]; linarith [hle' m hm]
  · rw [heq']; linarith [hle m' hm']

lemma norm_mid_sub_left (a b : ℂ) : ‖(a + b) / 2 - a‖ = ‖a - b‖ / 2 := by
  rw [show (a + b) / 2 - a = -(a - b) / 2 by ring, norm_div, norm_neg]; norm_num

lemma norm_mid_sub_right (a b : ℂ) : ‖(a + b) / 2 - b‖ = ‖a - b‖ / 2 := by
  rw [show (a + b) / 2 - b = (a - b) / 2 by ring, norm_div]; norm_num

/-- **Lemma `mid:reach`**: `|reachm(a, b) - reach(a, b)| ≤ |a - b| / 2`. -/
theorem abs_reachMid_sub_reach_le {φ : ℝ → ℂ} (hc : Continuous φ) {s t : ℝ} (hst : s ≤ t)
    (hts : t ≤ s + 1) : |reachMid φ s t - reach φ s t| ≤ ‖φ s - φ t‖ / 2 := by
  rw [reach_eq_arcMaxC]
  unfold reachMid
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · exact (abs_arcMaxC_sub_le hc _ _ hst).trans (norm_mid_sub_left _ _).le
  · exact (abs_arcMaxC_sub_le hc _ _ hts).trans (norm_mid_sub_left _ _).le

/-- The midpoint reach does not depend on which end of the pair comes first. -/
theorem reachMid_swap {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (s t : ℝ) :
    reachMid φ t (s + 1) = reachMid φ s t := by
  have hshift : ∀ (z : ℂ) (a b : ℝ), arcMaxC φ z (a + 1) (b + 1) = arcMaxC φ z a b := by
    intro z a b
    unfold arcMaxC
    rw [← image_add_const_Icc, image_image]
    rw [show (fun x => ‖φ (x + 1) - z‖) = fun u => ‖φ u - z‖ from funext fun x => by rw [hp x]]
  unfold reachMid
  rw [hp s, add_comm (φ t) (φ s), hshift, min_comm]

/-- **Lemma `mid:reach`, second form** (`reach(b, a)` in place of `reach(a, b)`). -/
theorem abs_reachMid_sub_reach_swap_le {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {s t : ℝ} (hst : s ≤ t) (hts : t ≤ s + 1) :
    |reachMid φ s t - reach φ t (s + 1)| ≤ ‖φ s - φ t‖ / 2 := by
  have h := abs_reachMid_sub_reach_le hc (s := t) (t := s + 1) hts (by linarith)
  rwa [reachMid_swap hp, hp s, norm_sub_rev] at h

/-- **Lemma `mid:comp` (1)**: `reachm(a, b) ≥ |a - b| / 2`. -/
theorem half_le_reachMid {φ : ℝ → ℂ} (hc : Continuous φ) {s t : ℝ} (hst : s ≤ t)
    (hts : t ≤ s + 1) : ‖φ s - φ t‖ / 2 ≤ reachMid φ s t := by
  unfold reachMid
  refine le_min ((le_arcMaxC_iff hc _ hst).2 ⟨s, ⟨le_rfl, hst⟩, ?_⟩)
    ((le_arcMaxC_iff hc _ hts).2 ⟨t, ⟨le_rfl, hts⟩, ?_⟩)
  · rw [norm_sub_rev (φ s) ((φ s + φ t) / 2), norm_mid_sub_left, norm_sub_rev (φ s) (φ t)]
  · rw [norm_sub_rev (φ t) ((φ s + φ t) / 2), norm_mid_sub_right, norm_sub_rev (φ s) (φ t)]

/-- **Lemma `mid:comp` (1), pair form**: parameters `s < t < s + 1` with `|φ s - φ t| ≥ 2 r` are a
midpoint pair for `r` (both ends are at distance `|φ s - φ t| / 2` from the midpoint).  No
continuity is needed. -/
theorem isMidPair_of_two_mul_le {φ : ℝ → ℂ} {r s t : ℝ} (hst : s < t) (hts : t < s + 1)
    (h : 2 * r ≤ ‖φ s - φ t‖) : IsMidPair r φ s t := by
  refine ⟨hst, hts, ⟨s, ⟨le_rfl, hst.le⟩, ?_⟩, ⟨t, ⟨le_rfl, hts.le⟩, ?_⟩⟩
  · rw [norm_sub_rev, norm_mid_sub_left]; linarith
  · rw [norm_sub_rev, norm_mid_sub_right]; linarith

/-- **Lemma `mid:reach` at the level of pairs, first half**: an endpoint pair for `r` is a midpoint
pair for `r - d / 2`, `d = |φ s - φ t|`.  No continuity is needed. -/
theorem IsGapPair.isMidPair {φ : ℝ → ℂ} {r s t : ℝ} (h : IsGapPair r φ s t) :
    IsMidPair (r - ‖φ s - φ t‖ / 2) φ s t := by
  obtain ⟨h1, h2, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have key : ∀ x, ‖φ x - φ s‖ - ‖φ s - φ t‖ / 2 ≤ ‖φ x - (φ s + φ t) / 2‖ := by
    intro x
    have : ‖φ x - φ s‖ ≤ ‖φ x - (φ s + φ t) / 2‖ + ‖(φ s + φ t) / 2 - φ s‖ := by
      calc ‖φ x - φ s‖ = ‖(φ x - (φ s + φ t) / 2) + ((φ s + φ t) / 2 - φ s)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_mid_sub_left] at this
    linarith
  exact ⟨h1, h2, ⟨u, hu, by linarith [key u]⟩, ⟨v, hv, by linarith [key v]⟩⟩

/-- **Lemma `mid:reach` at the level of pairs, second half**: a midpoint pair for `r` is an
endpoint pair for `r - d / 2`.  No continuity is needed. -/
theorem IsMidPair.isGapPair {φ : ℝ → ℂ} {r s t : ℝ} (h : IsMidPair r φ s t) :
    IsGapPair (r - ‖φ s - φ t‖ / 2) φ s t := by
  obtain ⟨h1, h2, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have key : ∀ x, ‖φ x - (φ s + φ t) / 2‖ - ‖φ s - φ t‖ / 2 ≤ ‖φ x - φ s‖ := by
    intro x
    have : ‖φ x - (φ s + φ t) / 2‖ ≤ ‖φ x - φ s‖ + ‖φ s - (φ s + φ t) / 2‖ := by
      calc ‖φ x - (φ s + φ t) / 2‖ = ‖(φ x - φ s) + (φ s - (φ s + φ t) / 2)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (φ s), norm_mid_sub_left] at this
    linarith
  exact ⟨h1, h2, ⟨u, hu, by linarith [key u]⟩, ⟨v, hv, by linarith [key v]⟩⟩

/-! ### The infimum -/

lemma gapMid_set_bddBelow (r : ℝ) (φ : ℝ → ℂ) :
    BddBelow {d | ∃ s t, IsMidPair r φ s t ∧ d = ‖φ s - φ t‖} :=
  ⟨0, by rintro _ ⟨s, t, -, rfl⟩; exact norm_nonneg _⟩

lemma gapMid_le_of_isMidPair {r : ℝ} {φ : ℝ → ℂ} {s t : ℝ} (h : IsMidPair r φ s t) :
    gapMid r φ ≤ ‖φ s - φ t‖ :=
  csInf_le (gapMid_set_bddBelow r φ) ⟨s, t, h, rfl⟩

lemma le_gapMid {r d : ℝ} {φ : ℝ → ℂ} (hne : ∃ s t, IsMidPair r φ s t)
    (hd : ∀ s t, IsMidPair r φ s t → d ≤ ‖φ s - φ t‖) : d ≤ gapMid r φ := by
  obtain ⟨s, t, h⟩ := hne
  exact le_csInf ⟨_, s, t, h, rfl⟩ (by rintro _ ⟨s, t, h, rfl⟩; exact hd s t h)

lemma gapMid_nonneg (r : ℝ) (φ : ℝ → ℂ) : 0 ≤ gapMid r φ :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, -, rfl⟩; exact norm_nonneg _)

/-- Monotonicity in the radius, at the level of pairs. -/
theorem IsMidPair.mono {φ : ℝ → ℂ} {r r' s t : ℝ} (h : IsMidPair r' φ s t) (hr : r ≤ r') :
    IsMidPair r φ s t := by
  obtain ⟨h1, h2, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  exact ⟨h1, h2, ⟨u, hu, hr.trans hu'⟩, ⟨v, hv, hr.trans hv'⟩⟩

/-- `g_mid,σ` is nondecreasing in `σ` (as long as a pair exists at the larger radius). -/
theorem gapMid_mono {φ : ℝ → ℂ} {r r' : ℝ} (hr : r ≤ r') (hne : ∃ s t, IsMidPair r' φ s t) :
    gapMid r φ ≤ gapMid r' φ :=
  le_gapMid hne fun _ _ h => gapMid_le_of_isMidPair (h.mono hr)

/-! ### Existence and the upper bound `g_mid,r ≤ 2 r` (Lemma `mid:basic` (2)) -/

/-- If a continuous closed curve has two points at distance at least `2 r`, `r > 0`, it has a
midpoint pair for `r` at distance exactly `2 r`. -/
theorem exists_isMidPair_of_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hfar : ∃ s u, 2 * r ≤ ‖φ u - φ s‖) :
    ∃ s t, IsMidPair r φ s t ∧ ‖φ s - φ t‖ = 2 * r := by
  obtain ⟨s, t, hpair, heq⟩ := exists_isGapPair_of_far hc hp (by linarith : 0 < 2 * r) hfar
  exact ⟨s, t, isMidPair_of_two_mul_le hpair.1 hpair.2.1 heq.ge, heq⟩

/-- `g_mid,r ≤ 2 r` when the curve has two points at distance at least `2 r`. -/
theorem gapMid_le {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r : ℝ}
    (hr : 0 < r) (hfar : ∃ s u, 2 * r ≤ ‖φ u - φ s‖) : gapMid r φ ≤ 2 * r := by
  obtain ⟨s, t, h, heq⟩ := exists_isMidPair_of_far hc hp hr hfar
  exact (gapMid_le_of_isMidPair h).trans heq.le

/-- Two points at distance at least `2 σ` for every `σ ≤ ρ` (`diam ≥ 2ρ`). -/
lemma far_of_le_inradius {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {σ : ℝ}
    (hσ : σ ≤ inradius φ) : ∃ s u, 2 * σ ≤ ‖φ u - φ s‖ := by
  obtain ⟨s, u, h⟩ := exists_two_mul_inradius_le hc hp
  exact ⟨s, u, by linarith⟩

/-- **Lemma `mid:basic` (2) of paper C, upper bound**: for `0 < σ ≤ ρ` there is a midpoint pair at
radius `σ` at distance exactly `2 σ`, and `g_mid,σ ≤ 2 σ`.  In particular `g_mid ≤ 2 ρ`. -/
theorem exists_isMidPair_of_le_inradius {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ inradius φ) :
    ∃ s t, IsMidPair σ φ s t ∧ ‖φ s - φ t‖ = 2 * σ :=
  exists_isMidPair_of_far hc hp hσ (far_of_le_inradius hc hp hσρ)

theorem gapMid_le_of_le_inradius {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ inradius φ) : gapMid σ φ ≤ 2 * σ :=
  gapMid_le hc hp hσ (far_of_le_inradius hc hp hσρ)

theorem gapMid_inradius_le {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (hρ : 0 < inradius φ) : gapMid (inradius φ) φ ≤ 2 * inradius φ :=
  gapMid_le_of_le_inradius hc hp hρ le_rfl

/-- A midpoint pair exists at the radius of the inradius, for every continuous closed curve
(if `ρ = 0`, every pair is one). -/
lemma exists_isMidPair_inradius' {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    ∃ s t, IsMidPair (inradius φ) φ s t := by
  rcases (inradius_nonneg φ).eq_or_lt with h | h
  · refine ⟨0, 1 / 2, by norm_num, by norm_num, ⟨0, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, ?_⟩⟩ <;>
      rw [← h] <;> exact norm_nonneg _
  · obtain ⟨s, t, hst, -⟩ := exists_isMidPair_of_le_inradius hc hp h le_rfl
    exact ⟨s, t, hst⟩

/-! ### Attainment and positivity (Lemma `mid:basic` (2); Lemma `mid:radius` (3) of paper C) -/

/-- Normalised configurations `(s, t, u, v)`: `0 ≤ s ≤ 1`, `s ≤ u ≤ t ≤ v ≤ s + 1`, both `u` and
`v` at distance at least `a` from the midpoint of `φ s`, `φ t`, and `‖φ s - φ t‖ ≤ b`. -/
def confMid (φ : ℝ → ℂ) (a b : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.2 ∧
    x.2.2.2 ≤ x.1 + 1 ∧ a ≤ ‖φ x.2.2.1 - (φ x.1 + φ x.2.1) / 2‖ ∧
    a ≤ ‖φ x.2.2.2 - (φ x.1 + φ x.2.1) / 2‖ ∧ ‖φ x.1 - φ x.2.1‖ ≤ b}

lemma isClosed_confMid {φ : ℝ → ℂ} (hc : Continuous φ) (a b : ℝ) :
    IsClosed (confMid φ a b) := by
  unfold confMid
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_confMid {φ : ℝ → ℂ} (hc : Continuous φ) (a b : ℝ) :
    IsCompact (confMid φ a b) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)) (b := (1, 2, 2, 2)))
    (isClosed_confMid hc a b) ?_
  rintro ⟨s, t, u, v⟩ ⟨h1, h2, h3, h4, h5, h6, -, -, -⟩
  simp only at h1 h2 h3 h4 h5 h6
  refine ⟨⟨h1, ?_, ?_, ?_⟩, ⟨h2, ?_, ?_, ?_⟩⟩ <;> simp only <;> linarith

/-- A configuration of `confMid φ r b` with `r > 0` is a midpoint pair: the degenerate cases
`t = s` and `t = s + 1` have the midpoint on the curve and both arcs reduced to it. -/
lemma isMidPair_of_mem_confMid {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r b : ℝ} (hr : 0 < r)
    {s t u v : ℝ} (h : (s, t, u, v) ∈ confMid φ r b) :
    IsMidPair r φ s t ∧ ‖φ s - φ t‖ ≤ b := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only at h3 h4 h5 h6 h7 h8 h9
  have hst : s < t := by
    by_contra hcon
    have hu : u = s := le_antisymm (by linarith) h3
    have ht : t = s := le_antisymm (by linarith) (by linarith)
    rw [hu, ht, show φ s - (φ s + φ s) / 2 = 0 by ring, norm_zero] at h7
    linarith
  have hts : t < s + 1 := by
    by_contra hcon
    have hv : v = s + 1 := le_antisymm h6 (by linarith)
    have ht : t = s + 1 := le_antisymm (by linarith) (by linarith)
    rw [hv, ht, hp s, show φ s - (φ s + φ s) / 2 = 0 by ring, norm_zero] at h8
    linarith
  exact ⟨⟨hst, hts, ⟨u, ⟨h3, h4⟩, h7⟩, ⟨v, ⟨h5, h6⟩, h8⟩⟩, h9⟩

lemma mem_confMid_of_isMidPair {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {r : ℝ} {s t : ℝ}
    (h : IsMidPair r φ s t) :
    ∃ u v, (s - ⌊s⌋, t - ⌊s⌋, u, v) ∈ confMid φ r ‖φ s - φ t‖ := by
  obtain ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have hs0 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs1 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  refine ⟨u - ⌊s⌋, v - ⌊s⌋, ?_⟩
  refine ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith [hu.1],
    by simp only; linarith [hu.2], by simp only; linarith [hv.1], by simp only; linarith [hv.2],
    ?_, ?_, ?_⟩
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
    exact hu'
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp, periodic_sub_int hp]
    exact hv'
  · simp only
    rw [periodic_sub_int hp, periodic_sub_int hp]

/-- **The midpoint gap is attained**: if a continuous closed curve has a midpoint pair for
`r > 0`, some midpoint pair has distance exactly `gapMid r φ`.  Injectivity is not needed. -/
theorem exists_isMidPair_eq_gapMid {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hne : ∃ s t, IsMidPair r φ s t) :
    ∃ s t, IsMidPair r φ s t ∧ ‖φ s - φ t‖ = gapMid r φ := by
  obtain ⟨s₀, t₀, h₀⟩ := hne
  obtain ⟨u₀, v₀, hmem₀⟩ := mem_confMid_of_isMidPair hp h₀
  set b := ‖φ s₀ - φ t₀‖ with hb
  obtain ⟨⟨s, t, u, v⟩, hx, hmin⟩ := (isCompact_confMid hc r b).exists_isMinOn ⟨_, hmem₀⟩
    (f := fun x : ℝ × ℝ × ℝ × ℝ => ‖φ x.1 - φ x.2.1‖) (by fun_prop)
  obtain ⟨hpair, hle⟩ := isMidPair_of_mem_confMid hp hr hx
  refine ⟨s, t, hpair, le_antisymm ?_ (gapMid_le_of_isMidPair hpair)⟩
  refine le_gapMid ⟨s, t, hpair⟩ ?_
  intro s' t' h'
  obtain ⟨u', v', hmem'⟩ := mem_confMid_of_isMidPair hp h'
  rcases le_or_gt ‖φ s' - φ t'‖ b with hcase | hcase
  · have hmem'' : (s' - ⌊s'⌋, t' - ⌊s'⌋, u', v') ∈ confMid φ r b := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmem'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.trans hcase⟩
    have := hmin hmem''
    simp only [mem_ofPred_eq] at this
    rw [periodic_sub_int hp, periodic_sub_int hp] at this
    exact this
  · exact hle.trans hcase.le

/-- **Attainment in the paper's form**: for `0 < σ ≤ ρ` the infimum defining `g_mid,σ` is
attained. -/
theorem exists_isMidPair_eq_gapMid_of_le_inradius {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : Function.Periodic φ 1) {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ inradius φ) :
    ∃ s t, IsMidPair σ φ s t ∧ ‖φ s - φ t‖ = gapMid σ φ := by
  obtain ⟨s, t, h, -⟩ := exists_isMidPair_of_le_inradius hc hp hσ hσρ
  exact exists_isMidPair_eq_gapMid hc hp hσ ⟨s, t, h⟩

/-- **Positivity**: the midpoint gap of a Jordan curve is positive at every radius `r > 0` at
which a midpoint pair exists. -/
theorem gapMid_pos {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {r : ℝ} (hr : 0 < r)
    (hne : ∃ s t, IsMidPair r φ s t) : 0 < gapMid r φ := by
  obtain ⟨s, t, hpair, heq⟩ := exists_isMidPair_eq_gapMid hφ.1 hφ.2.1 hr hne
  rw [← heq]
  exact norm_pos_iff.2 (sub_ne_zero.2 (ne_of_isJordanParam hφ hpair.1 hpair.2.1))

/-- **Lemma `mid:basic` (2) / `mid:radius` (3), in the paper's form**: for a Jordan
parametrisation and `0 < σ ≤ ρ`: `0 < g_mid,σ ≤ 2 σ`, attained. -/
theorem gapMid_pos_le_of_le_inradius {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {σ : ℝ} (hσ : 0 < σ)
    (hσρ : σ ≤ inradius φ) : 0 < gapMid σ φ ∧ gapMid σ φ ≤ 2 * σ := by
  obtain ⟨s, t, h, -⟩ := exists_isMidPair_of_le_inradius hφ.1 hφ.2.1 hσ hσρ
  exact ⟨gapMid_pos hφ hσ ⟨s, t, h⟩, gapMid_le_of_le_inradius hφ.1 hφ.2.1 hσ hσρ⟩

end Gap
