import Gap.SpiralV

/-!
# Lemma VG: the Fubini-type lemma for a pair `(q, h)`, weakly decreasing `g`; exponent `1/20`

Notes: `drafts/monotone-spirals-rectangles.md`, Section 5 (Lemma VG), Section 6 ("Squares"),
Section 8 (Theorem M for weakly decreasing `g`), confirmed in `referee-spiral-extensions.md`
1.5, 1.6.

For non-increasing `g` the note defines `Λ_q(θ) = max{L ≥ 0 : g(θ+L) ≥ g(θ)/q}` and
`Λ⁻_h(θ) = θ - max{u ≤ θ : g(u) ≥ h g(θ)}`.  Without maxima, `Λ_q(θ) < Λ⁻_h(θ) + C` says:
for all `a ≥ θ` with `g a ≥ g θ / q` and all `b ∈ [θ₀, θ]` with `g b ≥ h g θ`,
`a - θ < θ - b + C` (the largest `a` and the largest `b` are the binding ones).  This is the
hypothesis `hwin` below; it is vacuous where no such `b` exists, which is harmless.

The proof is the geometric-series argument of `integrableOn_rpow_of_window` (`Gap/SpiralV`),
with the factor `2` replaced by `h` and strict monotonicity replaced by monotonicity: the level
times `T k` are any points with `g (T k) = G / r^k`; distinct levels force `T` to be increasing
even when `g` has flat stretches.  The push-forward measure of the note is not needed.
-/

open Set Filter Topology MeasureTheory Finset

namespace Gap

/-- The choice of the fineness `N` for a pair `(q, h)`. -/
lemma exists_fine_h {q h c : ℝ} (hq : 1 < q) (hh : 0 < h) (hqc : 2 < q ^ c + h ^ (-c)) :
    ∃ N : ℕ, 0 < N ∧ (2 - q ^ c) * (h ^ c * q ^ (c / N)) < 1 := by
  have h1 : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have h2 : Tendsto (fun N : ℕ => q ^ (c / (N : ℝ))) atTop (𝓝 1) := by
    have := ((Real.continuousAt_const_rpow (a := q) (b := 0) (by linarith)).tendsto).comp h1
    rwa [Real.rpow_zero] at this
  have h3 : Tendsto (fun N : ℕ => (2 - q ^ c) * (h ^ c * q ^ (c / (N : ℝ)))) atTop
      (𝓝 ((2 - q ^ c) * (h ^ c * 1))) := (h2.const_mul _).const_mul _
  have h4 : (2 - q ^ c) * (h ^ c * 1) < 1 := by
    have e : h ^ c * h ^ (-c) = 1 := by
      rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
    have hp : 0 < h ^ c := Real.rpow_pos_of_pos hh c
    nlinarith
  obtain ⟨N, hN⟩ := ((h3.eventually (gt_mem_nhds h4)).and (eventually_ge_atTop 1)).exists
  exact ⟨N, by have := hN.2; omega, hN.1⟩

/-- **Lemma VG** (`monotone-spirals-rectangles.md`, Section 5).  Let `g` be positive, continuous
and non-increasing on `[θ₀, ∞)` with `g → 0`; let `q, h > 1`, `c > 0` with
`q^c + h^(-c) > 2`, and `C ≥ 0`.  Suppose that from `Θ₁` on, `Λ_q(θ) < Λ⁻_h(θ) + C` in the
inequality form: for every `θ ≥ max(Θ₁, θ₀)`, every `a ≥ θ` with `g a ≥ g θ / q` and every
`b ∈ [θ₀, θ]` with `g b ≥ h g θ`, `a - θ < (θ - b) + C`.  Then `g^c` is integrable on `[θ₀, ∞)`. -/
theorem integrableOn_rpow_of_window_h {g : ℝ → ℝ} {θ₀ q h c C Θ₁ : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : AntitoneOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 1 < q) (hh : 1 < h) (hc : 0 < c) (hqc : 2 < q ^ c + h ^ (-c)) (hC : 0 ≤ C)
    (hwin : ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ ≤ a → θ₀ ≤ b → b ≤ θ → g θ / q ≤ g a →
      h * g θ ≤ g b → a - θ < θ - b + C) :
    IntegrableOn (fun θ => g θ ^ c) (Ici θ₀) := by
  obtain ⟨N, hN, hfine⟩ := exists_fine_h hq (by linarith) hqc
  have hN0 : N ≠ 0 := hN.ne'
  set r : ℝ := q ^ ((N : ℝ)⁻¹) with hr
  have hr1 : 1 < r := Real.one_lt_rpow hq (inv_pos.2 (by exact_mod_cast hN))
  have hr0 : 0 < r := by linarith
  have hrN : r ^ N = q := Real.rpow_inv_natCast_pow (by linarith) hN0
  have hex : ∃ M : ℕ, h ≤ r ^ M := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt h hr1
    exact ⟨n, hn.le⟩
  classical
  set M := Nat.find hex with hMdef
  have hM2 : h ≤ r ^ M := Nat.find_spec hex
  have hM0 : M ≠ 0 := by
    intro h0
    have := hM2
    rw [h0, pow_zero] at this
    linarith
  have hMlt : r ^ M < h * r := by
    have hm := Nat.find_min hex (show M - 1 < M by omega)
    push Not at hm
    have e : r ^ M = r ^ (M - 1) * r := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    nlinarith
  -- the level times
  set θs := max Θ₁ θ₀ with hθs
  have hθs0 : θ₀ ≤ θs := le_max_right _ _
  have hθs1 : Θ₁ ≤ θs := le_max_left _ _
  have hdom : ∀ x, θs ≤ x → x ∈ Ici θ₀ := fun x hx => mem_Ici.2 (hθs0.trans hx)
  set G := g θs with hG
  have hGpos : 0 < G := hpos θs (mem_Ici.2 hθs0)
  have hlev : ∀ k : ℕ, ∃ θ, θs ≤ θ ∧ g θ = G / r ^ k := by
    intro k
    have hv : 0 < G / r ^ k := div_pos hGpos (pow_pos hr0 k)
    have hvle : G / r ^ k ≤ G := div_le_self hGpos.le (one_le_pow₀ hr1.le)
    obtain ⟨X, hX1, hX2⟩ := ((hlim.eventually (gt_mem_nhds hv)).and
      (eventually_ge_atTop θs)).exists
    have hsub : Icc θs X ⊆ Ici θ₀ := fun y hy => hdom y hy.1
    obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc' hX2 (hcont.mono hsub) ⟨hX1.le, hvle⟩
    exact ⟨θ, hθ.1, heq⟩
  choose T hT1 hT2 using hlev
  have hTdom : ∀ k, T k ∈ Ici θ₀ := fun k => hdom _ (hT1 k)
  have hTmono : ∀ j k, j ≤ k → T j ≤ T k := by
    intro j k hjk
    rcases eq_or_lt_of_le hjk with e | hlt
    · rw [e]
    by_contra hcon
    push Not at hcon
    have h1 := hanti (hTdom k) (hTdom j) hcon.le
    rw [hT2, hT2] at h1
    have h2 : G / r ^ k < G / r ^ j :=
      div_lt_div_of_pos_left hGpos (pow_pos hr0 j) (pow_lt_pow_right₀ hr1 hlt)
    linarith
  -- the window inequality for the lengths
  set x : ℕ → ℝ := fun k => T (k + 1) - T k with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k => by
    simp only [hx]; linarith [hTmono k (k + 1) (by omega)]
  have htele : ∀ a n, ∑ i ∈ range n, x (a + i) = T (a + n) - T a := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp only [hx]
      rw [show a + (n + 1) = a + n + 1 by omega]
      ring
  have hwin' : ∀ k, ∑ i ∈ range N, x (k + M + i) ≤ ∑ i ∈ range M, x (k + i) + C := by
    intro k
    rw [htele, htele]
    set θ := T (k + M) with hθ
    have hθ0 : θ₀ ≤ θ := hTdom _
    have hθ1 : Θ₁ ≤ θ := hθs1.trans (hT1 _)
    have hgθ : 0 < g θ := hpos θ (hTdom _)
    have ha : g (T (k + M + N)) = g θ / q := by
      rw [hθ, hT2, hT2, pow_add, hrN, div_div]
    have hk : g (T k) = g θ * r ^ M := by
      rw [hθ, hT2, hT2, pow_add]
      field_simp
    have hkM : T k ≤ θ := hTmono _ _ (by omega)
    have hsub : Icc (T k) θ ⊆ Ici θ₀ := fun y hy => mem_Ici.2 ((hTdom k).out.trans hy.1)
    obtain ⟨b, hb, hgb⟩ := intermediate_value_Icc' hkM (hcont.mono hsub)
      (show h * g θ ∈ Icc (g θ) (g (T k)) from ⟨by nlinarith, by rw [hk]; nlinarith⟩)
    have := hwin θ hθ0 hθ1 (T (k + M + N)) b (hTmono _ _ (by omega))
      ((hTdom k).out.trans hb.1) hb.2 ha.ge hgb.ge
    linarith [hb.1]
  -- the weights
  set u : ℝ := r ^ c with hu
  have hu1 : 1 < u := Real.one_lt_rpow hr1 hc
  have hu0 : 0 < u := by linarith
  set ρ : ℝ := u⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.2 hu0
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hu1
  have hpowc : ∀ n : ℕ, u ^ n = (r ^ n) ^ c := by
    intro n
    rw [hu, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast_mul hr0.le, mul_comm]
  have huN : u ^ N = q ^ c := by rw [hpowc, hrN]
  have huc : u = q ^ (c / N) := by
    rw [hu, hr, ← Real.rpow_mul (by linarith), inv_mul_eq_div]
  have hAB : ∑ i ∈ range M, ρ⁻¹ ^ i < ∑ i ∈ range N, ρ⁻¹ ^ (M + i) := by
    rw [hρ, inv_inv]
    simp_rw [pow_add]
    rw [← mul_sum, geom_sum_eq hu1.ne', geom_sum_eq hu1.ne', huN, mul_div_assoc',
      div_lt_div_iff_of_pos_right (by linarith)]
    have hM' : u ^ M < h ^ c * q ^ (c / N) := by
      rw [hpowc, ← huc, hu, ← Real.mul_rpow (by linarith) hr0.le]
      exact Real.rpow_lt_rpow (pow_nonneg hr0.le M) hMlt hc
    have huM : 0 < u ^ M := pow_pos hu0 M
    rcases le_or_gt (2 - q ^ c) 0 with h' | h'
    · nlinarith
    · nlinarith
  have hsum := summable_of_window hx0 hρ0 hρ1 hC hwin' hAB
  -- `T k → ∞`
  have hTtend : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun X => ?_
    set Y := max X θs
    have hY : 0 < g Y := hpos Y (hdom Y (le_max_right _ _))
    have hv : Tendsto (fun k : ℕ => G / r ^ k) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hr0.le)
        (inv_lt_one_of_one_lt₀ hr1)).const_mul G
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      rw [inv_pow, div_eq_mul_inv]
    filter_upwards [hv.eventually (gt_mem_nhds hY)] with k hk
    by_contra hlt
    push Not at hlt
    have hlt' : T k ≤ Y := (lt_of_lt_of_le hlt (le_max_left _ _)).le
    have := hanti (hTdom k) (hdom Y (le_max_right _ _)) hlt'
    rw [hT2] at this
    linarith
  -- the integral bound
  have hfc : ContinuousOn (fun θ => g θ ^ c) (Ici θ₀) :=
    hcont.rpow_const fun y hy => Or.inl (hpos y hy).ne'
  have hfcn : ContinuousOn (fun θ => ‖g θ ^ c‖) (Ici θ₀) := hfc.norm
  have hsubI : ∀ a b, θ₀ ≤ a → θ₀ ≤ b → uIcc a b ⊆ Ici θ₀ := by
    intro a b ha hb y hy
    exact mem_Ici.2 ((le_min ha hb).trans hy.1)
  have hpiece : ∀ k, ∫ y in T k..T (k + 1), ‖g y ^ c‖ ≤ x k * (G ^ c * ρ ^ k) := by
    intro k
    have hle : T k ≤ T (k + 1) := hTmono _ _ (by omega)
    have hgk : g (T k) ^ c = G ^ c * ρ ^ k := by
      rw [hT2, Real.div_rpow hGpos.le (pow_nonneg hr0.le k), ← hpowc, hρ, inv_pow,
        div_eq_mul_inv]
    calc ∫ y in T k..T (k + 1), ‖g y ^ c‖ ≤ ∫ _ in T k..T (k + 1), g (T k) ^ c := by
          refine intervalIntegral.integral_mono_on hle
            ((hfcn.mono (hsubI _ _ (hTdom k) (hTdom _))).intervalIntegrable)
            intervalIntegrable_const fun y hy => ?_
          have hyd : y ∈ Ici θ₀ := mem_Ici.2 ((hTdom k).out.trans hy.1)
          have hgy : 0 < g y := hpos y hyd
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hgy.le c)]
          exact Real.rpow_le_rpow hgy.le (hanti (hTdom k) hyd hy.1) hc.le
      _ = x k * (G ^ c * ρ ^ k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hgk]
  have hbound : ∀ K, ∫ y in T 0..T K, ‖g y ^ c‖ ≤ G ^ c * ∑' k, ρ ^ k * x k := by
    intro K
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
      (hfcn.mono (hsubI _ _ (hTdom k) (hTdom _))).intervalIntegrable)]
    calc ∑ k ∈ range K, ∫ y in T k..T (k + 1), ‖g y ^ c‖
        ≤ ∑ k ∈ range K, G ^ c * (ρ ^ k * x k) :=
          sum_le_sum fun k _ => (hpiece k).trans (le_of_eq (by ring))
      _ = G ^ c * ∑ k ∈ range K, ρ ^ k * x k := by rw [mul_sum]
      _ ≤ G ^ c * ∑' k, ρ ^ k * x k := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hGpos.le c)
          exact hsum.sum_le_tsum _ fun k _ => mul_nonneg (pow_nonneg hρ0.le k) (hx0 k)
  have hIoi : IntegrableOn (fun θ => g θ ^ c) (Ioi (T 0)) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded _ (T 0)
      (fun K => ((hfc.mono fun y hy => mem_Ici.2 ((hTdom 0).out.trans hy.1)).integrableOn_Icc
        (a := T 0) (b := T K)).mono_set Ioc_subset_Icc_self)
      hTtend (Eventually.of_forall hbound)
  have hIcc : IntegrableOn (fun θ => g θ ^ c) (Icc θ₀ (T 0)) :=
    (hfc.mono fun y hy => mem_Ici.2 hy.1).integrableOn_Icc
  refine (hIcc.union hIoi).mono_set fun y hy => ?_
  rcases le_or_gt y (T 0) with h' | h'
  · exact Or.inl ⟨hy, h'⟩
  · exact Or.inr h'

/-- For any continuous `g` (strictly decreasing in the application), the equality form of the window hypothesis (the one of
`integrableOn_rpow_of_window`, levels attained exactly) implies the inequality form of
`integrableOn_rpow_of_window_h`. -/
lemma window_le_of_window_eq {g : ℝ → ℝ} {θ₀ q h C Θ₁ : ℝ}
    (hcont : ContinuousOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0)) (hq : 1 < q) (hh : 1 < h)
    (hwin : ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ₀ ≤ a → θ₀ ≤ b → g a = g θ / q →
      g b = h * g θ → a - θ < θ - b + C) :
    ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ ≤ a → θ₀ ≤ b → b ≤ θ → g θ / q ≤ g a →
      h * g θ ≤ g b → a - θ < θ - b + C := by
  intro θ h0 h1 a b hθa hb hbθ hga hgb
  have hgθ : 0 < g θ := hpos θ h0
  -- `a' ≥ a` with `g a' = g θ / q`
  have hv : 0 < g θ / q := div_pos hgθ (by linarith)
  obtain ⟨X, hX1, hX2⟩ := ((hlim.eventually (gt_mem_nhds hv)).and
    (eventually_ge_atTop a)).exists
  have hsubA : Icc a X ⊆ Ici θ₀ := fun y hy => mem_Ici.2 (h0.trans (hθa.trans hy.1))
  obtain ⟨a', ha', hga'⟩ := intermediate_value_Icc' hX2 (hcont.mono hsubA) ⟨hX1.le, hga⟩
  -- `b' ∈ [b, θ]` with `g b' = h g θ`
  have hsubB : Icc b θ ⊆ Ici θ₀ := fun y hy => mem_Ici.2 (hb.trans hy.1)
  obtain ⟨b', hb', hgb'⟩ := intermediate_value_Icc' hbθ (hcont.mono hsubB)
    ⟨by nlinarith, hgb⟩
  have := hwin θ h0 h1 a' b' (h0.trans (hθa.trans ha'.1)) (hb.trans hb'.1) hga' hgb'
  linarith [ha'.1, hb'.1]

/-- The old Lemma `sp:Vlem` (`h = 2`, strictly decreasing `g`) is the special case `h = 2` of
`integrableOn_rpow_of_window_h`. -/
theorem integrableOn_rpow_of_window_of_h {g : ℝ → ℝ} {θ₀ q c C Θ₁ : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : StrictAntiOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 1 < q) (hc : 0 < c) (hqc : 2 < q ^ c + (2 : ℝ) ^ (-c)) (hC : 0 ≤ C)
    (hwin : ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ₀ ≤ a → θ₀ ≤ b → g a = g θ / q →
      g b = 2 * g θ → a - θ < θ - b + C) :
    IntegrableOn (fun θ => g θ ^ c) (Ici θ₀) :=
  integrableOn_rpow_of_window_h hcont (hanti.antitoneOn) hpos hlim hq one_lt_two hc hqc hC
    (window_le_of_window_eq hcont hpos hlim hq one_lt_two hwin)

/-- **Lemma VG, "in particular"** (the form used in Theorem MR): if `∫ g^c = ∞`, `g`
non-increasing, `q, h > 1`, `q^c + h^(-c) > 2`, then for every `C ≥ 0` and `Θ₁` there are
`θ ≥ Θ₁`, `a ≥ θ` with `g a ≥ g θ / q` and `u ∈ [θ₀, θ]` with `g u = h g θ` and
`a - θ ≥ (θ - u) + C`: this is (W1), (W2) of Proposition WR with `L = a - θ`, `P = θ - u`. -/
theorem exists_long_flat_h {g : ℝ → ℝ} {θ₀ q h c : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : AntitoneOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 1 < q) (hh : 1 < h) (hc : 0 < c) (hqc : 2 < q ^ c + h ^ (-c))
    (hdiv : ¬ IntegrableOn (fun θ => g θ ^ c) (Ici θ₀)) (C Θ₁ : ℝ) (hC : 0 ≤ C) :
    ∃ θ, θ₀ ≤ θ ∧ Θ₁ ≤ θ ∧ ∃ a u, θ ≤ a ∧ θ₀ ≤ u ∧ u ≤ θ ∧ g θ / q ≤ g a ∧
      g u = h * g θ ∧ θ - u + C ≤ a - θ := by
  by_contra hcon
  push Not at hcon
  refine hdiv (integrableOn_rpow_of_window_h (Θ₁ := Θ₁) hcont hanti hpos hlim hq hh hc hqc hC ?_)
  intro θ h0 h1 a b hθa hb hbθ hga hgb
  have hgθ : 0 < g θ := hpos θ h0
  have hsubB : Icc b θ ⊆ Ici θ₀ := fun y hy => mem_Ici.2 (hb.trans hy.1)
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' hbθ (hcont.mono hsubB) ⟨by nlinarith, hgb⟩
  have := hcon θ h0 h1 a u hθa (hb.trans hu.1) hu.2 hga hgu
  linarith [hu.1]

/-! ### Convexity in `c` and the exponent `1/20` -/

/-- For `q, h > 0`, `c ↦ q^c + h^(-c) - 2` is convex and vanishes at `0`; so positivity at
`c₁ > 0` gives positivity for every `c ≥ c₁`. -/
theorem rpow_add_rpow_neg_gt_of_ge {q h c₁ c : ℝ} (hq : 0 < q) (hh : 0 < h) (hc₁ : 0 < c₁)
    (h₁ : 2 < q ^ c₁ + h ^ (-c₁)) (hc : c₁ ≤ c) : 2 < q ^ c + h ^ (-c) := by
  have hc0 : 0 < c := by linarith
  set L := Real.log q
  set l := Real.log h
  have e1 : ∀ t : ℝ, q ^ t = Real.exp (L * t) := fun t => Real.rpow_def_of_pos hq t
  have e2 : ∀ t : ℝ, h ^ (-t) = Real.exp (-l * t) := fun t => by
    rw [Real.rpow_def_of_pos hh]; congr 1; ring
  set lam := c₁ / c with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hc0]; exact hc
  have hcv : ∀ K : ℝ, Real.exp (K * c₁) ≤ (1 - lam) + lam * Real.exp (K * c) := by
    intro K
    have := convexOn_exp.2 (mem_univ 0) (mem_univ (K * c)) (by linarith : 0 ≤ 1 - lam) hlam0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    have e : lam * (K * c) = K * c₁ := by rw [hlam]; field_simp
    rwa [e] at this
  have hA := hcv L
  have hB := hcv (-l)
  rw [e1, e2] at h₁
  rw [e1, e2]
  have hlampos : 0 < lam := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- `(48/25)^(1/20) ≥ 1.03315`. -/
lemma rpow_twentieth_48_25 : (1.03315 : ℝ) ≤ (48 / 25 : ℝ) ^ ((1 : ℝ) / 20) := by
  have h : (1.03315 : ℝ) = ((1.03315 : ℝ) ^ (20 : ℕ)) ^ (((20 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
  rw [h, show ((1 : ℝ) / 20) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- `1.961^(-1/20) ≥ 0.96688`. -/
lemma rpow_neg_twentieth_1961 : (0.96688 : ℝ) ≤ (1961 / 1000 : ℝ) ^ (-((1 : ℝ) / 20)) := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
  have h : (0.96688 : ℝ) = ((0.96688 : ℝ) ^ (20 : ℕ)) ^ (((20 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
  rw [h, show ((1 : ℝ) / 20) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- **The exponent `1/20`** (`monotone-spirals-rectangles.md`, Section 6, "Squares"):
`1.92^(1/20) + 1.961^(-1/20) > 2.00002`, and hence `> 2` for every `c ≥ 1/20`. -/
theorem phi_twentieth_pos :
    (2.00002 : ℝ) < (48 / 25 : ℝ) ^ ((1 : ℝ) / 20) + (1961 / 1000 : ℝ) ^ (-((1 : ℝ) / 20)) := by
  linarith [rpow_twentieth_48_25, rpow_neg_twentieth_1961]

theorem phi_pos_of_ge_twentieth {c : ℝ} (hc : 1 / 20 ≤ c) :
    2 < (48 / 25 : ℝ) ^ c + (1961 / 1000 : ℝ) ^ (-c) :=
  rpow_add_rpow_neg_gt_of_ge (by norm_num) (by norm_num) (by norm_num)
    (by linarith [phi_twentieth_pos]) hc

/-- The triple `(q, h, δ₀) = (48/25, 1961/1000, 1/25)` is admissible at `φ = π/2`
(`S = C = 1/√2`, `x = q^(-1/2) = √(25/48)`): (P1) `(S - C x)² = (1 - x)²/2 < δ₀`,
(P2) `1 + δ₀ < 2/q`, (P3) `h + δ₀ > 2`. -/
theorem admissible_square_triple :
    (1 - Real.sqrt (25 / 48)) ^ 2 / 2 < (1 / 25 : ℝ) ∧ (1 : ℝ) + 1 / 25 < 2 / (48 / 25) ∧
      (2 : ℝ) < 1961 / 1000 + 1 / 25 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have := spW_ineq_cliff.1
  linarith

/-- **Theorem M with exponent `1/20`, the step from Lemma VG, weakly decreasing `g`**: for
`c ≥ 1/20`, if `∫ g^c = ∞` then for every `Θ₁` there are `θ ≥ Θ₁`, `a ≥ θ` with
`g a ≥ (25/48) g θ` and `u ∈ [θ₀, θ]` with `g u = 1.961 g θ` and `a - θ ≥ (θ - u) + 5π`
(the flat length `19π/4 + φ/2` of Proposition WR at `φ = π/2`). -/
theorem thmM_long_flat_twentieth {g : ℝ → ℝ} {θ₀ c : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : AntitoneOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0)) (hc : 1 / 20 ≤ c)
    (hdiv : ¬ IntegrableOn (fun θ => g θ ^ c) (Ici θ₀)) (Θ₁ : ℝ) :
    ∃ θ, θ₀ ≤ θ ∧ Θ₁ ≤ θ ∧ ∃ a u, θ ≤ a ∧ θ₀ ≤ u ∧ u ≤ θ ∧ g θ / (48 / 25) ≤ g a ∧
      g u = 1961 / 1000 * g θ ∧ θ - u + 5 * Real.pi ≤ a - θ :=
  exists_long_flat_h hcont hanti hpos hlim (by norm_num) (by norm_num) (by linarith)
    (phi_pos_of_ge_twentieth hc) hdiv (5 * Real.pi) Θ₁ (by positivity)

end Gap
