import Mathlib

/-!
# Lemma `sp:Vlem` (divergence forces long flat stretches) and the numerical facts of Theorem M

Paper: `papers/spirals/sp_monotone.tex`, Subsections "Divergence forces long flat stretches" and
"Proof of Theorem M"; Proposition `sp:W`, Remark `sp:Wrem`, Lemmas `sp:Vlem`, `sp:phi10`.

`g` is positive, continuous and strictly decreasing on `[θ₀, ∞)` with `g → 0`.  The forward
`q`-time `Λ_q(θ)` is defined by `g(θ + Λ_q(θ)) = g(θ)/q`, the backward halving time `Λ⁻(θ)` by
`g(θ - Λ⁻(θ)) = 2 g(θ)`.  Both are unique (strict monotonicity), so the hypothesis
"`Λ_q(θ) < Λ⁻(θ) + C` for all `θ ≥ Θ₁`" is stated without inverse functions: for every
`θ ≥ Θ₁` and all `a`, `b ≥ θ₀` with `g a = g θ / q` and `g b = 2 g θ`, `a - θ < (θ - b) + C`.

The proof is NOT the paper's Fubini argument: it is a geometric-series comparison along level
times.  The levels `g(θ*) / r^k` with `r = q^(1/N)` give times `θ_k`; the hypothesis becomes a
window inequality for the lengths `x_k = θ_{k+1} - θ_k`, and a weighted summation of it
(`summable_of_window`) bounds `∑ x_k r^(-ck)`, which dominates the integral.  The condition
`q^c + 2^(-c) > 2` enters as: for `N` large, `q^c + 2^(-c) q^(-c/N) > 2`.
-/

open Set Filter Topology MeasureTheory Finset

namespace Gap

/-! ### The weighted window inequality for sequences -/

/-- If `x ≥ 0` satisfies the window inequality
`x(k+M) + … + x(k+M+N-1) ≤ x(k) + … + x(k+M-1) + C` for every `k`, and the weights `ρ^k`
(`0 < ρ < 1`) satisfy `∑_{i<M} ρ^{-i} < ∑_{i<N} ρ^{-(M+i)}`, then `∑ ρ^k x_k < ∞`. -/
theorem summable_of_window {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {ρ C : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C) {N M : ℕ}
    (hwin : ∀ k, ∑ i ∈ range N, x (k + M + i) ≤ ∑ i ∈ range M, x (k + i) + C)
    (hAB : ∑ i ∈ range M, ρ⁻¹ ^ i < ∑ i ∈ range N, ρ⁻¹ ^ (M + i)) :
    Summable fun k => ρ ^ k * x k := by
  set P : ℕ → ℝ := fun n => ∑ j ∈ range n, ρ ^ j * x j with hP
  have hterm : ∀ j, 0 ≤ ρ ^ j * x j := fun j => mul_nonneg (pow_nonneg hρ0.le _) (hx j)
  have hPmono : Monotone P := fun m n hmn =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hmn) (fun j _ _ => hterm j)
  have hP0 : ∀ n, 0 ≤ P n := fun n => sum_nonneg fun j _ => hterm j
  have hρne : ρ ≠ 0 := hρ0.ne'
  -- shifted weighted sums
  have hshift : ∀ a K, ∑ k ∈ range K, ρ ^ k * x (k + a) = ρ⁻¹ ^ a * (P (a + K) - P a) := by
    intro a K
    have h := sum_range_add (fun j => ρ ^ j * x j) a K
    simp only [hP] at h ⊢
    rw [h, add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [add_comm k a, pow_add, inv_pow]
    field_simp
  set Q : ℕ → ℝ := fun K => P (K + M) with hQ
  set A : ℝ := ∑ i ∈ range N, ρ⁻¹ ^ (M + i) with hA
  set B : ℝ := ∑ i ∈ range M, ρ⁻¹ ^ i with hB
  set E : ℝ := P (M + N) with hE
  have hgeom : ∀ K, ∑ k ∈ range K, ρ ^ k ≤ 1 / (1 - ρ) := by
    intro K
    rw [geom_sum_eq hρ1.ne]
    have h1 : (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) := by
      have : ρ - 1 ≠ 0 := by linarith
      have : 1 - ρ ≠ 0 := by linarith
      field_simp
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le K]) (by linarith)
  have hmain : ∀ K, A * (Q K - E) ≤ B * Q K + C / (1 - ρ) := by
    intro K
    have hsum := sum_le_sum (s := range K) fun k _ =>
      mul_le_mul_of_nonneg_left (hwin k) (pow_nonneg hρ0.le k)
    -- left side
    have hL : ∑ k ∈ range K, ρ ^ k * ∑ i ∈ range N, x (k + M + i) =
        ∑ i ∈ range N, ρ⁻¹ ^ (M + i) * (P (M + i + K) - P (M + i)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← hshift]
      refine sum_congr rfl fun k _ => ?_
      rw [add_assoc]
    have hL' : A * (Q K - E) ≤
        ∑ i ∈ range N, ρ⁻¹ ^ (M + i) * (P (M + i + K) - P (M + i)) := by
      rw [hA, sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hi' : i < N := mem_range.1 hi
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hρ0.le) _)
      have h1 : P (K + M) ≤ P (M + i + K) := hPmono (by omega)
      have h2 : P (M + i) ≤ P (M + N) := hPmono (by omega)
      simp only [hQ, hE]
      linarith
    -- right side
    have hR : ∑ k ∈ range K, ρ ^ k * (∑ i ∈ range M, x (k + i) + C) =
        ∑ i ∈ range M, ρ⁻¹ ^ i * (P (i + K) - P i) + C * ∑ k ∈ range K, ρ ^ k := by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [← hshift]
      · exact sum_congr rfl fun k _ => mul_comm _ _
    have hR' : ∑ i ∈ range M, ρ⁻¹ ^ i * (P (i + K) - P i) + C * ∑ k ∈ range K, ρ ^ k ≤
        B * Q K + C / (1 - ρ) := by
      have e1 : ∑ i ∈ range M, ρ⁻¹ ^ i * (P (i + K) - P i) ≤ B * Q K := by
        rw [hB, sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hi' : i < M := mem_range.1 hi
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hρ0.le) _)
        have h1 : P (i + K) ≤ P (K + M) := hPmono (by omega)
        simp only [hQ]
        linarith [hP0 i]
      have e2 : C * ∑ k ∈ range K, ρ ^ k ≤ C / (1 - ρ) := by
        have := mul_le_mul_of_nonneg_left (hgeom K) hC
        rwa [mul_one_div] at this
      linarith
    linarith [hL ▸ hR ▸ hsum]
  -- the partial sums are bounded
  have hbound : ∀ n, P n ≤ (A * E + C / (1 - ρ)) / (A - B) := by
    intro n
    have hAB' : 0 < A - B := by rw [hA, hB]; linarith
    rw [le_div_iff₀ hAB']
    have h1 := hmain n
    have h2 : P n ≤ Q n := hPmono (by omega)
    have h3 : 0 ≤ Q n := hP0 _
    nlinarith
  exact summable_of_sum_range_le hterm hbound

/-! ### Lemma `sp:Vlem` -/

/-- The choice of the fineness `N`: `q^(c/N) → 1`, so `(2 - q^c) 2^c q^(c/N) < 1` for large
`N`, which is `q^c + 2^(-c) q^(-c/N) > 2`. -/
lemma exists_fine {q c : ℝ} (hq : 1 < q) (h : 2 < q ^ c + (2 : ℝ) ^ (-c)) :
    ∃ N : ℕ, 0 < N ∧ (2 - q ^ c) * ((2 : ℝ) ^ c * q ^ (c / N)) < 1 := by
  have h1 : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have h2 : Tendsto (fun N : ℕ => q ^ (c / (N : ℝ))) atTop (𝓝 1) := by
    have := ((Real.continuousAt_const_rpow (a := q) (b := 0) (by linarith)).tendsto).comp h1
    rwa [Real.rpow_zero] at this
  have h3 : Tendsto (fun N : ℕ => (2 - q ^ c) * ((2 : ℝ) ^ c * q ^ (c / (N : ℝ)))) atTop
      (𝓝 ((2 - q ^ c) * ((2 : ℝ) ^ c * 1))) := (h2.const_mul _).const_mul _
  have h4 : (2 - q ^ c) * ((2 : ℝ) ^ c * 1) < 1 := by
    have e : (2 : ℝ) ^ c * (2 : ℝ) ^ (-c) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hp : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
    nlinarith
  obtain ⟨N, hN⟩ := ((h3.eventually (gt_mem_nhds h4)).and (eventually_ge_atTop 1)).exists
  exact ⟨N, by have := hN.2; omega, hN.1⟩

/-- **Lemma `sp:Vlem`.**  Let `g` be positive, continuous and strictly decreasing on
`[θ₀, ∞)` with `g → 0`; let `q > 1`, `c > 0` with `q^c + 2^(-c) > 2`, and `C ≥ 0`.  Suppose
that from `Θ₁` on, the forward `q`-time is less than the backward halving time plus `C`: for
every `θ ≥ max(Θ₁, θ₀)` and all `a, b ≥ θ₀` with `g a = g θ / q` and `g b = 2 g θ`,
`a - θ < (θ - b) + C` (that is, `Λ_q(θ) < Λ⁻(θ) + C`).  Then `g^c` is integrable on
`[θ₀, ∞)`. -/
theorem integrableOn_rpow_of_window {g : ℝ → ℝ} {θ₀ q c C Θ₁ : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : StrictAntiOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 1 < q) (hc : 0 < c) (hqc : 2 < q ^ c + (2 : ℝ) ^ (-c)) (hC : 0 ≤ C)
    (hwin : ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ₀ ≤ a → θ₀ ≤ b → g a = g θ / q →
      g b = 2 * g θ → a - θ < θ - b + C) :
    IntegrableOn (fun θ => g θ ^ c) (Ici θ₀) := by
  obtain ⟨N, hN, hfine⟩ := exists_fine hq hqc
  have hN0 : N ≠ 0 := hN.ne'
  set r : ℝ := q ^ ((N : ℝ)⁻¹) with hr
  have hr1 : 1 < r := Real.one_lt_rpow hq (inv_pos.2 (by exact_mod_cast hN))
  have hr0 : 0 < r := by linarith
  have hrN : r ^ N = q := Real.rpow_inv_natCast_pow (by linarith) hN0
  have hex : ∃ M : ℕ, 2 ≤ r ^ M := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr1
    exact ⟨n, hn.le⟩
  classical
  set M := Nat.find hex with hMdef
  have hM2 : 2 ≤ r ^ M := Nat.find_spec hex
  have hM0 : M ≠ 0 := by
    intro h0
    have := hM2
    rw [h0, pow_zero] at this
    norm_num at this
  have hMlt : r ^ M < 2 * r := by
    have h := Nat.find_min hex (show M - 1 < M by omega)
    push Not at h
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
    refine (hanti.le_iff_ge (hTdom k) (hTdom j)).1 ?_
    rw [hT2, hT2]
    exact div_le_div_of_nonneg_left hGpos.le (pow_pos hr0 j) (pow_le_pow_right₀ hr1.le hjk)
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
      (show 2 * g θ ∈ Icc (g θ) (g (T k)) from ⟨by linarith, by rw [hk]; nlinarith⟩)
    have := hwin θ hθ0 hθ1 (T (k + M + N)) b (hTdom _) ((hTdom k).out.trans hb.1) ha hgb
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
    have hM' : u ^ M < (2 : ℝ) ^ c * q ^ (c / N) := by
      rw [hpowc, ← huc, hu, ← Real.mul_rpow (by norm_num) hr0.le]
      exact Real.rpow_lt_rpow (pow_nonneg hr0.le M) hMlt hc
    have huM : 0 < u ^ M := pow_pos hu0 M
    rcases le_or_gt (2 - q ^ c) 0 with h | h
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
    have hlt' : T k < Y := lt_of_lt_of_le hlt (le_max_left _ _)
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
          exact Real.rpow_le_rpow hgy.le ((hanti.le_iff_ge hyd (hTdom k)).2 hy.1) hc.le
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
  rcases le_or_gt y (T 0) with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- **Lemma `sp:Vlem` for `c = 1`** (the condition is `q > 3/2`): `g` itself is integrable. -/
theorem integrableOn_of_window {g : ℝ → ℝ} {θ₀ q C Θ₁ : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : StrictAntiOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 3 / 2 < q) (hC : 0 ≤ C)
    (hwin : ∀ θ, θ₀ ≤ θ → Θ₁ ≤ θ → ∀ a b, θ₀ ≤ a → θ₀ ≤ b → g a = g θ / q →
      g b = 2 * g θ → a - θ < θ - b + C) :
    IntegrableOn g (Ici θ₀) := by
  have h := integrableOn_rpow_of_window (c := 1) hcont hanti hpos hlim (by linarith) one_pos
    (by rw [Real.rpow_one, Real.rpow_neg_one]; linarith) hC hwin
  simpa using h

/-- **Lemma `sp:Vlem`, "in particular"**: if `∫ g^c = ∞` and `q^c + 2^(-c) > 2`, then for every
`C ≥ 0` and every `Θ₁` there is `θ ≥ Θ₁` with `Λ_q(θ) ≥ Λ⁻(θ) + C`, i.e. points `a, b ≥ θ₀` with
`g a = g θ / q`, `g b = 2 g θ` and `a - θ ≥ (θ - b) + C`. -/
theorem exists_long_flat {g : ℝ → ℝ} {θ₀ q c : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : StrictAntiOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0))
    (hq : 1 < q) (hc : 0 < c) (hqc : 2 < q ^ c + (2 : ℝ) ^ (-c))
    (hdiv : ¬ IntegrableOn (fun θ => g θ ^ c) (Ici θ₀)) (C Θ₁ : ℝ) (hC : 0 ≤ C) :
    ∃ θ, θ₀ ≤ θ ∧ Θ₁ ≤ θ ∧ ∃ a b, θ₀ ≤ a ∧ θ₀ ≤ b ∧ g a = g θ / q ∧ g b = 2 * g θ ∧
      θ - b + C ≤ a - θ := by
  by_contra hcon
  push Not at hcon
  exact hdiv (integrableOn_rpow_of_window hcont hanti hpos hlim hq hc hqc hC
    fun θ h0 h1 a b ha hb hga hgb => hcon θ h0 h1 a b ha hb hga hgb)

/-! ### The numerical facts of Proposition `sp:W` and Theorem M -/

/-- Proposition `sp:W`, "`s` lies in `S_{a,b}`": `1 + 1/25 = 26/25 < 25/24 = 2 · 25/48`
(`624 < 625`); in decimals `1.04 < 2/1.92`. -/
theorem spW_ineq_S : (1 : ℝ) + 1 / 25 < 2 * (25 / 48) ∧ (1.04 : ℝ) < 2 / 1.92 := by
  constructor <;> norm_num

/-- Proposition `sp:W`, "no cliff": `(1 - √(25/48))² < 2/25`; and the paper's route, `√2 > 671/480`
since `2 · 480² = 460800 > 450241 = 671²`. -/
theorem spW_ineq_cliff : (1 - Real.sqrt (25 / 48)) ^ 2 < 2 / 25 ∧
    (671 / 480 : ℝ) < Real.sqrt 2 ∧ (2 : ℝ) * 480 ^ 2 = 460800 ∧ (671 : ℝ) ^ 2 = 450241 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have h1 : (0.7216 : ℝ) ≤ Real.sqrt (25 / 48) := by
      have := Real.sqrt_le_sqrt (show (0.7216 : ℝ) ^ 2 ≤ 25 / 48 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h2 : Real.sqrt (25 / 48) ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (25 / 48 : ℝ) ≤ 1 by norm_num)
      rwa [Real.sqrt_one] at this
    nlinarith
  · have := Real.sqrt_lt_sqrt (by norm_num) (show (671 / 480 : ℝ) ^ 2 < 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this

/-- Remark `sp:Wrem` (2): `q = 48/25` is below `(11 + 2√10)/9`. -/
theorem spWrem_q_lt : (48 / 25 : ℝ) < (11 + 2 * Real.sqrt 10) / 9 := by
  have := Real.sqrt_lt_sqrt (by norm_num) (show (3.14 : ℝ) ^ 2 < 10 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at this
  linarith

/-- `(48/25)^(1/10) ≥ 1.06736`. -/
lemma rpow_tenth_48_25 : (1.06736 : ℝ) ≤ (48 / 25 : ℝ) ^ ((1 : ℝ) / 10) := by
  have h : (1.06736 : ℝ) = ((1.06736 : ℝ) ^ (10 : ℕ)) ^ (((10 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
  rw [h, show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- `2^(-1/10) ≥ 0.9330318`. -/
lemma rpow_neg_tenth_two : (0.9330318 : ℝ) ≤ (2 : ℝ) ^ (-((1 : ℝ) / 10)) := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
  have h : (0.9330318 : ℝ) = ((0.9330318 : ℝ) ^ (10 : ℕ)) ^ (((10 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
  rw [h, show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- `1.92^(1/10) + 2^(-1/10) > 2` (the paper: the sum exceeds `2.00039`). -/
theorem phi_tenth_pos : (2.00039 : ℝ) < (48 / 25 : ℝ) ^ ((1 : ℝ) / 10) + (2 : ℝ) ^ (-((1 : ℝ) / 10)) ∧
    (2 : ℝ) < (1.92 : ℝ) ^ ((1 : ℝ) / 10) + (2 : ℝ) ^ (-((1 : ℝ) / 10)) := by
  have h1 := rpow_tenth_48_25
  have h2 := rpow_neg_tenth_two
  refine ⟨by linarith, ?_⟩
  rw [show (1.92 : ℝ) = 48 / 25 by norm_num]
  linarith

/-- **Lemma `sp:phi10`**: `φ(c) = (48/25)^c + 2^(-c) - 2 > 0` for every `c ≥ 1/10` (convexity of
`φ` and `φ(0) = 0`, from `φ(1/10) > 0`). -/
theorem phi_pos_of_ge {c : ℝ} (hc : 1 / 10 ≤ c) :
    0 < (48 / 25 : ℝ) ^ c + (2 : ℝ) ^ (-c) - 2 := by
  have hc0 : 0 < c := by linarith
  set L := Real.log (48 / 25) with hL
  set l := Real.log 2 with hl
  have e1 : ∀ t : ℝ, (48 / 25 : ℝ) ^ t = Real.exp (L * t) := fun t =>
    Real.rpow_def_of_pos (by norm_num) t
  have e2 : ∀ t : ℝ, (2 : ℝ) ^ (-t) = Real.exp (-l * t) := fun t => by
    rw [Real.rpow_def_of_pos (by norm_num), hl]; congr 1; ring
  set lam := 1 / (10 * c) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one (by positivity)]; linarith
  have hcv : ∀ K : ℝ, Real.exp (K * (1 / 10)) ≤ (1 - lam) + lam * Real.exp (K * c) := by
    intro K
    have := convexOn_exp.2 (mem_univ 0) (mem_univ (K * c)) (by linarith : 0 ≤ 1 - lam) hlam0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    have e : lam * (K * c) = K * (1 / 10) := by
      rw [hlam]; field_simp
    rwa [e] at this
  have h1 := hcv L
  have h2 := hcv (-l)
  have hp := phi_tenth_pos.1
  rw [e1, e2] at hp
  rw [e1, e2]
  have hlampos : 0 < lam := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **Theorem M, the step from Lemma `sp:Vlem`**: for `c ≥ 1/10`, if `∫ g^c = ∞` then for every
`Θ₁` there is `θ ≥ Θ₁` with `Λ_{48/25}(θ) ≥ Λ⁻(θ) + 7π`. -/
theorem thmM_long_flat {g : ℝ → ℝ} {θ₀ c : ℝ}
    (hcont : ContinuousOn g (Ici θ₀)) (hanti : StrictAntiOn g (Ici θ₀))
    (hpos : ∀ θ ∈ Ici θ₀, 0 < g θ) (hlim : Tendsto g atTop (𝓝 0)) (hc : 1 / 10 ≤ c)
    (hdiv : ¬ IntegrableOn (fun θ => g θ ^ c) (Ici θ₀)) (Θ₁ : ℝ) :
    ∃ θ, θ₀ ≤ θ ∧ Θ₁ ≤ θ ∧ ∃ a b, θ₀ ≤ a ∧ θ₀ ≤ b ∧ g a = g θ / (48 / 25) ∧
      g b = 2 * g θ ∧ θ - b + 7 * Real.pi ≤ a - θ :=
  exists_long_flat hcont hanti hpos hlim (by norm_num) (by linarith)
    (by linarith [phi_pos_of_ge hc]) hdiv (7 * Real.pi) Θ₁ (by positivity)

end Gap
