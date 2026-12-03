import Gap.SpiralH
import Gap.SpiralVH

/-!
# Proposition `sp:W` (squares, in the form of Proposition `sp:WR` at `χ = π/2`) and Theorem M

Paper: `papers/spirals/sp_monotone.tex`, Proposition `sp:W`, Proposition `sp:WR` with
`χ = π/2`, Corollary `sp:M20`, Theorem `sp:M`; referee account `drafts/referee-theorem-M.md`,
sections 3 and 4.

The constants are those of Corollary `sp:M20`: `(q, h, δ₀) = (48/25, 1961/1000, 1/25)` and the
flat length `19π/4 + χ/2 = 5π`.  With `h < 2` the point `f + B_F` must lie before `z`, which is
why `s` is taken in `[θ + A_S + π/4, θ + A_S + 9π/4)` (as in `sp:WR`) and not in
`[θ + A_S, θ + A_S + 2π)` (as in `sp:W`); this costs `π/4` of flat length.  One proposition
then serves every exponent `c ≥ 1/20`, including `c ≥ 1/10` and `c = 1`.
-/

open Set Filter Topology MeasureTheory Complex

namespace Gap

section propW

variable {g : ℝ → ℝ} {θ₀ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Proposition `sp:W` (form `sp:WR`, `χ = π/2`).**  `g` positive, continuous, strictly
decreasing on `[θ₀, ∞)`, `g → 0`.  Let `u ≤ θ` with `g(u) = 1.961 g(θ)`, `u - π/4 ≥ θ₀`, and
`e ≥ θ` with (W1) `g(e) ≥ g(θ)/(48/25)` and (W2) `e - θ ≥ (θ - u) + 5π`.  Then the spiral has a
square with four parameters `t₃ < t₂ < t₀ < t₁`, all `≥ u - π/4`. -/
theorem propW (hgc : ContinuousOn g (Ici θ₀)) (hgs : StrictAntiOn g (Ici θ₀))
    (hgp : ∀ t ∈ Ici θ₀, 0 < g t) (hlim : Tendsto g atTop (𝓝 0)) {θ u e : ℝ}
    (hθu : u ≤ θ) (hdom : θ₀ ≤ u - Real.pi / 4) (hu : g u = 1961 / 1000 * g θ) (he : θ ≤ e)
    (hge : g θ / (48 / 25) ≤ g e) (hlen : θ - u + 5 * Real.pi ≤ e - θ) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, u - Real.pi / 4 ≤ t₃ ∧ t₃ < t₂ ∧ t₂ < t₀ ∧ t₀ < t₁ ∧
      IsSquareCorners (spiralPt g t₀) (spiralPt g t₁) (spiralPt g t₂) (spiralPt g t₃) := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmono : AntitoneOn g (Ici θ₀) := hgs.antitoneOn
  have ge : ∀ t, θ₀ ≤ t → t ∈ Ici θ₀ := fun t h => h
  have hθ0 : θ₀ ≤ θ := by linarith
  set G := g θ with hGdef
  have hG : 0 < G := hgp θ hθ0
  set P := θ - u with hPdef
  have hP : 0 ≤ P := by linarith
  -- the integer `a` and the point `f`
  set a : ℕ := ⌈(P + Real.pi / 2) / (2 * Real.pi)⌉₊ with hadef
  have hx0 : 0 < (P + Real.pi / 2) / (2 * Real.pi) := by positivity
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  have haL : P + Real.pi / 2 ≤ 2 * Real.pi * a := by
    have := Nat.le_ceil ((P + Real.pi / 2) / (2 * Real.pi))
    rw [div_le_iff₀ h2pi] at this; linarith
  have haU : 2 * Real.pi * a < P + Real.pi / 2 + 2 * Real.pi := by
    have := Nat.ceil_lt_add_one hx0.le
    rw [← hadef] at this
    have := mul_lt_mul_of_pos_left this h2pi
    rw [mul_add, mul_div_cancel₀ _ h2pi.ne'] at this; linarith
  set AF := 2 * Real.pi * a - Real.pi / 2 with hAF
  set f := u + AF with hfdef
  have hθf : θ ≤ f := by linarith
  -- the point `z` with `g z = G/25`
  obtain ⟨z, hθz, hgz⟩ : ∃ z, θ ≤ z ∧ g z = G / 25 := by
    have hev : ∀ᶠ t in atTop, g t < G / 25 := hlim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set T := max N θ
    have hT := hN T (le_max_left _ _)
    have hθT : θ ≤ T := le_max_right _ _
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hθT
      (hgc.mono fun t ht => ge t (hθ0.trans ht.1)) ⟨hT.le, by linarith⟩
    exact ⟨z, hz.1, hgz⟩
  have hez : e < z := by
    by_contra hcon; push Not at hcon
    have := hmono (ge _ (hθ0.trans hθz)) (ge _ (hθ0.trans he)) hcon
    have : G / 25 < G / (48 / 25) := by
      rw [div_lt_div_iff_of_pos_left hG (by norm_num) (by norm_num)]; norm_num
    linarith
  -- the integer `b` and the point `s`
  set L₀ := θ + AF + Real.pi with hL₀
  set w := (z + 3 * Real.pi / 4 - L₀) / (2 * Real.pi) with hwdef
  have hw1 : 1 ≤ w := by
    rw [hwdef, le_div_iff₀ h2pi]; linarith
  set b : ℕ := ⌊w⌋₊ with hbdef
  have hb1 : 1 ≤ b := Nat.le_floor (by exact_mod_cast hw1)
  have hbL : 2 * Real.pi * b ≤ z + 3 * Real.pi / 4 - L₀ := by
    have := Nat.floor_le (le_trans zero_le_one hw1)
    rw [← hbdef, hwdef, le_div_iff₀ h2pi] at this; linarith
  have hbU : z + 3 * Real.pi / 4 - L₀ < 2 * Real.pi * b + 2 * Real.pi := by
    have := Nat.lt_floor_add_one w
    rw [← hbdef, hwdef, div_lt_iff₀ h2pi] at this; linarith
  set s := z + 3 * Real.pi / 4 - 2 * Real.pi * b with hsdef
  have hsL : L₀ ≤ s := by linarith
  have hse : s < e := by linarith
  have hsz : s + (2 * Real.pi * b - 3 * Real.pi / 4) = z := by rw [hsdef]; ring
  -- the hypotheses of the window criterion
  have hfs : f + Real.pi / 2 ≤ s := by linarith
  have hdom' : θ₀ ≤ f + Real.pi / 4 - 2 * Real.pi * a := by linarith
  have hF : 2 * g f < g (f - (2 * Real.pi * a - Real.pi / 2)) +
      g (f + (2 * Real.pi * b + Real.pi / 4)) := by
    have e1 : f - (2 * Real.pi * a - Real.pi / 2) = u := by rw [hfdef, hAF]; ring
    rw [e1, hu]
    have h1 : g f ≤ G := hmono (ge _ hθ0) (ge _ (hθ0.trans hθf)) hθf
    have h2 : G / 25 ≤ g (f + (2 * Real.pi * b + Real.pi / 4)) := by
      rw [← hgz]
      exact hmono (ge _ (by nlinarith)) (ge _ (hθ0.trans hθz)) (by linarith)
    linarith
  have hS : g (s - (2 * Real.pi * a + Real.pi / 4)) + g (s + (2 * Real.pi * b - 3 * Real.pi / 4)) <
      2 * g s := by
    rw [hsz, hgz]
    have h1 : g (s - (2 * Real.pi * a + Real.pi / 4)) ≤ G :=
      hmono (ge _ hθ0) (ge _ (by linarith)) (by linarith)
    have h2 : g e ≤ g s := hmono (ge _ (by linarith)) (ge _ (hθ0.trans he)) hse.le
    linarith
  have hK : ∀ v ∈ Icc f (s - Real.pi / 2),
      (Real.sqrt (g v) - Real.sqrt (g (v + Real.pi / 2))) ^ 2 <
        2 * g (v + 2 * Real.pi * b - Real.pi / 4) := by
    intro v hv
    have hθv : θ ≤ v := hθf.trans hv.1
    have h1 : g v ≤ G := hmono (ge _ hθ0) (ge _ (hθ0.trans hθv)) hθv
    have h2 : g (v + Real.pi / 2) ≤ g v :=
      hmono (ge _ (hθ0.trans hθv)) (ge _ (by linarith)) (by linarith)
    have h3 : 25 / 48 * G ≤ g (v + Real.pi / 2) := by
      have := hmono (ge _ (by linarith)) (ge _ (hθ0.trans he)) (by linarith [hv.2] :
        v + Real.pi / 2 ≤ e)
      have : G / (48 / 25) = 25 / 48 * G := by ring
      linarith
    have h4 : G / 25 ≤ g (v + 2 * Real.pi * b - Real.pi / 4) := by
      rw [← hgz]
      exact hmono (ge _ (by nlinarith [hv.1])) (ge _ (hθ0.trans hθz)) (by linarith [hv.2])
    set k := Real.sqrt (25 / 48)
    set R := Real.sqrt G
    have hR2 : R ^ 2 = G := Real.sq_sqrt hG.le
    have hxR : Real.sqrt (g v) ≤ R := Real.sqrt_le_sqrt h1
    have hyx : Real.sqrt (g (v + Real.pi / 2)) ≤ Real.sqrt (g v) := Real.sqrt_le_sqrt h2
    have hky : k * R ≤ Real.sqrt (g (v + Real.pi / 2)) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h3
    have hd : (Real.sqrt (g v) - Real.sqrt (g (v + Real.pi / 2))) ^ 2 ≤ (R - k * R) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hRk : (R - k * R) ^ 2 = G * (1 - k) ^ 2 := by
      have : (R - k * R) ^ 2 = R ^ 2 * (1 - k) ^ 2 := by ring
      rw [this, hR2]
    have hadm := admissible_square_triple.1
    have : G * (1 - k) ^ 2 < 2 * (G / 25) := by
      have := mul_lt_mul_of_pos_left hadm hG
      linarith
    linarith
  obtain ⟨m, φ, -, -, hφ0, -, h1, h2, h3, -, hsq⟩ :=
    window_criterion hgc hgs hgp ha1 hb1 hfs hdom' hF hS hK
  refine ⟨m + φ, psiIn g b m φ, m - φ, psiOut g a m φ, ?_, h2, by linarith, h3, hsq⟩
  have : f + Real.pi / 4 - 2 * Real.pi * a = u - Real.pi / 4 := by rw [hfdef, hAF]; ring
  linarith

end propW

/-- **Theorem `sp:M` for strictly decreasing `g` (Corollary `sp:M20`).**  Let `g` be positive,
continuous and strictly decreasing on `[θ₀, ∞)`, `g → 0`, and `∫_{θ₀}^∞ g^c = ∞` for some
`c ≥ 1/20`.  Then for every `Θ` there are four parameters `Θ ≤ t₃ < t₂ < t₀ < t₁` such that
`Z(t₀), Z(t₁), Z(t₂), Z(t₃)` (`Z(t) = √(g t) e^{it}`) are, in this order, the corners of a square
of positive side. -/
theorem monotone_spiral_square_chain {g : ℝ → ℝ} {θ₀ : ℝ} (hgc : ContinuousOn g (Ici θ₀))
    (hgs : StrictAntiOn g (Ici θ₀)) (hgp : ∀ t ∈ Ici θ₀, 0 < g t)
    (hlim : Tendsto g atTop (𝓝 0)) {c : ℝ} (hc : 1 / 20 ≤ c)
    (hdiv : ¬ IntegrableOn (fun t => g t ^ c) (Ici θ₀)) (Θ : ℝ) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, Θ ≤ t₃ ∧ t₃ < t₂ ∧ t₂ < t₀ ∧ t₀ < t₁ ∧
      IsSquareCorners (spiralPt g t₀) (spiralPt g t₁) (spiralPt g t₂) (spiralPt g t₃) := by
  have hpi := Real.pi_pos
  set Θ' := max Θ θ₀ + Real.pi / 4 with hΘ'd
  have hΘ'0 : θ₀ ≤ Θ' := by have := le_max_right Θ θ₀; linarith
  have hgΘ' : 0 < g Θ' := hgp _ hΘ'0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < g Θ' / (1961 / 1000))))
  obtain ⟨θ, hθ0, hθ1, e, u, hθe, hu0, huθ, hge, hgu, hlen⟩ :=
    thmM_long_flat_twentieth hgc hgs.antitoneOn hgp hlim hc hdiv (max N θ₀)
  have hgθ : g θ < g Θ' / (1961 / 1000) := hN θ (le_trans (le_max_left _ _) hθ1)
  have huΘ : Θ' ≤ u := by
    by_contra hcon; push Not at hcon
    have := hgs hu0 hΘ'0 hcon
    have : 1961 / 1000 * g θ < g Θ' := by
      rw [lt_div_iff₀ (by norm_num)] at hgθ; linarith
    linarith
  have hdom : θ₀ ≤ u - Real.pi / 4 := by have := le_max_right Θ θ₀; linarith
  obtain ⟨t₀, t₁, t₂, t₃, h3, h32, h20, h01, hsq⟩ :=
    propW hgc hgs hgp hlim huθ hdom hgu hθe hge hlen
  refine ⟨t₀, t₁, t₂, t₃, ?_, h32, h20, h01, hsq⟩
  have := le_max_left Θ θ₀
  linarith

/-- **Theorem `sp:M` (strictly decreasing `g`), in the form asked for**: four pairwise distinct
parameters, all `≥ Θ`, whose points are the corners `z + w, z + iw, z - w, z - iw` of a square
with `w ≠ 0`. -/
theorem monotone_spiral_square (g : ℝ → ℝ) (θ₀ : ℝ) (hcont : ContinuousOn g (Ici θ₀))
    (hpos : ∀ t ∈ Ici θ₀, 0 < g t) (hmono : StrictAntiOn g (Ici θ₀))
    (hlim : Tendsto g atTop (𝓝 0)) (c : ℝ) (hc : 1 / 20 ≤ c)
    (hdiv : ¬ IntegrableOn (fun t => g t ^ c) (Ici θ₀)) (Θ : ℝ) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, Θ ≤ t₀ ∧ Θ ≤ t₁ ∧ Θ ≤ t₂ ∧ Θ ≤ t₃ ∧
      t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      ∃ z w : ℂ, w ≠ 0 ∧ spiralPt g t₀ = z + w ∧ spiralPt g t₁ = z + I * w ∧
        spiralPt g t₂ = z - w ∧ spiralPt g t₃ = z - I * w := by
  obtain ⟨t₀, t₁, t₂, t₃, h3, h32, h20, h01, hsq⟩ :=
    monotone_spiral_square_chain hcont hmono hpos hlim hc hdiv Θ
  exact ⟨t₀, t₁, t₂, t₃, by linarith, by linarith, by linarith, h3, h01.ne, h20.ne', by linarith,
    by linarith, by linarith, h32.ne', hsq⟩

end Gap
