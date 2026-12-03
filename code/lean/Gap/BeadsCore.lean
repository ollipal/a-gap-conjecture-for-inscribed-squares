import Gap.BeadsNum

/-!
# The thin zone of a bead: Lemmas `sp:BN`, `sp:BD` and the hairpin identity, as inequalities

Paper: `papers/beads/sp_beads.tex`, Section `sp:B-one` ("The thin zone", Lemma `sp:BN`,
Lemma `sp:BD`, Lemma `sp:Bhair`).  What is formalised: every quantitative step, as an implication
between real (or complex) numbers.  What stays on paper: where the corners of a square can lie on
the bead (which arm, cap, strand), i.e. the geometric facts that produce the hypotheses below,
and the compactness step of Lemma `sp:Bhair`.
-/

open Real

namespace Gap

/-! ### The two kinds of thin squares -/

/-- **The range of the heights of a square** (`sp:B-one`, "two kinds of squares"): if the
corners `c + iᵏ v` all satisfy `1 ≤ |·|² ≤ 1 + h₀`, then `2√2 |c| |v| ≤ h₀` and
`|c|² + |v|² ≥ 1` (the four values are `|c|²+|v|² ± 2X`, `± 2Y` with `X² + Y² = |c|²|v|²`). -/
theorem square_heights_range (c v : ℂ) (h₀ : ℝ)
    (h1 : 1 ≤ ‖c + v‖ ^ 2) (h1' : ‖c + v‖ ^ 2 ≤ 1 + h₀)
    (h2 : 1 ≤ ‖c + Complex.I * v‖ ^ 2) (h2' : ‖c + Complex.I * v‖ ^ 2 ≤ 1 + h₀)
    (h3 : 1 ≤ ‖c - v‖ ^ 2) (h3' : ‖c - v‖ ^ 2 ≤ 1 + h₀)
    (h4 : 1 ≤ ‖c - Complex.I * v‖ ^ 2) (h4' : ‖c - Complex.I * v‖ ^ 2 ≤ 1 + h₀) :
    2 * √2 * (‖c‖ * ‖v‖) ≤ h₀ ∧ 1 ≤ ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
  have hc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hv : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hc, hv]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at h1 h1' h2 h2' h3 h3' h4 h4'
  set X := c.re * v.re + c.im * v.im
  set Y := c.im * v.re - c.re * v.im
  have hX : (4 * X) ^ 2 ≤ h₀ ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · simp only [X]; nlinarith
    · simp only [X]; nlinarith
  have hY : (4 * Y) ^ 2 ≤ h₀ ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · simp only [Y]; nlinarith
    · simp only [Y]; nlinarith
  have hXY : (‖c‖ * ‖v‖) ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [mul_pow, hc, hv]; simp only [X, Y]; ring
  have hh0 : 0 ≤ h₀ := by nlinarith
  refine ⟨?_, by nlinarith⟩
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hl : 0 ≤ 2 * √2 * (‖c‖ * ‖v‖) := by positivity
  rw [← pow_le_pow_iff_left₀ hl hh0 two_ne_zero]
  rw [mul_pow, mul_pow, h22, hXY]
  nlinarith

lemma sqrt_two_bounds : (1.4142 : ℝ) ≤ √2 ∧ √2 ≤ 1.4143 := by
  constructor
  · rw [le_sqrt' (by norm_num)]; norm_num
  · rw [sqrt_le_left (by norm_num)]; norm_num

/-- **Case N** (`|m| ≤ ϱ`): `ϱ² ≥ 0.99997` and `|m|/ϱ ≤ 0.3537 h₀`. -/
theorem thin_case_N {ρ m h₀ : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m) (hh : h₀ ≤ 0.01)
    (hA : 2 * √2 * (m * ρ) ≤ h₀) (hM : 1 ≤ m ^ 2 + ρ ^ 2) (hN : m ≤ ρ) :
    0.99997 ≤ ρ ^ 2 ∧ m / ρ ≤ 0.3537 * h₀ := by
  obtain ⟨s1, -⟩ := sqrt_two_bounds
  have hA' : 2.8284 * (m * ρ) ≤ h₀ := by nlinarith [mul_nonneg hm hρ.le]
  have hρ2 : 1 / 2 ≤ ρ ^ 2 := by nlinarith
  have hρ7 : 0.7071 ≤ ρ := by nlinarith
  have hmρ : m * ρ ≤ 0.01 / 2.8284 := by linarith
  have hm5 : m ≤ 0.0050002 := by
    by_contra hc; push Not at hc; nlinarith
  have hρ2' : 0.99997 ≤ ρ ^ 2 := by nlinarith
  refine ⟨hρ2', ?_⟩
  rw [div_le_iff₀ hρ]
  have : m * ρ ≤ h₀ / 2.8284 := by rw [le_div_iff₀ (by norm_num)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right this hρ.le, mul_le_mul_of_nonneg_left hρ2' hm]

/-- **Case S** (`|m| > ϱ`): `|m|² ≥ 0.99997`, side `√2 ϱ ≤ 0.50001 h₀`, `ϱ/|m| ≤ 0.3537 h₀`. -/
theorem thin_case_S {ρ m h₀ : ℝ} (hρ : 0 < ρ) (hh : h₀ ≤ 0.01)
    (hA : 2 * √2 * (m * ρ) ≤ h₀) (hM : 1 ≤ m ^ 2 + ρ ^ 2) (hS : ρ < m) :
    0.99997 ≤ m ^ 2 ∧ √2 * ρ ≤ 0.50001 * h₀ ∧ ρ / m ≤ 0.3537 * h₀ := by
  obtain ⟨s1, s2⟩ := sqrt_two_bounds
  have hm0 : 0 < m := by linarith
  have hA' : 2.8284 * (m * ρ) ≤ h₀ := by nlinarith [mul_pos hm0 hρ]
  have hm2 : 1 / 2 ≤ m ^ 2 := by nlinarith
  have hm7 : 0.7071 ≤ m := by nlinarith
  have hρ5 : ρ ≤ 0.0050002 := by
    by_contra hc; push Not at hc; nlinarith
  have hm2' : 0.999974 ≤ m ^ 2 := by nlinarith
  have hm1 : 0.999985 ≤ m := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have : √2 * (m * ρ) ≤ h₀ / 2 := by linarith
    have h2 : 0 ≤ √2 * ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm1 h2]
  · rw [div_le_iff₀ hm0]
    have : m * ρ ≤ h₀ / 2.8284 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hm0.le, mul_le_mul_of_nonneg_left hm2' hρ.le]

/-- `arcsin x ≤ 1.00003 x` for `0 ≤ x ≤ 0.003537` (`arcsin x ≤ tan(arcsin x) = x/√(1-x²)`). -/
lemma arcsin_le_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.003537) : arcsin x ≤ 1.00003 * x := by
  have ha0 : 0 ≤ arcsin x := arcsin_nonneg.2 h0
  have ha1 : arcsin x < π / 2 := arcsin_lt_pi_div_two.2 (by linarith)
  have ht := le_tan ha0 ha1
  rw [tan_arcsin] at ht
  have hq : 1 - x ^ 2 ≤ √(1 - x ^ 2) := by
    have h01 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h11 : 1 - x ^ 2 ≤ 1 := by nlinarith
    rw [le_sqrt h01 h01]; nlinarith
  have hpos : (0.99998 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
  have : x / √(1 - x ^ 2) ≤ x / 0.99998 :=
    div_le_div_of_nonneg_left h0 (by norm_num) (by linarith)
  have : x / (0.99998 : ℝ) ≤ 1.00003 * x := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

/-- **Angle constants of the thin zone**: `2 arcsin(0.3537 · 0.01) ≤ 0.0071` (Case N: adjacent
corners `π/2` apart up to `0.0071`), and `2 arcsin(0.3537 h₀) ≤ 0.72 h₀` (Case S). -/
theorem thin_angles {h₀ : ℝ} (h0 : 0 ≤ h₀) (h1 : h₀ ≤ 0.01) :
    2 * arcsin (0.3537 * 0.01) ≤ 0.0071 ∧ 2 * arcsin (0.3537 * h₀) ≤ 0.72 * h₀ := by
  constructor
  · have := arcsin_le_small (x := 0.3537 * 0.01) (by norm_num) (by norm_num)
    linarith
  · have := arcsin_le_small (x := 0.3537 * h₀) (by positivity) (by nlinarith)
    nlinarith

/-! ### Lemma `sp:BN` -/

/-- **Lemma `sp:BN` (a)**: two arm parameters within `0.1502` of each other cannot have polar
angles `π/2` apart modulo `π` up to `0.0071`. -/
theorem bn_a {p p' δ : ℝ} {k : ℤ} (hp : |p - p'| ≤ 0.1502) (h : p - p' = π / 2 + k * π + δ)
    (hδ : |δ| ≤ 0.0071) : False := by
  have hpl := pi_gt_d6
  rw [abs_le] at hp hδ
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith

/-- **Lemma `sp:BN` (b)**: `h(p_e - 0.16) > 2 h(p_e)` for `p_e ≥ 2π` (so the points with
`h ≤ 2h_+` are the cap and the arm points with parameter `≥ p_e - 0.16`). -/
theorem bn_b {pe : ℝ} (hpe : 2 * π ≤ pe) : 2 * hB pe < hB (pe - 0.16) := by
  have hpl := pi_gt_d6
  have h0 : 0 ≤ pe - 0.16 := by linarith
  have hd := hB_drop h0 (show pe - 0.16 ≤ pe by linarith)
  rw [show pe - (pe - 0.16) = 0.16 by ring] at hd
  have hl : 8.12 ≤ ellB (pe - 0.16) := by
    unfold ellB
    have := add_one_le_exp ((pe - 0.16) / 2)
    have h2 : exp ((pe - 0.16) / 2) / 2 ≤ cosh ((pe - 0.16) / 2) := by
      rw [cosh_eq]; linarith [exp_pos (-((pe - 0.16) / 2))]
    linarith
  have he : exp (-(ellB (pe - 0.16) * 0.16)) ≤ exp (-1.29) := exp_le_exp.2 (by nlinarith)
  have he2 : exp (-1.29) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 1.29]
  have := hB_pos (pe - 0.16)
  nlinarith

/-- **Lemma `sp:BN` (b), (c): the angle bookkeeping.**  As written, "cap at the angle `π` up to
`10⁻³`" plus `0.0071` gives `0.0081`, not `0.008` (first conjunct).  With the bound the cap
actually satisfies (`0.26 h_+ ≤ 0.26 h(2π) < 10⁻³⁸`) and the sharp `2 arcsin(0.003537) ≤
0.0070742`, the stated `0.008` and `0.015` hold, and `3π/2 ± 0.015` lies outside the angles
`[-0.16, π + 0.001]` modulo `2π`. -/
theorem bn_angles :
    (0.008 : ℝ) < 0.001 + 0.0071 ∧
    0.26 * hB (2 * π) + 2 * arcsin 0.003537 < 0.008 ∧
    0.26 * hB (2 * π) + 4 * arcsin 0.003537 < 0.015 ∧
    π + 0.001 < 3 * π / 2 - 0.015 ∧ 3 * π / 2 + 0.015 < 2 * π - 0.16 := by
  have hpl := pi_gt_d6
  have ha := arcsin_le_small (x := 0.003537) (by norm_num) (by norm_num)
  have hh : hB (2 * π) < 1e-30 := by
    have := (bead_ak (le_refl (2 * π))).1
    have h2 : exp (-92) < (1e-30 : ℝ) := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
      have := exp_92; linarith
    linarith
  refine ⟨by norm_num, by nlinarith, by nlinarith, by linarith, by linarith⟩

/-! ### Lemma `sp:BD` -/

/-- **Lemma `sp:BD` (i)**: two arm parameters within `0.1502` with polar angles within `0.0072`
modulo `2π` lie on the same arm (`A(p)`, `B(p') = -A(p')` would need `p - p' ≡ π`). -/
theorem bd_i {p p' δ : ℝ} {k : ℤ} (hp : |p - p'| ≤ 0.1502) (h : p - p' = π + 2 * k * π + δ)
    (hδ : |δ| ≤ 0.0072) : False := by
  have hpl := pi_gt_d6
  rw [abs_le] at hp hδ
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith

/-- **Lemma `sp:BD` (ii), the slope**: for `p ≥ 0` with `h(p) ≤ 0.01`,
`sl(p) = ℓh/(2(1+h)) ≤ 0.0231`, and `0.0072 + 0.0231 < π/2`. -/
theorem bd_slope {p : ℝ} (hp0 : 0 ≤ p) (hp : hB p ≤ 0.01) :
    ellB p * hB p / (2 * (1 + hB p)) ≤ 0.0231 ∧ (0.0072 : ℝ) + 0.0231 < π / 2 := by
  have h1 := bead_04616 hp0 hp
  have hpos := hB_pos p
  refine ⟨?_, by linarith [pi_gt_d6]⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ellB_pos p]

/-- **Lemma `sp:BD` (ii), the cap sector**: with `σ ≤ ε/2` (C1), `ε ≤ h_+/2` and radial
coordinate `ρ ≥ 25/26`, the polar angle `arctan(σ/ρ)` of a cap point is at most `0.26 h_+`;
and `h₀ > 2h_+` gives `0.26 h_+ < 0.13 h₀`. -/
theorem bd_cap_sector {σ ρ ε hp h₀ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ ε / 2) (hε : ε ≤ hp / 2)
    (hρ : 25 / 26 ≤ ρ) (h2 : 2 * hp < h₀) :
    arctan (σ / ρ) ≤ 0.26 * hp ∧ 0.26 * hp < 0.13 * h₀ := by
  have hρ0 : 0 < ρ := by linarith
  have hp0 : 0 ≤ hp := by linarith
  refine ⟨?_, by linarith⟩
  refine (arctan_le_self (div_nonneg hσ0 hρ0.le)).trans ?_
  rw [div_le_iff₀ hρ0]
  nlinarith

/-- **`ε = r_+ - r_-` satisfies `ε ≤ h_+/2`, and `ε ≥ 0.49 h_+` if `h_- ≤ 0.01 h_+`,
`h_+ ≤ 0.01`** (`r_± = √(1 + h_±)`). -/
theorem bead_eps {hp hm : ℝ} (hm0 : 0 ≤ hm) (hmp : hm ≤ hp) :
    √(1 + hp) - √(1 + hm) ≤ hp / 2 ∧
      (hm ≤ 0.01 * hp → hp ≤ 0.01 → 0.49 * hp ≤ √(1 + hp) - √(1 + hm)) := by
  have hA : √(1 + hp) ^ 2 = 1 + hp := sq_sqrt (by linarith)
  have hB' : √(1 + hm) ^ 2 = 1 + hm := sq_sqrt (by linarith)
  have hA1 : 1 ≤ √(1 + hp) := by rw [le_sqrt' (by norm_num)]; linarith
  have hB1 : 1 ≤ √(1 + hm) := by rw [le_sqrt' (by norm_num)]; linarith
  have hprod : (√(1 + hp) - √(1 + hm)) * (√(1 + hp) + √(1 + hm)) = hp - hm := by nlinarith
  have hle : √(1 + hm) ≤ √(1 + hp) := sqrt_le_sqrt (by linarith)
  constructor
  · nlinarith
  · intro h1 h2
    have hA2 : √(1 + hp) ≤ 1.005 := by rw [sqrt_le_left (by norm_num)]; nlinarith
    have hB2 : √(1 + hm) ≤ 1.005 := hle.trans hA2
    nlinarith

/-- **Lemma `sp:BD` (ii), "If `p₀ ≥ p_e - ω` ... excluded"**: for `0 ≤ p₀ ≤ p_e ≤ p₀ + ω`,
`ω = 0.85 h₀`, `h₀ = h(p₀) ≤ 0.01`: `ℓ(p_e) ≤ 1.01 ℓ(p₀)` and `h₀ < 2 h(p_e)`. -/
theorem bd_tip_excl {p₀ pe : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ pe) (h2 : pe ≤ p₀ + 0.85 * hB p₀)
    (hh : hB p₀ ≤ 0.01) : ellB pe ≤ 1.01 * ellB p₀ ∧ hB p₀ < 2 * hB pe := by
  have hd0 : 0 ≤ pe - p₀ := by linarith
  have hd1 : pe - p₀ ≤ 0.0085 := by linarith
  have hl := ellB_add_le p₀ hd0
  rw [show p₀ + (pe - p₀) = pe by ring] at hl
  have he1 : exp ((pe - p₀) / 2) ≤ 1.01 := by
    refine (exp_le_exp.2 (show (pe - p₀) / 2 ≤ 0.00425 by linarith)).trans ?_
    exact exp_le_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlp := ellB_pos p₀
  have hl' : ellB pe ≤ 1.01 * ellB p₀ := by nlinarith [exp_pos ((pe - p₀) / 2)]
  refine ⟨hl', ?_⟩
  have hr := hB_rise h0 h1
  have h46 := bead_04616 h0 hh
  have hx : ellB pe * (pe - p₀) ≤ 0.04 := by
    have : ellB pe * (pe - p₀) ≤ 1.01 * ellB p₀ * (0.85 * hB p₀) :=
      mul_le_mul hl' (by linarith) hd0 (by positivity)
    nlinarith
  have he2 : exp (ellB pe * (pe - p₀)) ≤ 1.05 := by
    refine (exp_le_exp.2 hx).trans ?_
    exact exp_le_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have := hB_pos pe
  nlinarith

/-- **Lemma `sp:BD` (v)**: with `y = p₀/2 ≥ 0` and `cosh a ≥ 2` for `a = (π - ω)/2 > 0`,
`h(p₀ + π - ω) < h(p₀)² ≤ 0.48 ℓ(p₀) h(p₀)²` (`sinh(y+a) - 2 sinh y > 0`, `1.92 cosh y ≥ 1`). -/
theorem bd_v {p₀ ω : ℝ} (h0 : 0 ≤ p₀) (hω1 : ω < π)
    (hc : 2 ≤ cosh ((π - ω) / 2)) :
    hB (p₀ + π - ω) < 0.48 * ellB p₀ * hB p₀ ^ 2 := by
  set y := p₀ / 2
  set a := (π - ω) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hsa : 0 < sinh a := sinh_pos_iff.2 ha
  have hsy : 0 ≤ sinh y := sinh_nonneg_iff.2 (by simp only [y]; linarith)
  have hcy := cosh_pos y
  have key : 2 * sinh y < sinh (y + a) := by
    rw [sinh_add]; nlinarith
  have e1 : hB (p₀ + π - ω) = exp (-8 * sinh (y + a)) := by
    unfold hB; congr 3; simp only [y, a]; ring
  have e2 : hB p₀ ^ 2 = exp (-16 * sinh y) := by
    unfold hB; rw [← exp_nat_mul]; congr 1; simp only [y]; push_cast; ring
  rw [e1, e2]
  have h3 : exp (-8 * sinh (y + a)) < exp (-16 * sinh y) := exp_lt_exp.2 (by linarith)
  have h4 : 1 ≤ 0.48 * ellB p₀ := by have := four_le_ellB p₀; linarith
  have := exp_pos (-16 * sinh y)
  nlinarith

/-- The arm `A(p) = √(1 + h(p)) e^{ip}` of a model bead. -/
noncomputable def armA (p : ℝ) : ℂ := (√(1 + hB p) : ℂ) * Complex.exp (Complex.I * p)

lemma norm_armA (p : ℝ) : ‖armA p‖ = √(1 + hB p) := by
  unfold armA
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]

/-- `|A(p₀) - A(p₀ + w)| ≤ √(1 + h(p₀)) w + (h(p₀) - h(p₀ + w))/2` (`w ≥ 0`). -/
theorem armA_chord {p₀ w : ℝ} (hw : 0 ≤ w) :
    ‖armA p₀ - armA (p₀ + w)‖ ≤ √(1 + hB p₀) * w + (hB p₀ - hB (p₀ + w)) / 2 := by
  set r₀ := √(1 + hB p₀)
  set r₁ := √(1 + hB (p₀ + w))
  have hle : hB (p₀ + w) ≤ hB p₀ := hB_strictAnti.antitone (by linarith)
  have hr₁ : r₁ ≤ r₀ := sqrt_le_sqrt (by linarith)
  have hr0 : 1 ≤ r₀ := by rw [le_sqrt' (by norm_num)]; linarith [hB_pos p₀]
  have hr1 : 1 ≤ r₁ := by rw [le_sqrt' (by norm_num)]; linarith [hB_pos (p₀ + w)]
  have e : armA p₀ - armA (p₀ + w) =
      Complex.exp (Complex.I * p₀) * (((r₀ - r₁ : ℝ) : ℂ) +
        (r₁ : ℂ) * (1 - Complex.exp (Complex.I * w))) := by
    unfold armA
    rw [show (Complex.I * ((p₀ + w : ℝ) : ℂ)) = Complex.I * p₀ + Complex.I * w by push_cast; ring,
      Complex.exp_add]
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have h1 : ‖(1 : ℂ) - Complex.exp (Complex.I * w)‖ ≤ w := by
    rw [norm_sub_rev]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := w)
    rwa [Real.norm_of_nonneg hw] at this
  have h2 : r₀ - r₁ ≤ (hB p₀ - hB (p₀ + w)) / 2 := by
    have hA : r₀ ^ 2 = 1 + hB p₀ := sq_sqrt (by linarith [hB_pos p₀])
    have hB2 : r₁ ^ 2 = 1 + hB (p₀ + w) := sq_sqrt (by linarith [hB_pos (p₀ + w)])
    nlinarith
  calc ‖((r₀ - r₁ : ℝ) : ℂ) + (r₁ : ℂ) * (1 - Complex.exp (Complex.I * w))‖
      ≤ ‖((r₀ - r₁ : ℝ) : ℂ)‖ + ‖(r₁ : ℂ) * (1 - Complex.exp (Complex.I * w))‖ := norm_add_le _ _
    _ = (r₀ - r₁) + r₁ * ‖(1 : ℂ) - Complex.exp (Complex.I * w)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
    _ ≤ (hB p₀ - hB (p₀ + w)) / 2 + r₀ * w := by
        have := mul_le_mul hr₁ h1 (norm_nonneg _) (by linarith)
        linarith
    _ = r₀ * w + (hB p₀ - hB (p₀ + w)) / 2 := by ring

lemma hB_add_two_mul (p a : ℝ) :
    hB (p + 2 * a) = hB p * exp (-8 * (sinh (p / 2 + a) - sinh (p / 2))) := by
  unfold hB
  rw [← exp_add, show (p + 2 * a) / 2 = p / 2 + a by ring]
  congr 1; ring

/-- `1 - e^{-t} ≥ t - t²/2` for `t ≥ 0`. -/
lemma one_sub_exp_neg_ge {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ 1 - exp (-t) := by
  have h1 := quadratic_le_exp_of_nonneg ht
  rw [exp_neg]
  have hpos : 0 < exp t := exp_pos t
  have : (exp t)⁻¹ ≤ 1 - t + t ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg ht (sq_nonneg t)]
  linarith

/-- **Lemma `sp:BD`, the quantitative core (steps (iii)–(v))**.  Let `z₀ = A(p₀)` with
`h₀ = h(p₀) ≤ 0.01`, `z₁ = A(p₀ + w)` with `0 ≤ w ≤ 0.72 h₀`, and let `Q₀`, `Q₁` have heights
`h(Q₀) = |Q₀|² - 1 ≤ h_next = h(p₀ + π - 0.85 h₀)` (claim (ii)) and `h(Q₁) > 0`.  If
`Q₀ z₀ z₁ Q₁` is a square in this cyclic order, then the British flag identity
`h₀ + h(Q₁) = h(z₁) + h(Q₀)` and equal sides `|z₀ - Q₀| = |z₀ - z₁|` hold; these two facts
alone are contradictory. -/
theorem bd_core {p₀ w hQ₀ hQ₁ : ℝ} {Q₀ : ℂ} (hh : hB p₀ ≤ 0.01) (hw0 : 0 ≤ w)
    (hw : w ≤ 0.72 * hB p₀) (hQ₀n : ‖Q₀‖ ^ 2 = 1 + hQ₀)
    (hQ₀le : hQ₀ ≤ hB (p₀ + π - 0.85 * hB p₀)) (hQ₁pos : 0 < hQ₁)
    (flag : hB p₀ + hQ₁ = hB (p₀ + w) + hQ₀)
    (side : ‖armA p₀ - Q₀‖ = ‖armA p₀ - armA (p₀ + w)‖) : False := by
  have hp₀ : 1.0956 ≤ p₀ := bead_p0 hh
  have hp0 : 0 ≤ p₀ := by linarith
  set h₀ := hB p₀ with hh₀
  set h₁ := hB (p₀ + w) with hh₁
  set hn := hB (p₀ + π - 0.85 * h₀) with hhn
  set ℓ := ellB p₀ with hℓ
  have hpos0 : 0 < h₀ := hB_pos p₀
  have hhnpos : 0 < hn := hB_pos _
  have hl0 : 0 < ℓ := ellB_pos p₀
  have h46 : ℓ * h₀ ≤ 0.04616 := bead_04616 hp0 hh
  have hd : h₁ ≤ h₀ * exp (-(ℓ * w)) := by
    have := hB_drop hp0 (show p₀ ≤ p₀ + w by linarith)
    rw [show p₀ + w - p₀ = w by ring] at this
    exact this
  have hup : ‖armA p₀ - Q₀‖ ≤ √(1 + h₀) * w + (h₀ - h₁) / 2 := by
    rw [side]; exact armA_chord hw0
  have hlow : √(1 + h₀) - ‖Q₀‖ ≤ ‖armA p₀ - Q₀‖ := by
    have := norm_sub_norm_le (armA p₀) Q₀
    rw [norm_armA] at this
    exact this
  have hpi := pi_gt_d6
  -- (iv) `h_next ≤ e^{-28} h₀ ≤ 10⁻¹⁰ h₀`
  have hbr := (bead_bracket (y := p₀ / 2) (a := (π - 0.85 * h₀) / 2) (by linarith)
    (bead_a hh)).2
  have hn_eq : hn = h₀ * exp (-8 * (sinh (p₀ / 2 + (π - 0.85 * h₀) / 2) - sinh (p₀ / 2))) := by
    have e : p₀ + π - 0.85 * h₀ = p₀ + 2 * ((π - 0.85 * h₀) / 2) := by ring
    rw [hhn, e, hB_add_two_mul]
  have he28 : exp (-28) ≤ (1e-10 : ℝ) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h := exp_one_gt_d9
    have : (2.7 : ℝ) ^ 28 ≤ exp 1 ^ 28 := pow_le_pow_left₀ (by norm_num) (by linarith) 28
    rw [← exp_nat_mul] at this
    norm_num at this ⊢; linarith
  have hn_small : hn ≤ 1e-10 * h₀ := by
    rw [hn_eq]; nlinarith [exp_pos (-8 * (sinh (p₀ / 2 + (π - 0.85 * h₀) / 2) - sinh (p₀ / 2)))]
  -- (v) `h_next < 0.48 ℓ h₀²`
  have hc2 : 2 ≤ cosh ((π - 0.85 * h₀) / 2) := by
    have := cosh_15665.1
    have : cosh 1.5665 ≤ cosh ((π - 0.85 * h₀) / 2) := cosh_le_cosh.2 (by
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact bead_a hh)
    linarith
  have hv : hn < 0.48 * ℓ * h₀ ^ 2 := bd_v hp0 (by linarith) hc2
  clear_value h₀ h₁ hn ℓ
  -- (iii) `Drop < h_next`
  have hdrop : h₀ - h₁ < hn := by linarith
  -- the side
  set r₀ := √(1 + h₀)
  have hr0sq : r₀ ^ 2 = 1 + h₀ := sq_sqrt (by linarith)
  have hr01 : 1 ≤ r₀ := by rw [le_sqrt' (by norm_num)]; linarith
  have hr02 : r₀ ≤ 1.005 := by rw [sqrt_le_left (by norm_num)]; linarith
  have hQle : hQ₀ ≤ h₀ := by linarith
  set q := ‖Q₀‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hqr : q ≤ r₀ :=
    (pow_le_pow_iff_left₀ hq0 (by linarith) two_ne_zero).1 (by rw [hQ₀n, hr0sq]; linarith)
  have hlow' : (h₀ - hQ₀) / (2 * r₀) ≤ r₀ - q := by
    rw [div_le_iff₀ (by positivity)]
    have e : (r₀ - q) * (2 * r₀) = (h₀ - hQ₀) + (r₀ - q) ^ 2 := by
      linear_combination hr0sq - hQ₀n
    nlinarith [sq_nonneg (r₀ - q)]
  clear_value r₀ q
  -- `w ≥ h₀/2.03`
  have hw2 : h₀ ≤ 2.03 * w := by
    have k1 : (h₀ - hn) / (2 * r₀) ≤ r₀ * w + hn / 2 := by
      have : (h₀ - hn) / (2 * r₀) ≤ (h₀ - hQ₀) / (2 * r₀) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)] at k1
    have k2 : (r₀ * w + hn / 2) * (2 * r₀) = 2 * (1 + h₀) * w + r₀ * hn := by
      rw [← hr0sq]; ring
    have k3 : r₀ * hn ≤ 1.005 * hn := mul_le_mul_of_nonneg_right hr02 hhnpos.le
    have k4 : 2 * (1 + h₀) * w ≤ 2.02 * w := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  -- `Drop ≥ 0.98 ℓ w h₀ ≥ 0.48 ℓ h₀²`
  have hlw : ℓ * w ≤ 0.04 := by
    have : ℓ * w ≤ ℓ * (0.72 * h₀) := mul_le_mul_of_nonneg_left hw hl0.le
    have e : ℓ * (0.72 * h₀) = 0.72 * (ℓ * h₀) := by ring
    linarith
  have hlw0 : 0 ≤ ℓ * w := mul_nonneg hl0.le hw0
  have hexp := one_sub_exp_neg_ge hlw0
  have hsq : (ℓ * w) ^ 2 ≤ 0.04 * (ℓ * w) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hlw hlw0
  have t1 : h₀ * (1 - exp (-(ℓ * w))) = h₀ - h₀ * exp (-(ℓ * w)) := by ring
  have t2 : h₀ * (0.98 * (ℓ * w)) ≤ h₀ * (1 - exp (-(ℓ * w))) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos0.le
  have t3 : ℓ * h₀ * h₀ ≤ ℓ * h₀ * (2.03 * w) :=
    mul_le_mul_of_nonneg_left hw2 (by positivity)
  have e1 : h₀ * (0.98 * (ℓ * w)) = 0.98 * (ℓ * h₀ * w) := by ring
  have e2 : ℓ * h₀ * (2.03 * w) = 2.03 * (ℓ * h₀ * w) := by ring
  have e3 : 0.48 * ℓ * h₀ ^ 2 = 0.48 * (ℓ * h₀ * h₀) := by ring
  have hpos3 : 0 ≤ ℓ * h₀ * w := by positivity
  linarith

/-! ### The hairpin (Lemma `sp:Bhair`), the identity step -/

/-- `ℓ(p_e - 2ε) ≥ 0.99 ℓ(p_e)` for `0 ≤ 2ε ≤ 0.02`. -/
theorem hairpin_ell {pe ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 0.01) :
    0.99 * ellB pe ≤ ellB (pe - 2 * ε) := by
  have h := ellB_add_le (pe - 2 * ε) (show 0 ≤ 2 * ε by linarith)
  rw [show pe - 2 * ε + 2 * ε = pe by ring, show 2 * ε / 2 = ε by ring] at h
  have he : exp ε ≤ 1.0101 := by
    refine (exp_le_exp.2 hε).trans ?_
    exact exp_le_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have := ellB_pos (pe - 2 * ε)
  nlinarith [exp_pos ε]

/-- **The hairpin drop**: if `c₀ = B(p_e - s₀)` with `s₀ ≥ 0.94 ε` and `c₁` is `B(p_e - s₁)` with
`0 ≤ s₁ ≤ 0.06 ε` (or on the cap, `h(c₁) ≤ h_+`), `ε ≥ 0.49 h_+`, `s₀ ≤ 2ε ≤ p_e` and
`ℓ(p_e - 2ε) ≥ 0.99 ℓ(p_e)`, then `h(c₀) - h(c₁) ≥ 0.4 ℓ(p_e) h_+²`. -/
theorem hairpin_drop {pe ε s₀ hc₁ : ℝ} (hε : 0.49 * hB pe ≤ ε) (hs0 : 0.94 * ε ≤ s₀)
    (hs02 : s₀ ≤ 2 * ε) (h2e : 2 * ε ≤ pe) (hℓ : 0.99 * ellB pe ≤ ellB (pe - 2 * ε))
    (hcases : (∃ s₁, 0 ≤ s₁ ∧ s₁ ≤ 0.06 * ε ∧ hc₁ = hB (pe - s₁)) ∨ hc₁ ≤ hB pe) :
    0.4 * ellB pe * hB pe ^ 2 ≤ hB (pe - s₀) - hc₁ := by
  have hp := hB_pos pe
  have hε0 : 0 < ε := by nlinarith
  have hl := ellB_pos pe
  have hl2 : 0.99 * ellB pe ≤ ellB (pe - s₀) :=
    hℓ.trans (ellB_mono (by linarith) (by linarith))
  -- `h(p_e - s₀) ≥ h(p_e - s₁) e^{ℓ(p_e - s₀)(s₀ - s₁)}` for `s₁ ≤ 0.06 ε`
  have key : ∀ s₁, 0 ≤ s₁ → s₁ ≤ 0.06 * ε →
      0.4 * ellB pe * hB pe ^ 2 ≤ hB (pe - s₀) - hB (pe - s₁) := by
    intro s₁ h1 h2
    have hd := hB_drop (a := pe - s₀) (b := pe - s₁) (by linarith) (by linarith)
    rw [show pe - s₁ - (pe - s₀) = s₀ - s₁ by ring] at hd
    set X := ellB (pe - s₀) * (s₀ - s₁)
    have hX : 0.99 * ellB pe * (0.88 * ε) ≤ X :=
      mul_le_mul hl2 (by linarith) (by positivity) (ellB_pos _).le
    have hb1 : hB pe ≤ hB (pe - s₁) := hB_strictAnti.antitone (by linarith)
    have he : 1 + X ≤ exp X := by linarith [add_one_le_exp X]
    have hd' : hB (pe - s₁) * exp X ≤ hB (pe - s₀) := by
      rw [exp_neg] at hd
      have := exp_pos X
      rw [← div_eq_mul_inv, le_div_iff₀ this] at hd
      exact hd
    have hX0 : 0 ≤ X := le_trans (by positivity) hX
    have : hB (pe - s₁) * X ≤ hB (pe - s₀) - hB (pe - s₁) := by
      have := mul_le_mul_of_nonneg_left he (hB_pos (pe - s₁)).le
      linarith
    have h3 : hB pe * X ≤ hB (pe - s₁) * X := mul_le_mul_of_nonneg_right hb1 hX0
    have h5 : hB pe * (0.99 * ellB pe * (0.88 * ε)) ≤ hB pe * X := mul_le_mul_of_nonneg_left hX hp.le
    have h6 : 0.49 * hB pe * (hB pe * ellB pe) ≤ ε * (hB pe * ellB pe) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    nlinarith
  rcases hcases with ⟨s₁, h1, h2, rfl⟩ | hcap
  · exact key s₁ h1 h2
  · have := key 0 le_rfl (by positivity)
    rw [sub_zero] at this
    linarith

/-- `h_- = h(p_e + π) ≤ 0.01 h_+` for `p_e ≥ 0` (in fact `≤ e^{-4π} h_+`). -/
theorem bead_hminus {pe : ℝ} (hpe : 0 ≤ pe) : hB (pe + π) ≤ 0.01 * hB pe := by
  have e : pe + π = pe + 2 * (π / 2) := by ring
  rw [e, hB_add_two_mul]
  have hs := sinh_add_sub_ge (a := pe / 2) (d := π / 2) (by linarith) (by positivity)
  have hc := one_le_cosh (pe / 2)
  have hpi := pi_gt_d6
  have h1 : exp (-8 * (sinh (pe / 2 + π / 2) - sinh (pe / 2))) ≤ exp (-12) :=
    exp_le_exp.2 (by nlinarith)
  have h2 : exp (-12) ≤ (0.01 : ℝ) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h4 : (5 : ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
    have : (5 : ℝ) ^ 3 ≤ exp 4 ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
    rw [← exp_nat_mul] at this
    norm_num at this ⊢; linarith
  have := hB_pos pe
  nlinarith

/-- **The corner `c₃` on `α`**: for `p_e ≥ 2π` and `0 ≤ s₃ ≤ 1.07 ε`, `ε ≤ h_+/2`:
`h(A(p_e + π - s₃)) ≤ 2 h_-` (the step "`ℓ(p_e + π) ε → 0`", here for every `T ≥ 1`). -/
theorem hairpin_c3 {pe s₃ : ℝ} (hpe : 2 * π ≤ pe) (hs0 : 0 ≤ s₃)
    (hs : s₃ ≤ 1.07 * (hB pe / 2)) : hB (pe + π - s₃) ≤ 2 * hB (pe + π) := by
  have hpi := pi_gt_d6
  have hpi' := pi_lt_d6
  have hpe0 : 0 ≤ pe := by linarith
  have hs3 : s₃ ≤ π := by
    have := (bead_ak hpe).2.1
    have h4 := four_le_ellB pe
    have hp := hB_pos pe
    nlinarith
  have hr := hB_rise (a := pe + π - s₃) (b := pe + π) (by linarith) (by linarith)
  rw [show pe + π - (pe + π - s₃) = s₃ by ring] at hr
  have hl := ellB_add_le pe (show 0 ≤ π by positivity)
  have he : exp (π / 2) ≤ 4.810479 :=
    (exp_le_exp.2 (by linarith)).trans epi2_hi
  have hak := (bead_ak hpe).2.1
  have hlp := ellB_pos pe
  have hX : ellB (pe + π) * s₃ ≤ 1 / 2 := by
    have h1 : ellB (pe + π) * s₃ ≤ ellB pe * 4.810479 * (1.07 * (hB pe / 2)) :=
      mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left he hlp.le)) hs hs0 (by positivity)
    nlinarith
  have he2 : exp (ellB (pe + π) * s₃) ≤ 2 := by
    refine (exp_le_exp.2 hX).trans ?_
    exact exp_le_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have := hB_pos (pe + π)
  nlinarith

/-- **The last inequality of Lemma `sp:Bhair`**: for `p_e ≥ 2` (`y = p_e/2 ≥ 1`),
`h(p_e + π) < 0.2 ℓ(p_e) h(p_e)²` (`cosh(π/2) > 2`, `0.8 cosh y ≥ 0.8 cosh 1 > 1`). -/
theorem hairpin_final {pe : ℝ} (hpe : 2 ≤ pe) : hB (pe + π) < 0.2 * ellB pe * hB pe ^ 2 := by
  obtain ⟨hc2, hc1⟩ := bead_cosh_pi_div_two
  set y := pe / 2
  have hy : 1 ≤ y := by simp only [y]; linarith
  have hsa : 0 < sinh (π / 2) := sinh_pos_iff.2 (by positivity)
  have hsy : 0 ≤ sinh y := sinh_nonneg_iff.2 (by linarith)
  have hcy := cosh_pos y
  have key : 2 * sinh y < sinh (y + π / 2) := by rw [sinh_add]; nlinarith
  have e1 : hB (pe + π) = exp (-8 * sinh (y + π / 2)) := by
    unfold hB; congr 3; simp only [y]; ring
  have e2 : hB pe ^ 2 = exp (-16 * sinh y) := by
    unfold hB; rw [← exp_nat_mul]; congr 1; simp only [y]; push_cast; ring
  have hcy1 : cosh 1 ≤ cosh y := cosh_le_cosh.2 (by
    rw [abs_of_pos one_pos, abs_of_pos (by linarith)]; exact hy)
  have h4 : 1 < 0.2 * ellB pe := by unfold ellB; linarith
  rw [e1, e2]
  have h3 : exp (-8 * sinh (y + π / 2)) < exp (-16 * sinh y) := exp_lt_exp.2 (by linarith)
  have := exp_pos (-16 * sinh y)
  nlinarith

/-- **Lemma `sp:Bhair`, the identity step**: with the flag `h(c₀) - h(c₁) = h(c₃) - h(c₂)`,
`h(c₂) > 0`, `h(c₃) ≤ 2 h(p_e + π)` and the hypotheses of `hairpin_drop`, `p_e ≥ 2`: no square. -/
theorem hairpin_core {pe ε s₀ hc₁ hc₂ hc₃ : ℝ} (hpe : 2 ≤ pe) (hε : 0.49 * hB pe ≤ ε)
    (hs0 : 0.94 * ε ≤ s₀) (hs02 : s₀ ≤ 2 * ε) (h2e : 2 * ε ≤ pe)
    (hℓ : 0.99 * ellB pe ≤ ellB (pe - 2 * ε))
    (hcases : (∃ s₁, 0 ≤ s₁ ∧ s₁ ≤ 0.06 * ε ∧ hc₁ = hB (pe - s₁)) ∨ hc₁ ≤ hB pe)
    (flag : hB (pe - s₀) - hc₁ = hc₃ - hc₂) (hc₂0 : 0 < hc₂) (hc₃le : hc₃ ≤ 2 * hB (pe + π)) :
    False := by
  have h1 := hairpin_drop hε hs0 hs02 h2e hℓ hcases
  have h2 := hairpin_final hpe
  linarith

end Gap
