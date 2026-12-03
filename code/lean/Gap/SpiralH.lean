import Gap.PoincareMiranda
import Gap.SquareAlgebra

/-!
# Form II with arguments, and the window criterion `sp:H` (strictly decreasing `g`)

Paper: `papers/spirals/sp_monotone.tex`, Theorem `sp:H` (window criterion), with Lemma
`sp:formII` of `sp_equations.tex`; referee account `drafts/referee-theorem-M.md`, sections 1, 2.

The spiral is `Z(t) = √(g t) e^{it}` (`spiralPt`).  For `(m, φ)` put `u₀ = m + φ`, `u₂ = m - φ`,
`r_i = √(g u_i)`, `Σ = (r₀+r₂)/2`, `δ = (r₂-r₀)/2`, `C = cos φ`, `S = sin φ` and
`v_out = Σ(C+S) + iδ(C-S)`, `v_in = Σ(C-S) + iδ(C+S)`; in the frame rotated by `e^{-im}` the
outer and inner corners of the square on the diagonal `Z(u₀) Z(u₂)` are `v_out` and `conj v_in`
(`formII_normSq`).  `α_out = arg v_out`, `α_in = arg v_in`, `ψ_out = m + α_out - 2πa`,
`ψ_in = m - α_in + 2πb`, `E_out = |v_out|² - g(ψ_out)`, `E_in = |v_in|² - g(ψ_in)`.
-/

open Set Complex

namespace Gap

/-- The monotone spiral `r² = g(θ)`: `Z(t) = √(g t) e^{it}`. -/
noncomputable def spiralPt (g : ℝ → ℝ) (t : ℝ) : ℂ := (Real.sqrt (g t) : ℂ) * Complex.exp (t * I)

/-- Four points are the corners `z + w, z + iw, z - w, z - iw` (in this order) of a square of
positive side (`w ≠ 0`). -/
def IsSquareCorners (p₀ p₁ p₂ p₃ : ℂ) : Prop :=
  ∃ z w : ℂ, w ≠ 0 ∧ p₀ = z + w ∧ p₁ = z + I * w ∧ p₂ = z - w ∧ p₃ = z - I * w

section defs

variable (g : ℝ → ℝ)

/-- `Σ = (r(m+φ) + r(m-φ))/2`. -/
noncomputable def fSg (m φ : ℝ) : ℝ := (Real.sqrt (g (m + φ)) + Real.sqrt (g (m - φ))) / 2
/-- `δ = (r(m-φ) - r(m+φ))/2`. -/
noncomputable def fDl (m φ : ℝ) : ℝ := (Real.sqrt (g (m - φ)) - Real.sqrt (g (m + φ))) / 2

/-- `v_out = Σ(C+S) + iδ(C-S)`. -/
noncomputable def vOut (m φ : ℝ) : ℂ :=
  ((fSg g m φ * (Real.cos φ + Real.sin φ) : ℝ) : ℂ) +
    ((fDl g m φ * (Real.cos φ - Real.sin φ) : ℝ) : ℂ) * I
/-- `v_in = Σ(C-S) + iδ(C+S)`. -/
noncomputable def vIn (m φ : ℝ) : ℂ :=
  ((fSg g m φ * (Real.cos φ - Real.sin φ) : ℝ) : ℂ) +
    ((fDl g m φ * (Real.cos φ + Real.sin φ) : ℝ) : ℂ) * I

/-- `ψ_out = m + α_out - 2πa`. -/
noncomputable def psiOut (a : ℕ) (m φ : ℝ) : ℝ := m + arg (vOut g m φ) - 2 * Real.pi * a
/-- `ψ_in = m - α_in + 2πb`. -/
noncomputable def psiIn (b : ℕ) (m φ : ℝ) : ℝ := m - arg (vIn g m φ) + 2 * Real.pi * b
/-- `E_out = |v_out|² - g(ψ_out)`. -/
noncomputable def EOut (a : ℕ) (m φ : ℝ) : ℝ := normSq (vOut g m φ) - g (psiOut g a m φ)
/-- `E_in = |v_in|² - g(ψ_in)`. -/
noncomputable def EIn (b : ℕ) (m φ : ℝ) : ℝ := normSq (vIn g m φ) - g (psiIn g b m φ)

end defs

@[simp] lemma vOut_re (g : ℝ → ℝ) (m φ : ℝ) :
    (vOut g m φ).re = fSg g m φ * (Real.cos φ + Real.sin φ) := by simp [vOut, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
@[simp] lemma vOut_im (g : ℝ → ℝ) (m φ : ℝ) :
    (vOut g m φ).im = fDl g m φ * (Real.cos φ - Real.sin φ) := by simp [vOut, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
@[simp] lemma vIn_re (g : ℝ → ℝ) (m φ : ℝ) :
    (vIn g m φ).re = fSg g m φ * (Real.cos φ - Real.sin φ) := by simp [vIn, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
@[simp] lemma vIn_im (g : ℝ → ℝ) (m φ : ℝ) :
    (vIn g m φ).im = fDl g m φ * (Real.cos φ + Real.sin φ) := by simp [vIn, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-! ### Elementary facts -/

lemma sin_le_cos_of_le_pi_div_four {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 4) :
    Real.sin φ ≤ Real.cos φ := by
  rw [← Real.sin_pi_div_two_sub]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith)

/-- A complex number with `0 ≤ im ≤ re`, `re > 0`, has argument in `[0, π/4]`. -/
lemma arg_le_pi_div_four {v : ℂ} (hre : 0 < v.re) (him : 0 ≤ v.im) (hle : v.im ≤ v.re) :
    arg v ≤ Real.pi / 4 := by
  rw [arg_of_re_nonneg hre.le, Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, Real.sin_pi_div_four]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 (fun h => by rw [h] at hre; simp at hre)
  rw [div_le_iff₀ hn]
  have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  by_contra hcon
  push Not at hcon
  have hpos : 0 ≤ Real.sqrt 2 / 2 * ‖v‖ := by positivity
  have := mul_self_lt_mul_self hpos hcon
  nlinarith

/-- The facts about one point `(m, φ)` of the rectangle. -/
structure PointFacts (g : ℝ → ℝ) (m φ : ℝ) : Prop where
  sg_pos : 0 < fSg g m φ
  dl_nonneg : 0 ≤ fDl g m φ
  dl_le : fDl g m φ ≤ fSg g m φ
  dl_pos : 0 < φ → 0 < fDl g m φ
  out_slit : vOut g m φ ∈ slitPlane
  in_slit : vIn g m φ ∈ slitPlane
  out_arg_nonneg : 0 ≤ arg (vOut g m φ)
  out_arg_le : arg (vOut g m φ) ≤ Real.pi / 4
  in_arg_nonneg : 0 ≤ arg (vIn g m φ)
  in_arg_le : arg (vIn g m φ) ≤ Real.pi / 2
  sum_normSq : normSq (vOut g m φ) + normSq (vIn g m φ) = g (m + φ) + g (m - φ)

lemma pointFacts {g : ℝ → ℝ} {θ₀ : ℝ} (hgs : StrictAntiOn g (Ici θ₀))
    (hgp : ∀ t ∈ Ici θ₀, 0 < g t) {m φ : ℝ} (hm : θ₀ ≤ m - φ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ Real.pi / 4) : PointFacts g m φ := by
  have hu2 : m - φ ∈ Ici θ₀ := hm
  have hu0 : m + φ ∈ Ici θ₀ := by simp only [mem_Ici]; linarith
  have hg0 := hgp _ hu0
  have hg2 := hgp _ hu2
  have hr0 : 0 < Real.sqrt (g (m + φ)) := Real.sqrt_pos.2 hg0
  have hle : g (m + φ) ≤ g (m - φ) := hgs.antitoneOn hu2 hu0 (by linarith)
  have hr02 : Real.sqrt (g (m + φ)) ≤ Real.sqrt (g (m - φ)) := Real.sqrt_le_sqrt hle
  have hC : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hS : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hSC := sin_le_cos_of_le_pi_div_four hφ0 hφ1
  have sg_pos : 0 < fSg g m φ := by unfold fSg; positivity
  have dl_nonneg : 0 ≤ fDl g m φ := by unfold fDl; linarith
  have dl_le : fDl g m φ ≤ fSg g m φ := by unfold fDl fSg; linarith
  have dl_pos : 0 < φ → 0 < fDl g m φ := fun h => by
    have : g (m + φ) < g (m - φ) := hgs hu2 hu0 (by linarith)
    have := Real.sqrt_lt_sqrt hg0.le this
    unfold fDl; linarith
  have out_re : 0 < (vOut g m φ).re := by rw [vOut_re]; positivity
  have out_im : 0 ≤ (vOut g m φ).im := by rw [vOut_im]; exact mul_nonneg dl_nonneg (by linarith)
  have in_re : 0 ≤ (vIn g m φ).re := by rw [vIn_re]; exact mul_nonneg sg_pos.le (by linarith)
  have in_im : 0 ≤ (vIn g m φ).im := by rw [vIn_im]; exact mul_nonneg dl_nonneg (by linarith)
  have in_slit : vIn g m φ ∈ slitPlane := by
    rcases hφ0.lt_or_eq with h | h
    · right
      rw [vIn_im]; exact (mul_pos (dl_pos h) (by linarith)).ne'
    · left
      have h1 : Real.cos φ - Real.sin φ = 1 := by rw [← h]; simp
      rw [vIn_re, h1, mul_one]; exact sg_pos
  refine ⟨sg_pos, dl_nonneg, dl_le, dl_pos, Or.inl out_re, in_slit,
    arg_nonneg_iff.2 out_im, ?_, arg_nonneg_iff.2 in_im, arg_le_pi_div_two_iff.2 (Or.inl in_re),
    ?_⟩
  · refine arg_le_pi_div_four out_re out_im ?_
    rw [vOut_re, vOut_im]
    have : fDl g m φ * (Real.cos φ - Real.sin φ) ≤ fSg g m φ * (Real.cos φ - Real.sin φ) :=
      mul_le_mul_of_nonneg_right dl_le (by linarith)
    nlinarith
  · have h0 : Real.sqrt (g (m + φ)) ^ 2 = g (m + φ) := Real.sq_sqrt hg0.le
    have h2 : Real.sqrt (g (m - φ)) ^ 2 = g (m - φ) := Real.sq_sqrt hg2.le
    have hcs := Real.cos_sq_add_sin_sq φ
    rw [normSq_apply, normSq_apply, vOut_re, vOut_im, vIn_re, vIn_im, ← h0, ← h2]
    unfold fSg fDl
    linear_combination (((Real.sqrt (g (m + φ)) + Real.sqrt (g (m - φ))) / 2) ^ 2 * 2 +
      ((Real.sqrt (g (m - φ)) - Real.sqrt (g (m + φ))) / 2) ^ 2 * 2) * hcs

/-! ### Form II: the square from a zero (S2) -/

lemma exp_shift (m α : ℝ) (n : ℕ) :
    Complex.exp (((m + α - 2 * Real.pi * n : ℝ) : ℂ) * I) =
      Complex.exp (m * I) * Complex.exp (α * I) := by
  have : ((m + α - 2 * Real.pi * n : ℝ) : ℂ) * I = (m * I + α * I) - n * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, div_one]

lemma exp_shift' (m α : ℝ) (n : ℕ) :
    Complex.exp (((m - α + 2 * Real.pi * n : ℝ) : ℂ) * I) =
      Complex.exp (m * I) * (starRingEnd ℂ) (Complex.exp (α * I)) := by
  have : ((m - α + 2 * Real.pi * n : ℝ) : ℂ) * I = (m * I + (starRingEnd ℂ) (α * I)) +
      n * (2 * Real.pi * I) := by
    simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
    Complex.exp_conj]

/-- `‖v‖ e^{-i arg v} = conj v`. -/
lemma norm_mul_conj_exp_arg (v : ℂ) :
    (‖v‖ : ℂ) * (starRingEnd ℂ) (Complex.exp (arg v * I)) = (starRingEnd ℂ) v := by
  conv_rhs => rw [← norm_mul_exp_arg_mul_I v]
  rw [map_mul, conj_ofReal]

/-- **Form II, the square from a zero.**  If `E_out = E_in = 0` at `(m, φ)` with `φ > 0` (and
`Σ > 0`), the four points `Z(m+φ), Z(ψ_in), Z(m-φ), Z(ψ_out)` are, in this order, the corners of
a square of positive side. -/
theorem square_of_zero {g : ℝ → ℝ} {a b : ℕ} {m φ : ℝ} (hsg : 0 < fSg g m φ)
    (hφ : 0 < Real.sin φ) (hout : EOut g a m φ = 0) (hin : EIn g b m φ = 0) :
    IsSquareCorners (spiralPt g (m + φ)) (spiralPt g (psiIn g b m φ)) (spiralPt g (m - φ))
      (spiralPt g (psiOut g a m φ)) := by
  set r₀ := Real.sqrt (g (m + φ))
  set r₂ := Real.sqrt (g (m - φ))
  set C := Real.cos φ
  set S := Real.sin φ
  set e := Complex.exp (m * I)
  set z₀ : ℂ := r₀ * (C + I * S)
  set z₂ : ℂ := r₂ * (C - I * S)
  have hz0 : spiralPt g (m + φ) = e * z₀ := by
    simp only [spiralPt, z₀, e, C, S, r₀]
    rw [show ((m + φ : ℝ) : ℂ) * I = m * I + φ * I by push_cast; ring, Complex.exp_add,
      Complex.exp_mul_I (φ : ℂ), ← ofReal_cos, ← ofReal_sin]
    ring
  have hz2 : spiralPt g (m - φ) = e * z₂ := by
    simp only [spiralPt, z₂, e, C, S, r₂]
    rw [show ((m - φ : ℝ) : ℂ) * I = m * I + (-φ : ℝ) * I by push_cast; ring, Complex.exp_add,
      Complex.exp_mul_I ((-φ : ℝ) : ℂ), ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hvout : vOut g m φ = (z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2) := by
    apply Complex.ext <;> simp [z₀, z₂, fSg, fDl, r₀, r₂, C, S, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  have hvin : (starRingEnd ℂ) (vIn g m φ) = (z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2) := by
    apply Complex.ext <;> simp [z₀, z₂, fSg, fDl, r₀, r₂, C, S, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  have hgout : g (psiOut g a m φ) = normSq (vOut g m φ) := by
    unfold EOut at hout; linarith
  have hgin : g (psiIn g b m φ) = normSq (vIn g m φ) := by
    unfold EIn at hin; linarith
  have hpout : spiralPt g (psiOut g a m φ) = e * vOut g m φ := by
    simp only [spiralPt]
    rw [hgout, ← Complex.norm_def]
    simp only [psiOut]
    rw [exp_shift, mul_left_comm, norm_mul_exp_arg_mul_I]
  have hpin : spiralPt g (psiIn g b m φ) = e * (starRingEnd ℂ) (vIn g m φ) := by
    simp only [spiralPt]
    rw [hgin, ← Complex.norm_def]
    simp only [psiIn]
    rw [exp_shift', mul_left_comm, norm_mul_conj_exp_arg]
  refine ⟨e * ((z₀ + z₂) / 2), e * ((z₀ - z₂) / 2), ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (Complex.exp_ne_zero _) (fun h => ?_)
    have := congrArg Complex.im h
    simp [z₀, z₂] at this
    have h2 : (r₀ + r₂) * S = 0 := by linarith
    have : r₀ + r₂ = 2 * fSg g m φ := by simp only [fSg, r₀, r₂]; ring
    rw [this] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  · rw [hz0]; ring
  · rw [hpin, hvin]; ring
  · rw [hz2]; ring
  · rw [hpout, hvout]; ring

/-! ### The window criterion `sp:H` (S3) -/

section window

variable {g : ℝ → ℝ} {θ₀ : ℝ}

lemma rect_mem {a : ℕ} (ha : 1 ≤ a) {m₁ m₂ : ℝ} (hm : θ₀ ≤ m₁ - 2 * Real.pi * a) {p : ℝ × ℝ}
    (hp : p ∈ Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4)) :
    θ₀ ≤ p.1 - p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi / 4 ∧ θ₀ ≤ p.1 - 2 * Real.pi * a ∧ m₁ ≤ p.1 ∧
      p.1 ≤ m₂ := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hpi := Real.pi_pos
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨?_, h3, h4, by linarith, h1, h2⟩
  nlinarith

lemma continuousOn_EOut_EIn (hgc : ContinuousOn g (Ici θ₀)) (hgs : StrictAntiOn g (Ici θ₀))
    (hgp : ∀ t ∈ Ici θ₀, 0 < g t) {a b : ℕ} (ha : 1 ≤ a) {m₁ m₂ : ℝ}
    (hm : θ₀ ≤ m₁ - 2 * Real.pi * a) :
    ContinuousOn (fun p : ℝ × ℝ => EOut g a p.1 p.2) (Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4)) ∧
      ContinuousOn (fun p : ℝ × ℝ => EIn g b p.1 p.2) (Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4)) := by
  set Q := Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4)
  have hpi := Real.pi_pos
  have hfacts : ∀ p ∈ Q, PointFacts g p.1 p.2 := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := rect_mem ha hm hp
    exact pointFacts hgs hgp h1 h2 h3
  have hplus : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (g (p.1 + p.2))) Q := by
    refine Real.continuous_sqrt.comp_continuousOn (hgc.comp (by fun_prop : Continuous
      fun p : ℝ × ℝ => p.1 + p.2).continuousOn fun p hp => ?_)
    obtain ⟨h1, h2, -⟩ := rect_mem ha hm hp
    simp only [mem_Ici]; linarith
  have hminus : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (g (p.1 - p.2))) Q := by
    refine Real.continuous_sqrt.comp_continuousOn (hgc.comp (by fun_prop : Continuous
      fun p : ℝ × ℝ => p.1 - p.2).continuousOn fun p hp => ?_)
    exact (rect_mem ha hm hp).1
  have hSg : ContinuousOn (fun p : ℝ × ℝ => fSg g p.1 p.2) Q := by
    simp only [fSg]; exact (hplus.add hminus).div_const _
  have hDl : ContinuousOn (fun p : ℝ × ℝ => fDl g p.1 p.2) Q := by
    simp only [fDl]; exact (hminus.sub hplus).div_const _
  have hcos : Continuous fun p : ℝ × ℝ => Real.cos p.2 := by fun_prop
  have hsin : Continuous fun p : ℝ × ℝ => Real.sin p.2 := by fun_prop
  have hvo : ContinuousOn (fun p : ℝ × ℝ => vOut g p.1 p.2) Q := by
    simp only [vOut]
    exact (continuous_ofReal.comp_continuousOn (hSg.mul (hcos.add hsin).continuousOn)).add
      ((continuous_ofReal.comp_continuousOn (hDl.mul (hcos.sub hsin).continuousOn)).mul
        continuousOn_const)
  have hvi : ContinuousOn (fun p : ℝ × ℝ => vIn g p.1 p.2) Q := by
    simp only [vIn]
    exact (continuous_ofReal.comp_continuousOn (hSg.mul (hcos.sub hsin).continuousOn)).add
      ((continuous_ofReal.comp_continuousOn (hDl.mul (hcos.add hsin).continuousOn)).mul
        continuousOn_const)
  have hao : ContinuousOn (fun p : ℝ × ℝ => arg (vOut g p.1 p.2)) Q := fun p hp =>
    (continuousAt_arg (hfacts p hp).out_slit).comp_continuousWithinAt
      (f := fun p : ℝ × ℝ => vOut g p.1 p.2) (hvo p hp)
  have hai : ContinuousOn (fun p : ℝ × ℝ => arg (vIn g p.1 p.2)) Q := fun p hp =>
    (continuousAt_arg (hfacts p hp).in_slit).comp_continuousWithinAt
      (f := fun p : ℝ × ℝ => vIn g p.1 p.2) (hvi p hp)
  have hpo : ContinuousOn (fun p : ℝ × ℝ => psiOut g a p.1 p.2) Q := by
    simp only [psiOut]
    exact (continuousOn_fst.add hao).sub continuousOn_const
  have hpi' : ContinuousOn (fun p : ℝ × ℝ => psiIn g b p.1 p.2) Q := by
    simp only [psiIn]
    exact (continuousOn_fst.sub hai).add continuousOn_const
  have hgo : ContinuousOn (fun p : ℝ × ℝ => g (psiOut g a p.1 p.2)) Q := by
    refine hgc.comp hpo fun p hp => ?_
    obtain ⟨-, -, -, h4, -⟩ := rect_mem ha hm hp
    have := (hfacts p hp).out_arg_nonneg
    simp only [mem_Ici, psiOut]; linarith
  have hgi : ContinuousOn (fun p : ℝ × ℝ => g (psiIn g b p.1 p.2)) Q := by
    refine hgc.comp hpi' fun p hp => ?_
    obtain ⟨-, -, -, h4, -⟩ := rect_mem ha hm hp
    have := (hfacts p hp).in_arg_le
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [mem_Ici, psiIn]; nlinarith
  constructor
  · simp only [EOut]
    exact (Complex.continuous_normSq.comp_continuousOn hvo).sub hgo
  · simp only [EIn]
    exact (Complex.continuous_normSq.comp_continuousOn hvi).sub hgi

lemma EIn_bot {b : ℕ} {x : ℝ} (hg : 0 ≤ g x) : EIn g b x 0 = g x - g (x + 2 * Real.pi * b) := by
  have hv : vIn g x 0 = (Real.sqrt (g x) : ℂ) := by
    apply Complex.ext <;> simp [fSg, fDl]
  have harg : arg (vIn g x 0) = 0 := by rw [hv]; exact arg_ofReal_of_nonneg (Real.sqrt_nonneg _)
  simp only [EIn, psiIn]
  rw [harg, hv, normSq_ofReal, sub_zero, ← sq, Real.sq_sqrt hg]

lemma EIn_top {b : ℕ} {x : ℝ} (hδ : 0 < fDl g x (Real.pi / 4)) :
    EIn g b x (Real.pi / 4) =
      (Real.sqrt (g (x - Real.pi / 4)) - Real.sqrt (g (x + Real.pi / 4))) ^ 2 / 2 -
        g (x - Real.pi / 4 + 2 * Real.pi * b - Real.pi / 4) := by
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hre : (vIn g x (Real.pi / 4)).re = 0 := by rw [vIn_re, hc, hs, sub_self, mul_zero]
  have him : (vIn g x (Real.pi / 4)).im = fDl g x (Real.pi / 4) * Real.sqrt 2 := by
    rw [vIn_im, hc, hs]; ring
  have harg : arg (vIn g x (Real.pi / 4)) = Real.pi / 2 :=
    arg_eq_pi_div_two_iff.2 ⟨hre, by rw [him]; positivity⟩
  have hns : normSq (vIn g x (Real.pi / 4)) =
      (Real.sqrt (g (x - Real.pi / 4)) - Real.sqrt (g (x + Real.pi / 4))) ^ 2 / 2 := by
    rw [normSq_apply, hre, him, zero_mul, zero_add,
      show ∀ y : ℝ, y * Real.sqrt 2 * (y * Real.sqrt 2) = y ^ 2 * Real.sqrt 2 ^ 2 from
        fun y => by ring, h2]
    simp only [fDl]; ring
  simp only [EIn, psiIn]
  rw [harg, hns]
  ring_nf

set_option maxHeartbeats 2000000 in
/-- **Theorem `sp:H` (window criterion), strictly decreasing `g`.**  `a, b ≥ 1`;
`f ∈ F_{a,b}`: `g(f - A_F) + g(f + B_F) > 2g(f)`; `s ∈ S_{a,b}`: `g(s - A_S) + g(s + B_S) < 2g(s)`
(`A_F = 2πa - π/2`, `B_F = 2πb + π/4`, `A_S = 2πa + π/4`, `B_S = 2πb - 3π/4`); `s ≥ f + π/2`;
`g` positive, continuous and strictly decreasing on `[θ₀, ∞)` with `θ₀ ≤ f + π/4 - 2πa` (the
window `J` lies in the domain); no cliff in `[f, s - π/2]`.  Then there are parameters
`t₃ < t₂ < t₀ < t₁` in `J = [f + π/4 - 2πa, s - π/4 + 2πb]` whose points `Z(t₀), Z(t₁), Z(t₂),
Z(t₃)` are, in this order, the corners of a square of positive side; `t₀, t₂ = m ± φ` with
`0 < φ < π/4`, `f + π/4 < m < s - π/4`. -/
theorem window_criterion (hgc : ContinuousOn g (Ici θ₀)) (hgs : StrictAntiOn g (Ici θ₀))
    (hgp : ∀ t ∈ Ici θ₀, 0 < g t) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {f s : ℝ}
    (hfs : f + Real.pi / 2 ≤ s) (hdom : θ₀ ≤ f + Real.pi / 4 - 2 * Real.pi * a)
    (hF : 2 * g f < g (f - (2 * Real.pi * a - Real.pi / 2)) + g (f + (2 * Real.pi * b + Real.pi / 4)))
    (hS : g (s - (2 * Real.pi * a + Real.pi / 4)) + g (s + (2 * Real.pi * b - 3 * Real.pi / 4)) <
      2 * g s)
    (hK : ∀ v ∈ Icc f (s - Real.pi / 2),
      (Real.sqrt (g v) - Real.sqrt (g (v + Real.pi / 2))) ^ 2 <
        2 * g (v + 2 * Real.pi * b - Real.pi / 4)) :
    ∃ m φ, f + Real.pi / 4 < m ∧ m < s - Real.pi / 4 ∧ 0 < φ ∧ φ < Real.pi / 4 ∧
      f + Real.pi / 4 - 2 * Real.pi * a ≤ psiOut g a m φ ∧ psiOut g a m φ < m - φ ∧
      m + φ < psiIn g b m φ ∧ psiIn g b m φ ≤ s - Real.pi / 4 + 2 * Real.pi * b ∧
      IsSquareCorners (spiralPt g (m + φ)) (spiralPt g (psiIn g b m φ)) (spiralPt g (m - φ))
        (spiralPt g (psiOut g a m φ)) := by
  have hpi := Real.pi_pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set m₁ := f + Real.pi / 4
  set m₂ := s - Real.pi / 4
  have hm1d : m₁ = f + Real.pi / 4 := rfl
  have hm2d : m₂ = s - Real.pi / 4 := rfl
  have hm : θ₀ ≤ m₁ - 2 * Real.pi * a := hdom
  have hm12 : m₁ ≤ m₂ := by simp only [m₁]; linarith
  have hmono : AntitoneOn g (Ici θ₀) := hgs.antitoneOn
  have hθf : θ₀ ≤ f := by nlinarith
  obtain ⟨hcO, hcI⟩ := continuousOn_EOut_EIn hgc hgs hgp (b := b) ha hm (m₂ := m₂)
  -- F₁ = S₀ = E_in + E_out, F₂ = -E_in
  have hsum : ∀ m φ, PointFacts g m φ →
      EIn g b m φ + EOut g a m φ =
        g (m + φ) + g (m - φ) - g (psiOut g a m φ) - g (psiIn g b m φ) := fun m φ hP => by
    simp only [EIn, EOut]; linarith [hP.sum_normSq]
  have Fm : ∀ p ∈ Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4), PointFacts g p.1 p.2 := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := rect_mem ha hm hp
    exact pointFacts hgs hgp h1 h2 h3
  have mem : ∀ x ∈ Icc m₁ m₂, ∀ y ∈ Icc (0 : ℝ) (Real.pi / 4),
      (x, y) ∈ Icc m₁ m₂ ×ˢ Icc 0 (Real.pi / 4) := fun x hx y hy => ⟨hx, hy⟩
  have ge : ∀ t, θ₀ ≤ t → t ∈ Ici θ₀ := fun t h => h
  obtain ⟨m, hmQ, φ, hφQ, hz1, hz2⟩ := poincare_miranda_strict hm12 (by positivity : (0 : ℝ) ≤ Real.pi / 4)
    (F₁ := fun m φ => EIn g b m φ + EOut g a m φ) (F₂ := fun m φ => -EIn g b m φ)
    (hcI.add hcO) hcI.neg
    (fun y hy => by
      -- left side `m = f + π/4`
      have hP := Fm _ (mem _ ⟨le_rfl, hm12⟩ _ hy)
      simp only at hP ⊢
      rw [hsum _ _ hP]
      have h1' : g (m₁ + y) ≤ g f := hmono (ge _ hθf) (ge _ (by linarith [hy.1]))
        (by linarith [hy.1])
      have h2 : g (m₁ - y) ≤ g f := hmono (ge _ hθf) (ge _ (by linarith [hy.2]))
        (by linarith [hy.2])
      have h3 : g (f - (2 * Real.pi * a - Real.pi / 2)) ≤ g (psiOut g a m₁ y) := by
        refine hmono (ge _ ?_) (ge _ (by nlinarith)) ?_
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
        · simp only [psiOut]; linarith [hP.out_arg_le]
      have h4 : g (f + (2 * Real.pi * b + Real.pi / 4)) ≤ g (psiIn g b m₁ y) := by
        refine hmono (ge _ ?_) (ge _ (by nlinarith)) ?_
        · simp only [psiIn]; nlinarith [hP.in_arg_le]
        · simp only [psiIn]; linarith [hP.in_arg_nonneg]
      linarith)
    (fun y hy => by
      -- right side `m = s - π/4`
      have hP := Fm _ (mem _ ⟨hm12, le_rfl⟩ _ hy)
      simp only at hP ⊢
      rw [hsum _ _ hP]
      have hθs : θ₀ ≤ s := by linarith
      have h1 : g s ≤ g (m₂ + y) := hmono (ge _ (by nlinarith [hy.1]))
        (ge _ hθs) (by linarith [hy.2])
      have h2 : g s ≤ g (m₂ - y) := hmono (ge _ (by nlinarith [hy.2]))
        (ge _ hθs) (by linarith [hy.1])
      have h3 : g (psiOut g a m₂ y) ≤ g (s - (2 * Real.pi * a + Real.pi / 4)) := by
        refine hmono (ge _ (by nlinarith)) (ge _ ?_) ?_
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
      have h4 : g (psiIn g b m₂ y) ≤ g (s + (2 * Real.pi * b - 3 * Real.pi / 4)) := by
        refine hmono (ge _ (by nlinarith)) (ge _ ?_) ?_
        · simp only [psiIn]; nlinarith [hP.in_arg_le]
        · simp only [psiIn]; linarith [hP.in_arg_le]
      linarith)
    (fun x hx => by
      -- bottom side `φ = 0`: `E_in = g(m) - g(m + 2πb) > 0`
      simp only [neg_neg, Left.neg_neg_iff]
      have hθx : θ₀ ≤ x := by nlinarith [hx.1]
      rw [EIn_bot (hgp x hθx).le]
      have : g (x + 2 * Real.pi * b) < g x := hgs (ge _ hθx) (ge _ (by nlinarith)) (by nlinarith)
      linarith)
    (fun x hx => by
      -- top side `φ = π/4`: `E_in < 0` iff `v = m - π/4` is not a cliff
      simp only [Left.neg_pos_iff]
      have hP := Fm _ (mem _ hx _ ⟨by positivity, le_rfl⟩)
      rw [EIn_top (hP.dl_pos (by positivity))]
      have hv : x - Real.pi / 4 ∈ Icc f (s - Real.pi / 2) := by
        constructor <;> linarith [hx.1, hx.2]
      have := hK _ hv
      rw [show x - Real.pi / 4 + Real.pi / 2 = x + Real.pi / 4 by ring] at this
      linarith)
  -- the zero
  have hin : EIn g b m φ = 0 := by linarith
  have hout : EOut g a m φ = 0 := by linarith
  have hP := Fm _ (mem _ hmQ _ hφQ)
  have hθm : θ₀ ≤ m - 2 * Real.pi * a := by linarith [hmQ.1]
  -- the zero is not on the boundary
  have hφ0 : 0 < φ := by
    rcases hφQ.1.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hθx : θ₀ ≤ m := by nlinarith
      rw [EIn_bot (hgp m hθx).le] at hin
      have : g (m + 2 * Real.pi * b) < g m := hgs (ge _ hθx) (ge _ (by nlinarith)) (by nlinarith)
      linarith
  have hS0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [hφQ.2])
  have hsq := square_of_zero hP.sg_pos hS0 hout hin
  -- strictness of the remaining sides
  have hφ1 : φ < Real.pi / 4 := by
    rcases hφQ.2.lt_or_eq with h | h
    · exact h
    · exfalso
      have hδ := hP.dl_pos hφ0
      rw [h] at hin hδ
      rw [EIn_top hδ] at hin
      have hv : m - Real.pi / 4 ∈ Icc f (s - Real.pi / 2) := by
        constructor <;> linarith [hmQ.1, hmQ.2]
      have := hK _ hv
      rw [show m - Real.pi / 4 + Real.pi / 2 = m + Real.pi / 4 by ring] at this
      linarith
  have hmlo : m₁ < m := by
    rcases hmQ.1.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      -- on the left side the sum is negative
      have h1 : g (m₁ + φ) ≤ g f := hmono (ge _ hθf) (ge _ (by linarith))
        (by linarith)
      have h2 : g (m₁ - φ) ≤ g f := hmono (ge _ hθf) (ge _ (by linarith))
        (by linarith)
      have h3 : g (f - (2 * Real.pi * a - Real.pi / 2)) ≤ g (psiOut g a m₁ φ) := by
        refine hmono (ge _ ?_) (ge _ (by nlinarith)) ?_
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
        · simp only [psiOut]; linarith [hP.out_arg_le]
      have h4 : g (f + (2 * Real.pi * b + Real.pi / 4)) ≤ g (psiIn g b m₁ φ) := by
        refine hmono (ge _ ?_) (ge _ (by nlinarith)) ?_
        · simp only [psiIn]; nlinarith [hP.in_arg_le]
        · simp only [psiIn]; linarith [hP.in_arg_nonneg]
      have := hsum _ _ hP
      linarith
  have hmhi : m < m₂ := by
    rcases hmQ.2.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hθs : θ₀ ≤ s := by linarith
      have h1 : g s ≤ g (m₂ + φ) := hmono (ge _ (by nlinarith))
        (ge _ hθs) (by linarith)
      have h2 : g s ≤ g (m₂ - φ) := hmono (ge _ (by nlinarith))
        (ge _ hθs) (by linarith)
      have h3 : g (psiOut g a m₂ φ) ≤ g (s - (2 * Real.pi * a + Real.pi / 4)) := by
        refine hmono (ge _ (by nlinarith)) (ge _ ?_) ?_
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
        · simp only [psiOut]; linarith [hP.out_arg_nonneg]
      have h4 : g (psiIn g b m₂ φ) ≤ g (s + (2 * Real.pi * b - 3 * Real.pi / 4)) := by
        refine hmono (ge _ (by nlinarith)) (ge _ ?_) ?_
        · simp only [psiIn]; nlinarith [hP.in_arg_le]
        · simp only [psiIn]; linarith [hP.in_arg_le]
      have := hsum _ _ hP
      linarith
  refine ⟨m, φ, hmlo, hmhi, hφ0, hφ1, ?_, ?_, ?_, ?_, hsq⟩
  · simp only [psiOut]; linarith [hP.out_arg_nonneg, hmQ.1]
  · simp only [psiOut]; nlinarith [hP.out_arg_le]
  · simp only [psiIn]; nlinarith [hP.in_arg_le]
  · simp only [psiIn]; linarith [hP.in_arg_nonneg, hmQ.2]

end window

end Gap
