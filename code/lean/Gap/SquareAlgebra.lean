import Mathlib

/-!
# Algebra of squares in `ℂ`: the British flag identity, forms I and II, the bead identity

Papers: `papers/spirals/sp_equations.tex` (Lemma `sp:formI`, Lemma `sp:formII`, the remark
"(S) is the British flag identity"); `drafts/beads-candidate-decision.md`, (BF) and Section 5.2.

Only the algebra is formalised.  What the lemmas of the paper add to it is the statement about
arguments ("the argument of `c + ih` is `π + ω₁`", via `arctan`), which here is a hypothesis:
the curve point is a non-negative real multiple of `c ± ih`.
-/

namespace Gap

open Complex

/-! ### The British flag identity -/

/-- For a parallelogram with diagonals through `z`: `|z+w|² + |z-w|² = 2|z|² + 2|w|²`. -/
lemma normSq_add_add_normSq_sub (z w : ℂ) :
    normSq (z + w) + normSq (z - w) = 2 * normSq z + 2 * normSq w := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im]; ring

/-- **British flag identity for a rectangle**: half-diagonals `w`, `w'` of equal length about
the centre `z`: `|z+w|² + |z-w|² = |z+w'|² + |z-w'|²`. -/
theorem british_flag_rect (z w w' : ℂ) (h : ‖w‖ = ‖w'‖) :
    ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = ‖z + w'‖ ^ 2 + ‖z - w'‖ ^ 2 := by
  simp only [Complex.sq_norm] at *
  rw [normSq_add_add_normSq_sub, normSq_add_add_normSq_sub]
  have : normSq w = normSq w' := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, h]
  rw [this]

/-- **British flag identity for a square** `c + i^k h`, measured from any point `o`:
`|p₀ - o|² + |p₂ - o|² = |p₁ - o|² + |p₃ - o|²`. -/
theorem british_flag_square (c h o : ℂ) :
    ‖c + h - o‖ ^ 2 + ‖c - h - o‖ ^ 2 = ‖c + I * h - o‖ ^ 2 + ‖c - I * h - o‖ ^ 2 := by
  have e : ∀ v : ℂ, c + v - o = (c - o) + v := fun v => by ring
  have e' : ∀ v : ℂ, c - v - o = (c - o) - v := fun v => by ring
  rw [e, e', e, e']
  exact british_flag_rect _ _ _ (by rw [norm_mul, norm_I, one_mul])

/-- **The bead identity** (`beads-candidate-decision.md`, (BF)): if the corners
`p_k = c + i^k h` of a square satisfy `|p_k - o|² = R² (1 + x_k)` (`R ≠ 0`), then
`x₀ + x₂ = x₁ + x₃`. -/
theorem bead_flag {c h o : ℂ} {R x₀ x₁ x₂ x₃ : ℝ} (hR : R ≠ 0)
    (h₀ : ‖c + h - o‖ ^ 2 = R ^ 2 * (1 + x₀)) (h₁ : ‖c + I * h - o‖ ^ 2 = R ^ 2 * (1 + x₁))
    (h₂ : ‖c - h - o‖ ^ 2 = R ^ 2 * (1 + x₂)) (h₃ : ‖c - I * h - o‖ ^ 2 = R ^ 2 * (1 + x₃)) :
    x₀ + x₂ = x₁ + x₃ := by
  have hf := british_flag_square c h o
  rw [h₀, h₁, h₂, h₃] at hf
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have : R ^ 2 * (x₀ + x₂ - x₁ - x₃) = 0 := by linear_combination hf
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hR2
  · linarith

/-- Consequence used in Section 5.2 of the bead note: if moreover `x₂ > 0`, a corner adjacent to
`p₀` has `x > x₀ / 2`. -/
theorem bead_adjacent {x₀ x₁ x₂ x₃ : ℝ} (h : x₀ + x₂ = x₁ + x₃) (hx₂ : 0 < x₂) :
    x₀ / 2 < x₁ ∨ x₀ / 2 < x₃ := by
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

/-! ### Form I (Lemma `sp:formI`), in the frame rotated by `e^{-im}` -/

/-- A non-negative real multiple `w = t v` of `v` equals `v` iff `|w|² = |v|²`. -/
lemma eq_iff_normSq_eq_of_nonneg_mul {v : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) * v = v ↔ normSq ((t : ℂ) * v) = normSq v := by
  constructor
  · intro h; rw [h]
  · intro h
    rw [normSq_mul, normSq_ofReal] at h
    rcases eq_or_ne (normSq v) 0 with hv | hv
    · rw [normSq_eq_zero.1 hv, mul_zero]
    · have : t * t = 1 := by
        have := mul_right_cancel₀ hv (h.trans (one_mul _).symm)
        exact this
      have ht1 : t = 1 := by nlinarith
      rw [ht1, ofReal_one, one_mul]

/-- The corners in form I: with `z₀ = r₀(-s + ic)`, `z₂ = r₂(-s - ic)`, centre `(z₀+z₂)/2` and
half-diagonal `h = (z₀-z₂)/2`, `Σ = (r₀+r₂)/2`, `δ = (r₂-r₀)/2`:
`c + ih = -Σ(c_η+s_η) - iδ(c_η-s_η)`, `c - ih = Σ(c_η-s_η) - iδ(c_η+s_η)`. -/
theorem formI_corners (r₀ r₂ s c : ℝ) :
    let z₀ : ℂ := r₀ * (-s + I * c)
    let z₂ : ℂ := r₂ * (-s - I * c)
    let Sg := (r₀ + r₂) / 2
    let δ := (r₂ - r₀) / 2
    (z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2) = -(Sg * (c + s) : ℝ) - I * (δ * (c - s) : ℝ) ∧
    (z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2) = (Sg * (c - s) : ℝ) - I * (δ * (c + s) : ℝ) := by
  intro z₀ z₂ Sg δ
  constructor <;> apply Complex.ext <;> simp [z₀, z₂, Sg, δ] <;> ring

/-- Form I, the moduli: with `s² + c² = 1` and `sin η = 2 s c`,
`|c+ih|² = Σ²(1+sin η) + δ²(1-sin η)`, `|c-ih|² = Σ²(1-sin η) + δ²(1+sin η)`; their sum is
`r₀² + r₂²` and their difference `2 r₀ r₂ sin η`; and `|h|² = δ² s² + Σ² c²`. -/
theorem formI_normSq (r₀ r₂ s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    let z₀ : ℂ := r₀ * (-s + I * c)
    let z₂ : ℂ := r₂ * (-s - I * c)
    let Sg := (r₀ + r₂) / 2
    let δ := (r₂ - r₀) / 2
    normSq ((z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2)) = Sg ^ 2 * (1 + 2 * s * c) + δ ^ 2 * (1 - 2 * s * c) ∧
    normSq ((z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2)) = Sg ^ 2 * (1 - 2 * s * c) + δ ^ 2 * (1 + 2 * s * c) ∧
    normSq z₀ = r₀ ^ 2 ∧ normSq z₂ = r₂ ^ 2 ∧
    normSq ((z₀ - z₂) / 2) = δ ^ 2 * s ^ 2 + Sg ^ 2 * c ^ 2 := by
  intro z₀ z₂ Sg δ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [z₀, z₂, Sg, δ, normSq_apply]
  · linear_combination (((r₀ + r₂) / 2) ^ 2 + ((r₂ - r₀) / 2) ^ 2) * hsc
  · linear_combination (((r₀ + r₂) / 2) ^ 2 + ((r₂ - r₀) / 2) ^ 2) * hsc
  · linear_combination r₀ ^ 2 * hsc
  · linear_combination r₂ ^ 2 * hsc
  · ring

/-- **Lemma `sp:formI`, the algebraic equivalence.**  In the frame rotated by `e^{-im}`: let
`z₀ = r₀(-s + ic)`, `z₂ = r₂(-s - ic)` with `s² + c² = 1` (`s = sin(η/2)`, `c = cos(η/2)`, so
`2sc = sin η`), and let `w₁`, `w₃` be non-negative real multiples of `c₀ + ih` and `c₀ - ih`
(`c₀`, `h` the centre and half-diagonal of the diagonal `z₀ z₂`: in the paper, the points
`Z(ψ₁)`, `Z(ψ₃)`, whose arguments are those of `c₀ ± ih` by the choice of `ω₁`, `ω₃`).  Then
`z₀, w₁, z₂, w₃` are the corners `c₀ + i^k h` iff
(S) `r₀² + r₂² = |w₁|² + |w₃|²` and (D) `2 r₀ r₂ sin η = |w₁|² - |w₃|²`. -/
theorem formI_iff (r₀ r₂ s c t₁ t₃ : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (ht₁ : 0 ≤ t₁) (ht₃ : 0 ≤ t₃) :
    let z₀ : ℂ := r₀ * (-s + I * c)
    let z₂ : ℂ := r₂ * (-s - I * c)
    let c₀ := (z₀ + z₂) / 2
    let h := (z₀ - z₂) / 2
    let w₁ := (t₁ : ℂ) * (c₀ + I * h)
    let w₃ := (t₃ : ℂ) * (c₀ - I * h)
    (w₁ = c₀ + I * h ∧ w₃ = c₀ - I * h) ↔
      (r₀ ^ 2 + r₂ ^ 2 = normSq w₁ + normSq w₃ ∧
        2 * r₀ * r₂ * (2 * s * c) = normSq w₁ - normSq w₃) := by
  intro z₀ z₂ c₀ h w₁ w₃
  obtain ⟨n1, n2, -, -, -⟩ := formI_normSq r₀ r₂ s c hsc
  rw [eq_iff_normSq_eq_of_nonneg_mul ht₁, eq_iff_normSq_eq_of_nonneg_mul ht₃]
  change normSq ((z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2)) = _ at n1
  change normSq ((z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2)) = _ at n2
  simp only [w₁, w₃, c₀, h]
  rw [n1, n2]
  constructor
  · rintro ⟨h1, h3⟩
    rw [h1, h3]
    constructor <;> ring
  · rintro ⟨h1, h3⟩
    constructor <;> linarith

/-- Form I: the four points are the corners `c₀ + i^k h` in this order: `z₀ = c₀ + h`,
`z₂ = c₀ - h`. -/
theorem corners_of_diagonal (z₀ z₂ : ℂ) :
    z₀ = (z₀ + z₂) / 2 + (z₀ - z₂) / 2 ∧ z₂ = (z₀ + z₂) / 2 - (z₀ - z₂) / 2 := by
  constructor <;> ring

/-! ### Form II (Lemma `sp:formII`) -/

/-- Form II, the corners and moduli: `z₀ = r₀(C + iS)`, `z₂ = r₂(C - iS)` (`C = cos φ`,
`S = sin φ`, `C² + S² = 1`, `X = 2SC = sin 2φ`): `c₀ + ih = Σ(C-S) - iδ(C+S)`,
`c₀ - ih = Σ(C+S) + iδ(C-S)`, `|c₀+ih|² = Σ²(1-X) + δ²(1+X)`, `|c₀-ih|² = Σ²(1+X) + δ²(1-X)`. -/
theorem formII_normSq (r₀ r₂ C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    let z₀ : ℂ := r₀ * (C + I * S)
    let z₂ : ℂ := r₂ * (C - I * S)
    let Sg := (r₀ + r₂) / 2
    let δ := (r₂ - r₀) / 2
    (z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2) = (Sg * (C - S) : ℝ) - I * (δ * (C + S) : ℝ) ∧
    (z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2) = (Sg * (C + S) : ℝ) + I * (δ * (C - S) : ℝ) ∧
    normSq ((z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2)) =
      Sg ^ 2 * (1 - 2 * S * C) + δ ^ 2 * (1 + 2 * S * C) ∧
    normSq ((z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2)) =
      Sg ^ 2 * (1 + 2 * S * C) + δ ^ 2 * (1 - 2 * S * C) := by
  intro z₀ z₂ Sg δ
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [z₀, z₂, Sg, δ] <;> ring
  · apply Complex.ext <;> simp [z₀, z₂, Sg, δ] <;> ring
  · simp [z₀, z₂, Sg, δ, normSq_apply]
    linear_combination (((r₀ + r₂) / 2) ^ 2 + ((r₂ - r₀) / 2) ^ 2) * hCS
  · simp [z₀, z₂, Sg, δ, normSq_apply]
    linear_combination (((r₀ + r₂) / 2) ^ 2 + ((r₂ - r₀) / 2) ^ 2) * hCS

/-- **Lemma `sp:formII`, the algebraic equivalence**: with `w_in`, `w_out` non-negative real
multiples of `c₀ + ih`, `c₀ - ih`, the four points `z₀, w_in, z₂, w_out` are the corners
`c₀ + i^k h` iff `|w_out|² = Σ²(1+X) + δ²(1-X)` and `|w_in|² = Σ²(1-X) + δ²(1+X)`. -/
theorem formII_iff (r₀ r₂ C S t₁ t₃ : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) (ht₁ : 0 ≤ t₁)
    (ht₃ : 0 ≤ t₃) :
    let z₀ : ℂ := r₀ * (C + I * S)
    let z₂ : ℂ := r₂ * (C - I * S)
    let c₀ := (z₀ + z₂) / 2
    let h := (z₀ - z₂) / 2
    let Sg := (r₀ + r₂) / 2
    let δ := (r₂ - r₀) / 2
    let wIn := (t₁ : ℂ) * (c₀ + I * h)
    let wOut := (t₃ : ℂ) * (c₀ - I * h)
    (wIn = c₀ + I * h ∧ wOut = c₀ - I * h) ↔
      (normSq wOut = Sg ^ 2 * (1 + 2 * S * C) + δ ^ 2 * (1 - 2 * S * C) ∧
        normSq wIn = Sg ^ 2 * (1 - 2 * S * C) + δ ^ 2 * (1 + 2 * S * C)) := by
  intro z₀ z₂ c₀ h Sg δ wIn wOut
  obtain ⟨-, -, n1, n2⟩ := formII_normSq r₀ r₂ C S hCS
  rw [eq_iff_normSq_eq_of_nonneg_mul ht₁, eq_iff_normSq_eq_of_nonneg_mul ht₃]
  change normSq ((z₀ + z₂) / 2 + I * ((z₀ - z₂) / 2)) = _ at n1
  change normSq ((z₀ + z₂) / 2 - I * ((z₀ - z₂) / 2)) = _ at n2
  simp only [wIn, wOut, c₀, h]
  rw [n1, n2]
  exact and_comm

end Gap
