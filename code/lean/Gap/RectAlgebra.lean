import Gap.SquareAlgebra

/-!
# Algebra of rectangles in `ℂ`: (RECT), relabelling, form II for rectangles (Lemma R)

Note: `drafts/monotone-spirals-rectangles.md`, Sections 1 and 2 (Lemma R), confirmed in
`referee-spiral-extensions.md` 1.1.  `w = e^{iφ}` is written `e²` with `e = C + iS`
(`C = cos(φ/2)`, `S = sin(φ/2)`, `C² + S² = 1`); the frame is rotated by `e^{-im}`, so
`z₀ = r₀ e^{iβ}`, `z₂ = r₂ e^{-iβ}` with `e^{iβ} = cb + i sb`.  As in `SquareAlgebra`, only the
algebra is formalised; the statements about arguments (offsets `ε_in`, `ε_out`, their ranges)
are not.
-/

namespace Gap

open Complex

/-- (RECT) from centre and half-diagonal: `P₁ = c + wh`, `P₃ = c - wh` give
`P₀ + P₂ = P₁ + P₃` and `P₃ - P₁ = w (P₂ - P₀)`. -/
theorem rect_of_centre (c h w : ℂ) :
    (c + h) + (c - h) = (c + w * h) + (c - w * h) ∧
    (c - w * h) - (c + w * h) = w * ((c - h) - (c + h)) := by
  constructor <;> ring

/-- **Relabelling**: if `(P₀, P₁, P₂, P₃)` satisfies (RECT) with `w ≠ 0`, then `(P₁, P₂, P₃, P₀)`
satisfies (RECT) with `-w⁻¹` (for `w = e^{iφ}` this is `e^{i(π - φ)}`). -/
theorem rect_relabel {P₀ P₁ P₂ P₃ w : ℂ} (hw : w ≠ 0) (h1 : P₀ + P₂ = P₁ + P₃)
    (h2 : P₃ - P₁ = w * (P₂ - P₀)) :
    P₁ + P₃ = P₂ + P₀ ∧ P₀ - P₂ = -w⁻¹ * (P₃ - P₁) := by
  refine ⟨by rw [← h1]; ring, ?_⟩
  rw [h2]; field_simp; ring

/-- `e^{iπ - iφ} = -conj(e^{iφ}) = -(e^{iφ})⁻¹`: for `w = e²`, `e = C + iS` on the unit circle,
`-w⁻¹ = (S + iC)²`, i.e. the half-angle of `π - φ` is `(S, C)`. -/
theorem rect_relabel_half (C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    -(((C : ℂ) + I * S) ^ 2)⁻¹ = ((S : ℂ) + I * C) ^ 2 := by
  have hc : ((C : ℂ)) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
  have k1 : ((S : ℂ) + I * C) * (C + I * S) = I := by
    linear_combination I * hc + ((C : ℂ) * S) * I_sq
  have k2 : ((C : ℂ) + I * S) ^ 2 * (-((S : ℂ) + I * C) ^ 2) = 1 := by
    have : ((C : ℂ) + I * S) ^ 2 * (-((S : ℂ) + I * C) ^ 2) = -((((S : ℂ) + I * C) * (C + I * S)) ^ 2) := by ring
    rw [this, k1, I_sq]; ring
  rw [inv_eq_of_mul_eq_one_right k2]; ring

/-- The half-angle factorisation: with `e = C + iS`, `C² + S² = 1`, `w = e²`:
`(1 + w)/2 = C e`, `(1 - w)/2 = -iS e`; so `P₁ = c + wh = e (C P₀ - iS P₂)` and
`P₃ = c - wh = e (C P₂ - iS P₀)` for `c = (P₀+P₂)/2`, `h = (P₀-P₂)/2`. -/
theorem rect_corners_half (C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) (P₀ P₂ : ℂ) :
    let e : ℂ := C + I * S
    let c := (P₀ + P₂) / 2
    let h := (P₀ - P₂) / 2
    c + e ^ 2 * h = e * (C * P₀ - I * S * P₂) ∧ c - e ^ 2 * h = e * (C * P₂ - I * S * P₀) := by
  intro e c h
  have hc : ((C : ℂ)) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
  constructor
  · simp only [e, c, h]
    linear_combination (-(P₀ + P₂) / 2) * hc + ((P₀ + P₂) * (S : ℂ) ^ 2 / 2) * I_sq
  · simp only [e, c, h]
    linear_combination (-(P₀ + P₂) / 2) * hc + ((P₀ + P₂) * (S : ℂ) ^ 2 / 2) * I_sq

/-- Sides of the rectangle: `|P₁ - P₀| = 2|h| S`, `|P₂ - P₁| = 2|h| C` (`C, S ≥ 0`). -/
theorem rect_sides (C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) (hC : 0 ≤ C) (hS : 0 ≤ S) (c h : ℂ) :
    let e : ℂ := C + I * S
    ‖(c + e ^ 2 * h) - (c + h)‖ = 2 * S * ‖h‖ ∧ ‖(c - h) - (c + e ^ 2 * h)‖ = 2 * C * ‖h‖ := by
  intro e
  have he : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, one_pow]
    simp [e, normSq_apply]; nlinarith
  have hc : ((C : ℂ)) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
  constructor
  · have : (c + e ^ 2 * h) - (c + h) = (2 * S : ℝ) * (I * e * h) := by
      simp only [e]; push_cast; linear_combination h * hc - (h * (S : ℂ) ^ 2) * I_sq
    rw [this, norm_mul, norm_mul, norm_mul, he, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    ring
  · have : (c - h) - (c + e ^ 2 * h) = (2 * C : ℝ) * (-e * h) := by
      simp only [e]; push_cast; linear_combination h * hc - (h * (S : ℂ) ^ 2) * I_sq
    rw [this, norm_mul, norm_mul, norm_neg, he, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    ring

/-- **Lemma R, the corners in the rotated frame**: with `z₀ = r₀(cb + i sb)`,
`z₂ = r₂(cb - i sb)` (`cb² + sb² = 1`, `s₂ = 2 sb cb = sin 2β`, `c₂ = cb² - sb² = cos 2β`):
`C z₀ - iS z₂ = e^{iβ} B_in`, `C z₂ - iS z₀ = e^{-iβ} B_out` with
`B_in = (C r₀ - S r₂ s₂) - i S r₂ c₂`, `B_out = (C r₂ + S r₀ s₂) - i S r₀ c₂`. -/
theorem lemmaR_corners (C S r₀ r₂ cb sb : ℝ) (hb : cb ^ 2 + sb ^ 2 = 1) :
    let z₀ : ℂ := r₀ * (cb + I * sb)
    let z₂ : ℂ := r₂ * (cb - I * sb)
    let s₂ := 2 * sb * cb
    let c₂ := cb ^ 2 - sb ^ 2
    C * z₀ - I * S * z₂ =
        ((cb : ℂ) + I * sb) * (((C * r₀ - S * r₂ * s₂ : ℝ) : ℂ) - I * (S * r₂ * c₂ : ℝ)) ∧
    C * z₂ - I * S * z₀ =
        ((cb : ℂ) - I * sb) * (((C * r₂ + S * r₀ * s₂ : ℝ) : ℂ) - I * (S * r₀ * c₂ : ℝ)) := by
  intro z₀ z₂ s₂ c₂
  constructor <;> apply Complex.ext <;> simp [z₀, z₂, s₂, c₂, sq] <;>
    first
    | linear_combination (S * r₂ * sb) * hb
    | linear_combination (-(S * r₂ * sb)) * hb
    | linear_combination (S * r₂ * cb) * hb
    | linear_combination (-(S * r₂ * cb)) * hb
    | linear_combination (S * r₀ * sb) * hb
    | linear_combination (-(S * r₀ * sb)) * hb
    | linear_combination (S * r₀ * cb) * hb

/-- **Lemma R, the levels**: `N_in = |B_in|² = C²r₀² + S²r₂² - σ r₀ r₂ s₂`,
`N_out = |B_out|² = C²r₂² + S²r₀² + σ r₀ r₂ s₂` (`σ = 2CS = sin φ`), and
`N_in + N_out = r₀² + r₂²`; at `β = π/4` (`s₂ = 1`, `c₂ = 0`) `B_in = C r₀ - S r₂` is real. -/
theorem lemmaR_levels (C S r₀ r₂ s₂ c₂ : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (h2 : s₂ ^ 2 + c₂ ^ 2 = 1) :
    normSq (((C * r₀ - S * r₂ * s₂ : ℝ) : ℂ) - I * (S * r₂ * c₂ : ℝ)) =
        C ^ 2 * r₀ ^ 2 + S ^ 2 * r₂ ^ 2 - 2 * C * S * r₀ * r₂ * s₂ ∧
    normSq (((C * r₂ + S * r₀ * s₂ : ℝ) : ℂ) - I * (S * r₀ * c₂ : ℝ)) =
        C ^ 2 * r₂ ^ 2 + S ^ 2 * r₀ ^ 2 + 2 * C * S * r₀ * r₂ * s₂ ∧
    (C ^ 2 * r₀ ^ 2 + S ^ 2 * r₂ ^ 2 - 2 * C * S * r₀ * r₂ * s₂) +
        (C ^ 2 * r₂ ^ 2 + S ^ 2 * r₀ ^ 2 + 2 * C * S * r₀ * r₂ * s₂) = r₀ ^ 2 + r₂ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [normSq_apply, sq]; linear_combination S ^ 2 * r₂ ^ 2 * h2
  · simp [normSq_apply, sq]; linear_combination S ^ 2 * r₀ ^ 2 * h2
  · linear_combination (r₀ ^ 2 + r₂ ^ 2) * hCS

/-- `sin² 2β + cos² 2β = 1` in the variables of `lemmaR_corners`. -/
lemma double_angle_sq (cb sb : ℝ) (hb : cb ^ 2 + sb ^ 2 = 1) :
    (2 * sb * cb) ^ 2 + (cb ^ 2 - sb ^ 2) ^ 2 = 1 := by
  have : (2 * sb * cb) ^ 2 + (cb ^ 2 - sb ^ 2) ^ 2 = (cb ^ 2 + sb ^ 2) ^ 2 := by ring
  rw [this, hb, one_pow]

/-- **Lemma R, form II for rectangles (algebraic part)**: in the rotated frame, with
`z₀ = r₀ e^{iβ}`, `z₂ = r₂ e^{-iβ}`, `e = C + iS = e^{iφ/2}`, the corners
`P₁ = e (C z₀ - iS z₂)` and `P₃ = e (C z₂ - iS z₀)`, and curve points `w_in = t₁ P₁`,
`w_out = t₃ P₃` on the rays of `P₁`, `P₃` (`t ≥ 0`): `w_in = P₁ ∧ w_out = P₃` iff
`|w_in|² = N_in` and `|w_out|² = N_out`.  Together with `rect_corners_half` the four points
`z₀, w_in, z₂, w_out` then satisfy (RECT) with `w = e²`. -/
theorem lemmaR_iff (C S r₀ r₂ cb sb t₁ t₃ : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (hb : cb ^ 2 + sb ^ 2 = 1) (ht₁ : 0 ≤ t₁) (ht₃ : 0 ≤ t₃) :
    let z₀ : ℂ := r₀ * (cb + I * sb)
    let z₂ : ℂ := r₂ * (cb - I * sb)
    let e : ℂ := C + I * S
    let P₁ := e * (C * z₀ - I * S * z₂)
    let P₃ := e * (C * z₂ - I * S * z₀)
    let s₂ := 2 * sb * cb
    ((t₁ : ℂ) * P₁ = P₁ ∧ (t₃ : ℂ) * P₃ = P₃) ↔
      (normSq ((t₁ : ℂ) * P₁) = C ^ 2 * r₀ ^ 2 + S ^ 2 * r₂ ^ 2 - 2 * C * S * r₀ * r₂ * s₂ ∧
       normSq ((t₃ : ℂ) * P₃) = C ^ 2 * r₂ ^ 2 + S ^ 2 * r₀ ^ 2 + 2 * C * S * r₀ * r₂ * s₂) := by
  intro z₀ z₂ e P₁ P₃ s₂
  obtain ⟨c1, c3⟩ := lemmaR_corners C S r₀ r₂ cb sb hb
  obtain ⟨n1, n3, -⟩ := lemmaR_levels C S r₀ r₂ (2 * sb * cb) (cb ^ 2 - sb ^ 2) hCS
    (double_angle_sq cb sb hb)
  have he : normSq e = 1 := by simp [e, normSq_apply]; nlinarith
  have hbp : normSq ((cb : ℂ) + I * sb) = 1 := by simp [normSq_apply]; nlinarith
  have hbm : normSq ((cb : ℂ) - I * sb) = 1 := by simp [normSq_apply]; nlinarith
  have hP1 : normSq P₁ = C ^ 2 * r₀ ^ 2 + S ^ 2 * r₂ ^ 2 - 2 * C * S * r₀ * r₂ * s₂ := by
    simp only [P₁]; rw [c1, normSq_mul, normSq_mul, he, hbp, n1]; ring
  have hP3 : normSq P₃ = C ^ 2 * r₂ ^ 2 + S ^ 2 * r₀ ^ 2 + 2 * C * S * r₀ * r₂ * s₂ := by
    simp only [P₃]; rw [c3, normSq_mul, normSq_mul, he, hbm, n3]; ring
  rw [eq_iff_normSq_eq_of_nonneg_mul ht₁, eq_iff_normSq_eq_of_nonneg_mul ht₃, hP1, hP3]

/-- On an exact circle (`r₀ = r₂ = 1`): `N_in = 1 - σ s₂`, `N_out = 1 + σ s₂` (`σ = 2CS`); the
inner corner descends only to `1 - sin φ`. -/
theorem lemmaR_circle (C S s₂ : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    C ^ 2 * 1 ^ 2 + S ^ 2 * 1 ^ 2 - 2 * C * S * 1 * 1 * s₂ = 1 - 2 * C * S * s₂ ∧
    C ^ 2 * 1 ^ 2 + S ^ 2 * 1 ^ 2 + 2 * C * S * 1 * 1 * s₂ = 1 + 2 * C * S * s₂ := by
  constructor <;> linear_combination hCS

end Gap
