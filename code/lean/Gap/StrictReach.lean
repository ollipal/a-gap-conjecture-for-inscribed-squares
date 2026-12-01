import Gap.Reach
import Gap.Basic
import Gap.Inradius
import Gap.Polygon

/-!
# Strict reach, the largest inscribed square `S`, and the area of an inscribed disc

Tenth round.  Three general facts used to state the theorems for the hub families as in the
draft `gap_hubs.tex`.

* `IsStrictGapPair r φ s t`: each of the two parameter arcs `[s, t]`, `[t, s + 1]` contains a
  parameter at distance **more** than `r` from `φ s`.  For a continuous curve this is
  `r < reach (φ s, φ t)` (`isStrictGapPair_iff_lt_reach`), the form used in the draft.
* `supSide φ`: the supremum of the sides of the squares inscribed in `φ` (the draft's `S(J)`),
  and `gap_le_supSide`: a gap pair of neighbouring corners of an inscribed square gives
  `gap r φ ≤ supSide φ`.
* `pi_mul_inradius_sq_le`: `π ρ² ≤ A` as soon as the set of inside points has Lebesgue measure at
  most `A` (a disc of radius `infDist c J` round an inside point `c` consists of inside points).
  That the inside of a polygon has measure equal to its shoelace sum is NOT proved here.
-/

open Set Metric MeasureTheory

namespace Gap

/-- A gap pair with strict inequalities: each of the two parameter arcs `[s, t]` and `[t, s + 1]`
contains a parameter `u` with `r < ‖φ u - φ s‖`. -/
def IsStrictGapPair (r : ℝ) (φ : ℝ → ℂ) (s t : ℝ) : Prop :=
  s < t ∧ t < s + 1 ∧ (∃ u ∈ Set.Icc s t, r < ‖φ u - φ s‖) ∧
    ∃ u ∈ Set.Icc t (s + 1), r < ‖φ u - φ s‖

lemma IsStrictGapPair.isGapPair {r : ℝ} {φ : ℝ → ℂ} {s t : ℝ} (h : IsStrictGapPair r φ s t) :
    IsGapPair r φ s t := by
  obtain ⟨h1, h2, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  exact ⟨h1, h2, ⟨u, hu, hu'.le⟩, ⟨v, hv, hv'.le⟩⟩

lemma lt_arcMax_iff {φ : ℝ → ℂ} (hc : Continuous φ) {s a b r : ℝ} (hab : a ≤ b) :
    r < arcMax φ s a b ↔ ∃ u ∈ Icc a b, r < ‖φ u - φ s‖ := by
  have hcont : ContinuousOn (fun u => ‖φ u - φ s‖) (Icc a b) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hcont
  have hbdd : BddAbove ((fun u => ‖φ u - φ s‖) '' Icc a b) :=
    ⟨‖φ m - φ s‖, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have heq : arcMax φ s a b = ‖φ m - φ s‖ :=
    le_antisymm (csSup_le ⟨_, mem_image_of_mem _ hm⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
      (le_csSup hbdd (mem_image_of_mem _ hm))
  rw [heq]
  constructor
  · intro h
    exact ⟨m, hm, h⟩
  · rintro ⟨u, hu, h⟩
    exact h.trans_le (hmax hu)

/-- For a continuous curve, `(s, t)` is a strict gap pair for `r` exactly when `s < t < s + 1`
and `r < reach (φ s, φ t)`. -/
theorem isStrictGapPair_iff_lt_reach {φ : ℝ → ℂ} (hc : Continuous φ) {r s t : ℝ} :
    IsStrictGapPair r φ s t ↔ s < t ∧ t < s + 1 ∧ r < reach φ s t := by
  unfold IsStrictGapPair reach
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, lt_min ((lt_arcMax_iff hc h1.le).2 h3) ((lt_arcMax_iff hc h2.le).2 h4)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (lt_arcMax_iff hc h1.le).1 (h3.trans_le (min_le_left _ _)),
      (lt_arcMax_iff hc h2.le).1 (h3.trans_le (min_le_right _ _))⟩

/-- Two parameters, one on each arc between `s` and `t`, at distance more than `R` from `φ s`,
with `R` at least the inradius: `(s, t)` is a strict gap pair for the inradius. -/
theorem strictGapPair_of_far {φ : ℝ → ℂ} {R s t u₁ u₂ : ℝ} (hR : inradius φ ≤ R)
    (hst : s < t) (hts : t < s + 1) (h1 : u₁ ∈ Icc s t) (h1' : R < ‖φ u₁ - φ s‖)
    (h2 : u₂ ∈ Icc t (s + 1)) (h2' : R < ‖φ u₂ - φ s‖) : IsStrictGapPair (inradius φ) φ s t :=
  ⟨hst, hts, ⟨u₁, h1, hR.trans_lt h1'⟩, ⟨u₂, h2, hR.trans_lt h2'⟩⟩

/-- `R < ‖z‖` from `R² < (Re z)² + (Im z)²`. -/
lemma lt_norm_of_sq_lt {z : ℂ} {R : ℝ} (h : R ^ 2 < z.re ^ 2 + z.im ^ 2) : R < ‖z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_contra hlt
  push Not at hlt
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith [mul_self_le_mul_self hn hlt]

/-- **Lemma (area and two far points), part 2, of `gap_hubs.tex`.**  If `3 ρ² < A` and each of
the two arcs between `s` and `t` contains a parameter `u` with `3 |φ u - φ s|² > A`, then
`(s, t)` is a strict gap pair for the inradius: `reach > √(A/3) > ρ`. -/
theorem strictGapPair_of_far_area {φ : ℝ → ℂ} {A s t u₁ u₂ : ℝ} (hA : 3 * inradius φ ^ 2 < A)
    (hst : s < t) (hts : t < s + 1) (h1 : u₁ ∈ Icc s t) (h1' : A < 3 * ‖φ u₁ - φ s‖ ^ 2)
    (h2 : u₂ ∈ Icc t (s + 1)) (h2' : A < 3 * ‖φ u₂ - φ s‖ ^ 2) :
    IsStrictGapPair (inradius φ) φ s t := by
  have key : ∀ x : ℝ, 0 ≤ x → A < 3 * x ^ 2 → inradius φ < x := by
    intro x hx h
    by_contra hlt
    push Not at hlt
    nlinarith [mul_self_le_mul_self hx hlt]
  exact ⟨hst, hts, ⟨u₁, h1, key _ (norm_nonneg _) h1'⟩, ⟨u₂, h2, key _ (norm_nonneg _) h2'⟩⟩

/-- The draft's `S(J)`: the supremum of the sides `√2 ‖w‖` of the squares inscribed in the curve
(four corners on the curve, in any order). -/
noncomputable def supSide (φ : ℝ → ℂ) : ℝ :=
  sSup {d | ∃ z w, IsInscribedSquare φ z w ∧ d = Real.sqrt 2 * ‖w‖}

lemma supSide_bddAbove {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    BddAbove {d | ∃ z w, IsInscribedSquare φ z w ∧ d = Real.sqrt 2 * ‖w‖} := by
  obtain ⟨s₀, u₀, hmax⟩ := exists_max_dist hc hp
  refine ⟨Real.sqrt 2 * (‖φ u₀ - φ s₀‖ / 2), ?_⟩
  rintro _ ⟨z, w, ⟨⟨a, ha⟩, -, ⟨b, hb⟩, -⟩, rfl⟩
  have h := hmax b a
  rw [ha, hb] at h
  have h2 : z + w - (z - w) = 2 * w := by ring
  rw [h2, norm_mul] at h
  simp only [Complex.norm_ofNat] at h
  have : ‖w‖ ≤ ‖φ u₀ - φ s₀‖ / 2 := by linarith
  exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg 2)

/-- The side of an inscribed square is at most `S`. -/
lemma le_supSide {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {z w : ℂ}
    (h : IsInscribedSquare φ z w) : Real.sqrt 2 * ‖w‖ ≤ supSide φ :=
  le_csSup (supSide_bddAbove hc hp) ⟨z, w, h, rfl⟩

/-- **A non-local square gives `g ≤ S`.**  If two neighbouring corners `z + w`, `z + i w` of an
inscribed square are the points of a gap pair for `r`, then `gap r φ ≤ √2 ‖w‖ ≤ S`. -/
theorem gap_le_supSide {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {r : ℝ}
    {z w : ℂ} (h : IsInscribedSquare φ z w) {s t : ℝ} (hg : IsGapPair r φ s t)
    (hd : ‖φ s - φ t‖ = Real.sqrt 2 * ‖w‖) :
    gap r φ ≤ Real.sqrt 2 * ‖w‖ ∧ gap r φ ≤ supSide φ := by
  have h1 : gap r φ ≤ Real.sqrt 2 * ‖w‖ := hd ▸ gap_le_of_isGapPair hg
  exact ⟨h1, h1.trans (le_supSide hc hp h)⟩

/-- The open disc of radius `infDist c J` round an inside point `c` consists of inside
points. -/
lemma ball_subset_inside {φ : ℝ → ℂ} {c : ℂ} (h : IsInside φ c) :
    ball c (infDist c (range φ)) ⊆ {x | IsInside φ x} := by
  have hsub : ball c (infDist c (range φ)) ⊆ (range φ)ᶜ := by
    intro x hx hxr
    have := infDist_le_dist_of_mem (x := c) hxr
    rw [mem_ball, dist_comm] at hx
    linarith
  intro x hx
  have hpos : 0 < infDist c (range φ) := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  have hc : c ∈ ball c (infDist c (range φ)) := mem_ball_self hpos
  have hconn : IsPreconnected (ball c (infDist c (range φ))) := (convex_ball _ _).isPreconnected
  have hxc : x ∈ connectedComponentIn (range φ)ᶜ c :=
    hconn.subset_connectedComponentIn hc hsub hx
  refine ⟨hsub hx, ?_⟩
  rw [← connectedComponentIn_eq hxc]
  exact h.2

/-- **`π ρ² ≤ A`** whenever the set of inside points has Lebesgue measure at most `A`: the
first half of the area bound of `gap_hubs.tex`. -/
theorem pi_mul_inradius_sq_le {φ : ℝ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hV : volume {x | IsInside φ x} ≤ ENNReal.ofReal A) : Real.pi * inradius φ ^ 2 ≤ A := by
  have hpi := Real.pi_pos
  have hle : inradius φ ≤ Real.sqrt (A / Real.pi) := by
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro _ ⟨c, hin, rfl⟩
    have hd : (0 : ℝ) ≤ infDist c (range φ) := infDist_nonneg
    have h1 : volume (ball c (infDist c (range φ))) ≤ ENNReal.ofReal A :=
      (measure_mono (ball_subset_inside hin)).trans hV
    rw [Complex.volume_ball] at h1
    have h2 : ENNReal.ofReal (infDist c (range φ)) ^ 2 * (NNReal.pi : ENNReal) =
        ENNReal.ofReal (infDist c (range φ) ^ 2 * Real.pi) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hd]
      congr 1
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [h2, ENNReal.ofReal_le_ofReal_iff hA] at h1
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hpi]
    exact h1
  have h0 := inradius_nonneg φ
  have hsq : inradius φ ^ 2 ≤ A / Real.pi := by
    have := Real.sq_sqrt (show 0 ≤ A / Real.pi by positivity)
    nlinarith [mul_self_le_mul_self h0 hle]
  rw [le_div_iff₀ hpi] at hsq
  linarith

/-- `ρ² ≤ A/π < A/3`: with `A > 0`, the bound on the measure of the inside gives `3 ρ² < A`. -/
theorem three_mul_inradius_sq_lt {φ : ℝ → ℂ} {A : ℝ} (hA : 0 < A)
    (hV : volume {x | IsInside φ x} ≤ ENNReal.ofReal A) : 3 * inradius φ ^ 2 < A := by
  have h := pi_mul_inradius_sq_le hA.le hV
  have h3 := Real.pi_gt_three
  by_cases h0 : inradius φ ^ 2 = 0
  · rw [h0]; linarith
  · have : 0 < inradius φ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    nlinarith

end Gap
