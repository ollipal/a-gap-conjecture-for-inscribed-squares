import Gap.Extras

/-!
# Lemma (basic) 3 of the draft, in full: every similarity of the plane

A map `f : ℂ → ℂ` with `‖f z - f w‖ = lam * ‖z - w‖` for all `z, w` (`lam > 0`) multiplies all
distances by `lam`.  Since gap pairs, the reach and the gap are defined through distances between
points of the curve only, they transfer directly:

* `isGapPair_comp_similarity`, `reach_comp_similarity`, `gap_comp_similarity`: the general form;
* `isGapPair_conj`, `reach_conj`, `gap_conj`: complex conjugation (a reflection);
* `gap_smul_conj_add`: `g_{|a| r}(a * conj φ + b) = |a| g_r(φ)`, the orientation-reversing
  similarities (the orientation-preserving ones are `gap_smul_add`, rederived here as
  `gap_smul_add'`).

For the inradius (`Gap/Inradius.lean`) the map has to be a homeomorphism of the plane, so that it
carries bounded components of the complement to bounded components:

* `isInside_comp_similarity`, `inradius_comp_similarity`: for a homeomorphism `e : ℂ ≃ₜ ℂ` that
  multiplies distances by `lam`;
* `inradius_smul_add`, `inradius_smul_conj_add`: the two families of similarities;
* `gap_inradius_smul_add`, `gap_inradius_smul_conj_add`: the gap at the threshold of the
  inradius, `g(ψ) = |a| g(φ)`.
-/

open Set Metric
open scoped Pointwise ComplexConjugate

namespace Gap

/-! ### Maps that multiply distances by a constant -/

section general

variable {f : ℂ → ℂ} {lam : ℝ}

lemma isGapPair_comp_similarity (hlam : 0 < lam) (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖)
    {φ : ℝ → ℂ} {r s t : ℝ} :
    IsGapPair (lam * r) (fun x => f (φ x)) s t ↔ IsGapPair r φ s t := by
  have key : ∀ u, lam * r ≤ ‖f (φ u) - f (φ s)‖ ↔ r ≤ ‖φ u - φ s‖ := by
    intro u
    rw [hf]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hlam
    · intro h; exact mul_le_mul_of_nonneg_left h hlam.le
  unfold IsGapPair
  simp only [key]

/-- The reach is multiplied by `lam`. -/
theorem reach_comp_similarity (hlam : 0 < lam) (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖)
    (φ : ℝ → ℂ) (s t : ℝ) :
    reach (fun x => f (φ x)) s t = lam * reach φ s t := by
  have harc : ∀ a b, arcMax (fun x => f (φ x)) s a b = lam * arcMax φ s a b := by
    intro a b
    unfold arcMax
    have : (fun u => ‖f (φ u) - f (φ s)‖) '' Icc a b =
        lam • ((fun u => ‖φ u - φ s‖) '' Icc a b) := by
      ext d
      simp only [mem_image, mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨‖φ u - φ s‖, ⟨u, hu, rfl⟩, (hf _ _).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, hf _ _⟩
    rw [this, Real.sSup_smul_of_nonneg hlam.le, smul_eq_mul]
  unfold reach
  rw [harc, harc, mul_min_of_nonneg _ _ hlam.le]

/-- **Lemma (basic) 3, general form**: if `f` multiplies distances by `lam > 0`, then
`g_{lam r}(f ∘ φ) = lam g_r(φ)`. -/
theorem gap_comp_similarity (hlam : 0 < lam) (hf : ∀ z w, ‖f z - f w‖ = lam * ‖z - w‖)
    (φ : ℝ → ℂ) (r : ℝ) :
    gap (lam * r) (fun x => f (φ x)) = lam * gap r φ := by
  unfold gap
  have hset : {d | ∃ s t, IsGapPair (lam * r) (fun x => f (φ x)) s t ∧
      d = ‖f (φ s) - f (φ t)‖} =
      lam • {d | ∃ s t, IsGapPair r φ s t ∧ d = ‖φ s - φ t‖} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨s, t, h, rfl⟩
      exact ⟨‖φ s - φ t‖, ⟨s, t, (isGapPair_comp_similarity hlam hf).1 h, rfl⟩, (hf _ _).symm⟩
    · rintro ⟨_, ⟨s, t, h, rfl⟩, rfl⟩
      exact ⟨s, t, (isGapPair_comp_similarity hlam hf).2 h, (hf _ _).symm⟩
  rw [hset, Real.sInf_smul_of_nonneg hlam.le, smul_eq_mul]

end general

/-! ### Conjugation, and the two families of similarities -/

lemma norm_conj_sub_conj (z w : ℂ) : ‖conj z - conj w‖ = 1 * ‖z - w‖ := by
  rw [one_mul, ← map_sub, Complex.norm_conj]

lemma norm_smul_add_sub (a b z w : ℂ) : ‖(a * z + b) - (a * w + b)‖ = ‖a‖ * ‖z - w‖ := by
  rw [← norm_mul]; congr 1; ring

lemma norm_smul_conj_add_sub (a b z w : ℂ) :
    ‖(a * conj z + b) - (a * conj w + b)‖ = ‖a‖ * ‖z - w‖ := by
  rw [norm_smul_add_sub, ← map_sub, Complex.norm_conj]

/-- Gap pairs are invariant under complex conjugation of the curve. -/
theorem isGapPair_conj {φ : ℝ → ℂ} {r s t : ℝ} :
    IsGapPair r (fun x => conj (φ x)) s t ↔ IsGapPair r φ s t := by
  have := isGapPair_comp_similarity (f := conj) one_pos norm_conj_sub_conj (φ := φ) (r := r)
    (s := s) (t := t)
  rwa [one_mul] at this

/-- The reach is invariant under complex conjugation of the curve. -/
theorem reach_conj (φ : ℝ → ℂ) (s t : ℝ) : reach (fun x => conj (φ x)) s t = reach φ s t := by
  have := reach_comp_similarity (f := conj) one_pos norm_conj_sub_conj φ s t
  rwa [one_mul] at this

/-- The gap is invariant under complex conjugation of the curve. -/
theorem gap_conj (φ : ℝ → ℂ) (r : ℝ) : gap r (fun x => conj (φ x)) = gap r φ := by
  have := gap_comp_similarity (f := conj) one_pos norm_conj_sub_conj φ r
  rwa [one_mul, one_mul] at this

/-- Lemma (basic) 3 for `z ↦ a z + b`, from the general form (same statement as
`gap_smul_add`). -/
theorem gap_smul_add' (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (r : ℝ) :
    gap (‖a‖ * r) (fun x => a * φ x + b) = ‖a‖ * gap r φ :=
  gap_comp_similarity (f := fun z => a * z + b) (norm_pos_iff.2 ha) (norm_smul_add_sub a b) φ r

/-- **Lemma (basic) 3 for the orientation-reversing similarities** `z ↦ a conj z + b`. -/
theorem gap_smul_conj_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (r : ℝ) :
    gap (‖a‖ * r) (fun x => a * conj (φ x) + b) = ‖a‖ * gap r φ :=
  gap_comp_similarity (f := fun z => a * conj z + b) (norm_pos_iff.2 ha)
    (norm_smul_conj_add_sub a b) φ r

/-- The reach under `z ↦ a conj z + b`. -/
theorem reach_smul_conj_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) (s t : ℝ) :
    reach (fun x => a * conj (φ x) + b) s t = ‖a‖ * reach φ s t :=
  reach_comp_similarity (f := fun z => a * conj z + b) (norm_pos_iff.2 ha)
    (norm_smul_conj_add_sub a b) φ s t

/-! ### The inradius -/

section inradius

variable {lam : ℝ}

lemma infDist_image_similarity (hlam : 0 < lam) (e : ℂ ≃ₜ ℂ)
    (he : ∀ z w, ‖e z - e w‖ = lam * ‖z - w‖) (c : ℂ) {S : Set ℂ} (hS : S.Nonempty) :
    infDist (e c) (e '' S) = lam * infDist c S := by
  have hd : ∀ z, dist (e c) (e z) = lam * dist c z := fun z => by
    rw [dist_eq_norm, dist_eq_norm, he]
  apply le_antisymm
  · have h1 : infDist (e c) (e '' S) / lam ≤ infDist c S := by
      refine (le_infDist hS).2 fun z hz => ?_
      rw [div_le_iff₀ hlam, mul_comm, ← hd]
      exact infDist_le_dist_of_mem (mem_image_of_mem _ hz)
    rw [div_le_iff₀ hlam] at h1
    linarith
  · refine (le_infDist (hS.image _)).2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hd]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hz) hlam.le

lemma isBounded_image_similarity (hlam : 0 < lam) (e : ℂ ≃ₜ ℂ)
    (he : ∀ z w, ‖e z - e w‖ = lam * ‖z - w‖) {B : Set ℂ} :
    Bornology.IsBounded (e '' B) ↔ Bornology.IsBounded B := by
  rw [isBounded_iff, isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / lam, fun x hx y hy => ?_⟩
    have := hC (mem_image_of_mem e hx) (mem_image_of_mem e hy)
    rw [dist_eq_norm, he, ← dist_eq_norm] at this
    rw [le_div_iff₀ hlam]
    linarith
  · rintro ⟨C, hC⟩
    refine ⟨lam * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, he, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hC hx hy) hlam.le

lemma range_comp_homeomorph (e : ℂ ≃ₜ ℂ) (φ : ℝ → ℂ) :
    range (fun x => e (φ x)) = e '' range φ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨φ x, mem_range_self x, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩

/-- A homeomorphism of the plane that multiplies distances by `lam` carries inside points to
inside points. -/
theorem isInside_comp_similarity (hlam : 0 < lam) (e : ℂ ≃ₜ ℂ)
    (he : ∀ z w, ‖e z - e w‖ = lam * ‖z - w‖) (φ : ℝ → ℂ) (c : ℂ) :
    IsInside (fun x => e (φ x)) (e c) ↔ IsInside φ c := by
  unfold IsInside
  rw [range_comp_homeomorph]
  have h1 : e c ∉ e '' range φ ↔ c ∉ range φ := by
    rw [e.injective.mem_set_image]
  have hcompl : (e '' range φ)ᶜ = e '' (range φ)ᶜ := (image_compl_eq e.bijective).symm
  by_cases hc : c ∈ range φ
  · exact ⟨fun h => absurd hc (h1.1 h.1), fun h => absurd hc h.1⟩
  · have hc' : c ∈ (range φ)ᶜ := hc
    rw [hcompl, ← e.image_connectedComponentIn hc', isBounded_image_similarity hlam e he, h1]

/-- **The inradius under a similarity**: a homeomorphism of the plane that multiplies distances
by `lam > 0` multiplies the inradius by `lam`. -/
theorem inradius_comp_similarity (hlam : 0 < lam) (e : ℂ ≃ₜ ℂ)
    (he : ∀ z w, ‖e z - e w‖ = lam * ‖z - w‖) (φ : ℝ → ℂ) :
    inradius (fun x => e (φ x)) = lam * inradius φ := by
  unfold inradius
  have hne : (range φ).Nonempty := range_nonempty φ
  have hset : {d | ∃ c, IsInside (fun x => e (φ x)) c ∧
      d = infDist c (range fun x => e (φ x))} =
      lam • {d | ∃ c, IsInside φ c ∧ d = infDist c (range φ)} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨c', h, rfl⟩
      obtain ⟨c, rfl⟩ := e.surjective c'
      refine ⟨infDist c (range φ), ⟨c, (isInside_comp_similarity hlam e he φ c).1 h, rfl⟩, ?_⟩
      rw [range_comp_homeomorph, infDist_image_similarity hlam e he c hne]
    · rintro ⟨_, ⟨c, h, rfl⟩, rfl⟩
      refine ⟨e c, (isInside_comp_similarity hlam e he φ c).2 h, ?_⟩
      rw [range_comp_homeomorph, infDist_image_similarity hlam e he c hne]
  rw [hset, Real.sSup_smul_of_nonneg hlam.le, smul_eq_mul]

/-- The homeomorphism `z ↦ a z + b` of the plane, `a ≠ 0`. -/
noncomputable def affineHomeo (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

lemma affineHomeo_apply (a b : ℂ) (ha : a ≠ 0) (z : ℂ) : affineHomeo a b ha z = a * z + b := rfl

/-- The inradius under `z ↦ a z + b`. -/
theorem inradius_smul_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    inradius (fun x => a * φ x + b) = ‖a‖ * inradius φ :=
  inradius_comp_similarity (norm_pos_iff.2 ha) (affineHomeo a b ha)
    (fun z w => norm_smul_add_sub a b z w) φ

/-- The inradius under `z ↦ a conj z + b`. -/
theorem inradius_smul_conj_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    inradius (fun x => a * conj (φ x) + b) = ‖a‖ * inradius φ :=
  inradius_comp_similarity (norm_pos_iff.2 ha)
    (Complex.conjCLE.toHomeomorph.trans (affineHomeo a b ha))
    (fun z w => norm_smul_conj_add_sub a b z w) φ

/-- **Lemma (basic) 3 at the threshold of the inradius**, orientation-preserving similarities:
`g(a φ + b) = |a| g(φ)`. -/
theorem gap_inradius_smul_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    gap (inradius fun x => a * φ x + b) (fun x => a * φ x + b) = ‖a‖ * gap (inradius φ) φ := by
  rw [inradius_smul_add φ b ha, gap_smul_add φ b ha]

/-- **Lemma (basic) 3 at the threshold of the inradius**, orientation-reversing similarities:
`g(a conj φ + b) = |a| g(φ)`. -/
theorem gap_inradius_smul_conj_add (φ : ℝ → ℂ) {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    gap (inradius fun x => a * conj (φ x) + b) (fun x => a * conj (φ x) + b) =
      ‖a‖ * gap (inradius φ) φ := by
  rw [inradius_smul_conj_add φ b ha, gap_smul_conj_add φ b ha]

end inradius

end Gap
