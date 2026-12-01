import Mathlib

/-!
# From the theorem on loops to a square: the analytic part of Theorem `nb:U`
(draft `gap_nobottle.tex`, proof of Theorem `nb:U`, Steps 2 and 3; Theorem `nb:main` is the case
in which `ℓ = ℓ*`)

The topological input, Theorem `loc:Mprime` of the draft, is NOT proved here.  It enters as the
hypothesis `hM`; nothing is assumed as an axiom.

Abstract setting.

* `S` is a compact metric space (in the draft: the circle `ℝ/ℤ` of parameters).
* `ℓ ≤ ℓs` are functions on `S`, `ℓ` lower and `ℓs` upper semicontinuous, `0 < ℓ`, `ℓs ≤ c < 1/2`
  (in the draft: the first exit `ℓ` and its bridged form `ℓ*`, `c = 277/576`).
* `Q` is a compact metric space with continuous maps `x1 : Q → S` and `lam, a, b : Q → ℝ`
  (in the draft: the closed set of quadruples `x₁ ≤ x₂ ≤ x₃ ≤ x₄ ≤ x₁ + 1` whose six distances
  have the pattern `(a, a, a, b, e, e)`; `lam = x₄ - x₁`; a *special trapezoid* is a point of `Q`
  with `b < a`).
* `hstep1` is Step 1 of the proof: no special trapezoid has `ℓ (x₁) ≤ x₄ - x₁ ≤ ℓ* (x₁)`.
* `hM` is Theorem `loc:Mprime`: for every continuous `L : S → (0, 1/2)`, either a special
  trapezoid lies on the loop `x₄ = x₁ + L (x₁)`, or the conclusion `SqOut L` holds (a cyclic
  inscribed square not contained in the loop arc of any of its corners).

Conclusion: either `SqOut L` holds for some continuous `L` with `ℓ* ≤ L < 1/2` (Case (i): the
square is `r`-large), or there is a point of `Q` with `a = b` and `ℓ (x₁) ≤ x₄ - x₁ ≤ ℓ* (x₁)`
(Case (ii): a square on a bridge).
-/

open Filter Topology

namespace Gap

section approx

variable {S : Type*} [MetricSpace S]

/-- The sup-convolution `ℓ_n (t) = sup_s (ℓ* (s) - n d(s, t))`. -/
noncomputable def supConv (f : S → ℝ) (n : ℕ) (t : S) : ℝ := ⨆ s, f s - n * dist s t

variable {f : S → ℝ} {c : ℝ}

lemma supConv_bdd (hc : ∀ s, f s ≤ c) (n : ℕ) (t : S) :
    BddAbove (Set.range fun s => f s - n * dist s t) :=
  ⟨c, by
    rintro _ ⟨s, rfl⟩
    have : 0 ≤ (n : ℝ) * dist s t := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    simp only; linarith [hc s]⟩

lemma le_supConv (hc : ∀ s, f s ≤ c) (n : ℕ) (t : S) : f t ≤ supConv f n t := by
  have := le_ciSup (supConv_bdd hc n t) t
  simpa [supConv] using this

lemma supConv_le [Nonempty S] (hc : ∀ s, f s ≤ c) (n : ℕ) (t : S) : supConv f n t ≤ c := by
  refine ciSup_le fun s => ?_
  have : 0 ≤ (n : ℝ) * dist s t := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  linarith [hc s]

lemma supConv_anti [Nonempty S] (hc : ∀ s, f s ≤ c) {k n : ℕ} (hkn : k ≤ n) (t : S) :
    supConv f n t ≤ supConv f k t := by
  refine ciSup_le fun s => ?_
  have h1 : (k : ℝ) * dist s t ≤ n * dist s t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) dist_nonneg
  have h2 := le_ciSup (supConv_bdd hc k t) s
  simp only [supConv] at h2 ⊢
  linarith

lemma supConv_lipschitz [Nonempty S] (hc : ∀ s, f s ≤ c) (n : ℕ) :
    LipschitzWith n (supConv f n) := by
  refine LipschitzWith.of_le_add_mul _ fun t t' => ?_
  refine ciSup_le fun s => ?_
  have h2 := le_ciSup (supConv_bdd hc n t') s
  have htri : dist s t' ≤ dist s t + dist t t' := dist_triangle s t t'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) * dist s t' ≤ n * dist s t + n * dist t t' := by nlinarith
  simp only [supConv, NNReal.coe_natCast] at h2 ⊢
  linarith

lemma supConv_continuous [Nonempty S] (hc : ∀ s, f s ≤ c) (n : ℕ) :
    Continuous (supConv f n) := (supConv_lipschitz hc n).continuous

/-- The sup-convolutions decrease to an upper semicontinuous function. -/
lemma supConv_le_add [Nonempty S] (hf : UpperSemicontinuous f) (hc : ∀ s, f s ≤ c)
    (hpos : ∀ s, 0 ≤ f s) (t : S) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ n, K ≤ n → supConv f n t ≤ f t + η := by
  have hev : ∀ᶠ s in 𝓝 t, f s < f t + η := hf t (f t + η) (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨K, hK⟩ := exists_nat_ge (c / δ)
  refine ⟨K, fun n hn => ciSup_le fun s => ?_⟩
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hs : dist s t < δ
  · have : 0 ≤ (n : ℝ) * dist s t := mul_nonneg hnn dist_nonneg
    linarith [hball hs]
  · have hd : δ ≤ dist s t := not_lt.1 hs
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : c ≤ K * δ := by
      have := (div_le_iff₀ hδ).1 hK; linarith
    have h2 : (K : ℝ) * δ ≤ n * dist s t := by
      calc (K : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hKn hδ.le
        _ ≤ n * dist s t := mul_le_mul_of_nonneg_left hd hnn
    linarith [hc s, hpos t]

end approx

/-- **The analytic part of the proof of Theorem `nb:U`** (Steps 2 and 3), with Theorem
`loc:Mprime` as the hypothesis `hM`.  See the header of this file for the dictionary. -/
theorem square_of_no_bridge_trapezoid {S Q : Type*} [MetricSpace S] [CompactSpace S]
    [Nonempty S] [MetricSpace Q] [CompactSpace Q]
    {ℓ ℓs : S → ℝ} (hℓ : LowerSemicontinuous ℓ) (hℓs : UpperSemicontinuous ℓs)
    (h0 : ∀ t, 0 < ℓ t) (hle : ∀ t, ℓ t ≤ ℓs t) {c : ℝ} (hc : c < 1 / 2) (hsup : ∀ t, ℓs t ≤ c)
    {x1 : Q → S} {lam a b : Q → ℝ} (hx1 : Continuous x1) (hlam : Continuous lam)
    (ha : Continuous a) (hb : Continuous b)
    (hstep1 : ∀ q, b q < a q → ℓ (x1 q) ≤ lam q → lam q ≤ ℓs (x1 q) → False)
    (SqOut : (S → ℝ) → Prop)
    (hM : ∀ L : S → ℝ, Continuous L → (∀ t, 0 < L t) → (∀ t, L t < 1 / 2) →
      (∃ q, b q < a q ∧ lam q = L (x1 q)) ∨ SqOut L) :
    (∃ L : S → ℝ, Continuous L ∧ (∀ t, ℓs t ≤ L t) ∧ (∀ t, L t < 1 / 2) ∧ SqOut L) ∨
      ∃ q, a q = b q ∧ ℓ (x1 q) ≤ lam q ∧ lam q ≤ ℓs (x1 q) := by
  have hpos : ∀ s, 0 ≤ ℓs s := fun s => ((h0 s).trans_le (hle s)).le
  by_cases hcase : ∃ n : ℕ, ¬ ∃ q, b q < a q ∧ lam q = supConv ℓs n (x1 q)
  · -- Case (i)
    obtain ⟨n, hn⟩ := hcase
    left
    refine ⟨supConv ℓs n, supConv_continuous hsup n, fun t => le_supConv hsup n t,
      fun t => (supConv_le hsup n t).trans_lt hc, ?_⟩
    exact (hM _ (supConv_continuous hsup n)
      (fun t => (h0 t).trans_le ((hle t).trans (le_supConv hsup n t)))
      (fun t => (supConv_le hsup n t).trans_lt hc)).resolve_left hn
  · -- Case (ii)
    right
    push Not at hcase
    choose q hq using hcase
    obtain ⟨qq, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := q) (fun n => Set.mem_univ _)
    have hx : Tendsto (fun n => x1 (q (φ n))) atTop (𝓝 (x1 qq)) := (hx1.tendsto qq).comp hlim
    have hl : Tendsto (fun n => lam (q (φ n))) atTop (𝓝 (lam qq)) := (hlam.tendsto qq).comp hlim
    have hab : b qq ≤ a qq :=
      le_of_tendsto_of_tendsto' ((hb.tendsto qq).comp hlim) ((ha.tendsto qq).comp hlim)
        (fun n => (hq (φ n)).1.le)
    -- lower bound, by lower semicontinuity of `ℓ`
    have hlow : ℓ (x1 qq) ≤ lam qq := by
      by_contra hcon
      have hlt : lam qq < ℓ (x1 qq) := not_le.1 hcon
      obtain ⟨y, hy1, hy2⟩ := exists_between hlt
      have e1 : ∀ᶠ n in atTop, y < ℓ (x1 (q (φ n))) := hx.eventually (hℓ (x1 qq) y hy2)
      have e2 : ∀ᶠ n in atTop, lam (q (φ n)) < y := hl.eventually (gt_mem_nhds hy1)
      obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
      have : ℓ (x1 (q (φ n))) ≤ lam (q (φ n)) := by
        rw [(hq (φ n)).2]
        exact (hle _).trans (le_supConv hsup _ _)
      linarith
    -- upper bound, by the convergence of the sup-convolutions
    have hup : lam qq ≤ ℓs (x1 qq) := by
      by_contra hcon
      have hlt : ℓs (x1 qq) < lam qq := not_le.1 hcon
      obtain ⟨K, hK⟩ := supConv_le_add hℓs hsup hpos (x1 qq)
        (half_pos (sub_pos.2 hlt))
      have hKlim : Tendsto (fun n => supConv ℓs K (x1 (q (φ n)))) atTop
          (𝓝 (supConv ℓs K (x1 qq))) := ((supConv_continuous hsup K).tendsto _).comp hx
      have hev : ∀ᶠ n in atTop, lam (q (φ n)) ≤ supConv ℓs K (x1 (q (φ n))) := by
        filter_upwards [eventually_ge_atTop K] with n hn
        rw [(hq (φ n)).2]
        exact supConv_anti hsup (hn.trans (hφ.id_le n)) _
      have := le_of_tendsto_of_tendsto hl hKlim hev
      have := hK K le_rfl
      linarith
    refine ⟨qq, ?_, hlow, hup⟩
    by_contra hne
    exact hstep1 qq (lt_of_le_of_ne hab (fun h => hne h.symm)) hlow hup

/-- **Theorem `nb:main`, the analytic part**: the case without bridges, `ℓ` continuous.  Then
Theorem `loc:Mprime` applies to `ℓ` itself and no approximation is needed: if no special
trapezoid lies on the loop of the first exit, `SqOut ℓ` holds. -/
theorem square_of_continuous_exit {S Q : Type*} {ℓ : S → ℝ} [TopologicalSpace S]
    (hℓ : Continuous ℓ) (h0 : ∀ t, 0 < ℓ t) (h12 : ∀ t, ℓ t < 1 / 2)
    {x1 : Q → S} {lam a b : Q → ℝ}
    (hstep1 : ∀ q, b q < a q → lam q = ℓ (x1 q) → False)
    (SqOut : (S → ℝ) → Prop)
    (hM : ∀ L : S → ℝ, Continuous L → (∀ t, 0 < L t) → (∀ t, L t < 1 / 2) →
      (∃ q, b q < a q ∧ lam q = L (x1 q)) ∨ SqOut L) : SqOut ℓ :=
  (hM ℓ hℓ h0 h12).resolve_left (fun ⟨q, h1, h2⟩ => hstep1 q h1 h2)

end Gap
