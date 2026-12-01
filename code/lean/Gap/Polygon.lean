import Mathlib
import Gap.Inradius

/-!
# Closed polygons as closed curves, and an elementary bound for the inradius

* `polyParam n v`: the closed polygon with corners `v 0, …, v (n-1)` as a map `ℝ → ℂ` of
  period 1, side `i` being traversed on `[i/n, (i+1)/n]`; it is continuous
  (`polyParam_continuous`), and its values are given by `polyParam_eval`, `polyParam_vertex`,
  `polyParam_exists`.
* `inradius_le_half_height`: a closed curve that lies in the strip `lo ≤ Im z ≤ hi` has
  inradius at most `(hi - lo) / 2`.  (The vertical line through an inside point meets the curve
  above and below it.)  No Jordan curve theorem is used: "inside" is `Gap.IsInside`, bounded
  component of the complement.
* `gapPair_of_far`: two parameters, one on each arc, at distance at least `R ≥ inradius` from
  `φ s`, make `(s, t)` a gap pair for the inradius.
-/

open Set Metric

namespace Gap

/-- The tent function `max 0 (1 - |y|)`. -/
noncomputable def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

lemma tent_continuous : Continuous tent := by
  unfold tent; fun_prop

lemma tent_eq_zero {y : ℝ} (h : 1 ≤ |y|) : tent y = 0 := by
  unfold tent; exact max_eq_left (by linarith)

lemma tent_of_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : tent y = 1 - y := by
  unfold tent; rw [abs_of_nonneg h0]; exact max_eq_right (by linarith)

lemma tent_of_nonpos {y : ℝ} (h0 : y ≤ 0) (h1 : -1 ≤ y) : tent y = 1 + y := by
  unfold tent; rw [abs_of_nonpos h0]; rw [max_eq_right (by linarith)]; ring

/-- Piecewise linear interpolation, on `[0, n]`, of the points `v 0, …, v (n-1), v 0`. -/
noncomputable def polyLin (n : ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), ((tent (x - j) : ℝ) : ℂ) * v (j % n)

lemma polyLin_continuous (n : ℕ) (v : ℕ → ℂ) : Continuous (polyLin n v) := by
  unfold polyLin
  refine continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp (tent_continuous.comp (by fun_prop))).mul continuous_const

/-- On side `i` the interpolation is the segment from `v i` to `v ((i + 1) % n)`. -/
lemma polyLin_eval {n : ℕ} (v : ℕ → ℂ) {i : ℕ} (hi : i < n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    polyLin n v (i + t) = ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) := by
  unfold polyLin
  rw [Finset.sum_eq_add (i) (i + 1) (by omega)]
  · have e1 : tent ((i : ℝ) + t - (i : ℕ)) = 1 - t := by
      rw [show (i : ℝ) + t - (i : ℕ) = t by ring]; exact tent_of_nonneg h0 h1
    have e2 : tent ((i : ℝ) + t - ((i + 1 : ℕ) : ℝ)) = t := by
      rw [show (i : ℝ) + t - ((i + 1 : ℕ) : ℝ) = t - 1 by push_cast; ring]
      rw [tent_of_nonpos (by linarith) (by linarith)]; ring
    rw [e1, e2, Nat.mod_eq_of_lt hi]
  · intro c _ hc
    have : tent ((i : ℝ) + t - (c : ℝ)) = 0 := by
      apply tent_eq_zero
      rcases Nat.lt_or_ge c i with h | h
      · have : (c : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h2 : i + 2 ≤ c := by omega
        have : (i : ℝ) + 2 ≤ c := by exact_mod_cast h2
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The closed polygon with corners `v 0, …, v (n-1)`, as a closed curve of period 1. -/
noncomputable def polyParam (n : ℕ) (v : ℕ → ℂ) (u : ℝ) : ℂ := polyLin n v (n * Int.fract u)

lemma polyParam_periodic (n : ℕ) (v : ℕ → ℂ) : Function.Periodic (polyParam n v) 1 := by
  intro u; unfold polyParam; rw [Int.fract_add_one]

lemma polyParam_continuous {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) : Continuous (polyParam n v) := by
  have hc : ContinuousOn (fun x : ℝ => polyLin n v (n * x)) (Icc 0 1) :=
    ((polyLin_continuous n v).comp (by fun_prop)).continuousOn
  have h01 : (fun x : ℝ => polyLin n v (n * x)) 0 = (fun x : ℝ => polyLin n v (n * x)) 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have a := polyLin_eval v (i := 0) (n := k + 1) (by omega) (t := 0) le_rfl zero_le_one
    have b := polyLin_eval v (i := k) (n := k + 1) (by omega) (t := 1) zero_le_one le_rfl
    simp only [mul_zero, mul_one]
    have e0 : ((0 : ℕ) : ℝ) + 0 = 0 := by simp
    have e1 : ((k : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e0] at a; rw [e1] at b
    rw [a, b]; simp
  exact hc.comp_fract'' h01

/-- Value on side `i`. -/
lemma polyParam_eval {n : ℕ} (v : ℕ → ℂ) {i : ℕ} (hi : i < n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    polyParam n v (((i : ℝ) + t) / n) =
      ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hfr : Int.fract (((i : ℝ) + t) / n) = ((i : ℝ) + t) / n := by
    rw [Int.fract_eq_self]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn]; linarith
  unfold polyParam
  rw [hfr, mul_div_cancel₀ _ hn.ne']
  exact polyLin_eval v hi h0 h1.le

/-- Value at corner `i`. -/
lemma polyParam_vertex {n : ℕ} (v : ℕ → ℂ) {i : ℕ} (hi : i < n) :
    polyParam n v ((i : ℝ) / n) = v i := by
  have := polyParam_eval v hi (t := 0) le_rfl zero_lt_one
  simpa using this

/-- Every point of the polygon is on a side. -/
lemma polyParam_exists {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) (u : ℝ) :
    ∃ i, i < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      polyParam n v u = ((1 - t : ℝ) : ℂ) * v i + ((t : ℝ) : ℂ) * v ((i + 1) % n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := n * Int.fract u with hx
  have hx0 : 0 ≤ x := mul_nonneg hn'.le (Int.fract_nonneg u)
  have hxn : x < n := by
    have := Int.fract_lt_one u
    calc x = n * Int.fract u := rfl
      _ < n * 1 := by exact mul_lt_mul_of_pos_left this hn'
      _ = n := mul_one _
  refine ⟨⌊x⌋₊, ?_, x - ⌊x⌋₊, ?_, ?_, ?_⟩
  · exact (Nat.floor_lt hx0).mpr hxn
  · linarith [Nat.floor_le hx0]
  · linarith [Nat.lt_floor_add_one x]
  · have hi : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr hxn
    have := polyLin_eval v hi (t := x - ⌊x⌋₊) (by linarith [Nat.floor_le hx0])
      (by linarith [Nat.lt_floor_add_one x])
    unfold polyParam
    rw [← hx]
    rw [show ((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊)) = x by ring] at this
    exact this

/-- If all corners lie in the strip `lo ≤ Im z ≤ hi`, so does the polygon. -/
lemma polyParam_im_mem {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) {lo hi : ℝ}
    (h : ∀ i < n, lo ≤ (v i).im ∧ (v i).im ≤ hi) (u : ℝ) :
    lo ≤ (polyParam n v u).im ∧ (polyParam n v u).im ≤ hi := by
  obtain ⟨i, hi', t, h0, h1, e⟩ := polyParam_exists hn v u
  have ha := h i hi'
  have hb := h ((i + 1) % n) (Nat.mod_lt _ hn)
  rw [e]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- **The inradius is at most half the height.**  A closed curve in the strip
`lo ≤ Im z ≤ hi` has inradius at most `(hi - lo) / 2`. -/
theorem inradius_le_half_height {φ : ℝ → ℂ} {lo hi : ℝ}
    (h : ∀ u, lo ≤ (φ u).im ∧ (φ u).im ≤ hi) : inradius φ ≤ (hi - lo) / 2 := by
  have h00 := h 0
  refine Real.sSup_le ?_ (by linarith [h00.1, h00.2])
  rintro _ ⟨c, hin, rfl⟩
  obtain ⟨t₁, ht₁, u, hu⟩ := exists_mem_ray hin Complex.I (by simp)
  obtain ⟨t₂, ht₂, s, hs⟩ := exists_mem_ray hin (-Complex.I) (by simp)
  have hd₁ : infDist c (range φ) ≤ t₁ := by
    have := infDist_le_dist_of_mem (x := c) (mem_range_self (f := φ) u)
    rw [hu, dist_eq_norm] at this
    simpa [Complex.norm_real, abs_of_nonneg ht₁] using this
  have hd₂ : infDist c (range φ) ≤ t₂ := by
    have := infDist_le_dist_of_mem (x := c) (mem_range_self (f := φ) s)
    rw [hs, dist_eq_norm] at this
    simpa [Complex.norm_real, abs_of_nonneg ht₂] using this
  have hu' := h u
  have hs' := h s
  rw [hu] at hu'; rw [hs] at hs'
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im] at hu' hs'
  linarith [hu'.2, hs'.1]

/-- Two parameters, one on each arc between `s` and `t`, at distance at least `R` from `φ s`,
with `R` at least the inradius: `(s, t)` is a gap pair for the inradius. -/
theorem gapPair_of_far {φ : ℝ → ℂ} {R s t u₁ u₂ : ℝ} (hR : inradius φ ≤ R)
    (hst : s < t) (hts : t < s + 1) (h1 : u₁ ∈ Icc s t) (h1' : R ≤ ‖φ u₁ - φ s‖)
    (h2 : u₂ ∈ Icc t (s + 1)) (h2' : R ≤ ‖φ u₂ - φ s‖) : IsGapPair (inradius φ) φ s t :=
  ⟨hst, hts, ⟨u₁, h1, hR.trans h1'⟩, ⟨u₂, h2, hR.trans h2'⟩⟩

/-- `R ≤ ‖z‖` from `R² ≤ (Re z)² + (Im z)²`. -/
lemma le_norm_of_sq_le {z : ℂ} {R : ℝ} (h : R ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : R ≤ ‖z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_contra hlt
  push Not at hlt
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith [mul_self_lt_mul_self hn hlt]

end Gap
