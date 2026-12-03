import Mathlib

/-!
# The bead arm law and its numerical constants (paper G, Section `sp:beads`)

Paper: `papers/beads/sp_beads.tex`, the arm law `h(p) = exp(-8 sinh(p/2))`,
`ℓ(p) = -h'/h = 4 cosh(p/2)` (the note `beads-candidate-decision.md` writes `x(p)`, `Λ(p)`).
All decimals are proved from Taylor enclosures of `exp` (`Real.exp_bound'`,
`Real.sum_le_exp_of_nonneg`), `Real.exp_one_gt_d9`, `Real.pi_gt_d6`, `Real.pi_lt_d6`,
`Real.log_two_lt_d9`; no floating point.
-/

open Real Finset

namespace Gap

/-- The arm law `h(p) = exp(-8 sinh(p/2))`. -/
noncomputable def hB (p : ℝ) : ℝ := exp (-8 * sinh (p / 2))

/-- `ℓ(p) = -h'(p)/h(p) = 4 cosh(p/2)`. -/
noncomputable def ellB (p : ℝ) : ℝ := 4 * cosh (p / 2)

lemma hB_pos (p : ℝ) : 0 < hB p := exp_pos _

lemma ellB_pos (p : ℝ) : 0 < ellB p := by unfold ellB; have := cosh_pos (p / 2); linarith

lemma four_le_ellB (p : ℝ) : 4 ≤ ellB p := by unfold ellB; have := one_le_cosh (p / 2); linarith

lemma hB_strictAnti : StrictAnti hB := fun a b hab => by
  unfold hB
  apply exp_lt_exp.2
  have := sinh_strictMono (show a / 2 < b / 2 by linarith)
  linarith

/-- `h' = -ℓ h`. -/
theorem hasDerivAt_hB (p : ℝ) : HasDerivAt hB (-(ellB p * hB p)) p := by
  have h := (((hasDerivAt_id p).div_const 2).sinh.const_mul (-8)).exp
  have e : hB = fun x => exp (-8 * sinh (id x / 2)) := rfl
  rw [e]
  convert h using 1
  simp only [ellB, id]
  ring

/-! ### Elementary inequalities for `sinh`, `cosh` and the arm law -/

/-- Convexity of `sinh` on `[0, ∞)`, lower form: `sinh(a + d) - sinh a ≥ cosh a · d`. -/
lemma sinh_add_sub_ge {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    cosh a * d ≤ sinh (a + d) - sinh a := by
  rw [sinh_add]
  have h1 := one_le_cosh d
  have h2 : 0 ≤ sinh a := sinh_nonneg_iff.2 ha
  have h3 : d ≤ sinh d := self_le_sinh_iff.2 hd
  have h4 := cosh_pos a
  nlinarith

/-- Upper form: `sinh b - sinh a ≤ cosh b · (b - a)` for `0 ≤ a ≤ b` (mean value theorem). -/
lemma sinh_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : sinh b - sinh a ≤ cosh b * (b - a) := by
  rcases eq_or_lt_of_le hab with e | hlt
  · rw [e]; simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope sinh cosh hlt
    continuous_sinh.continuousOn (fun x _ => Real.hasDerivAt_sinh x)
  have hcb : cosh c ≤ cosh b := cosh_le_cosh.2 (by
    rw [abs_of_nonneg (by linarith [hc.1]), abs_of_nonneg (by linarith)]; exact hc.2.le)
  have hba : 0 < b - a := by linarith
  rw [eq_div_iff hba.ne'] at hd
  nlinarith

/-- `cosh(y + d) ≤ e^d cosh y` for `d ≥ 0`. -/
lemma cosh_add_le_exp_mul (y : ℝ) {d : ℝ} (hd : 0 ≤ d) : cosh (y + d) ≤ cosh y * exp d := by
  rw [cosh_add, ← cosh_add_sinh d]
  have h1 := (sinh_lt_cosh (x := y)).le
  have h2 : 0 ≤ sinh d := sinh_nonneg_iff.2 hd
  nlinarith

/-- `ℓ(p + d) ≤ e^(d/2) ℓ(p)` for `d ≥ 0`. -/
lemma ellB_add_le (p : ℝ) {d : ℝ} (hd : 0 ≤ d) : ellB (p + d) ≤ ellB p * exp (d / 2) := by
  unfold ellB
  rw [show (p + d) / 2 = p / 2 + d / 2 by ring]
  have := cosh_add_le_exp_mul (p / 2) (show 0 ≤ d / 2 by linarith)
  linarith

/-- `ℓ` is monotone on `[0, ∞)`. -/
lemma ellB_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ellB a ≤ ellB b := by
  unfold ellB
  have : cosh (a / 2) ≤ cosh (b / 2) := cosh_le_cosh.2 (by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  linarith

/-- **`log h` has derivative `-ℓ`, lower form**: for `0 ≤ a ≤ b`,
`h(b) ≤ h(a) e^{-ℓ(a)(b - a)}`. -/
theorem hB_drop {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    hB b ≤ hB a * exp (-(ellB a * (b - a))) := by
  unfold hB ellB
  rw [← exp_add]
  apply exp_le_exp.2
  have := sinh_add_sub_ge (a := a / 2) (d := (b - a) / 2) (by linarith) (by linarith)
  rw [show a / 2 + (b - a) / 2 = b / 2 by ring] at this
  linarith

/-- **Upper form**: for `0 ≤ a ≤ b`, `h(a) ≤ h(b) e^{ℓ(b)(b - a)}`. -/
theorem hB_rise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    hB a ≤ hB b * exp (ellB b * (b - a)) := by
  unfold hB ellB
  rw [← exp_add]
  apply exp_le_exp.2
  have := sinh_sub_le (a := a / 2) (b := b / 2) (by linarith) (by linarith)
  nlinarith [cosh_pos (b / 2)]

/-- **`ℓh` is decreasing on `[0, ∞)`** (the paper: `(log ℓh)' = ½ tanh(p/2) - ℓ < 0`). -/
theorem ellB_mul_hB_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ellB b * hB b ≤ ellB a * hB a := by
  have h1 := ellB_add_le a (show 0 ≤ b - a by linarith)
  rw [show a + (b - a) = b by ring] at h1
  have h2 := hB_drop ha hab
  have h4 := four_le_ellB a
  have hpos := hB_pos b
  have hl := ellB_pos b
  calc ellB b * hB b ≤ (ellB a * exp ((b - a) / 2)) * (hB a * exp (-(ellB a * (b - a)))) :=
        mul_le_mul h1 h2 hpos.le (by have := ellB_pos a; positivity)
    _ = ellB a * hB a * exp ((b - a) / 2 - ellB a * (b - a)) := by
        rw [show (b - a) / 2 - ellB a * (b - a) = (b - a) / 2 + -(ellB a * (b - a)) by ring,
          exp_add]; ring
    _ ≤ ellB a * hB a * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by have := ellB_pos a; have := hB_pos a; positivity)
        apply exp_le_one_iff.2
        nlinarith
    _ = ellB a * hB a := mul_one _

/-! ### Taylor enclosures of `exp` -/

lemma exp_le_taylor {x u : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : (∑ m ∈ range 14, x ^ m / (m.factorial : ℝ)) +
      x ^ 14 * ((14 : ℕ) + 1) / (((14 : ℕ).factorial : ℝ) * (14 : ℕ)) ≤ u) : exp x ≤ u :=
  (exp_bound' h0 h1 (n := 14) (by norm_num)).trans h

lemma le_exp_taylor {x l : ℝ} (h0 : 0 ≤ x) (h : l ≤ ∑ m ∈ range 14, x ^ m / (m.factorial : ℝ)) :
    l ≤ exp x :=
  h.trans (sum_le_exp_of_nonneg h0 14)

lemma sinh_le_of {x u : ℝ} (hu : exp x ≤ u) : sinh x ≤ (u - u⁻¹) / 2 := by
  rw [sinh_eq, exp_neg]
  have : u⁻¹ ≤ (exp x)⁻¹ := inv_anti₀ (exp_pos x) hu
  linarith

lemma le_sinh_of {x l : ℝ} (hl : 0 < l) (h : l ≤ exp x) : (l - l⁻¹) / 2 ≤ sinh x := by
  rw [sinh_eq, exp_neg]
  have : (exp x)⁻¹ ≤ l⁻¹ := inv_anti₀ hl h
  linarith

lemma le_cosh_of {x l u : ℝ} (hl : l ≤ exp x) (hu : exp x ≤ u) : (l + u⁻¹) / 2 ≤ cosh x := by
  rw [cosh_eq, exp_neg]
  have : u⁻¹ ≤ (exp x)⁻¹ := inv_anti₀ (exp_pos x) hu
  linarith

lemma cosh_le_of {x l u : ℝ} (hl0 : 0 < l) (hl : l ≤ exp x) (hu : exp x ≤ u) :
    cosh x ≤ (u + l⁻¹) / 2 := by
  rw [cosh_eq, exp_neg]
  have : (exp x)⁻¹ ≤ l⁻¹ := inv_anti₀ hl0 hl
  linarith

lemma e5478_lo : (1.729444052 : ℝ) ≤ exp 0.5478 :=
  le_exp_taylor (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e5478_hi : exp 0.5478 ≤ (1.729444053 : ℝ) :=
  exp_le_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e575625_hi : exp 0.575625 ≤ (1.778241581 : ℝ) :=
  exp_le_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e57564_lo : (1.778268254 : ℝ) ≤ exp 0.57564 :=
  le_exp_taylor (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e57564_hi : exp 0.57564 ≤ (1.778268255 : ℝ) :=
  exp_le_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e78325_lo : (2.188573583 : ℝ) ≤ exp 0.78325 :=
  le_exp_taylor (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma e78325_hi : exp 0.78325 ≤ (2.188573584 : ℝ) :=
  exp_le_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma epi4_lo : (2.193279692 : ℝ) ≤ exp 0.785398 :=
  le_exp_taylor (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
lemma epi4_hi : exp 0.78539825 ≤ (2.193280241 : ℝ) :=
  exp_le_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- `exp (n x) = (exp x)^n`, bounds pass to powers. -/
lemma exp_mul_nat_le {x u : ℝ} (n : ℕ) (hu : exp x ≤ u) : exp (n * x) ≤ u ^ n := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos x).le hu n

lemma le_exp_mul_nat {x l : ℝ} (n : ℕ) (hl0 : 0 ≤ l) (hl : l ≤ exp x) : l ^ n ≤ exp (n * x) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ hl0 hl n

lemma epi_lo : (23.140677 : ℝ) ≤ exp 3.141592 := by
  have h := le_exp_mul_nat 4 (by norm_num) epi4_lo
  rw [show ((4 : ℕ) : ℝ) * 0.785398 = 3.141592 by norm_num] at h
  exact le_trans (by norm_num) h
lemma epi_hi : exp 3.141593 ≤ (23.140701 : ℝ) := by
  have h := exp_mul_nat_le 4 epi4_hi
  rw [show ((4 : ℕ) : ℝ) * 0.78539825 = 3.141593 by norm_num] at h
  exact h.trans (by norm_num)
lemma epi2_lo : (4.810475 : ℝ) ≤ exp 1.570796 := by
  have h := le_exp_mul_nat 2 (by norm_num) epi4_lo
  rw [show ((2 : ℕ) : ℝ) * 0.785398 = 1.570796 by norm_num] at h
  exact le_trans (by norm_num) h
lemma epi2_hi : exp 1.5707965 ≤ (4.810479 : ℝ) := by
  have h := exp_mul_nat_le 2 epi4_hi
  rw [show ((2 : ℕ) : ℝ) * 0.78539825 = 1.5707965 by norm_num] at h
  exact h.trans (by norm_num)
lemma e15665_lo : (4.789854 : ℝ) ≤ exp 1.5665 := by
  have h := le_exp_mul_nat 2 (by norm_num) e78325_lo
  rw [show ((2 : ℕ) : ℝ) * 0.78325 = 1.5665 by norm_num] at h
  exact le_trans (by norm_num) h
lemma e15665_hi : exp 1.5665 ≤ (4.789855 : ℝ) := by
  have h := exp_mul_nat_le 2 e78325_hi
  rw [show ((2 : ℕ) : ℝ) * 0.78325 = 1.5665 by norm_num] at h
  exact h.trans (by norm_num)
lemma e4605_hi : exp 4.605 ≤ (99.983 : ℝ) := by
  have h := exp_mul_nat_le 8 e575625_hi
  rw [show ((8 : ℕ) : ℝ) * 0.575625 = 4.605 by norm_num] at h
  exact h.trans (by norm_num)
lemma e460512_lo : (99.9949 : ℝ) ≤ exp 4.60512 := by
  have h := le_exp_mul_nat 8 (by norm_num) e57564_lo
  rw [show ((8 : ℕ) : ℝ) * 0.57564 = 4.60512 by norm_num] at h
  exact le_trans (by norm_num) h
lemma e460512_hi : exp 4.60512 ≤ (99.995 : ℝ) := by
  have h := exp_mul_nat_le 8 e57564_hi
  rw [show ((8 : ℕ) : ℝ) * 0.57564 = 4.60512 by norm_num] at h
  exact h.trans (by norm_num)

/-! ### The constants of Section `sp:B-arc` (the cap) -/

/-- **`8 sinh π > 92` and `ℓ(2π) = 4 cosh π < 47`.** -/
theorem bead_sinh_pi : 92 < 8 * sinh π ∧ ellB (2 * π) < 47 := by
  have hpl := pi_gt_d6
  have hpu := pi_lt_d6
  constructor
  · have h1 : sinh 3.141592 < sinh π := sinh_strictMono hpl
    have h2 := le_sinh_of (by norm_num) epi_lo
    have : (92 : ℝ) / 8 < (23.140677 - (23.140677 : ℝ)⁻¹) / 2 := by norm_num
    linarith
  · unfold ellB
    rw [show 2 * π / 2 = π by ring]
    have h1 : cosh π ≤ cosh 3.141593 := cosh_le_cosh.2 (by
      rw [abs_of_pos pi_pos, abs_of_pos (by norm_num)]; exact hpu.le)
    have hL' : (23.140677 : ℝ) ≤ exp 3.141593 := epi_lo.trans (exp_le_exp.2 (by norm_num))
    have h2 := cosh_le_of (by norm_num) hL' epi_hi
    have : (23.140701 + (23.140677 : ℝ)⁻¹) / 2 < 47 / 4 := by norm_num
    linarith

/-- `exp 92 > 2.35 · 10^39` (from `e > 2.7182818283`). -/
lemma exp_92 : (2.35e39 : ℝ) < exp 92 := by
  have h := exp_one_gt_d9
  have : (2.7182818283 : ℝ) ^ 92 < exp 1 ^ 92 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← exp_nat_mul] at this
  norm_num at this ⊢
  linarith

/-- **`h(2π) = e^{-8 sinh π} < e^{-92}` and `ℓ(p) h(p)/2 < 10^{-38}` for every `p ≥ 2π`**; hence
the tangent angles of the arms at the cap satisfy `a_k ≤ arctan(sl) ≤ ℓ h/2 < 10^{-38}`
(`sl = ℓ h/(2(1 + h))`). -/
theorem bead_ak {p : ℝ} (hp : 2 * π ≤ p) :
    hB (2 * π) < exp (-92) ∧ ellB p * hB p / 2 < 1e-38 ∧
      arctan (ellB p * hB p / (2 * (1 + hB p))) < 1e-38 := by
  obtain ⟨h92, h47⟩ := bead_sinh_pi
  have hh : hB (2 * π) < exp (-92) := by
    unfold hB; apply exp_lt_exp.2; rw [show 2 * π / 2 = π by ring]; linarith
  have hmono := ellB_mul_hB_anti (by positivity) hp
  have hval : ellB (2 * π) * hB (2 * π) < 47 * exp (-92) :=
    mul_lt_mul'' h47 hh (ellB_pos _).le (hB_pos _).le
  have he : 47 * exp (-92) / 2 < (1e-38 : ℝ) := by
    rw [exp_neg]
    have := exp_92
    rw [div_lt_iff₀ (by norm_num), ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    nlinarith
  have hlh : ellB p * hB p / 2 < 1e-38 := by linarith
  refine ⟨hh, hlh, ?_⟩
  have hpos : 0 ≤ ellB p * hB p / (2 * (1 + hB p)) := by
    have := ellB_pos p; have := hB_pos p; positivity
  calc arctan (ellB p * hB p / (2 * (1 + hB p))) ≤ ellB p * hB p / (2 * (1 + hB p)) :=
        arctan_le_self hpos
    _ ≤ ellB p * hB p / 2 := by
        apply div_le_div_of_nonneg_left (by have := ellB_pos p; have := hB_pos p; positivity)
          (by norm_num) (by have := hB_pos p; linarith)
    _ < 1e-38 := hlh

/-! ### The constants of the thin zone -/

/-- `exp 4.605 ≤ 100`, hence **`h(1.0956) ≥ 0.01`** (`refbeads`: `h(1.0956) ≥ 0.01000276`). -/
theorem hB_10956 : (0.01 : ℝ) ≤ hB 1.0956 := by
  have hs := sinh_le_of e5478_hi
  have hs' : (1.729444053 - (1.729444053 : ℝ)⁻¹) / 2 ≤ 4.605 / 8 := by norm_num
  unfold hB
  rw [show (1.0956 : ℝ) / 2 = 0.5478 by norm_num]
  have h1 : exp (-4.605) ≤ exp (-8 * sinh 0.5478) := exp_le_exp.2 (by linarith)
  have h2 : (0.01 : ℝ) ≤ exp (-4.605) := by
    rw [exp_neg, show (0.01 : ℝ) = (100)⁻¹ by norm_num]
    exact inv_anti₀ (exp_pos _) (e4605_hi.trans (by norm_num))
  linarith

/-- **`p₀ ≥ 1.0956`**: a point of an arm with `h ≤ 0.01` has parameter at least `1.0956`. -/
theorem bead_p0 {p : ℝ} (hp : hB p ≤ 0.01) : 1.0956 ≤ p := by
  by_contra hc
  push Not at hc
  have := hB_strictAnti hc
  linarith [hB_10956]

/-- `cosh 0.5478 ≥ 1.15383` and `sinh 0.5478 ∈ [0.5756117, 0.5756119]`. -/
lemma cosh_5478 : (1.15383 : ℝ) ≤ cosh 0.5478 ∧ (0.5756117 : ℝ) ≤ sinh 0.5478 := by
  have h1 := le_cosh_of e5478_lo e5478_hi
  have h2 := le_sinh_of (by norm_num) e5478_lo
  have a1 : (1.15383 : ℝ) ≤ (1.729444052 + (1.729444053 : ℝ)⁻¹) / 2 := by norm_num
  have a2 : (0.5756117 : ℝ) ≤ (1.729444052 - (1.729444052 : ℝ)⁻¹) / 2 := by norm_num
  constructor <;> linarith

/-- **`ln 2/ℓ(p₀) ≤ 0.15020`** for `p₀ ≥ 1.0956` (`ℓ(1.0956) = 4 cosh 0.5478 ≥ 4.61532`). -/
theorem bead_015020 {p₀ : ℝ} (hp : 1.0956 ≤ p₀) : log 2 / ellB p₀ ≤ 0.15020 := by
  have h1 := ellB_mono (by norm_num) hp
  have h2 : ellB 1.0956 = 4 * cosh 0.5478 := by unfold ellB; norm_num
  have h3 := cosh_5478.1
  have hl := log_two_lt_d9
  rw [div_le_iff₀ (ellB_pos _)]
  nlinarith

/-- **A point of an arm with `h₀/2 ≤ h ≤ h₀` has parameter in `[p₀, p₀ + ln 2/ℓ(p₀)]`**
(`p₀ ≥ 0`, `h(p₀) = h₀`). -/
theorem bead_param_window {p₀ p : ℝ} (h0 : 0 ≤ p₀) (hp : p₀ ≤ p) (hh : hB p₀ / 2 ≤ hB p) :
    p - p₀ ≤ log 2 / ellB p₀ := by
  have hd := hB_drop h0 hp
  have hpos := hB_pos p₀
  have hE : 1 / 2 ≤ exp (-(ellB p₀ * (p - p₀))) := by
    by_contra hc; push Not at hc; nlinarith
  have hlog : log (1 / 2) ≤ -(ellB p₀ * (p - p₀)) := by
    rw [log_le_iff_le_exp (by norm_num)]; exact hE
  rw [one_div, log_inv] at hlog
  rw [le_div_iff₀ (ellB_pos _)]
  linarith

/-- **`ℓh ≤ 0.04616` wherever `h ≤ 0.01`** (`p ≥ 0`): with `s = sinh(p/2) ≥ s₀ = 0.57564`
(as `e^{8 s₀} ≤ 100`), `cosh(p/2) ≤ 1.153847 + (s - s₀)`, `e^{-8 s₀} ≤ 0.010001`. -/
theorem bead_04616 {p : ℝ} (hp0 : 0 ≤ p) (hp : hB p ≤ 0.01) : ellB p * hB p ≤ 0.04616 := by
  have U := e460512_hi
  have L := e460512_lo
  set s := sinh (p / 2) with hs
  set c := cosh (p / 2) with hc
  have hcs : c ^ 2 = s ^ 2 + 1 := cosh_sq _
  have hc0 : 0 < c := cosh_pos _
  have hs0 : 0 ≤ s := sinh_nonneg_iff.2 (by linarith)
  -- `s ≥ s₀`
  have hss : 0.57564 ≤ s := by
    by_contra hcon; push Not at hcon
    have : exp (-8 * 0.57564) < exp (-8 * s) := exp_lt_exp.2 (by linarith)
    have h2 : (0.01 : ℝ) ≤ exp (-8 * 0.57564) := by
      rw [show (-8 * 0.57564 : ℝ) = -4.60512 by norm_num, exp_neg,
        show (0.01 : ℝ) = (100)⁻¹ by norm_num]
      exact inv_anti₀ (exp_pos _) (U.trans (by norm_num))
    unfold hB at hp
    linarith
  set t := s - 0.57564 with ht
  have ht0 : 0 ≤ t := by linarith
  have hcle : c ≤ 1.153847 + t := by nlinarith
  have hE : exp (-8 * s) = exp (-4.60512) * exp (-8 * t) := by
    rw [← exp_add]; congr 1; rw [ht]; ring
  have hE0 : exp (-4.60512) ≤ 0.010001 := by
    rw [exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have h8 : 1 + 8 * t ≤ exp (8 * t) := by linarith [add_one_le_exp (8 * t)]
  have hEt : exp (-8 * t) * (1 + 8 * t) ≤ 1 := by
    rw [show -8 * t = -(8 * t) by ring, exp_neg]
    rw [inv_mul_le_iff₀ (exp_pos _)]; linarith
  have hEtpos : 0 < exp (-8 * t) := exp_pos _
  unfold ellB hB
  rw [← hs, ← hc, hE]
  have : c * exp (-8 * t) ≤ 1.153847 := by nlinarith
  have hE0' : 0 < exp (-4.60512) := exp_pos _
  nlinarith

/-- **`cosh 1.5665 ≥ 2.4993`**, `sinh 1.5665 ≥ 2.290539`. -/
lemma cosh_15665 : (2.4993 : ℝ) ≤ cosh 1.5665 ∧ (2.290539 : ℝ) ≤ sinh 1.5665 := by
  have h1 := le_cosh_of e15665_lo e15665_hi
  have h2 := le_sinh_of (by norm_num) e15665_lo
  have a1 : (2.4993 : ℝ) ≤ (4.789854 + (4.789855 : ℝ)⁻¹) / 2 := by norm_num
  have a2 : (2.290539 : ℝ) ≤ (4.789854 - (4.789854 : ℝ)⁻¹) / 2 := by norm_num
  constructor <;> linarith

/-- **`a = (π - ω)/2 ≥ 1.5665`** for `ω = 0.85 h₀`, `h₀ ≤ 0.01`. -/
theorem bead_a {h₀ : ℝ} (hh : h₀ ≤ 0.01) : 1.5665 ≤ (π - 0.85 * h₀) / 2 := by
  have := pi_gt_d6; linarith

/-- **The bracket `sinh(y + a) - sinh y ≥ 3.5059`** for `y ≥ 0.5478`, `a ≥ 1.5665` (increasing
in `y` and `a`); so `h_next/h₀ = exp(-8[sinh(y+a) - sinh y]) ≤ e^{-28}`. -/
theorem bead_bracket {y a : ℝ} (hy : 0.5478 ≤ y) (ha : 1.5665 ≤ a) :
    3.5059 ≤ sinh (y + a) - sinh y ∧ exp (-8 * (sinh (y + a) - sinh y)) ≤ exp (-28) := by
  have key : 3.5059 ≤ sinh (y + a) - sinh y := by
    rw [sinh_add]
    obtain ⟨c1, s1⟩ := cosh_15665
    obtain ⟨c2, s2⟩ := cosh_5478
    have hya : cosh 1.5665 ≤ cosh a := cosh_le_cosh.2 (by
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact ha)
    have hsa : sinh 1.5665 ≤ sinh a := sinh_le_sinh.2 ha
    have hyy : cosh 0.5478 ≤ cosh y := cosh_le_cosh.2 (by
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact hy)
    have hsy : sinh 0.5478 ≤ sinh y := sinh_le_sinh.2 hy
    have : sinh y * cosh a + cosh y * sinh a - sinh y =
      sinh y * (cosh a - 1) + cosh y * sinh a := by ring
    rw [this]
    have e1 : 0.5756117 * (2.4993 - 1) ≤ sinh y * (cosh a - 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have e2 : 1.15383 * 2.290539 ≤ cosh y * sinh a :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    norm_num at e1 e2
    linarith
  exact ⟨key, exp_le_exp.2 (by linarith)⟩

/-- `cosh(π/2) > 2.5` and `0.8 cosh 1 > 1` (the hairpin). -/
theorem bead_cosh_pi_div_two : 2.5 < cosh (π / 2) ∧ 1 < 0.8 * cosh 1 := by
  have hpl := pi_gt_d6
  have hpu := pi_lt_d6
  constructor
  · have h1 : cosh 1.570796 ≤ cosh (π / 2) := cosh_le_cosh.2 (by
      rw [abs_of_pos (by norm_num), abs_of_pos (by positivity)]; linarith)
    have hU' : exp 1.570796 ≤ (4.810479 : ℝ) := (exp_le_exp.2 (by norm_num)).trans epi2_hi
    have h2 := le_cosh_of epi2_lo hU'
    have : (2.5 : ℝ) < (4.810475 + (4.810479 : ℝ)⁻¹) / 2 := by norm_num
    linarith
  · have h := exp_one_gt_d9
    have h2 : (0 : ℝ) < exp (-1) := exp_pos _
    rw [cosh_eq]
    linarith

end Gap
