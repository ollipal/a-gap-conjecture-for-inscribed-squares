import Gap.Basic
import Gap.Reach

/-!
# One room and one door: transfer of a square, heights, the step without loss

Elementary parts of `gap_door.tex` and Lemma `nb:half` of `gap_nobottle.tex`.

Model.  Two closed curves `φ, ψ : ℝ → ℂ` of period 1 that agree on a parameter interval
`[a, b]`, `a ≤ b ≤ a + 1`: the common arc `W` (the walls) is `φ '' [a, b] = ψ '' [a, b]`, the
closings are `φ '' [b, a + 1]` and `ψ '' [b, a + 1]`.

A cyclic inscribed square is given with parameters, as in `hH_final`, `hP_final`:
`s₀ < s₁ < s₂ < s₃ < s₀ + 1` and `φ s_k = z + i^k w`.  The arc `T_i` of the paper (from `p_i`
through the other three corners to `p_{i-1}`) is the parameter interval `[s_i, s_{i-1} + 1]`
(`[s₀, s₃]` for `i = 0`).

* `IsCyclicSquareAt`, `IsLargeFwd`, `IsLargeBwd`: the definitions.
* `large_of_side_ge`: Lemma `nb:half`.
* `IsCyclicSquareAt.transfer`, `cyclic_transfer_of_mem_arc`: Theorem `one:transfer` (1), the
  square and its cyclic order.
* `far_transfer`, `arcMax_le_of_hull`, `arcMax_eq_of_agree`, `heights_grow`: Lemma `one:grow` (heights grow).
* `IsLargeFwd.transfer`, `IsLargeBwd.transfer`: Theorem `one:lossless`, first sentence.
* `transfer_large`: Theorem `one:transfer` (1), with largeness.
* `dist_le_max_of_mem_triangle`, `triangle_move_far`, `triangle_move_sSup`: the monotonicity
  behind Proposition `one:absorb`.
-/

open Set

namespace Gap

/-- The parameters `s₀ < s₁ < s₂ < s₃ < s₀ + 1` carry the corners `z + w`, `z + i w`, `z - w`,
`z - i w` of a square, in this order along the curve: a *cyclic* inscribed square of `φ`, with
its parameters. -/
def IsCyclicSquareAt (φ : ℝ → ℂ) (z w : ℂ) (s₀ s₁ s₂ s₃ : ℝ) : Prop :=
  (s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₀ + 1) ∧
    φ s₀ = z + w ∧ φ s₁ = z + Complex.I * w ∧ φ s₂ = z - w ∧ φ s₃ = z - Complex.I * w

lemma IsCyclicSquareAt.isInscribedSquare {φ : ℝ → ℂ} {z w : ℂ} {s₀ s₁ s₂ s₃ : ℝ}
    (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃) : IsInscribedSquare φ z w :=
  ⟨⟨s₀, h.2.1⟩, ⟨s₁, h.2.2.1⟩, ⟨s₂, h.2.2.2.1⟩, ⟨s₃, h.2.2.2.2⟩⟩

/-- The square with corners at `s₀, s₁, s₂, s₃` is *`r`-large* (forward direction): each arc
`T_i = [s_i, s_{i-1} + 1]` contains a point at distance at least `r` from its first point
`p_i = φ s_i`.  (`gap_nobottle.tex`, before Lemma `nb:S`.) -/
def IsLargeFwd (r : ℝ) (φ : ℝ → ℂ) (s₀ s₁ s₂ s₃ : ℝ) : Prop :=
  (∃ u ∈ Icc s₀ s₃, r ≤ ‖φ u - φ s₀‖) ∧ (∃ u ∈ Icc s₁ (s₀ + 1), r ≤ ‖φ u - φ s₁‖) ∧
    (∃ u ∈ Icc s₂ (s₁ + 1), r ≤ ‖φ u - φ s₂‖) ∧ ∃ u ∈ Icc s₃ (s₂ + 1), r ≤ ‖φ u - φ s₃‖

/-- `r`-large in the other direction: each arc `T_i = [s_i, s_{i-1} + 1]` contains a point at
distance at least `r` from its last point `p_{i-1} = φ s_{i-1}`. -/
def IsLargeBwd (r : ℝ) (φ : ℝ → ℂ) (s₀ s₁ s₂ s₃ : ℝ) : Prop :=
  (∃ u ∈ Icc s₀ s₃, r ≤ ‖φ u - φ s₃‖) ∧ (∃ u ∈ Icc s₁ (s₀ + 1), r ≤ ‖φ u - φ s₀‖) ∧
    (∃ u ∈ Icc s₂ (s₁ + 1), r ≤ ‖φ u - φ s₁‖) ∧ ∃ u ∈ Icc s₃ (s₂ + 1), r ≤ ‖φ u - φ s₂‖

private lemma norm_opp (z v : ℂ) : ‖(z - v) - (z + v)‖ = 2 * ‖v‖ := by
  rw [show (z - v) - (z + v) = -(2 * v) by ring, norm_neg, norm_mul]; simp

private lemma norm_opp' (z v : ℂ) : ‖(z + v) - (z - v)‖ = 2 * ‖v‖ := by
  rw [show (z + v) - (z - v) = 2 * v by ring, norm_mul]; simp

private lemma norm_I_mul (w : ℂ) : ‖Complex.I * w‖ = ‖w‖ := by simp

/-- **Lemma `nb:half`** (`gap_nobottle.tex`). A cyclic inscribed square of side at least
`r / √2` is `r`-large, in both directions along the curve.  (The side is `√2 ‖w‖`.) -/
theorem large_of_side_ge {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) {z w : ℂ} {s₀ s₁ s₂ s₃ r : ℝ}
    (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃) (hr : r / Real.sqrt 2 ≤ Real.sqrt 2 * ‖w‖) :
    IsLargeFwd r φ s₀ s₁ s₂ s₃ ∧ IsLargeBwd r φ s₀ s₁ s₂ s₃ := by
  obtain ⟨⟨h01, h12, h23, h30⟩, e0, e1, e2, e3⟩ := h
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr' : r ≤ 2 * ‖w‖ := by
    rw [div_le_iff₀ h2] at hr
    have : Real.sqrt 2 * ‖w‖ * Real.sqrt 2 = 2 * ‖w‖ := by
      rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  have p0 : φ (s₀ + 1) = z + w := (hp s₀).trans e0
  have p1 : φ (s₁ + 1) = z + Complex.I * w := (hp s₁).trans e1
  have dI : ‖(z - Complex.I * w) - (z + Complex.I * w)‖ = 2 * ‖w‖ := by
    rw [norm_opp, norm_I_mul]
  have dI' : ‖(z + Complex.I * w) - (z - Complex.I * w)‖ = 2 * ‖w‖ := by
    rw [norm_opp', norm_I_mul]
  refine ⟨⟨⟨s₂, ⟨by linarith, by linarith⟩, ?_⟩, ⟨s₃, ⟨by linarith, by linarith⟩, ?_⟩,
    ⟨s₀ + 1, ⟨by linarith, by linarith⟩, ?_⟩, ⟨s₁ + 1, ⟨by linarith, by linarith⟩, ?_⟩⟩,
    ⟨⟨s₁, ⟨by linarith, by linarith⟩, ?_⟩, ⟨s₂, ⟨by linarith, by linarith⟩, ?_⟩,
    ⟨s₃, ⟨by linarith, by linarith⟩, ?_⟩, ⟨s₀ + 1, ⟨by linarith, by linarith⟩, ?_⟩⟩⟩
  · rw [e2, e0, norm_opp]; exact hr'
  · rw [e3, e1, dI]; exact hr'
  · rw [p0, e2, norm_opp']; exact hr'
  · rw [p1, e3, dI']; exact hr'
  · rw [e1, e3, dI']; exact hr'
  · rw [e2, e0, norm_opp]; exact hr'
  · rw [e3, e1, dI]; exact hr'
  · rw [p0, e2, norm_opp']; exact hr'

/-! ### Transfer of the square and of its cyclic order -/

/-- **Theorem `one:transfer` (1), with a common parametrisation.** If `φ` and `ψ` agree on
`[a, b]` and the four parameters of a cyclic square of `φ` lie in `[a, b]`, the same parameters
give a cyclic square of `ψ`: inscribed, and in the same cyclic order. -/
theorem IsCyclicSquareAt.transfer {φ ψ : ℝ → ℂ} {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    {z w : ℂ} {s₀ s₁ s₂ s₃ : ℝ} (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃)
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b) :
    IsCyclicSquareAt ψ z w s₀ s₁ s₂ s₃ :=
  ⟨h.1, (hag _ m₀).symm.trans h.2.1, (hag _ m₁).symm.trans h.2.2.1,
    (hag _ m₂).symm.trans h.2.2.2.1, (hag _ m₃).symm.trans h.2.2.2.2⟩

/-- The same as an equivalence: cyclic in `M` if and only if cyclic in `P`. -/
theorem isCyclicSquareAt_iff_of_agree {φ ψ : ℝ → ℂ} {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    {z w : ℂ} {s₀ s₁ s₂ s₃ : ℝ}
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b) :
    IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃ ↔ IsCyclicSquareAt ψ z w s₀ s₁ s₂ s₃ :=
  ⟨fun h => h.transfer hag m₀ m₁ m₂ m₃,
    fun h => h.transfer (fun u hu => (hag u hu).symm) m₀ m₁ m₂ m₃⟩

/-- Two parameters with the same point on a Jordan curve differ by an integer. -/
lemma exists_int_shift {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (hinj : InjOn φ (Ico 0 1))
    {s t : ℝ} (h : φ t = φ s) : ∃ n : ℤ, s = t + n := by
  have hs : φ (Int.fract s) = φ s := periodic_sub_int hp s ⌊s⌋
  have ht : φ (Int.fract t) = φ t := periodic_sub_int hp t ⌊t⌋
  have := hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    (hs.trans (h.symm.trans ht.symm))
  refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
  have e1 := Int.fract_add_floor s
  have e2 := Int.fract_add_floor t
  push_cast
  linarith

/-- **Theorem `one:transfer` (1), the cyclic order, for arbitrary parameters.** Let `φ` be a
Jordan curve, `ψ` a curve that agrees with `φ` on `[a, b]`, `b < a + 1`, and let a cyclic square
of `φ`, given with any parameters, have its four corners on the common arc `φ '' [a, b]`.  Then
there are parameters in `[a, b]`, the same for both curves, at which the square is cyclic in
`φ` and in `ψ`; the half-diagonal `w` is replaced by `i^j w`, which is the same square with the
corners renumbered cyclically. -/
theorem cyclic_transfer_of_mem_arc {φ ψ : ℝ → ℂ} (hp : Function.Periodic φ 1)
    (hinj : InjOn φ (Ico 0 1)) {a b : ℝ} (hb : b < a + 1) (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    {z w : ℂ} {s₀ s₁ s₂ s₃ : ℝ} (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃)
    (c₀ : φ s₀ ∈ φ '' Icc a b) (c₁ : φ s₁ ∈ φ '' Icc a b) (c₂ : φ s₂ ∈ φ '' Icc a b)
    (c₃ : φ s₃ ∈ φ '' Icc a b) :
    ∃ w' : ℂ, (w' = w ∨ w' = Complex.I * w ∨ w' = -w ∨ w' = -(Complex.I * w)) ∧
      ∃ t₀ t₁ t₂ t₃ : ℝ, t₀ ∈ Icc a b ∧ t₁ ∈ Icc a b ∧ t₂ ∈ Icc a b ∧ t₃ ∈ Icc a b ∧
        IsCyclicSquareAt φ z w' t₀ t₁ t₂ t₃ ∧ IsCyclicSquareAt ψ z w' t₀ t₁ t₂ t₃ := by
  obtain ⟨⟨h01, h12, h23, h30⟩, e0, e1, e2, e3⟩ := h
  obtain ⟨t0, m0, q0⟩ := c₀
  obtain ⟨t1, m1, q1⟩ := c₁
  obtain ⟨t2, m2, q2⟩ := c₂
  obtain ⟨t3, m3, q3⟩ := c₃
  obtain ⟨n0, k0⟩ := exists_int_shift hp hinj q0
  obtain ⟨n1, k1⟩ := exists_int_shift hp hinj q1
  obtain ⟨n2, k2⟩ := exists_int_shift hp hinj q2
  obtain ⟨n3, k3⟩ := exists_int_shift hp hinj q3
  have v0 : φ t0 = z + w := q0.trans e0
  have v1 : φ t1 = z + Complex.I * w := q1.trans e1
  have v2 : φ t2 = z - w := q2.trans e2
  have v3 : φ t3 = z - Complex.I * w := q3.trans e3
  have hII : Complex.I * (Complex.I * w) = -w := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  obtain ⟨a0, b0⟩ := m0
  obtain ⟨a1, b1⟩ := m1
  obtain ⟨a2, b2⟩ := m2
  obtain ⟨a3, b3⟩ := m3
  have i1 : n0 < n1 + 1 := by exact_mod_cast (by linarith : (n0 : ℝ) < n1 + 1)
  have i2 : n1 < n2 + 1 := by exact_mod_cast (by linarith : (n1 : ℝ) < n2 + 1)
  have i3 : n2 < n3 + 1 := by exact_mod_cast (by linarith : (n2 : ℝ) < n3 + 1)
  have i4 : n3 < n0 + 2 := by exact_mod_cast (by linarith : (n3 : ℝ) < n0 + 2)
  have hcases : (n1 = n0 ∧ n2 = n0 ∧ n3 = n0) ∨ (n1 = n0 + 1 ∧ n2 = n0 + 1 ∧ n3 = n0 + 1) ∨
      (n1 = n0 ∧ n2 = n0 + 1 ∧ n3 = n0 + 1) ∨ (n1 = n0 ∧ n2 = n0 ∧ n3 = n0 + 1) := by omega
  have key : ∀ (w' : ℂ) (u₀ u₁ u₂ u₃ : ℝ), u₀ ∈ Icc a b → u₁ ∈ Icc a b → u₂ ∈ Icc a b →
      u₃ ∈ Icc a b → IsCyclicSquareAt φ z w' u₀ u₁ u₂ u₃ →
      u₀ ∈ Icc a b ∧ u₁ ∈ Icc a b ∧ u₂ ∈ Icc a b ∧ u₃ ∈ Icc a b ∧
        IsCyclicSquareAt φ z w' u₀ u₁ u₂ u₃ ∧ IsCyclicSquareAt ψ z w' u₀ u₁ u₂ u₃ :=
    fun w' u₀ u₁ u₂ u₃ hm₀ hm₁ hm₂ hm₃ hc =>
      ⟨hm₀, hm₁, hm₂, hm₃, hc, hc.transfer hag hm₀ hm₁ hm₂ hm₃⟩
  rcases hcases with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · subst r1 r2 r3
    exact ⟨w, Or.inl rfl, t0, t1, t2, t3, key _ _ _ _ _ ⟨a0, b0⟩ ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
      ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, v0, v1, v2, v3⟩⟩
  · subst r1 r2 r3
    push_cast at k1 k2 k3
    refine ⟨Complex.I * w, Or.inr (Or.inl rfl), t1, t2, t3, t0,
      key _ _ _ _ _ ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ ⟨a0, b0⟩
      ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, v1, v2.trans ?_, v3.trans ?_,
        v0.trans ?_⟩⟩
    · linear_combination -hII
    · ring
    · linear_combination hII
  · subst r1 r2 r3
    push_cast at k2 k3
    refine ⟨-w, Or.inr (Or.inr (Or.inl rfl)), t2, t3, t0, t1,
      key _ _ _ _ _ ⟨a2, b2⟩ ⟨a3, b3⟩ ⟨a0, b0⟩ ⟨a1, b1⟩
      ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, v2.trans ?_, v3.trans ?_,
        v0.trans ?_, v1.trans ?_⟩⟩ <;> ring
  · subst r1 r2 r3
    push_cast at k3
    refine ⟨-(Complex.I * w), Or.inr (Or.inr (Or.inr rfl)), t3, t0, t1, t2,
      key _ _ _ _ _ ⟨a3, b3⟩ ⟨a0, b0⟩ ⟨a1, b1⟩ ⟨a2, b2⟩
      ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, v3.trans ?_, v0.trans ?_,
        v1.trans ?_, v2.trans ?_⟩⟩
    · ring
    · linear_combination hII
    · ring
    · linear_combination -hII

/-! ### Heights grow -/

/-- A point of the convex hull of `S` is no farther from `y` than some point of `S`: the
distance from a fixed point is convex.  (The last sentence of the proof of Lemma `one:grow`.) -/
lemma exists_far_of_mem_convexHull {S : Set ℂ} {x : ℂ} (hx : x ∈ convexHull ℝ S) (y : ℂ) :
    ∃ p ∈ S, ‖x - y‖ ≤ ‖p - y‖ := by
  by_contra hne
  have hS : S ⊆ Metric.ball y ‖x - y‖ := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra hlt
    exact hne ⟨p, hp, not_lt.1 hlt⟩
  have := convexHull_min hS (convex_ball y ‖x - y‖) hx
  rw [Metric.mem_ball, dist_eq_norm] at this
  exact lt_irrefl _ this

/-- **Lemma `one:grow`, pointwise form** (`gap_door.tex`). Let `φ, ψ` have period 1 and agree
on `[a, b]`, and let the closing of `φ` lie in the convex hull of the closing
of `ψ`.  For `s, t ∈ [a, b]` and any point `y`: every point of the arc `[s, t + 1]` of `φ` is no
farther from `y` than some point of the arc `[s, t + 1]` of `ψ`. -/
theorem far_transfer {φ ψ : ℝ → ℂ} (hφ : Function.Periodic φ 1) (hψ : Function.Periodic ψ 1)
    {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    (hhull : φ '' Icc b (a + 1) ⊆ convexHull ℝ (ψ '' Icc b (a + 1))) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (y : ℂ) {u : ℝ} (hu : u ∈ Icc s (t + 1)) :
    ∃ u' ∈ Icc s (t + 1), ‖φ u - y‖ ≤ ‖ψ u' - y‖ := by
  rcases le_or_gt u b with h1 | h1
  · exact ⟨u, hu, by rw [hag u ⟨hs.1.trans hu.1, h1⟩]⟩
  rcases le_or_gt u (a + 1) with h2 | h2
  · obtain ⟨p, ⟨v, hv, rfl⟩, hle⟩ :=
      exists_far_of_mem_convexHull (hhull (mem_image_of_mem φ ⟨h1.le, h2⟩)) y
    exact ⟨v, ⟨hs.2.trans hv.1, hv.2.trans (by linarith [ht.1])⟩, hle⟩
  · refine ⟨u, hu, ?_⟩
    have e : φ u = ψ u := by
      have h := hag (u - 1) ⟨by linarith, by linarith [hu.2, ht.2]⟩
      have e1 : φ (u - 1) = φ u := by simpa using periodic_sub_int hφ u 1
      have e2 : ψ (u - 1) = ψ u := by simpa using periodic_sub_int hψ u 1
      rw [← e1, ← e2, h]
    rw [e]

/-- **Lemma `one:grow`** (`gap_door.tex`): each height in `W ∪ c'` is at least the
corresponding height in `W ∪ c`, for an arc `[s, t + 1]` that contains the closing.  The height
is `arcMax`, the largest distance from the point `φ s' = ψ s'` on the arc. -/
theorem arcMax_le_of_hull {φ ψ : ℝ → ℂ} (hcφ : Continuous φ) (hcψ : Continuous ψ)
    (hφ : Function.Periodic φ 1) (hψ : Function.Periodic ψ 1)
    {a b : ℝ} (hb : b ≤ a + 1) (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    (hhull : φ '' Icc b (a + 1) ⊆ convexHull ℝ (ψ '' Icc b (a + 1))) {s t s' : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : φ s' = ψ s') :
    arcMax φ s' s (t + 1) ≤ arcMax ψ s' s (t + 1) := by
  have hst : s ≤ t + 1 := by linarith [hs.2, ht.1]
  obtain ⟨u, hu, hle⟩ := (le_arcMax_iff hcφ hst).1 (le_refl (arcMax φ s' s (t + 1)))
  obtain ⟨u', hu', hle'⟩ := far_transfer hφ hψ hag hhull hs ht (φ s') hu
  exact (le_arcMax_iff hcψ hst).2 ⟨u', hu', by rw [← hs']; exact hle.trans hle'⟩

/-- **Lemma `one:grow`, the arc inside the walls**: for an arc `[s, t] ⊆ [a, b]` the height is
the same in both curves. -/
theorem arcMax_eq_of_agree {φ ψ : ℝ → ℂ} {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u) {s t s' : ℝ}
    (hs : a ≤ s) (ht : t ≤ b) (hs' : φ s' = ψ s') : arcMax φ s' s t = arcMax ψ s' s t := by
  unfold arcMax
  congr 1
  apply image_congr
  intro u hu
  rw [hag u ⟨hs.trans hu.1, hu.2.trans ht⟩, hs']

/-- **Lemma `one:grow`** (`gap_door.tex`), assembled: a cyclic square of `W ∪ c` (the curve `φ`)
with all corners on the walls is a cyclic square of `W ∪ c'` (the curve `ψ`), and each of its
heights in `W ∪ c'` is at least the corresponding height in `W ∪ c`; the height of the arc that
lies in the walls is the same.  First four: heights from the first point of each arc `T_i`;
last four: from its last point. -/
theorem heights_grow {φ ψ : ℝ → ℂ} (hcφ : Continuous φ) (hcψ : Continuous ψ)
    (hφ : Function.Periodic φ 1) (hψ : Function.Periodic ψ 1)
    {a b : ℝ} (hb : b ≤ a + 1) (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    (hhull : φ '' Icc b (a + 1) ⊆ convexHull ℝ (ψ '' Icc b (a + 1))) {z w : ℂ}
    {s₀ s₁ s₂ s₃ : ℝ} (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃)
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b) :
    IsCyclicSquareAt ψ z w s₀ s₁ s₂ s₃ ∧
      (arcMax φ s₀ s₀ s₃ = arcMax ψ s₀ s₀ s₃ ∧
        arcMax φ s₁ s₁ (s₀ + 1) ≤ arcMax ψ s₁ s₁ (s₀ + 1) ∧
        arcMax φ s₂ s₂ (s₁ + 1) ≤ arcMax ψ s₂ s₂ (s₁ + 1) ∧
        arcMax φ s₃ s₃ (s₂ + 1) ≤ arcMax ψ s₃ s₃ (s₂ + 1)) ∧
      (arcMax φ s₃ s₀ s₃ = arcMax ψ s₃ s₀ s₃ ∧
        arcMax φ s₀ s₁ (s₀ + 1) ≤ arcMax ψ s₀ s₁ (s₀ + 1) ∧
        arcMax φ s₁ s₂ (s₁ + 1) ≤ arcMax ψ s₁ s₂ (s₁ + 1) ∧
        arcMax φ s₂ s₃ (s₂ + 1) ≤ arcMax ψ s₂ s₃ (s₂ + 1)) :=
  ⟨h.transfer hag m₀ m₁ m₂ m₃,
    ⟨arcMax_eq_of_agree hag m₀.1 m₃.2 (hag _ m₀),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₁ m₀ (hag _ m₁),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₂ m₁ (hag _ m₂),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₃ m₂ (hag _ m₃)⟩,
    ⟨arcMax_eq_of_agree hag m₀.1 m₃.2 (hag _ m₃),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₁ m₀ (hag _ m₀),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₂ m₁ (hag _ m₁),
      arcMax_le_of_hull hcφ hcψ hφ hψ hb hag hhull m₃ m₂ (hag _ m₂)⟩⟩

/-! ### The step without loss -/

/-- **Theorem `one:lossless`, first sentence** (`gap_door.tex`), forward direction: a cyclic
square with corners on the walls that is `r`-large in `W ∪ c` is `r`-large in `W ∪ c'`, when `c`
lies in the convex hull of `c'` (for a lid `c`, a segment, and any `c'` from `p` to `q`). -/
theorem IsLargeFwd.transfer {φ ψ : ℝ → ℂ} (hφ : Function.Periodic φ 1)
    (hψ : Function.Periodic ψ 1) {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    (hhull : φ '' Icc b (a + 1) ⊆ convexHull ℝ (ψ '' Icc b (a + 1))) {r s₀ s₁ s₂ s₃ : ℝ}
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b)
    (h : IsLargeFwd r φ s₀ s₁ s₂ s₃) : IsLargeFwd r ψ s₀ s₁ s₂ s₃ := by
  obtain ⟨⟨u0, hu0, l0⟩, ⟨u1, hu1, l1⟩, ⟨u2, hu2, l2⟩, ⟨u3, hu3, l3⟩⟩ := h
  refine ⟨⟨u0, hu0, ?_⟩, ?_, ?_, ?_⟩
  · rwa [← hag u0 ⟨m₀.1.trans hu0.1, hu0.2.trans m₃.2⟩, ← hag s₀ m₀]
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₁ m₀ (φ s₁) hu1
    exact ⟨u', hu', by rw [← hag s₁ m₁]; exact l1.trans hle⟩
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₂ m₁ (φ s₂) hu2
    exact ⟨u', hu', by rw [← hag s₂ m₂]; exact l2.trans hle⟩
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₃ m₂ (φ s₃) hu3
    exact ⟨u', hu', by rw [← hag s₃ m₃]; exact l3.trans hle⟩

/-- **Theorem `one:lossless`, first sentence**, the other direction. -/
theorem IsLargeBwd.transfer {φ ψ : ℝ → ℂ} (hφ : Function.Periodic φ 1)
    (hψ : Function.Periodic ψ 1) {a b : ℝ} (hag : ∀ u ∈ Icc a b, φ u = ψ u)
    (hhull : φ '' Icc b (a + 1) ⊆ convexHull ℝ (ψ '' Icc b (a + 1))) {r s₀ s₁ s₂ s₃ : ℝ}
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b)
    (h : IsLargeBwd r φ s₀ s₁ s₂ s₃) : IsLargeBwd r ψ s₀ s₁ s₂ s₃ := by
  obtain ⟨⟨u0, hu0, l0⟩, ⟨u1, hu1, l1⟩, ⟨u2, hu2, l2⟩, ⟨u3, hu3, l3⟩⟩ := h
  refine ⟨⟨u0, hu0, ?_⟩, ?_, ?_, ?_⟩
  · rwa [← hag u0 ⟨m₀.1.trans hu0.1, hu0.2.trans m₃.2⟩, ← hag s₃ m₃]
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₁ m₀ (φ s₀) hu1
    exact ⟨u', hu', by rw [← hag s₀ m₀]; exact l1.trans hle⟩
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₂ m₁ (φ s₁) hu2
    exact ⟨u', hu', by rw [← hag s₁ m₁]; exact l2.trans hle⟩
  · obtain ⟨u', hu', hle⟩ := far_transfer hφ hψ hag hhull m₃ m₂ (φ s₂) hu3
    exact ⟨u', hu', by rw [← hag s₂ m₂]; exact l3.trans hle⟩

/-- **Theorem `one:transfer` (1)** (`gap_door.tex`), with a common parametrisation: an inscribed
square of `M` (the curve `φ`) with its corners on the walls `[a, b]` is an inscribed square of
`P` (the curve `ψ`), cyclic in `P` as in `M`; and if its side `√2 ‖w‖` is at least `r / √2`, it
is `r`-large in `P` in both directions.  No hypothesis on the closing of `ψ`. -/
theorem transfer_large {φ ψ : ℝ → ℂ} (hψ : Function.Periodic ψ 1) {a b : ℝ}
    (hag : ∀ u ∈ Icc a b, φ u = ψ u) {z w : ℂ} {s₀ s₁ s₂ s₃ r : ℝ}
    (h : IsCyclicSquareAt φ z w s₀ s₁ s₂ s₃)
    (m₀ : s₀ ∈ Icc a b) (m₁ : s₁ ∈ Icc a b) (m₂ : s₂ ∈ Icc a b) (m₃ : s₃ ∈ Icc a b)
    (hr : r / Real.sqrt 2 ≤ Real.sqrt 2 * ‖w‖) :
    IsInscribedSquare ψ z w ∧ IsCyclicSquareAt ψ z w s₀ s₁ s₂ s₃ ∧
      IsLargeFwd r ψ s₀ s₁ s₂ s₃ ∧ IsLargeBwd r ψ s₀ s₁ s₂ s₃ :=
  have hc := h.transfer hag m₀ m₁ m₂ m₃
  ⟨hc.isInscribedSquare, hc, large_of_side_ge hψ hc hr⟩

/-! ### Triangle moves: the maximum over the two moving sides is monotone -/

/-- A point of the closed triangle `a b x` is no farther from `y` than the farthest of the three
corners. -/
theorem dist_le_max_of_mem_triangle {y a b x p : ℂ} (hp : p ∈ convexHull ℝ {a, b, x}) :
    dist y p ≤ max (dist y a) (max (dist y b) (dist y x)) := by
  have hsub : ({a, b, x} : Set ℂ) ⊆
      Metric.closedBall y (max (dist y a) (max (dist y b) (dist y x))) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_comm]
    rcases hq with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have := convexHull_min hsub (convex_closedBall y _) hp
  rwa [Metric.mem_closedBall, dist_comm] at this

/-- The path `a - x' - b` lies in the closed triangle `a b x` when `x'` does. -/
lemma path_subset_triangle {a b x x' : ℂ} (hx' : x' ∈ convexHull ℝ {a, b, x}) :
    segment ℝ a x' ∪ segment ℝ x' b ⊆ convexHull ℝ {a, b, x} := by
  have ha : a ∈ convexHull ℝ ({a, b, x} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, x} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  exact union_subset ((convex_convexHull ℝ _).segment_subset ha hx')
    ((convex_convexHull ℝ _).segment_subset hx' hb)

/-- **The analytic core of Proposition `one:absorb`** (`gap_door.tex`): for nested triangles
(`x'` in the closed triangle `a b x`) every point of the path `a - x' - b` is no farther from a
fixed point `y` than some point of the path `a - x - b`. -/
theorem triangle_move_far {y a b x x' : ℂ} (hx' : x' ∈ convexHull ℝ {a, b, x}) {p : ℂ}
    (hp : p ∈ segment ℝ a x' ∪ segment ℝ x' b) :
    ∃ q ∈ segment ℝ a x ∪ segment ℝ x b, dist y p ≤ dist y q := by
  have h := dist_le_max_of_mem_triangle (y := y) (path_subset_triangle hx' hp)
  rcases le_max_iff.1 h with h | h
  · exact ⟨a, Or.inl (left_mem_segment ℝ a x), h⟩
  rcases le_max_iff.1 h with h | h
  · exact ⟨b, Or.inr (right_mem_segment ℝ x b), h⟩
  · exact ⟨x, Or.inl (right_mem_segment ℝ a x), h⟩

/-- **The same with suprema**: the largest distance from `y` over the path `a - x' - b` is at
most the largest distance over the path `a - x - b`. -/
theorem triangle_move_sSup {y a b x x' : ℂ} (hx' : x' ∈ convexHull ℝ {a, b, x}) :
    sSup (dist y '' (segment ℝ a x' ∪ segment ℝ x' b)) ≤
      sSup (dist y '' (segment ℝ a x ∪ segment ℝ x b)) := by
  have hbdd : BddAbove (dist y '' (segment ℝ a x ∪ segment ℝ x b)) := by
    refine ⟨max (dist y a) (max (dist y b) (dist y x)), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact dist_le_max_of_mem_triangle
      (path_subset_triangle (subset_convexHull ℝ _ (by simp)) hq)
  refine csSup_le ⟨dist y a, mem_image_of_mem _ (Or.inl (left_mem_segment ℝ a x'))⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hle⟩ := triangle_move_far (y := y) hx' hp
  exact hle.trans (le_csSup hbdd (mem_image_of_mem _ hq))

end Gap
