import Mathlib

/-!
# The pair criterion, finite case (draft `gap_nobottle.tex`, Theorem `nb:pair`)

The circle is `ℝ/ℤ`, written as `ℝ` with period `1`.  An open arc is `PArc a b`, the set of
reals that lie in `(a + n, b + n)` for some integer `n`, with `0 < b - a ≤ 1`; its complement is
a closed arc that is not the whole circle (a single point if `b - a = 1`).  "No two of the closed
arcs cover the circle" is "any two of the open arcs meet".

* `exists_depth_gt_half`: the combinatorial claim of the proof (for every probability vector `w`
  on the arcs some point lies in arcs of total weight more than `1/2`), from two properties of
  the family: Helly's property off a point, and the end-point property.
* `exists_weights_of_depth`: the minimax step, by the Hahn–Banach separation theorem.
* `parc_helly`, `parc_end`: open arcs of the circle have the two properties.
* `pair_criterion_finite`: finitely many open arcs, any two of which meet, admit a finitely
  supported probability measure that gives each of them mass more than `1/2`; so the closed arcs
  have mass less than `1/2` (`pair_criterion_finite_closed`).
* `not_both_gt_half`, `not_both_lt_half_of_cover`: the converse direction.
-/

open Set Filter Topology

namespace Gap

/-- The total weight of the sets `C k` that contain `x`. -/
noncomputable def depth {ι X : Type*} [Fintype ι] (C : ι → Set X) (w : ι → ℝ) (x : X) : ℝ :=
  ∑ k, (C k).indicator (fun _ => w k) x

/-- **The claim in the proof of Theorem `nb:pair`.**  Let the family `C` have Helly's property
off every point (sets of the family that miss a point `y` have a common point) and the end-point
property (every `C k` has a point `e` outside it and a point `x` inside it such that every set of
the family that contains `e` contains `x`).  Then for every probability vector `w` some point
has depth more than `1/2`. -/
theorem exists_depth_gt_half {ι X : Type*} [Fintype ι] (C : ι → Set X)
    (hHelly : ∀ (y : X) (S : Finset ι), S.Nonempty → (∀ k ∈ S, y ∉ C k) →
      ∃ z, ∀ k ∈ S, z ∈ C k)
    (hEnd : ∀ k, ∃ e x, e ∉ C k ∧ x ∈ C k ∧ ∀ j, e ∈ C j → x ∈ C j)
    (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∃ x, 1 / 2 < depth C w x := by
  classical
  by_contra hcon
  push Not at hcon
  have hind0 : ∀ (k : ι) (x : X), 0 ≤ (C k).indicator (fun _ => w k) x := by
    intro k x; by_cases h : x ∈ C k <;> simp [h, hw0 k]
  -- every point has depth at least 1/2
  have hge : ∀ y, 1 / 2 ≤ depth C w y := by
    intro y
    set S : Finset ι := Finset.univ.filter (fun k => 0 < w k ∧ y ∉ C k) with hS
    have hsum : ∑ k ∈ S, w k = 1 - depth C w y := by
      rw [hS, Finset.sum_filter, ← hw1, depth, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hy : y ∈ C k
      · simp [hy]
      · rcases (hw0 k).eq_or_lt with h0 | h0
        · simp [hy, ← h0]
        · simp [hy, h0]
    by_cases hne : S.Nonempty
    · obtain ⟨z, hz⟩ := hHelly y S hne (fun k hk => (Finset.mem_filter.1 hk).2.2)
      have hzd : ∑ k ∈ S, w k ≤ depth C w z := by
        rw [hS, Finset.sum_filter, depth]
        refine Finset.sum_le_sum (fun k _ => ?_)
        by_cases hp : 0 < w k ∧ y ∉ C k
        · have : z ∈ C k := hz k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
          simp [hp, this]
        · simp only [hp, ite_false]; exact hind0 k z
      have := hcon z
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hsum
      linarith
  -- an index of positive weight
  obtain ⟨k0, hk0⟩ : ∃ k, 0 < w k := by
    by_contra h
    push Not at h
    have : ∑ k, w k = 0 := Finset.sum_eq_zero (fun k _ => le_antisymm (h k) (hw0 k))
    linarith
  obtain ⟨e, x, he, hx, hex⟩ := hEnd k0
  have hstep : depth C w e + w k0 ≤ depth C w x := by
    have h1 : depth C w e + w k0
        = ∑ j, ((C j).indicator (fun _ => w j) e + if j = k0 then w k0 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0]
      simp [depth]
    rw [h1, depth]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : j = k0
    · subst hj; simp [he, hx]
    · by_cases hej : e ∈ C j
      · simp [hj, hej, hex j hej]
      · simp only [hj, ite_false, add_zero]
        rw [Set.indicator_of_notMem hej]
        exact hind0 j x
  have := hge e
  have := hcon x
  linarith

/-- **The minimax step.**  If for every probability vector `w` on the (finitely many) sets some
point has depth more than `1/2`, then there is a finitely supported probability measure (points
`pt i` with weights `μ i`, `i ∈ t`) that gives every set mass more than `1/2`. -/
theorem exists_weights_of_depth {ι X : Type*} [Fintype ι] [Nonempty X] (C : ι → Set X)
    (h : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 → ∃ x, 1 / 2 < depth C w x) :
    ∃ (κ : Type) (t : Finset κ) (μ : κ → ℝ) (pt : κ → X),
      (∀ i ∈ t, 0 ≤ μ i) ∧ ∑ i ∈ t, μ i = 1 ∧
        ∀ k, 1 / 2 < ∑ i ∈ t, (C k).indicator (fun _ => μ i) (pt i) := by
  classical
  -- pay-off vectors
  set v : X → ι → ℝ := fun x k => (C k).indicator (fun _ => (1 : ℝ)) x with hv
  set U : Set (ι → ℝ) := {u | ∀ k, 1 / 2 < u k} with hU
  set K : Set (ι → ℝ) := convexHull ℝ (range v) with hK
  have hUopen : IsOpen U := by
    have : U = ⋂ k, {u : ι → ℝ | 1 / 2 < u k} := by ext u; simp [hU]
    rw [this]
    exact isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const (continuous_apply k))
  have hUconv : Convex ℝ U := by
    have : U = ⋂ k, {u : ι → ℝ | 1 / 2 < u k} := by ext u; simp [hU]
    rw [this]
    exact convex_iInter (fun k => convex_halfSpace_gt (LinearMap.proj k).isLinear _)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  by_cases hdisj : Disjoint U K
  · exfalso
    obtain ⟨f, s, hfU, hfK⟩ := geometric_hahn_banach_open hUconv hUopen hKconv hdisj
    set w : ι → ℝ := fun k => f (fun j => if k = j then 1 else 0) with hw
    have hf : ∀ u : ι → ℝ, f u = ∑ k, u k * w k := by
      intro u
      have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) u
      simpa [hw, smul_eq_mul] using this
    set W : ℝ := ∑ k, w k with hW
    -- the weights are nonpositive
    have hwle : ∀ k, w k ≤ 0 := by
      intro k
      by_contra hpos
      push Not at hpos
      set M : ℝ := (|s| + |W|) / w k with hM
      have hM0 : 0 ≤ M := div_nonneg (by positivity) hpos.le
      have hu : (fun j => 1 + if j = k then M else 0) ∈ U := by
        intro j
        show 1 / 2 < 1 + if j = k then M else 0
        split_ifs <;> linarith
      have h1 := hfU _ hu
      rw [hf] at h1
      have h2 : ∑ j, (1 + if j = k then M else 0) * w j = W + M * w k := by
        simp only [add_mul, one_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
        simp [hW]
      rw [h2] at h1
      have h3 : M * w k = |s| + |W| := by rw [hM]; field_simp
      have := le_abs_self s
      have := neg_abs_le W
      linarith
    have hWle : W ≤ 0 := Finset.sum_nonpos (fun k _ => hwle k)
    obtain ⟨x0⟩ := ‹Nonempty X›
    have hKx : ∀ x, s ≤ f (v x) := fun x => hfK _ (subset_convexHull ℝ _ (mem_range_self x))
    have hconst : ∀ c : ℝ, 1 / 2 < c → c * W < s := by
      intro c hc
      have hu : (fun _ : ι => c) ∈ U := fun _ => hc
      have h1 := hfU _ hu
      rw [hf] at h1
      rwa [← Finset.mul_sum] at h1
    have hWneg : W < 0 := by
      rcases hWle.eq_or_lt with h0 | h0
      · exfalso
        have hw0 : ∀ k, w k = 0 := by
          intro k
          have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hwle k)).1 h0 k (Finset.mem_univ k)
          exact this
        have h1 := hKx x0
        rw [hf] at h1
        have h2 := hconst 1 (by norm_num)
        rw [h0] at h2
        simp [hw0] at h1
        linarith
      · exact h0
    -- the normalised weights
    obtain ⟨x, hx⟩ := h (fun k => w k / W) (fun k => div_nonneg_of_nonpos (hwle k) hWle)
      (by rw [← Finset.sum_div]; exact div_self hWneg.ne)
    have hdepth : depth C (fun k => w k / W) x = f (v x) / W := by
      rw [hf, Finset.sum_div, depth]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hxk : x ∈ C k <;> simp [hv, hxk]
    rw [hdepth] at hx
    have hfx : f (v x) < W / 2 := by
      have h1 : f (v x) = f (v x) / W * W := by rw [div_mul_cancel₀ _ hWneg.ne]
      nlinarith
    have hs := hKx x
    -- choose a constant vector whose value is `f (v x)`
    set ε : ℝ := (W / 2 - f (v x)) / (-W) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have h2 := hconst (1 / 2 + ε) (by linarith)
    have h3 : (1 / 2 + ε) * W = f (v x) := by
      have hW0 : W ≠ 0 := hWneg.ne
      have hW0' : -W ≠ 0 := neg_ne_zero.2 hW0
      rw [hε]; field_simp; ring
    linarith
  · obtain ⟨u, huU, huK⟩ := Set.not_disjoint_iff.1 hdisj
    rw [hK, convexHull_eq] at huK
    obtain ⟨κ, t, μ, z, hμ0, hμ1, hz, hcm⟩ := huK
    have hex : ∀ i, ∃ x : X, i ∈ t → v x = z i := by
      intro i
      by_cases hi : i ∈ t
      · obtain ⟨x, hx⟩ := hz i hi
        exact ⟨x, fun _ => hx⟩
      · exact ⟨Classical.arbitrary X, fun h => absurd h hi⟩
    choose pt hpt using hex
    refine ⟨κ, t, μ, pt, hμ0, hμ1, fun k => ?_⟩
    have huk : u k = ∑ i ∈ t, (C k).indicator (fun _ => μ i) (pt i) := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hμ1, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Pi.smul_apply, ← hpt i hi, smul_eq_mul]
      by_cases hxk : pt i ∈ C k <;> simp [hv, hxk]
    rw [← huk]
    exact huU k

/-! ### Open arcs of the circle -/

/-- The open arc from `a` to `b` of the circle `ℝ/ℤ`, as a `1`-periodic subset of `ℝ`. -/
def PArc (a b : ℝ) : Set ℝ := {y | ∃ n : ℤ, a + n < y ∧ y < b + n}

theorem isOpen_PArc (a b : ℝ) : IsOpen (PArc a b) := by
  have : PArc a b = ⋃ n : ℤ, Ioo (a + n) (b + n) := by
    ext y; simp [PArc]
  rw [this]
  exact isOpen_iUnion (fun _ => isOpen_Ioo)

theorem PArc_add_int {a b y : ℝ} (hy : y ∈ PArc a b) (m : ℤ) : y + m ∈ PArc a b := by
  obtain ⟨n, h1, h2⟩ := hy
  refine ⟨n + m, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The end point `b` is not in the arc, if the arc is not longer than the circle. -/
theorem right_notMem_PArc {a b : ℝ} (h1 : b - a ≤ 1) : b ∉ PArc a b := by
  rintro ⟨n, hn1, hn2⟩
  have hn : (0 : ℝ) < n := by linarith
  have : (1 : ℝ) ≤ n := by exact_mod_cast Int.cast_pos.1 hn
  linarith

/-- An arc that misses `y` is, inside the window `(y, y + 1)`, one interval `(α, β)`. -/
theorem PArc_window {a b y : ℝ} (hy : y ∉ PArc a b) :
    ∃ α β : ℝ, (∀ z, y < z → z < y + 1 → z ∈ PArc a b → α < z ∧ z < β) ∧
      (∀ z, α < z → z < β → z ∈ PArc a b) := by
  set n : ℤ := ⌈y - a⌉ with hn
  have h1 : y - a ≤ n := Int.le_ceil _
  have h2 : (n : ℝ) < y - a + 1 := Int.ceil_lt_add_one _
  have h3 : b + n - 1 ≤ y := by
    by_contra hcon
    push Not at hcon
    exact hy ⟨n - 1, by push_cast; linarith, by push_cast; linarith⟩
  refine ⟨a + n, b + n, ?_, fun z hz1 hz2 => ⟨n, hz1, hz2⟩⟩
  rintro z hz1 hz2 ⟨m, hm1, hm2⟩
  have hmn : m = n := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have : (m : ℝ) ≤ n - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · exact heq
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
      linarith
  subst hmn
  exact ⟨hm1, hm2⟩

/-- **Helly's property off a point**, for open arcs of the circle any two of which meet. -/
theorem parc_helly {ι : Type*} (a b : ι → ℝ)
    (hpair : ∀ j k, ∃ z, z ∈ PArc (a j) (b j) ∧ z ∈ PArc (a k) (b k))
    (y : ℝ) (S : Finset ι) (hS : S.Nonempty) (hy : ∀ k ∈ S, y ∉ PArc (a k) (b k)) :
    ∃ z, ∀ k ∈ S, z ∈ PArc (a k) (b k) := by
  have hwin : ∀ k, ∃ α β : ℝ, k ∈ S →
      (∀ z, y < z → z < y + 1 → z ∈ PArc (a k) (b k) → α < z ∧ z < β) ∧
      (∀ z, α < z → z < β → z ∈ PArc (a k) (b k)) := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨α, β, h⟩ := PArc_window (hy k hk)
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hwin
  have hlt : ∀ j ∈ S, ∀ k ∈ S, α j < β k := by
    intro j hj k hk
    obtain ⟨z, hzj, hzk⟩ := hpair j k
    -- move `z` into the window `[y, y + 1)`
    set m : ℤ := -⌊z - y⌋ with hm
    have hzj' := PArc_add_int hzj m
    have hzk' := PArc_add_int hzk m
    have h1 : (⌊z - y⌋ : ℝ) ≤ z - y := Int.floor_le _
    have h2 : z - y < ⌊z - y⌋ + 1 := Int.lt_floor_add_one _
    have hm' : (m : ℝ) = -(⌊z - y⌋ : ℝ) := by rw [hm]; push_cast; ring
    have hge : y ≤ z + m := by rw [hm']; linarith
    have hlt1 : z + m < y + 1 := by rw [hm']; linarith
    have hne : y ≠ z + m := by
      intro heq
      exact hy j hj (heq ▸ hzj')
    have hgt : y < z + m := lt_of_le_of_ne hge hne
    have ha := ((hαβ j hj).1 _ hgt hlt1 hzj').1
    have hb := ((hαβ k hk).1 _ hgt hlt1 hzk').2
    linarith
  obtain ⟨j0, hj0, hj0max⟩ := Finset.exists_max_image S α hS
  obtain ⟨k0, hk0, hk0min⟩ := Finset.exists_min_image S β hS
  have h0 := hlt j0 hj0 k0 hk0
  refine ⟨(α j0 + β k0) / 2, fun k hk => (hαβ k hk).2 _ ?_ ?_⟩
  · have := hj0max k hk; linarith
  · have := hk0min k hk; linarith

/-- **The end-point property**, for finitely many open arcs of the circle, none longer than the
circle. -/
theorem parc_end {ι : Type*} [Finite ι] (a b : ι → ℝ) (hab : ∀ k, a k < b k)
    (hab1 : ∀ k, b k - a k ≤ 1) (k : ι) :
    ∃ e x, e ∉ PArc (a k) (b k) ∧ x ∈ PArc (a k) (b k) ∧
      ∀ j, e ∈ PArc (a j) (b j) → x ∈ PArc (a j) (b j) := by
  have h1 : ∀ᶠ x in 𝓝[<] (b k), x ∈ PArc (a k) (b k) := by
    filter_upwards [Ioo_mem_nhdsLT (hab k)] with x hx
    exact ⟨0, by simpa using hx.1, by simpa using hx.2⟩
  have h2 : ∀ᶠ x in 𝓝 (b k), ∀ j, b k ∈ PArc (a j) (b j) → x ∈ PArc (a j) (b j) := by
    rw [eventually_all]
    intro j
    by_cases hj : b k ∈ PArc (a j) (b j)
    · filter_upwards [(isOpen_PArc (a j) (b j)).mem_nhds hj] with x hx _ using hx
    · exact Eventually.of_forall (fun x h => absurd h hj)
  obtain ⟨x, hx1, hx2⟩ := (h1.and (h2.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b k, x, right_notMem_PArc (hab1 k), hx1, hx2⟩

/-- **Theorem `nb:pair`, (ii) ⇒ (i), for finitely many arcs: the measure.**  Finitely many open
arcs of the circle, none longer than the circle, any two of which meet, admit a finitely
supported probability measure that gives each of them mass more than `1/2`. -/
theorem pair_criterion_finite {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hab : ∀ k, a k < b k)
    (hab1 : ∀ k, b k - a k ≤ 1)
    (hpair : ∀ j k, ∃ z, z ∈ PArc (a j) (b j) ∧ z ∈ PArc (a k) (b k)) :
    ∃ (κ : Type) (t : Finset κ) (μ : κ → ℝ) (pt : κ → ℝ),
      (∀ i ∈ t, 0 ≤ μ i) ∧ ∑ i ∈ t, μ i = 1 ∧
        ∀ k, 1 / 2 < ∑ i ∈ t, (PArc (a k) (b k)).indicator (fun _ => μ i) (pt i) :=
  exists_weights_of_depth (fun k => PArc (a k) (b k)) (fun w hw0 hw1 =>
    exists_depth_gt_half _ (parc_helly a b hpair) (parc_end a b hab hab1) w hw0 hw1)

/-- The same for the closed arcs (the complements): each has mass less than `1/2`. -/
theorem pair_criterion_finite_closed {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ k, a k < b k) (hab1 : ∀ k, b k - a k ≤ 1)
    (hpair : ∀ j k, ∃ z, z ∈ PArc (a j) (b j) ∧ z ∈ PArc (a k) (b k)) :
    ∃ (κ : Type) (t : Finset κ) (μ : κ → ℝ) (pt : κ → ℝ),
      (∀ i ∈ t, 0 ≤ μ i) ∧ ∑ i ∈ t, μ i = 1 ∧
        ∀ k, ∑ i ∈ t, (PArc (a k) (b k))ᶜ.indicator (fun _ => μ i) (pt i) < 1 / 2 := by
  obtain ⟨κ, t, μ, pt, h0, h1, h2⟩ := pair_criterion_finite a b hab hab1 hpair
  refine ⟨κ, t, μ, pt, h0, h1, fun k => ?_⟩
  have hsum : ∑ i ∈ t, (PArc (a k) (b k)).indicator (fun _ => μ i) (pt i)
      + ∑ i ∈ t, (PArc (a k) (b k))ᶜ.indicator (fun _ => μ i) (pt i) = 1 := by
    rw [← Finset.sum_add_distrib, ← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact Set.indicator_self_add_compl_apply _ _ _
  have := h2 k
  linarith

/-- **Theorem `nb:pair`, (i) ⇒ (ii), for weights.**  Two disjoint sets cannot both have mass more
than `1/2`. -/
theorem not_both_gt_half {X κ : Type*} {A B : Set X} (hAB : Disjoint A B) (t : Finset κ)
    (μ : κ → ℝ) (pt : κ → X) (h0 : ∀ i ∈ t, 0 ≤ μ i) (h1 : ∑ i ∈ t, μ i = 1) :
    ¬ (1 / 2 < ∑ i ∈ t, A.indicator (fun _ => μ i) (pt i) ∧
       1 / 2 < ∑ i ∈ t, B.indicator (fun _ => μ i) (pt i)) := by
  rintro ⟨hA, hB⟩
  have : ∑ i ∈ t, A.indicator (fun _ => μ i) (pt i) + ∑ i ∈ t, B.indicator (fun _ => μ i) (pt i)
      ≤ 1 := by
    rw [← Finset.sum_add_distrib, ← h1]
    refine Finset.sum_le_sum (fun i hi => ?_)
    by_cases ha : pt i ∈ A
    · have hb : pt i ∉ B := fun hb => (Set.disjoint_left.1 hAB) ha hb
      simp [ha, hb]
    · by_cases hb : pt i ∈ B
      · simp [ha, hb]
      · simp [ha, hb, h0 i hi]
  linarith

/-- **Theorem `nb:pair`, (i) ⇒ (ii), for measures.**  If two sets cover the space, a probability
measure cannot give both of them mass less than `1/2`. -/
theorem not_both_lt_half_of_cover {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] {A B : Set X} (hAB : A ∪ B = univ) :
    ¬ (μ A < 1 / 2 ∧ μ B < 1 / 2) := by
  rintro ⟨hA, hB⟩
  have h1 : (1 : ENNReal) ≤ μ A + μ B := by
    calc (1 : ENNReal) = μ (A ∪ B) := by rw [hAB, MeasureTheory.measure_univ]
      _ ≤ μ A + μ B := MeasureTheory.measure_union_le A B
  have h2 : μ A + μ B < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hA hB
  rw [ENNReal.add_halves] at h2
  exact absurd h1 (not_le.2 h2)

end Gap
