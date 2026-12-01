import Gap.TwoRays

/-!
# The horn lemma and two convex rooms (draft: subsection "Convex rooms", Lemma `door:horn`,
Theorem `door:two` (2))

A *horn* at the origin, in the frame of the coordinate axes: two sets `Γ⁺`, `Γ⁻` such that

* `y ≥ 0` on `Γ⁺` and `y ≤ 0` on `Γ⁻`;
* on `Γ⁺` a point with strictly larger `x` has `y` at least as large, on `Γ⁻` at most as large;
* two points of `Γ⁺` (of `Γ⁻`) at the same level `y ≠ 0` are equal.

These are the three properties of two arcs from the origin, monotone in the two coordinates,
that the proof in the draft uses (`horn_of_monotone_arcs` derives the first two from the
monotonicity; the third is the hypothesis "no segment parallel to `e` other than the first").
No four points of `Γ⁺ ∪ Γ⁻` are the corners of a square.
-/

namespace Gap

section real

variable {Gp Gm : ℝ → ℝ → Prop}

/-- The case in which the first corner is the one of greatest `x`. -/
lemma horn_aux
    (hp : ∀ x y, Gp x y → 0 ≤ y) (hm : ∀ x y, Gm x y → y ≤ 0)
    (cp : ∀ x y x' y', Gp x y → Gp x' y' → x < x' → y ≤ y')
    (cm : ∀ x y x' y', Gm x y → Gm x' y' → x < x' → y' ≤ y)
    (fp : ∀ x y x' y', Gp x y → Gp x' y' → y = y' → y ≠ 0 → x = x')
    (fm : ∀ x y x' y', Gm x y → Gm x' y' → y = y' → y ≠ 0 → x = x')
    {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ} (h : Sq x1 y1 x2 y2 x3 y3 x4 y4)
    (h1 : Gp x1 y1 ∨ Gm x1 y1) (h2 : Gp x2 y2 ∨ Gm x2 y2)
    (h3 : Gp x3 y3 ∨ Gm x3 y3) (h4 : Gp x4 y4 ∨ Gm x4 y4)
    (hmax : |y1 - y3| ≤ x1 - x3) (hpos : x3 < x1) : False := by
  obtain ⟨mx, my, rx, ry⟩ := h
  have habs := abs_le.1 hmax
  rcases h1 with g1 | g1
  · -- the corner of greatest `x` is on `Γ⁺`: it is also the corner of greatest `y`
    have hy1 : 0 ≤ y1 := hp _ _ g1
    have le : ∀ x y, (Gp x y ∨ Gm x y) → x < x1 → y ≤ y1 := by
      rintro x y (g | g) hx
      · exact cp _ _ _ _ g g1 hx
      · linarith [hm _ _ g]
    have l3 := le _ _ h3 hpos
    have l2 := le _ _ h2 (by linarith)
    have e : x1 - x3 = y1 - y3 := by linarith [habs.2]
    have ey2 : y2 = y1 := by linarith
    have ex2 : x2 = x3 := by linarith
    have ey4 : y4 = y3 := by linarith
    have ex4 : x4 = x1 := by linarith
    by_cases hy : 0 < y1
    · have g2 : Gp x2 y2 := by
        rcases h2 with g | g
        · exact g
        · exact absurd (hm _ _ g) (by linarith)
      have := fp _ _ _ _ g1 g2 ey2.symm hy.ne'
      linarith
    · have hy0 : y1 = 0 := le_antisymm (not_lt.1 hy) hy1
      have hy3 : y3 < 0 := by linarith
      have g3 : Gm x3 y3 := by
        rcases h3 with g | g
        · exact absurd (hp _ _ g) (by linarith)
        · exact g
      have g4 : Gm x4 y4 := by
        rcases h4 with g | g
        · exact absurd (hp _ _ g) (by linarith)
        · exact g
      have := fm _ _ _ _ g3 g4 ey4.symm hy3.ne
      linarith
  · -- on `Γ⁻`: it is also the corner of smallest `y`
    have hy1 : y1 ≤ 0 := hm _ _ g1
    have ge : ∀ x y, (Gp x y ∨ Gm x y) → x < x1 → y1 ≤ y := by
      rintro x y (g | g) hx
      · linarith [hp _ _ g]
      · exact cm _ _ _ _ g g1 hx
    have l3 := ge _ _ h3 hpos
    have l4 := ge _ _ h4 (by linarith)
    have e : x1 - x3 = y3 - y1 := by linarith [habs.1]
    have ey4 : y4 = y1 := by linarith
    have ex4 : x4 = x3 := by linarith
    have ey2 : y2 = y3 := by linarith
    have ex2 : x2 = x1 := by linarith
    by_cases hy : y1 < 0
    · have g4 : Gm x4 y4 := by
        rcases h4 with g | g
        · exact absurd (hp _ _ g) (by linarith)
        · exact g
      have := fm _ _ _ _ g1 g4 ey4.symm hy.ne
      linarith
    · have hy0 : y1 = 0 := le_antisymm hy1 (not_lt.1 hy)
      have hy3 : 0 < y3 := by linarith
      have g3 : Gp x3 y3 := by
        rcases h3 with g | g
        · exact g
        · exact absurd (hm _ _ g) (by linarith)
      have g2 : Gp x2 y2 := by
        rcases h2 with g | g
        · exact g
        · exact absurd (hm _ _ g) (by linarith)
      have := fp _ _ _ _ g2 g3 ey2 (by linarith)
      linarith

/-- **Horn lemma**, real coordinates: a square with its four corners on a horn is
degenerate. -/
theorem degen_of_horn
    (hp : ∀ x y, Gp x y → 0 ≤ y) (hm : ∀ x y, Gm x y → y ≤ 0)
    (cp : ∀ x y x' y', Gp x y → Gp x' y' → x < x' → y ≤ y')
    (cm : ∀ x y x' y', Gm x y → Gm x' y' → x < x' → y' ≤ y)
    (fp : ∀ x y x' y', Gp x y → Gp x' y' → y = y' → y ≠ 0 → x = x')
    (fm : ∀ x y x' y', Gm x y → Gm x' y' → y = y' → y ≠ 0 → x = x')
    {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ} (h : Sq x1 y1 x2 y2 x3 y3 x4 y4)
    (h1 : Gp x1 y1 ∨ Gm x1 y1) (h2 : Gp x2 y2 ∨ Gm x2 y2)
    (h3 : Gp x3 y3 ∨ Gm x3 y3) (h4 : Gp x4 y4 ∨ Gm x4 y4) :
    Degen x1 y1 x2 y2 x3 y3 x4 y4 := by
  by_contra hnd
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  have aux := @horn_aux Gp Gm hp hm cp cm fp fm
  obtain ⟨mx, my, rx, ry⟩ := h
  rcases le_total |y1 - y3| |x1 - x3| with hc | hc
  · rcases lt_trichotomy x3 x1 with hlt | heq | hgt
    · exact aux ⟨mx, my, rx, ry⟩ h1 h2 h3 h4
        (by rwa [abs_of_pos (show (0 : ℝ) < x1 - x3 by linarith)] at hc) hlt
    · have : |y1 - y3| ≤ 0 := by simpa [heq] using hc
      have hy : y1 = y3 := by
        have := abs_nonneg (y1 - y3)
        have h0 : |y1 - y3| = 0 := le_antisymm ‹_› this
        linarith [abs_eq_zero.1 h0]
      exact hnd ⟨heq.symm, hy, by linarith, by linarith⟩
    · refine aux r2 h3 h4 h1 h2 ?_ hgt
      rw [abs_of_neg (show x1 - x3 < 0 by linarith)] at hc
      rw [abs_sub_comm]; linarith
  · -- `|x1 - x3| ≤ |y1 - y3|`; note `x2 - x4 = -(y1 - y3)` and `y2 - y4 = x1 - x3`
    rcases lt_trichotomy y3 y1 with hlt | heq | hgt
    · -- `y1 > y3`: `x4 > x2`, the fourth corner is extreme
      refine aux r3 h4 h1 h2 h3 ?_ (by linarith)
      rw [abs_of_pos (show (0 : ℝ) < y1 - y3 by linarith)] at hc
      have : y4 - y2 = -(x1 - x3) := by linarith
      rw [this, abs_neg]; linarith
    · have : |x1 - x3| ≤ 0 := by simpa [heq] using hc
      have hx : x1 = x3 := by
        have h0 : |x1 - x3| = 0 := le_antisymm this (abs_nonneg _)
        linarith [abs_eq_zero.1 h0]
      exact hnd ⟨hx, heq.symm, by linarith, by linarith⟩
    · refine aux r1 h2 h3 h4 h1 ?_ (by linarith)
      rw [abs_of_neg (show y1 - y3 < 0 by linarith)] at hc
      have : y2 - y4 = x1 - x3 := by linarith
      rw [this]; linarith

end real

/-- **Lemma `door:horn`** (horn at the origin, frame of the coordinate axes).  `Γp` and `Γm`
are sets with: imaginary part `≥ 0` on `Γp` and `≤ 0` on `Γm`; on `Γp` a point with strictly
larger real part has imaginary part at least as large, on `Γm` at most as large; two points of
`Γp`, or of `Γm`, with the same non-zero imaginary part are equal.  Then no square
`z + v, z + i v, z - v, z - i v` with `v ≠ 0` has its four corners in `Γp ∪ Γm`. -/
theorem no_square_on_horn {Γp Γm : Set ℂ}
    (hp : ∀ P ∈ Γp, 0 ≤ P.im) (hm : ∀ P ∈ Γm, P.im ≤ 0)
    (cp : ∀ P ∈ Γp, ∀ Q ∈ Γp, P.re < Q.re → P.im ≤ Q.im)
    (cm : ∀ P ∈ Γm, ∀ Q ∈ Γm, P.re < Q.re → Q.im ≤ P.im)
    (fp : ∀ P ∈ Γp, ∀ Q ∈ Γp, P.im = Q.im → P.im ≠ 0 → P.re = Q.re)
    (fm : ∀ P ∈ Γm, ∀ Q ∈ Γm, P.im = Q.im → P.im ≠ 0 → P.re = Q.re)
    {z v : ℂ} (hv : v ≠ 0)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), P ∈ Γp ∪ Γm) :
    False := by
  have mem : ∀ P : ℂ, P ∈ Γp ∪ Γm →
      (fun x y => (⟨x, y⟩ : ℂ) ∈ Γp) P.re P.im ∨ (fun x y => (⟨x, y⟩ : ℂ) ∈ Γm) P.re P.im := by
    rintro P (h | h)
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨hx, hy, -, -⟩ := degen_of_horn
    (Gp := fun x y => (⟨x, y⟩ : ℂ) ∈ Γp) (Gm := fun x y => (⟨x, y⟩ : ℂ) ∈ Γm)
    (fun x y h => hp _ h) (fun x y h => hm _ h)
    (fun x y x' y' h h' => cp _ h _ h') (fun x y x' y' h h' => cm _ h _ h')
    (fun x y x' y' h h' => fp _ h _ h') (fun x y x' y' h h' => fm _ h _ h')
    (sq_of_complex z v) (mem _ (hc _ (by simp))) (mem _ (hc _ (by simp)))
    (mem _ (hc _ (by simp))) (mem _ (hc _ (by simp)))
  apply hv
  apply Complex.ext
  · simp at hx; simp; linarith
  · simp at hy; simp; linarith

/-- The first two properties of a horn hold for two arcs from the origin that are monotone in
the coordinates: along `γp` both coordinates are nondecreasing, along `γm` the real part is
nondecreasing and the imaginary part nonincreasing.  (The third property is the hypothesis of
the draft that no segment other than the first is parallel to the axis of the horn.) -/
theorem no_square_on_monotone_arcs {γp γm : ℝ → ℂ} (hp0 : γp 0 = 0) (hm0 : γm 0 = 0)
    (hpre : MonotoneOn (fun t => (γp t).re) (Set.Icc 0 1))
    (hpim : MonotoneOn (fun t => (γp t).im) (Set.Icc 0 1))
    (hmre : MonotoneOn (fun t => (γm t).re) (Set.Icc 0 1))
    (hmim : AntitoneOn (fun t => (γm t).im) (Set.Icc 0 1))
    (fp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, (γp s).im = (γp t).im →
      (γp s).im ≠ 0 → (γp s).re = (γp t).re)
    (fm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, (γm s).im = (γm t).im →
      (γm s).im ≠ 0 → (γm s).re = (γm t).re)
    {z v : ℂ} (hv : v ≠ 0)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      P ∈ γp '' Set.Icc 0 1 ∪ γm '' Set.Icc 0 1) : False := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  refine no_square_on_horn (Γp := γp '' Set.Icc 0 1) (Γm := γm '' Set.Icc 0 1)
    ?_ ?_ ?_ ?_ ?_ ?_ hv hc
  · rintro _ ⟨t, ht, rfl⟩
    have := hpim h0 ht ht.1
    simpa [hp0] using this
  · rintro _ ⟨t, ht, rfl⟩
    have := hmim h0 ht ht.1
    simpa [hm0] using this
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hlt
    rcases le_total s t with hst | hst
    · exact hpim hs ht hst
    · exact absurd (hpre ht hs hst) (not_le.2 hlt)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hlt
    rcases le_total s t with hst | hst
    · exact hmim hs ht hst
    · exact absurd (hmre ht hs hst) (not_le.2 hlt)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he hne
    exact fp s hs t ht he hne
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he hne
    exact fm s hs t ht he hne

/-- Two corners of the square with centre `z` and half-diagonal `v` are at most `2 ‖v‖` apart
(the diagonal; the side is `√2 ‖v‖`). -/
lemma dist_corners_le {z v P Q : ℂ}
    (hP : P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ))
    (hQ : Q ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ)) :
    ‖P - Q‖ ≤ 2 * ‖v‖ := by
  have key : ∀ R ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      ‖R - z‖ = ‖v‖ := by
    intro R hR
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> simp
  calc ‖P - Q‖ = ‖(P - z) - (Q - z)‖ := by ring_nf
    _ ≤ ‖P - z‖ + ‖Q - z‖ := norm_sub_le _ _
    _ = 2 * ‖v‖ := by rw [key P hP, key Q hQ]; ring

/-- **Theorem `door:two` (2)**, the step after the horn lemma.  `L` and `R` are sets that carry
no square (the two horns at the ends of the door), at distance at least `w` from each other;
`OA`, `OB` are further sets (the outer arcs).  A square whose corners lie in
`L ∪ R ∪ OA ∪ OB`, with a corner `c₁` at distance at least `ηA` from `OA` and a corner `c₂` at
distance at least `ηB` from `OB`, has diagonal `2 ‖v‖ ≥ min (w, ηA, ηB)`; its side `√2 ‖v‖` is
therefore at least `min (w, ηA, ηB) / √2`. -/
theorem diag_ge_of_two_horns {L R OA OB : Set ℂ} {w ηA ηB : ℝ} {z v : ℂ}
    (hL : ¬ ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), P ∈ L)
    (hR : ¬ ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), P ∈ R)
    (hLR : ∀ P ∈ L, ∀ Q ∈ R, w ≤ ‖P - Q‖)
    (hc : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      P ∈ L ∪ R ∪ OA ∪ OB)
    {c1 c2 : ℂ}
    (hc1 : c1 ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ))
    (hc2 : c2 ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ))
    (hA : ∀ P ∈ OA, ηA ≤ ‖P - c1‖) (hB : ∀ P ∈ OB, ηB ≤ ‖P - c2‖) :
    min w (min ηA ηB) ≤ 2 * ‖v‖ := by
  by_cases hOA : ∃ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), P ∈ OA
  · obtain ⟨P, hP, hPA⟩ := hOA
    exact (min_le_right _ _).trans ((min_le_left _ _).trans
      ((hA P hPA).trans (dist_corners_le hP hc1)))
  by_cases hOB : ∃ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ), P ∈ OB
  · obtain ⟨P, hP, hPB⟩ := hOB
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((hB P hPB).trans (dist_corners_le hP hc2)))
  push Not at hOA hOB hL hR
  have hLR' : ∀ P ∈ ({z + v, z + Complex.I * v, z - v, z - Complex.I * v} : Set ℂ),
      P ∈ L ∨ P ∈ R := by
    intro P hP
    rcases hc P hP with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hOA P hP)
    · exact absurd h (hOB P hP)
  obtain ⟨P, hP, hPL⟩ := hL
  obtain ⟨Q, hQ, hQR⟩ := hR
  have hPR : P ∈ R := (hLR' P hP).resolve_left hPL
  have hQL : Q ∈ L := (hLR' Q hQ).resolve_right hQR
  exact (min_le_left _ _).trans ((hLR Q hQL P hPR).trans (dist_corners_le hQ hP))

end Gap
