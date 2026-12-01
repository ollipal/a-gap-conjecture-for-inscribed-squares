import Gap.Annulus

/-!
# The lemma of the annulus paper: the equality case in full

Setting as in `Gap/Annulus.lean`: `p`, `q` are two neighbouring corners of a square, both on the
unit circle, and the square is the one whose other two corners are `q + i (q - p)` and
`p + i (q - p)`.  (The square on the other side of the chord, with `-i`, is this one with `p` and
`q` exchanged: `p - i (q - p) = p + i (p - q)`.)

Which side of the chord?  Let `m = (p + q) / 2` be the midpoint of the chord.  The midpoint of the
opposite side of the square is `m + i (q - p)`.  We say the square lies on the **far side** of the
chord from the centre if the displacement `i (q - p)` points away from the origin, that is, has
positive inner product with `m`:

  `0 < re (conj m * (i (q - p)))`.

In coordinates `p = a + i b`, `q = c + i d` this number is `b c - a d = im (conj q * p)`
(`side_eq`).  If it is zero, the chord is a diameter or degenerate and the square is on neither
side; the far corners are then at distance at most `√5`.

Results:
* `norm_far_corner_eq_norm`: the two far corners are at the same distance from the origin;
* `norm_far_corner_eq_iff`: a far corner is at distance exactly `1 + √2` **if and only if**
  `‖q - p‖ ^ 2 = 2 + √2` and the square lies on the far side of its chord;
* `norm_far_corner_le_sqrt_five`, `norm_far_corner_lt_of_near`: if the square is not on the far
  side, the far corners are at distance at most `√5 < 1 + √2`.
-/

open Complex ComplexConjugate

namespace Gap

/-- The number that decides the side of the chord, in coordinates. -/
lemma side_eq (p q : ℂ) :
    ((conj ((p + q) / 2)) * (I * (q - p))).re = p.im * q.re - p.re * q.im := by
  simp only [map_div₀, map_add, mul_re, mul_im, I_re, I_im, sub_re, sub_im, div_re, div_im,
    add_re, add_im, conj_re, conj_im, map_ofNat]
  norm_num [normSq_apply]
  ring

private lemma coords {p : ℂ} (hp : ‖p‖ = 1) : p.re ^ 2 + p.im ^ 2 = 1 := by
  have := Complex.sq_norm p
  rw [hp, Complex.normSq_apply] at this
  nlinarith

/-- The squared distance of the first far corner, in coordinates. -/
private lemma far_sq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q + I * (q - p)‖ ^ 2 =
      3 - 2 * (p.re * q.re + p.im * q.im) + 2 * (p.im * q.re - p.re * q.im) := by
  have hp' := coords hp
  have hq' := coords hq
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im]
  nlinarith

/-- The squared distance of the second far corner, in coordinates: the same number. -/
private lemma far_sq' {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p + I * (q - p)‖ ^ 2 =
      3 - 2 * (p.re * q.re + p.im * q.im) + 2 * (p.im * q.re - p.re * q.im) := by
  have hp' := coords hp
  have hq' := coords hq
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im]
  nlinarith

/-- The two far corners are at the same distance from the origin. -/
theorem norm_far_corner_eq_norm {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p + I * (q - p)‖ = ‖q + I * (q - p)‖ := by
  have h : ‖p + I * (q - p)‖ ^ 2 = ‖q + I * (q - p)‖ ^ 2 := by
    rw [far_sq hp hq, far_sq' hp hq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The squared side, in coordinates. -/
private lemma side_sq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q - p‖ ^ 2 = 2 - 2 * (p.re * q.re + p.im * q.im) := by
  have hp' := coords hp
  have hq' := coords hq
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im]
  nlinarith

/-- `D ^ 2 + E ^ 2 = 1` for `D = re (conj q * p)`, `E = im (conj q * p)`. -/
private lemma DE {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (p.re * q.re + p.im * q.im) ^ 2 + (p.im * q.re - p.re * q.im) ^ 2 = 1 := by
  have hp' := coords hp
  have hq' := coords hq
  have : (p.re * q.re + p.im * q.im) ^ 2 + (p.im * q.re - p.re * q.im) ^ 2 =
      (p.re ^ 2 + p.im ^ 2) * (q.re ^ 2 + q.im ^ 2) := by ring
  rw [this, hp', hq', mul_one]

/-- **Equality case, in full.**  The far corner `q + i (q - p)` is at distance exactly `1 + √2`
from the centre if and only if the side is `√(2 + √2)` and the square lies on the far side of the
chord `pq` from the centre. -/
theorem norm_far_corner_eq_iff {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q + I * (q - p)‖ = 1 + Real.sqrt 2 ↔
      ‖q - p‖ ^ 2 = 2 + Real.sqrt 2 ∧ 0 < ((conj ((p + q) / 2)) * (I * (q - p))).re := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hDE := DE hp hq
  rw [side_eq, side_sq hp hq]
  set D := p.re * q.re + p.im * q.im with hD
  set E := p.im * q.re - p.re * q.im with hE
  have hfar : ‖q + I * (q - p)‖ ^ 2 = 3 - 2 * D + 2 * E := far_sq hp hq
  constructor
  · intro h
    rw [h] at hfar
    -- `E - D = √2` and `D ^ 2 + E ^ 2 = 1` force `D = -√2/2`, `E = √2/2`
    have hX : E - D = Real.sqrt 2 := by nlinarith
    have hsum : (E + D) ^ 2 = 0 := by nlinarith
    have hsum' : E + D = 0 := pow_eq_zero_iff (by norm_num) |>.1 hsum
    constructor <;> nlinarith
  · rintro ⟨hside, hpos⟩
    have hDval : D = -(Real.sqrt 2) / 2 := by linarith
    have hE2 : E ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hDval] at hDE
      nlinarith
    have hEval : E = Real.sqrt 2 / 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hE2 with h | h
      · exact h
      · linarith
    have hsq : ‖q + I * (q - p)‖ ^ 2 = (1 + Real.sqrt 2) ^ 2 := by
      rw [hfar, hDval, hEval]
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The same for the second far corner. -/
theorem norm_far_corner_eq_iff' {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p + I * (q - p)‖ = 1 + Real.sqrt 2 ↔
      ‖q - p‖ ^ 2 = 2 + Real.sqrt 2 ∧ 0 < ((conj ((p + q) / 2)) * (I * (q - p))).re := by
  rw [norm_far_corner_eq_norm hp hq]
  exact norm_far_corner_eq_iff hp hq

/-- If the square is not on the far side of its chord, the far corners are at distance at most
`√5` from the centre.  (`√5` is attained when the chord is a diameter.) -/
theorem norm_far_corner_le_sqrt_five {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hnear : ((conj ((p + q) / 2)) * (I * (q - p))).re ≤ 0) :
    ‖q + I * (q - p)‖ ≤ Real.sqrt 5 := by
  have hDE := DE hp hq
  rw [side_eq] at hnear
  have hfar := far_sq hp hq
  have hD : -1 ≤ p.re * q.re + p.im * q.im := by
    nlinarith [sq_nonneg (p.im * q.re - p.re * q.im)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [hfar]
  linarith

/-- If the square is not on the far side of its chord, the far corners are at distance strictly
less than `1 + √2` from the centre. -/
theorem norm_far_corner_lt_of_near {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hnear : ((conj ((p + q) / 2)) * (I * (q - p))).re ≤ 0) :
    ‖q + I * (q - p)‖ < 1 + Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlt : Real.sqrt 5 < 1 + Real.sqrt 2 := by
    by_contra hcon
    push Not at hcon
    have hmul := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt 2) hcon
    have h1 : 1 < Real.sqrt 2 := by
      by_contra h1
      push Not at h1
      nlinarith
    nlinarith
  exact (norm_far_corner_le_sqrt_five hp hq hnear).trans_lt hlt

/-! ### The square on the other side of the chord (`-i` in place of `i`) -/

/-- The bound for the square on the other side: first far corner. -/
theorem norm_far_corner_neg_le {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - I * (q - p)‖ ≤ 1 + Real.sqrt 2 := by
  have h := norm_far_corner_le hq hp
  have e : p + I * (p - q) = p - I * (q - p) := by ring
  rwa [e] at h

/-- The bound for the square on the other side: second far corner. -/
theorem norm_far_corner_neg_le' {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q - I * (q - p)‖ ≤ 1 + Real.sqrt 2 := by
  have h := norm_far_corner_le' hq hp
  have e : q + I * (p - q) = q - I * (q - p) := by ring
  rwa [e] at h

/-- The two far corners of the square on the other side are at the same distance. -/
theorem norm_far_corner_neg_eq_norm {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q - I * (q - p)‖ = ‖p - I * (q - p)‖ := by
  have h := norm_far_corner_eq_norm hq hp
  have e1 : q + I * (p - q) = q - I * (q - p) := by ring
  have e2 : p + I * (p - q) = p - I * (q - p) := by ring
  rwa [e1, e2] at h

/-- **Equality case for the square on the other side**: its far corner `p - i (q - p)` is at
distance exactly `1 + √2` if and only if the side is `√(2 + √2)` and this square lies on the far
side of the chord, i.e. its displacement `-i (q - p)` has positive inner product with the
midpoint of the chord. -/
theorem norm_far_corner_neg_eq_iff {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - I * (q - p)‖ = 1 + Real.sqrt 2 ↔
      ‖q - p‖ ^ 2 = 2 + Real.sqrt 2 ∧ 0 < ((conj ((p + q) / 2)) * (-(I * (q - p)))).re := by
  have h := norm_far_corner_eq_iff hq hp
  have e1 : p + I * (p - q) = p - I * (q - p) := by ring
  have e2 : (q + p) / 2 = (p + q) / 2 := by ring
  have e3 : I * (p - q) = -(I * (q - p)) := by ring
  rw [e1, e2, e3, norm_sub_rev p q] at h
  exact h

/-- At most one of the two squares on a chord reaches `1 + √2`: if the square with `i` does,
the far corners of the square with `-i` are at distance less than `1 + √2`. -/
theorem norm_far_corner_neg_lt_of_eq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : ‖q + I * (q - p)‖ = 1 + Real.sqrt 2) : ‖p - I * (q - p)‖ < 1 + Real.sqrt 2 := by
  have hpos := ((norm_far_corner_eq_iff hp hq).1 h).2
  have hnear : ((conj ((q + p) / 2)) * (I * (p - q))).re ≤ 0 := by
    have e2 : (q + p) / 2 = (p + q) / 2 := by ring
    have e3 : I * (p - q) = -(I * (q - p)) := by ring
    rw [e2, e3, mul_neg, neg_re]
    linarith
  have := norm_far_corner_lt_of_near hq hp hnear
  have e : p + I * (p - q) = p - I * (q - p) := by ring
  rwa [e] at this

/-- The bound `√5` on the near side is attained: for the diameter `p = 1`, `q = -1`. -/
theorem norm_far_corner_diameter : ‖(-1 : ℂ) + I * ((-1 : ℂ) - 1)‖ = Real.sqrt 5 := by
  have h : ‖(-1 : ℂ) + I * ((-1 : ℂ) - 1)‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im, neg_re, neg_im,
      one_re, one_im]
    norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

end Gap
