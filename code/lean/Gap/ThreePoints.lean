import Mathlib

/-!
# Three points in a disc, and a point between two far points

* `gap_failure.tex`, Lemma `fail:T`: three points in a closed disc of radius `R` with pairwise
  distances at least `g` force `R ≥ g / √3`, with equality only for an equilateral triangle of
  side `g` inscribed in the boundary circle.
* `gap_door.tex`, Proposition `one:rigid`, first step of the proof: a point of a segment `[p, q]`
  at distance at least `ρ` from `p` and from `q` forces `|p - q| ≥ 2ρ`.

The proof of the first is not the paper's (angles at the centre) but the centroid identity
`∑ |p_i - p_j|² = 3 ∑ |p_i - x|² - |∑ (p_i - x)|²`.
-/

namespace Gap

private lemma dist_sq_eq (a b : ℂ) :
    dist a b ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- The inequality between squares behind Lemma `fail:T`: `g² ≤ 3 R²`. -/
lemma three_points_sq {a b c x : ℂ} {R g : ℝ} (hg : 0 ≤ g) (ha : dist a x ≤ R)
    (hb : dist b x ≤ R) (hc : dist c x ≤ R) (hab : g ≤ dist a b) (hbc : g ≤ dist b c)
    (hac : g ≤ dist a c) : g ^ 2 ≤ 3 * R ^ 2 := by
  have ha2 : dist a x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg ha 2
  have hb2 : dist b x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hb 2
  have hc2 : dist c x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hc 2
  have hab2 : g ^ 2 ≤ dist a b ^ 2 := pow_le_pow_left₀ hg hab 2
  have hbc2 : g ^ 2 ≤ dist b c ^ 2 := pow_le_pow_left₀ hg hbc 2
  have hac2 : g ^ 2 ≤ dist a c ^ 2 := pow_le_pow_left₀ hg hac 2
  rw [dist_sq_eq] at ha2 hb2 hc2 hab2 hbc2 hac2
  nlinarith [sq_nonneg (a.re - x.re + (b.re - x.re) + (c.re - x.re)),
    sq_nonneg (a.im - x.im + (b.im - x.im) + (c.im - x.im))]

/-- **Lemma `fail:T`** (`gap_failure.tex`). If three points lie in a closed disc of radius `R`
and their pairwise distances are at least `g`, then `R ≥ g / √3`. -/
theorem three_points_in_disc {a b c x : ℂ} {R g : ℝ} (ha : dist a x ≤ R) (hb : dist b x ≤ R)
    (hc : dist c x ≤ R) (hab : g ≤ dist a b) (hbc : g ≤ dist b c) (hac : g ≤ dist a c) :
    g / Real.sqrt 3 ≤ R := by
  have hR : 0 ≤ R := dist_nonneg.trans ha
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rcases le_or_gt g 0 with hg | hg
  · exact (div_nonpos_of_nonpos_of_nonneg hg h3.le).trans hR
  · have hsq := three_points_sq hg.le ha hb hc hab hbc hac
    rw [div_le_iff₀ h3]
    by_contra hlt
    rw [not_le] at hlt
    have h := pow_lt_pow_left₀ hlt (mul_nonneg hR h3.le) (two_ne_zero)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith

/-- **Lemma `fail:T`, the case of equality.** If moreover `R = g / √3`, the triangle is
equilateral of side `g` and its corners are on the boundary circle. -/
theorem three_points_in_disc_eq {a b c x : ℂ} {R g : ℝ} (ha : dist a x ≤ R) (hb : dist b x ≤ R)
    (hc : dist c x ≤ R) (hab : g ≤ dist a b) (hbc : g ≤ dist b c) (hac : g ≤ dist a c)
    (hRg : R = g / Real.sqrt 3) :
    (dist a b = g ∧ dist b c = g ∧ dist a c = g) ∧
      (dist a x = R ∧ dist b x = R ∧ dist c x = R) := by
  have hR : 0 ≤ R := dist_nonneg.trans ha
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hgR : g = R * Real.sqrt 3 := by rw [hRg]; field_simp
  have hg : 0 ≤ g := by rw [hgR]; exact mul_nonneg hR h3.le
  have hgsq : g ^ 2 = 3 * R ^ 2 := by
    rw [hgR, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have ha2 : dist a x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg ha 2
  have hb2 : dist b x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hb 2
  have hc2 : dist c x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hc 2
  have hab2 : g ^ 2 ≤ dist a b ^ 2 := pow_le_pow_left₀ hg hab 2
  have hbc2 : g ^ 2 ≤ dist b c ^ 2 := pow_le_pow_left₀ hg hbc 2
  have hac2 : g ^ 2 ≤ dist a c ^ 2 := pow_le_pow_left₀ hg hac 2
  have key : dist a b ^ 2 + dist b c ^ 2 + dist a c ^ 2 ≤
      3 * (dist a x ^ 2 + dist b x ^ 2 + dist c x ^ 2) := by
    simp only [dist_sq_eq]
    nlinarith [sq_nonneg (a.re - x.re + (b.re - x.re) + (c.re - x.re)),
      sq_nonneg (a.im - x.im + (b.im - x.im) + (c.im - x.im))]
  have e1 : dist a b ^ 2 = g ^ 2 := by linarith
  have e2 : dist b c ^ 2 = g ^ 2 := by linarith
  have e3 : dist a c ^ 2 = g ^ 2 := by linarith
  have e4 : dist a x ^ 2 = R ^ 2 := by linarith
  have e5 : dist b x ^ 2 = R ^ 2 := by linarith
  have e6 : dist c x ^ 2 = R ^ 2 := by linarith
  have two : (2 : ℕ) ≠ 0 := two_ne_zero
  exact ⟨⟨(pow_left_inj₀ dist_nonneg hg two).1 e1, (pow_left_inj₀ dist_nonneg hg two).1 e2,
    (pow_left_inj₀ dist_nonneg hg two).1 e3⟩,
    (pow_left_inj₀ dist_nonneg hR two).1 e4, (pow_left_inj₀ dist_nonneg hR two).1 e5,
    (pow_left_inj₀ dist_nonneg hR two).1 e6⟩

/-- **Proposition `one:rigid`, the first step of the proof** (`gap_door.tex`). If `c` lies on
the segment `[p, q]` and is at distance at least `ρ` from `p` and from `q`, then
`|p - q| ≥ 2ρ`. -/
theorem two_mul_le_dist_of_mem_segment {c p q : ℂ} {ρ : ℝ} (hc : c ∈ segment ℝ p q)
    (hp : ρ ≤ dist c p) (hq : ρ ≤ dist c q) : 2 * ρ ≤ dist p q := by
  have h := dist_add_dist_of_mem_segment hc
  rw [dist_comm p c] at h
  linarith

/-- **Proposition `one:rigid`, the first step, for a set.** If `c` is at distance at least `ρ`
from every point of `J` and lies on a segment `[p, q]` with `p, q ∈ J`, then `|p - q| ≥ 2ρ`. -/
theorem two_mul_le_dist_of_far {J : Set ℂ} {c p q : ℂ} {ρ : ℝ} (hJ : ∀ x ∈ J, ρ ≤ dist c x)
    (hp : p ∈ J) (hq : q ∈ J) (hc : c ∈ segment ℝ p q) : 2 * ρ ≤ dist p q :=
  two_mul_le_dist_of_mem_segment hc (hJ p hp) (hJ q hq)

/-- The same with the inradius-style hypothesis `ρ ≤ infDist c J`. -/
theorem two_mul_le_dist_of_infDist {J : Set ℂ} {c p q : ℂ} {ρ : ℝ} (hJ : ρ ≤ Metric.infDist c J)
    (hp : p ∈ J) (hq : q ∈ J) (hc : c ∈ segment ℝ p q) : 2 * ρ ≤ dist p q :=
  two_mul_le_dist_of_far (fun _ hx => hJ.trans (Metric.infDist_le_dist_of_mem hx)) hp hq hc

end Gap
