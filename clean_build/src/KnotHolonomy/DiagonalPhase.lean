import KnotHolonomy.ActionBounds

/-!
# A lower bound for the diagonal phase parameter

The assumed trigonometric diagonal relation and the explicit terminal window
force `u > 1 / 3`.  Together with the branch hypotheses in `ActionBounds`, this
yields a phase bound and an integral action bound.  The diagonal relation,
continuous phase, and branch descriptions are assumptions, not identifications
with a geometric holonomy or a Chern--Simons functional.
-/

namespace KnotHolonomy

open Set


/-- A uniform sine lower bound throughout the terminal interval. -/
theorem m_mul_sin_gt_twenty_seven_fiftieths
    {m θ : ℝ} (hm : 2 ≤ m)
    (hlo : 11 / (20 * m) ≤ θ) (hhi : θ ≤ 3 / (5 * m)) :
    (27 : ℝ) / 50 < m * Real.sin θ := by
  have hmpos : 0 < m := by linarith
  have hm20 : 0 < 20 * m := by positivity
  have hm5 : 0 < 5 * m := by positivity
  have hθnonneg : 0 ≤ θ := le_trans (by positivity) hlo
  have hlowmul : (11 : ℝ) ≤ θ * (20 * m) := (div_le_iff₀ hm20).mp hlo
  have hhighmul : θ * (5 * m) ≤ 3 := (le_div_iff₀ hm5).mp hhi
  have hθmax : θ ≤ (3 : ℝ) / 10 := by
    nlinarith [mul_nonneg hθnonneg (show 0 ≤ m - 2 by linarith)]
  have hθsq : θ ^ 2 ≤ (9 : ℝ) / 100 := by
    nlinarith [mul_self_le_mul_self hθnonneg hθmax]
  have hθcube : θ ^ 3 ≤ ((9 : ℝ) / 100) * θ := by
    nlinarith [mul_le_mul_of_nonneg_right hθsq hθnonneg]
  have hsine : ((197 : ℝ) / 200) * θ ≤ Real.sin θ := by
    nlinarith [Real.sin_ge_sub_cube hθnonneg]
  have hmθ : (11 : ℝ) / 20 ≤ m * θ := by
    nlinarith [hlowmul]
  have hmsine := mul_le_mul_of_nonneg_left hsine (le_of_lt hmpos)
  nlinarith

/-- Under `u ≤ 1 / 3`, the diagonal relation forces an upper bound
incompatible with the phase window.  The statement uses only real functions. -/
theorem diagonal_scaled_sin_sq_le_of_u_le_third
    {m u theta : ℝ} (hm : 0 < m) (hu : 0 < u) (huthird : u ≤ (1 : ℝ) / 3)
    (hdiag : Real.sin theta ^ 2 = Real.sin (u / (2 * m)) ^ 2 +
      Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2)) :
    (m * Real.sin theta) ^ 2 ≤ (1 : ℝ) / 36 + 729 / 2809 := by
  have husq : u ^ 2 ≤ (1 : ℝ) / 9 := by
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr huthird)]
  have hucube : u ^ 3 ≤ u / 9 := by
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr husq)]
  have hsin : (53 : ℝ) / 54 * u ≤ Real.sin u := by
    nlinarith [Real.sin_ge_sub_cube hu.le]
  have hsinpos : 0 < Real.sin u := by linarith
  have hsinsq : ((53 : ℝ) / 54 * u) ^ 2 ≤ Real.sin u ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsin)
      (add_nonneg hsinpos.le (show 0 ≤ (53 : ℝ) / 54 * u by positivity))]
  have hquot : u ^ 2 / (4 * Real.sin u ^ 2) ≤ (729 : ℝ) / 2809 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hsinsq]
  calc
    (m * Real.sin theta) ^ 2 = m ^ 2 * Real.sin (u / (2 * m)) ^ 2 +
        (m ^ 2 * Real.sin (u / m) ^ 2) / (4 * Real.sin u ^ 2) := by
      rw [mul_pow, hdiag]
      ring
    _ ≤ m ^ 2 * (u / (2 * m)) ^ 2 +
        (m ^ 2 * (u / m) ^ 2) / (4 * Real.sin u ^ 2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (sq_nonneg m)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (sq_nonneg m)) (by positivity)
    _ = u ^ 2 / 4 + u ^ 2 / (4 * Real.sin u ^ 2) := by
      field_simp [ne_of_gt hm, ne_of_gt hsinpos]
      ring
    _ ≤ (1 : ℝ) / 36 + 729 / 2809 := by
      linarith

/-- The diagonal relation forces `u > 1 / 3` at every point in the window,
for every real `m ≥ 2`.  This is a universal inequality, with no sampling. -/
theorem one_third_lt_of_diagonal_relation
    {m u theta : ℝ} (hm : 2 ≤ m)
    (htheta_lower : 11 / (20 * m) ≤ theta)
    (htheta_upper : theta ≤ 3 / (5 * m)) (hu : 0 < u)
    (hdiag : Real.sin theta ^ 2 = Real.sin (u / (2 * m)) ^ 2 +
      Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2)) :
    (1 : ℝ) / 3 < u := by
  by_contra hnot
  have huthird : u ≤ (1 : ℝ) / 3 := le_of_not_gt hnot
  have hmpos : 0 < m := by linarith
  have hupper := diagonal_scaled_sin_sq_le_of_u_le_third hmpos hu huthird hdiag
  have hlower := m_mul_sin_gt_twenty_seven_fiftieths hm htheta_lower htheta_upper
  nlinarith only [hupper, hlower, sq_nonneg (m * Real.sin theta - (27 : ℝ) / 50)]

/-- The former `u > 1 / 3` input is now derived from the diagonal relation.
The lower and upper phase-branch descriptions remain explicit assumptions. -/
theorem phase_upper_of_diagonal_and_branch_hypotheses
    {beta m u theta : ℝ} (hm : 2 ≤ m)
    (htheta_lower : 11 / (20 * m) ≤ theta)
    (htheta_upper : theta ≤ 3 / (5 * m)) (hu : 0 < u)
    (hdiag : Real.sin theta ^ 2 = Real.sin (u / (2 * m)) ^ 2 +
      Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2))
    (hlow : u < Real.pi / 2 → beta = -2 * Real.arctan
      (Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta / Real.sin theta))
    (hhigh : Real.pi / 2 ≤ u → beta ≤ -Real.pi) :
    beta ≤ -(24 / 145 : ℝ) := by
  have hmpos : 0 < m := by linarith
  have htpos : 0 < theta := lt_of_lt_of_le (by positivity) htheta_lower
  exact phase_upper_of_branch_hypotheses hm
    (one_third_lt_of_diagonal_relation hm htheta_lower htheta_upper hu hdiag)
    htpos htheta_upper hlow hhigh

/-- The diagonal relation and explicit phase hypotheses imply the uniform
lower bound for the defined boundary primitive.  In particular, `u > 1 / 3`
is not an additional assumption of this theorem. -/
theorem boundaryAction_lower_of_diagonal_and_branch_hypotheses
    {beta u : ℝ → ℝ} {theta0 m : ℝ} (hm : 2 ≤ m)
    (h0 : theta0 ≤ 11 / (20 * m))
    (hcont : ContinuousOn beta (Icc theta0 (3 / (5 * m))))
    (hnonpos : ∀ t ∈ Icc theta0 (3 / (5 * m)), beta t ≤ 0)
    (hu : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)), 0 < u t)
    (hdiag : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      Real.sin t ^ 2 = Real.sin (u t / (2 * m)) ^ 2 +
        Real.sin (u t / m) ^ 2 / (4 * Real.sin (u t) ^ 2))
    (hlow : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      u t < Real.pi / 2 → beta t = -2 * Real.arctan
        (Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t))
    (hhigh : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      Real.pi / 2 ≤ u t → beta t ≤ -Real.pi) :
    6 / (725 * Real.pi ^ 2 * m) ≤
      boundaryAction beta theta0 (3 / (5 * m)) := by
  apply boundaryAction_lower_all_m hm h0 hcont hnonpos
  intro t ht
  exact phase_upper_of_diagonal_and_branch_hypotheses hm ht.1 ht.2 (hu t ht)
    (hdiag t ht) (hlow t ht) (hhigh t ht)

end KnotHolonomy
