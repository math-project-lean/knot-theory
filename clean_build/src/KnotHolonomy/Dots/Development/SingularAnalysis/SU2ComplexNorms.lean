import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient

/-!
# Explicit complex coefficient norm conversion

For arbitrary complex traceless matrices the two comparison constants are both
sqrt(2). The sharper lower constant 1 from the real su(2) slice is not extended
without proof. Matrix norms here remain the original Elementwise/max norms.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient

theorem color_norm_sq (z : Color) :
    ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 := by
  simpa [Fin.sum_univ_succ, add_assoc] using EuclideanSpace.norm_sq_eq z

/-- The two off-diagonal complex entries recover twice the last two colour energies. -/
theorem offdiagonal_energy (z : Color) :
    ‖matrix z 0 1‖ ^ 2 + ‖matrix z 1 0‖ ^ 2 =
      2 * (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) := by
  simp [matrix, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Complex matrix realization has the stated sqrt(2) bound in the fixed max norm. -/
theorem norm_matrix_le (z : Color) : ‖matrix z‖ ≤ Real.sqrt 2 * ‖z‖ := by
  have hn := color_norm_sq z
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnon : 0 ≤ Real.sqrt 2 * ‖z‖ := by positivity
  have h0 : ‖z 0‖ ≤ Real.sqrt 2 * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
    nlinarith [sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖, sq_nonneg ‖z‖]
  have h12 : ‖z 1‖ + ‖z 2‖ ≤ Real.sqrt 2 * ‖z‖ := by
    apply (sq_le_sq₀ (by positivity) hnon).mp
    nlinarith [sq_nonneg (‖z 1‖ - ‖z 2‖), sq_nonneg ‖z 0‖]
  have hplus : ‖z 1 + Complex.I * z 2‖ ≤ Real.sqrt 2 * ‖z‖ := by
    calc
      _ ≤ ‖z 1‖ + ‖Complex.I * z 2‖ := norm_add_le _ _
      _ = ‖z 1‖ + ‖z 2‖ := by simp
      _ ≤ _ := h12
  have hminus : ‖-z 1 + Complex.I * z 2‖ ≤ Real.sqrt 2 * ‖z‖ := by
    calc
      _ ≤ ‖-z 1‖ + ‖Complex.I * z 2‖ := norm_add_le _ _
      _ = ‖z 1‖ + ‖z 2‖ := by simp
      _ ≤ _ := h12
  apply (Matrix.norm_le_iff hnon).2
  intro i j
  fin_cases i <;> fin_cases j <;> simpa [matrix] using (by assumption)

/-- The inverse comparison also has sqrt(2), for all complex colour vectors. -/
theorem norm_color_le (z : Color) : ‖z‖ ≤ Real.sqrt 2 * ‖matrix z‖ := by
  have h0 : ‖z 0‖ ≤ ‖matrix z‖ := by
    simpa [matrix] using (Matrix.norm_entry_le_entrywise_sup_norm (matrix z) (i := 0) (j := 0))
  have h01 : ‖matrix z 0 1‖ ≤ ‖matrix z‖ := Matrix.norm_entry_le_entrywise_sup_norm _
  have h10 : ‖matrix z 1 0‖ ≤ ‖matrix z‖ := Matrix.norm_entry_le_entrywise_sup_norm _
  have h02 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h0
  have h012 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h01
  have h102 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h10
  have hn := color_norm_sq z
  have he := offdiagonal_energy z
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

theorem norm_matrixCLM_le : ‖matrixCLM‖ ≤ Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact norm_matrix_le

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2ComplexCoefficient
