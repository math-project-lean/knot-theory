import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitaryParallelSolutionsAreStableUnderTheActualL1Difference

private theorem product_bound (A B : Matrix2) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (show 0 ≤ (2 : ℝ) * ‖A‖ * ‖B‖ from by positivity)).2
  intro i j
  have h (k : Fin 2) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))

private theorem unit_bound (A : Matrix2) (hA : A ∈ SU2) : ‖A‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).2
  intro i
  have hUnit : A * star A = 1 := hA.1.2
  have hDiagonal := congrArg (fun T : Matrix2 => (T i i).re) hUnit
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
    Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hDiagonal
  have hRow : ‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2 = 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simpa only [mul_neg, sub_neg_eq_add] using hDiagonal
  rw [Fin.forall_fin_two]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← hRow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← hRow]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem adjoint_bound (A : Matrix2) (hA : A ∈ SU2) : ‖Aᴴ‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).2
  intro i j
  have h := (Matrix.norm_le_iff zero_le_one).mp (unit_bound A hA) j i
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

theorem unitary_parallel_transport_has_an_absolute_linear_bound_in_the_l1_change_of_the_coefficient :
  ∀ (B C U V : ℝ → Matrix2),
    Continuous B → Continuous C →
    (∀ t, B t ∈ su2) → (∀ t, C t ∈ su2) →
    U 0 = 1 → V 0 = 1 → (∀ t, U t ∈ SU2) → (∀ t, V t ∈ SU2) →
    (∀ t, HasDerivAt U (-(B t * U t)) t) →
    (∀ t, HasDerivAt V (-(C t * V t)) t) →
    ‖U 1 - V 1‖ ≤ 8 * ∫ t in (0 : ℝ)..1, ‖B t - C t‖ := by
  intro B C U V hB hC hskew _hCskew hU0 hV0 hu hv hU hV
  let W : ℝ → Matrix2 := fun t => (U t)ᴴ * V t
  let D : ℝ → Matrix2 := fun t => (U t)ᴴ * (B t - C t) * V t
  have hDeriv (t : ℝ) : HasDerivAt W (D t) t := by
    apply hasDerivWithinAt_univ.mp
    have h := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_conjTranspose (hasDerivWithinAt_univ.mpr (hU t)))
      (hasDerivWithinAt_univ.mpr (hV t))
    have hs : (B t)ᴴ = -B t := (hskew t).1
    apply h.congr_deriv
    simp only [D, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hs,
      mul_neg, neg_neg, sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_assoc]
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).continuousAt
  have hDc : Continuous D := (hUc.matrix_conjTranspose.matrix_mul (hB.sub hC)).matrix_mul hVc
  have hPoint (t : ℝ) : ‖D t‖ ≤ 4 * ‖B t - C t‖ := by
    have hm : ‖(U t)ᴴ * (B t - C t)‖ ≤ 2 * ‖B t - C t‖ := by
      apply (product_bound _ _).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) (adjoint_bound _ (hu t))) (norm_nonneg _)
    calc
      ‖D t‖ ≤ 2 * ‖(U t)ᴴ * (B t - C t)‖ * ‖V t‖ := product_bound _ _
      _ ≤ 2 * ‖(U t)ᴴ * (B t - C t)‖ :=
        mul_le_of_le_one_right (by positivity) (unit_bound _ (hv t))
      _ ≤ 2 * (2 * ‖B t - C t‖) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  have hW0 : W 0 = 1 := by simp [W, hU0, hV0]
  have hFTC : (∫ t in (0 : ℝ)..1, D t) = W 1 - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hDc.intervalIntegrable 0 1)
  have hDist : ‖W 1 - 1‖ ≤ 4 * ∫ t in (0 : ℝ)..1, ‖B t - C t‖ := by
    rw [hW0] at hFTC
    rw [← hFTC, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact Filter.Eventually.of_forall fun t _ => hPoint t
    · exact (continuous_const.mul (hB.sub hC).norm).intervalIntegrable 0 1
  have hUnit : U 1 * (U 1)ᴴ = 1 := (hu 1).1.2
  have hMeet : U 1 * (1 - W 1) = U 1 - V 1 := by
    simp only [W, mul_sub, ← mul_assoc, hUnit, one_mul, mul_one]
  rw [← hMeet]
  calc
    _ ≤ 2 * ‖U 1‖ * ‖1 - W 1‖ := product_bound _ _
    _ ≤ 2 * ‖1 - W 1‖ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (unit_bound _ (hu 1))) (norm_nonneg _)
    _ = 2 * ‖W 1 - 1‖ := by rw [norm_sub_rev]
    _ ≤ 2 * (4 * ∫ t in (0 : ℝ)..1, ‖B t - C t‖) :=
      mul_le_mul_of_nonneg_left hDist (by norm_num)
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.OriginalUnitaryParallelSolutionsAreStableUnderTheActualL1Difference
