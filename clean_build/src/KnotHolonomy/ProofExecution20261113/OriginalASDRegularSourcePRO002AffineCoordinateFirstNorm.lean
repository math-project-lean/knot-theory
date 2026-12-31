import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function ContinuousLinearMap
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AffineCoordinateFirstNorm

abbrev Coordinate4 := EuclideanSpace ℝ (Fin 4)

/-- The four actual coordinate derivatives control the same differential's
operator norm. No replacement Sobolev norm is introduced. -/
theorem same_four_coordinate_directions_bound_the_operator_norm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Coordinate4 →L[ℝ] F) :
    ‖A‖ ≤ ∑ j : Fin 4, ‖A (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : (∑ j : Fin 4, v.ofLp j • EuclideanSpace.basisFun (Fin 4) ℝ j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hAv : A v = ∑ j : Fin 4, v.ofLp j • A (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
    have h := congrArg A hv
    simp only [map_sum, map_smul] at h
    exact h.symm
  rw [hAv]
  calc
    _ ≤ ∑ j : Fin 4, ‖v.ofLp j • A (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 4, ‖v.ofLp j‖ * ‖A (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ j : Fin 4, ‖v‖ * ‖A (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- The fixed affine spatial coordinate change has a uniform first-jet
bound in the same four directions. Inverse affine charts use this statement
with the original L.symm and the actual translated center. -/
theorem same_fixed_affine_coordinate_change_bounds_the_first_jet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Coordinate4 →L[ℝ] Coordinate4) (b z : Coordinate4) (f : Coordinate4 → F)
    (hf : DifferentiableAt ℝ f (b + L z)) :
    ‖f (b + L z)‖ +
      ∑ j : Fin 4, ‖fderiv ℝ (fun w => f (b + L w)) z
        (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤
    (1 + 4 * ‖L‖) * (‖f (b + L z)‖ +
      ∑ j : Fin 4, ‖fderiv ℝ f (b + L z) (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  let D := ∑ j : Fin 4, ‖fderiv ℝ f (b + L z) (EuclideanSpace.basisFun (Fin 4) ℝ j)‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDerivative : fderiv ℝ (fun w => f (b + L w)) z =
      (fderiv ℝ f (b + L z)).comp L := by
    simpa only [zero_add, Function.comp_def, Pi.add_apply] using
      (hf.hasFDerivAt.comp z ((hasFDerivAt_const b z).add L.hasFDerivAt)).fderiv
  have hdir (j : Fin 4) :
      ‖fderiv ℝ (fun w => f (b + L w)) z (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤
        D * ‖L‖ := by
    rw [hDerivative]
    have hL : ‖L (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤ ‖L‖ := by
      simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
        L.le_opNorm (EuclideanSpace.basisFun (Fin 4) ℝ j)
    exact (fderiv ℝ f (b + L z)).le_opNorm _ |>.trans
      (mul_le_mul (same_four_coordinate_directions_bound_the_operator_norm _) hL
        (norm_nonneg _) hD)
  have hsum : (∑ j : Fin 4,
      ‖fderiv ℝ (fun w => f (b + L w)) z (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) ≤
        4 * (D * ‖L‖) := by
    calc
      _ ≤ ∑ _j : Fin 4, D * ‖L‖ := Finset.sum_le_sum fun j _ => hdir j
      _ = _ := by simp
  change ‖f (b + L z)‖ + _ ≤ (1 + 4 * ‖L‖) * (‖f (b + L z)‖ + D)
  nlinarith [norm_nonneg (f (b + L z)), mul_nonneg (norm_nonneg L) (norm_nonneg (f (b + L z)))]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AffineCoordinateFirstNorm
