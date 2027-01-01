import KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

/-! Algebraic facts of the already existing literal dA + A wedge A curvature.
No curvature witness, coefficient array, or fixedness premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

/-- Alternation of the literal operator Cartan expression. -/
theorem actual_operator_curvature_swap (B : CoverCoefficients) (z u v : Model 4) :
    coverOperatorCurvature B z v u = -coverOperatorCurvature B z u v := by
  rw [coverOperatorCurvature_apply, coverOperatorCurvature_apply]
  abel

/-- Diagonal vanishing for the recovered physical-model coefficient. -/
theorem actual_recovered_curvature_self (B : CoverCoefficients) (z u : Model 4) :
    recoveredCoverBilinear B z u u = 0 := by
  rw [recoveredCoverBilinear_apply, coverOperatorCurvature_self, map_zero]

/-- Swapping the actual two tangent slots negates the recovered coefficient. -/
theorem actual_recovered_curvature_swap (B : CoverCoefficients) (z u v : Model 4) :
    recoveredCoverBilinear B z v u = -recoveredCoverBilinear B z u v := by
  rw [recoveredCoverBilinear_apply, actual_operator_curvature_swap, map_neg,
    recoveredCoverBilinear_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33AxisAlgebra
