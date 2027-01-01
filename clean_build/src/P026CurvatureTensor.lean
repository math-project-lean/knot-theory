import P026AlternatingProjection
import P026RetainedCurvatureAlgebra
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open P026ArrowCurvature Geometry.GG33AxisAlgebra
/-- The actual smooth degree-two alternating curvature, constructed by the
fixed faithful adjoint recovery of dB+[B,B]. -/
def curvatureFromCoefficients (B : CoverCoefficients) (z : Model 4) :
    ContinuousAlternatingMap ℝ (Model 4) AdjointModel (Fin 2) :=
  alternatingOfBilinear (recoveredCoverBilinear B z)
    (fun w => actual_recovered_curvature_self B z w)

theorem curvatureFromCoefficients_apply (B : CoverCoefficients) (z : Model 4)
    (v : Fin 2 → Model 4) :
    curvatureFromCoefficients B z v = recoveredCoverBilinear B z (v 0) (v 1) := rfl

theorem curvatureFromCoefficients_smooth (B : CoverCoefficients)
    (U : Set (Model 4)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (curvatureFromCoefficients B) U := by
  apply alternating_smooth_of_multilinear
  exact recoveredCoverTensor_contDiffOn B hU hB


#print axioms curvatureFromCoefficients_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
