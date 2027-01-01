import P037CalibratedHodge

/-! The actual calibrated inverse-Gram Hodge commutes with coefficient
linear maps while keeping both tangent slots unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationHodgePostcompose
open P037Hodge P026Hodge
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem coefficients (b : Module.Basis (Fin 4) ℝ E) (J : V→L[ℝ]W)
    (A : E [⋀^Fin 2]→L[ℝ]V) :
    actualTwoFormFrameCoefficient (J.compContinuousAlternatingMap A) b=
      fun k=>J (actualTwoFormFrameCoefficient A b k) := rfl

theorem hodge (b : Module.Basis (Fin 4) ℝ E) (g : E→L[ℝ]E→L[ℝ]ℝ) (σ : ℝ)
    (J : V→L[ℝ]W) (A : E [⋀^Fin 2]→L[ℝ]V) :
    calibratedHodge b g σ (J.compContinuousAlternatingMap A)=
      J.compContinuousAlternatingMap (calibratedHodge b g σ A) := by
  apply actualTwoFormFrameCoefficient_injective b
  rw [calibratedHodge_coefficients,coefficients,coefficients,calibratedHodge_coefficients]
  exact calibratedCoefficients_map _ _ _ J

theorem selfDual (b : Module.Basis (Fin 4) ℝ E) (g : E→L[ℝ]E→L[ℝ]ℝ) (σ : ℝ)
    (J : V→L[ℝ]W) (A : E [⋀^Fin 2]→L[ℝ]V)
    (hA : calibratedHodge b g σ A=A) :
    calibratedHodge b g σ (J.compContinuousAlternatingMap A)=J.compContinuousAlternatingMap A := by
  rw [hodge,hA]

#print axioms hodge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationHodgePostcompose
