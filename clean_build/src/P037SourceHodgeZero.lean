import P037MatchingWeightAlgebra

/-! Positive scalar weights preserve the actual calibrated two-form Hodge
subspace and act in all scalar/one/two-form coefficient slots. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceHodge
open P037Hodge P037BandFields
open P026Hodge
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u v
variable {X : Type u} {F : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem calibratedHodge_zero (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (σ : ℝ) :
    calibratedHodge b g σ (0 : X [⋀^Fin 2]→L[ℝ] F)=0 := by
  simpa only [zero_smul] using
    P037MatchingWeight.calibratedHodge_smul b g σ (0 : ℝ) (0 : X [⋀^Fin 2]→L[ℝ] F)

#print axioms calibratedHodge_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceHodge
