import KnotHolonomy.ContractRevision20261029.ActualConnectionAxisIsotropy
import KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential

/-! The CP035 scalar cancellations now apply to the same original WEAK
configuration. Its axis isotropy has been proved from its derived C0
representative and a.e. deck law; no differentiability is needed. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualWeakAxisLowerTerms

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionAxisIsotropy
open KnotHolonomy.ContractRevision20261029.ActualOriginalAxisMatrix
open KnotHolonomy.ContractRevision20261029.ActualAxisCoverCoefficient
open KnotHolonomy.ContractRevision20261029.ActualAxisScalarDifferential

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

theorem actualWeakConnection_axis_quadratic_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (haxis : normalProjection z = 0) (v w : Model 4)
    (hv : normalProjection v = 0) (hw : normalProjection w = 0) :
    actualCommutator SU2Model
      (actualConnectionCoverContinuousTensor S hS s a z (fun _ => v))
      (actualConnectionCoverContinuousTensor S hS s a z (fun _ => w)) = 0 :=
  original_axis_fixed_commutator_zero S.bundle (S.atlas.charts s) h0 hhalf _ _
    (actualConnectionCoverContinuousTensor_axis_fixed S hS s a z hz haxis
      (fun _ => v) (fun _ => hv) 1)
    (actualConnectionCoverContinuousTensor_axis_fixed S hS s a z hz haxis
      (fun _ => w) (fun _ => hw) 1)

theorem actualWeakConnection_axis_reference_scalar_zero
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (haxis : normalProjection z = 0) (v w : Model 4)
    (hw : normalProjection w = 0) :
    firstImaginary (referenceCoverCoefficients S hS s z v
      (actualConnectionCoverContinuousTensor S hS s a z (fun _ => w))) = 0 := by
  rw [firstImaginary_apply]
  have h := referenceCoverCoefficient_first_fixed_zero S hS h0 hhalf s z hz v _
    (actualConnectionCoverContinuousTensor_axis_fixed S hS s a z hz haxis
      (fun _ => w) (fun _ => hw) 1)
  rw [h]
  rfl

#print axioms actualWeakConnection_axis_quadratic_zero
#print axioms actualWeakConnection_axis_reference_scalar_zero

end KnotHolonomy.ContractRevision20261029.ActualWeakAxisLowerTerms
end
