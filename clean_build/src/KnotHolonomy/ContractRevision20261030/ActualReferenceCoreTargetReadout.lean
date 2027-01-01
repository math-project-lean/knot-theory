import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the actual original m-core output readout is extracted here. The
same reference D0, positive Regular weight, scalar trace and ordered
self-dual target are retained. This common physical statement has no
auxiliary adjoint, H1-base map or graph-pair adjoint dependency.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceCoreTargetReadout
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
theorem actualReferenceCore_targetReadout
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    actualTargetReadout S (D0 (actualBracketCoreElement S 1 S.order b))
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order
      (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0) :=
    revisedPhysicalRealization_zero S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1)
  obtain ⟨C0,C1,hC0,hC1,hfirst⟩ := actualConjugatedFirstTensor_boundedMap S hS hphi
  obtain ⟨Lref,hLref,hLrefnorm⟩ := hfirst
    (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0) hzero
  obtain ⟨D,hD,hreadout⟩ := actualTargetReadout_exists_bound S hS
  obtain ⟨y,hy,hynorm⟩ := hreadout (Lref (actualBracketCoreElement S 1 S.order b))
    _ (hLref b).1
  have heq := actualGraphRealizes_core_value S (fun _ => 0) D0 hD0 b y
    (actualTargetReadout_nativeCoreGraph S hphi (fun _ => 0) b y hy)
  rw [heq]
  exact hy

#print axioms actualReferenceCore_targetReadout
end KnotHolonomy.ContractRevision20261030.ActualReferenceCoreTargetReadout
end
