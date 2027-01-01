import P043OriginalIncomingCylinderTensor

/-! The literal original physical cylinder reading is linear in its
original compact core, before any choice of a smooth extension. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
local instance originalScalar (i : (originalNativeAtlas S).Chart) :
    SMul ℝ (NativeOrdered 4 r (OriginalNativeColour S i)) :=
  (inferInstance : SMul ℝ (NativeOrdered 4 r AdjointModel))
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem regularTensor_add (s t : OriginalCore S r R) (p : active) :
    regularTensor x d n S hS hAb anchor hR tau R (s+t) p=
      regularTensor x d n S hS hAb anchor hR tau R s p+
      regularTensor x d n S hS hAb anchor hR tau R t p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have ht := congrArg (fun T : CovariantTensor S.bundle r=>T (point x d n S p))
    ((physicalTensorLinear S R).map_add s t)
  change physicalTensor S R (s+t) (point x d n S p)=
    physicalTensor S R s (point x d n S p)+physicalTensor S R t (point x d n S p) at ht
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [regularTensor_apply,ht,ContinuousMultilinearMap.add_apply,map_add]

theorem regularTensor_smul (c : ℝ) (s : OriginalCore S r R) (p : active) :
    regularTensor x d n S hS hAb anchor hR tau R (c•s) p=
      c•regularTensor x d n S hS hAb anchor hR tau R s p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have ht := congrArg (fun T : CovariantTensor S.bundle r=>T (point x d n S p))
    ((physicalTensorLinear S R).map_smul c s)
  change physicalTensor S R (c•s) (point x d n S p)=c•physicalTensor S R s (point x d n S p) at ht
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [regularTensor_apply,ht,ContinuousMultilinearMap.smul_apply,map_smul]

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)

theorem tensor_add (s t : OriginalCore S r R) (p : UnitS3×ℝ) :
    tensor x d n S hS hAb anchor hR tau R (s+t) hn B p=
      tensor x d n S hS hAb anchor hR tau R s hn B p+
      tensor x d n S hS hAb anchor hR tau R t hn B p := by
  classical
  by_cases hp : p∈active
  · simp only [tensor,dif_pos hp,regularTensor_add]
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.add_apply]
    exact _root_.smul_add (M:=ℝ) (A:=V0) _ _ _
  · simp only [tensor,dif_neg hp,add_zero]

theorem tensor_smul (c : ℝ) (s : OriginalCore S r R) (p : UnitS3×ℝ) :
    tensor x d n S hS hAb anchor hR tau R (c•s) hn B p=
      c•tensor x d n S hS hAb anchor hR tau R s hn B p := by
  classical
  by_cases hp : p∈active
  · simp only [tensor,dif_pos hp,regularTensor_smul]
    exact smul_comm _ _ _
  · simp only [tensor,dif_neg hp]
    apply ContinuousMultilinearMap.ext
    intro v
    change (0 : V0)=c • (0 : V0)
    exact (_root_.smul_zero (M:=ℝ) (A:=V0) c).symm

#print axioms tensor_add
#print axioms tensor_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderTensor
