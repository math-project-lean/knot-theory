import P036OriginalTargetDensitySourceReceiver

/-! C0306-057: the original full-native rank-one core mapped to the literal
original physical source by its complete degree-one finite jet tuple.
The fixed P036 construction is reused for the same S, hS, and R1. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.A01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

abbrev Ecore := OriginalCore S 1 R1
abbrev E_orig := actualGraphSource S

/-- The target is the unchanged original physical source, with the
unrescaled degree-one jet tuple and the original physical measure. -/
def sourceCoreMap : Ecore S R1 →ₗ[ℝ] E_orig S :=
  P036OriginalTargetDensity.retainedSourceCoreMap S hS R1

@[simp] theorem sourceCoreMap_value (s : Ecore S R1) :
    (sourceCoreMap S hS R1 s).val =
      cutoffJetMap S 1 S.order (physicalCore S hS R1 S.order s) := rfl

theorem sourceCoreMap_physicalJet (s : Ecore S R1) :
    (sourceCoreMap S hS R1 s).val =
      physicalJetMapLinear S hS R1 S.order s := rfl

theorem sourceCoreMap_mem (s : Ecore S R1) :
    (sourceCoreMap S hS R1 s).val ∈
      closure (range (cutoffJetMap S 1 S.order)) :=
  (sourceCoreMap S hS R1 s).property

theorem sourceCoreMap_add (s t : Ecore S R1) :
    sourceCoreMap S hS R1 (s+t) =
      sourceCoreMap S hS R1 s + sourceCoreMap S hS R1 t :=
  (sourceCoreMap S hS R1).map_add s t

theorem sourceCoreMap_smul (c : ℝ) (s : Ecore S R1) :
    sourceCoreMap S hS R1 (c • s) = c • sourceCoreMap S hS R1 s :=
  (sourceCoreMap S hS R1).map_smul c s

theorem sourceCoreMap_eq_retained : sourceCoreMap S hS R1 =
    P036OriginalTargetDensity.retainedSourceCoreMap S hS R1 := rfl

#print axioms sourceCoreMap
#print axioms sourceCoreMap_value
#print axioms sourceCoreMap_mem
#print axioms sourceCoreMap_add
#print axioms sourceCoreMap_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.A01
