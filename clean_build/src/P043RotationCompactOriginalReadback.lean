import P043RotationCompactOriginal
import P043RotationSelectedCoreReadback

/-! Exact linearity and selected-chart readback of the actual retained
column of the compact rotation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace
    x d S.completion

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

def core_read (s : OriginalCore S 1 R) (i : w.Q.D7.native.Chart) (z : E4)
    (hz : z∈w.Q.D7.native.domain i) (v : Fin 1→E4) :=
  P043RotationSelectedCore.core_read x d n S hS hAb anchor hn w.Q.D7
    (D).D28 (D).D29
    (one x d n S hn anchor w hS hAb pos hR R s)
    (one_smooth x d n S hn anchor w hS hAb pos hR R s)
    (one_covariant x d n S hn anchor w hS hAb pos hR R s)
    univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz v

#print axioms core_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
