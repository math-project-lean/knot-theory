import NativePacketOriginalTarget
import GeometryTargetChartCore

/-! Compact-packet synthesis for the unchanged original same-Q P026 tensor
core.  Every locality and smoothness input of the internal gluing theorem is
proved here from the exact original atlas, family, and tensor package. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalTargetStage
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P038NativePacket
open P038NativePacketOriginal P038NativePacketOriginalStage P038NativePacketOriginalTarget NativeCompactTestStages P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native


local notation "Ra" => (P).D29.tensor.alternating 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q

local notation "R0" => (P).D29.tensor.ordered 0
local notation "R2" => (P).D29.tensor.ordered 2

/-- The scalar and genuine selfdual packet carrier, with the original
Hodge equation retained before reconstruction. -/
abbrev TargetPackets (i : (A).Chart) (K : Set E4) :=
  (compactPackets A (fun j => NativeOrdered 4 0 (F j)) (R0).toNativeLinearTransport i K) ×
    (originalSelfDualPackets x d n S hS hAb pos anchor hn Q hReduction i K)

def originalTargetPacketSynthesis (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    TargetPackets x d n S hS hAb pos anchor hn Q hReduction i K →ₗ[ℝ]
      P038.TargetChartCore.Stage R0 Ra R2 H i K where
  toFun v := by
    let s0 := originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction 0 i K hK hKU v.1
    let s2 := originalSelfDualPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v.2
    refine ⟨(s0.val,s2),s0.property,?_,?_⟩
    · intro z hz
      change (s2.val.val i z).toContinuousMultilinearMap = 0
      have he := originalSelfDualPacketSynthesis_readback x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v.2
      change s2.val.val i = v.2.val.val at he
      rw [he,v.2.val.property.2.1 z hz]
      rfl
    · intro j z hz hp
      change (s2.val.val j z).toContinuousMultilinearMap = 0
      rw [originalSelfDualPacketSynthesis_support x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v.2 j z hz hp]
      rfl
  map_add' v w := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction 0 i K hK hKU).map_add v.1 w.1)
    · exact (originalSelfDualPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).map_add v.2 w.2
  map_smul' c v := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction 0 i K hK hKU).map_smul c v.1)
    · exact (originalSelfDualPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).map_smul c v.2

theorem originalTargetPacketSynthesis_readback (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : TargetPackets x d n S hS hAb pos anchor hn Q hReduction i K) (z : E4) :
    P038.TargetChartCore.nativeField R0 Ra R2 H i K
      (originalTargetPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v) z =
      (v.1.val z,v.2.val.val z) := by
  apply Prod.ext
  · exact congrFun (originalOrderedPacketSynthesis_readback x d n S hS hAb pos anchor hn Q hReduction 0 i K hK hKU v.1) z
  · exact congrFun (originalSelfDualPacketSynthesis_readback x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v.2) z

#print axioms originalTargetPacketSynthesis
#print axioms originalTargetPacketSynthesis_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalTargetStage
