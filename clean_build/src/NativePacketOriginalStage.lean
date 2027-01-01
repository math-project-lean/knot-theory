import NativePacketOriginal
import NativePacketStage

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalStage
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P038NativePacket P038NativePacketOriginal
open NativeCompactTestStages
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


def originalOrderedPacketEquiv (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    nativeChartStage ((P).D29.tensor.ordered q).toNativeLinearTransport i K ≃ₗ[ℝ]
      compactPackets A (fun j => NativeOrdered 4 q (F j))
        ((P).D29.tensor.ordered q).toNativeLinearTransport i K :=
  packetEquiv A Q.D7.laws (fun j => NativeOrdered 4 q (F j))
    ((P).D29.tensor.ordered q).toNativeLinearTransport ((P).D29.tensor.ordered_laws q)
    (original_ordered_germ x d n S hS hAb pos anchor hn Q hReduction q)
    (original_deckLocal x d n S anchor hn Q)
    (original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction q)
    i K hK hKU

def originalOrderedPacketSynthesis (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :=
  (originalOrderedPacketEquiv x d n S hS hAb pos anchor hn Q hReduction q i K hK hKU).symm.toLinearMap

theorem originalOrderedPacketSynthesis_readback (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : compactPackets A (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport i K) :
    (originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction q i K hK hKU v).val.val i = v.val :=
  congrArg Subtype.val ((originalOrderedPacketEquiv x d n S hS hAb pos anchor hn Q hReduction q i K hK hKU).apply_symm_apply v)

theorem originalOrderedPacketSynthesis_original (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (s : nativeChartStage ((P).D29.tensor.ordered q).toNativeLinearTransport i K) :
    originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction q i K hK hKU
      (packetRestriction A (fun j => NativeOrdered 4 q (F j))
        ((P).D29.tensor.ordered q).toNativeLinearTransport i K hK hKU s) = s :=
  (originalOrderedPacketEquiv x d n S hS hAb pos anchor hn Q hReduction q i K hK hKU).symm_apply_apply s

/-- Actual finite deck averaging turns any smooth compact packet into a
packet accepted by the literal original ordered stage. -/
def originalAveragedOrderedPacket (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (hSat : ∀ g : ZMod ((A).order i), (A).deck i g '' K = K)
    (v : E4 → NativeOrdered 4 q (F i)) (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0) :
    compactPackets A (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport i K :=
  ⟨average A (fun j => NativeOrdered 4 q (F j)) ((P).D29.tensor.ordered q).toNativeLinearTransport i v,
    average_contDiff A Q.D7.laws (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport ((P).D29.tensor.ordered_laws q)
      (original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction q)
      i K hK hKU hSat v hv hs,
    average_zeroOutside A (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport i K hSat v hs,
    average_deck A Q.D7.laws (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport ((P).D29.tensor.ordered_laws q) i v⟩

#print axioms originalOrderedPacketEquiv
#print axioms originalAveragedOrderedPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalStage
