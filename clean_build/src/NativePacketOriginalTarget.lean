import NativePacketOriginalStage
import NativePacketAlternating
import NativePacketSelfDual
import P030ExactSelectedHodgeLaws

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P038NativePacket
open P038NativePacketOriginal P038NativePacketOriginalStage NativeCompactTestStages P030ExactHodge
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

theorem original_alternating_germ (q : ℕ) :
    GermLocal A (fun i => NativeAlternating 4 q (F i)) ((P).D29.tensor.alternating q).toNativeLinearTransport := by
  rw [(P).D29.tensor.alternating_prescribed q]
  exact alternating_germ_of_colour A F B
    (original_colour_germ x d n S hS hAb pos anchor hn Q hReduction) q

theorem original_alternating_overlap_smooth (a : (A).Arrow) :
    ContDiffOn ℝ ∞ ((Ra).overlap a) ((A).arrowDomain a) := by
  rw [(P).D29.tensor.alternating_prescribed 2]
  exact alternating_two_overlap_smooth A F B a

def originalAlternatingPacketEquiv (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    nativeChartStage (Ra).toNativeLinearTransport i K ≃ₗ[ℝ]
      compactPackets A (fun j => NativeAlternating 4 2 (F j)) (Ra).toNativeLinearTransport i K :=
  packetEquiv A Q.D7.laws (fun j => NativeAlternating 4 2 (F j))
    (Ra).toNativeLinearTransport ((P).D29.tensor.alternating_laws 2)
    (original_alternating_germ x d n S hS hAb pos anchor hn Q hReduction 2)
    (original_deckLocal x d n S anchor hn Q)
    (original_alternating_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction)
    i K hK hKU

def originalSelfDualPackets (i : (A).Chart) (K : Set E4) :
    Submodule ℝ (compactPackets A (fun j => NativeAlternating 4 2 (F j))
      (Ra).toNativeLinearTransport i K) where
  carrier := {v | ∀ z, z ∈ (A).domain i → (H).star i z (v.val z) = v.val z}
  zero_mem' := by intro z hz; exact map_zero _
  add_mem' := by
    intro v w hv hw z hz
    change (H).star i z (v.val z + w.val z) = v.val z + w.val z
    rw [map_add,hv z hz,hw z hz]
  smul_mem' := by
    intro c v hv z hz
    change (H).star i z (c • v.val z) = c • v.val z
    rw [map_smul,hv z hz]

def originalAlternatingSynthesisCore (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    compactPackets A (fun j => NativeAlternating 4 2 (F j)) (Ra).toNativeLinearTransport i K →ₗ[ℝ]
      NativeCompactCore.Core A (fun j => NativeAlternating 4 2 (F j)) (Ra).toNativeLinearTransport :=
  (nativeChartStage (Ra).toNativeLinearTransport i K).subtype.comp
    (originalAlternatingPacketEquiv x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).symm.toLinearMap

def originalSelfDualPacketSynthesis (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    originalSelfDualPackets x d n S hS hAb pos anchor hn Q hReduction i K →ₗ[ℝ]
      ActualNativeCores.SelfDual A F B Ra H :=
  ((originalAlternatingSynthesisCore x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).comp
    (originalSelfDualPackets x d n S hS hAb pos anchor hn Q hReduction i K).subtype).codRestrict
      (ActualNativeCores.selfDualSubmodule A F B Ra H) (by
        intro v
        let u := (originalAlternatingPacketEquiv x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).symm v.val
        apply stage_selfDual_of_own A Q.D7.laws F B Ra H
          (originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hReduction) i K hKU u
        intro z hz
        have he : u.val.val i = v.val.val := congrArg Subtype.val
          ((originalAlternatingPacketEquiv x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).apply_symm_apply v.val)
        rw [he]
        exact v.property z hz)

theorem originalSelfDualPacketSynthesis_readback (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : originalSelfDualPackets x d n S hS hAb pos anchor hn Q hReduction i K) :
    (originalSelfDualPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v).val.val i = v.val.val :=
  congrArg Subtype.val ((originalAlternatingPacketEquiv x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).apply_symm_apply v.val)

theorem originalSelfDualPacketSynthesis_support (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : originalSelfDualPackets x d n S hS hAb pos anchor hn Q hReduction i K) :
    ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      (originalSelfDualPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction i K hK hKU v).val.val j z = 0 :=
  ((originalAlternatingPacketEquiv x d n S hS hAb pos anchor hn Q hReduction i K hK hKU).symm v.val).property.2

#print axioms originalAlternatingPacketEquiv
#print axioms originalSelfDualPacketSynthesis
#print axioms originalSelfDualPacketSynthesis_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginalTarget
