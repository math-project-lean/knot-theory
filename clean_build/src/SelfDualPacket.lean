import FastBound
import NativePacketOriginalTargetStage

noncomputable section
set_option quotPrecheck false

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local notation "A" => Q.D7.native
local notation "F" => GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR
local notation "R" => (P).D29.tensor.alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn Q

theorem average_self_dual (i : (A).Chart) (K : Set E4) (hc : IsCompact K)
    (hu : K ⊆ (A).domain i) (hG : ∀ g, (A).deck i g '' K = K)
    (f : E4 → NativeAlternating 4 2 (F i)) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z ∉ K, f z = 0) (hsd : ∀ z ∈ (A).domain i, (H).star i z (f z) = f z) :
    ∃ p : P038NativePacketOriginalTarget.originalSelfDualPackets
      x d n S hS hAb pos anchor hn Q hR i K,
      p.val.val = P038NativePacket.average (A) (fun j => NativeAlternating 4 2 (F j))
        (R).toNativeLinearTransport i f := by
  let packet : P038NativePacket.compactPackets (A) (fun j => NativeAlternating 4 2 (F j))
      (R).toNativeLinearTransport i K :=
    ⟨P038NativePacket.average (A) (fun j => NativeAlternating 4 2 (F j))
        (R).toNativeLinearTransport i f,
      P038NativePacket.average_contDiff (A) Q.D7.laws (fun j => NativeAlternating 4 2 (F j))
        (R).toNativeLinearTransport ((P).D29.tensor.alternating_laws 2)
        (P038NativePacketOriginalTarget.original_alternating_overlap_smooth
          x d n S hS hAb pos anchor hn Q hR) i K hc hu hG f hf hs,
      P038NativePacket.average_zeroOutside (A) (fun j => NativeAlternating 4 2 (F j))
        (R).toNativeLinearTransport i K hG f hs,
      P038NativePacket.average_deck (A) Q.D7.laws (fun j => NativeAlternating 4 2 (F j))
        (R).toNativeLinearTransport ((P).D29.tensor.alternating_laws 2) i f⟩
  let p : P038NativePacketOriginalTarget.originalSelfDualPackets
      x d n S hS hAb pos anchor hn Q hR i K :=
    ⟨packet, P038NativePacket.average_selfDual (A) (F) (P).D28.native (R) (H)
      (P030ExactHodge.originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hR) i f hsd⟩
  exact ⟨p, rfl⟩

#print axioms average_self_dual

end Knot036.Chart
