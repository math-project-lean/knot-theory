import P053RetainedOrderedPackets
import P053RawPacketAlternating
import P053RetainedHodgeNaturality
import P053RawPacketSelfDual

/-! Actual full retained compact packet synthesis, on the unchanged native
core and original stages. All groupoid, locality and transport inputs are
constructed from the original S. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter
open scoped Topology ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages
namespace P053.RetainedPacket
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
local instance targetPacketColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance targetPacketColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance targetPacketColourSpace : NormedSpace ℝ AdjointModel := inferInstance

def alternatingPacketEquiv (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :
    nativeChartStage ((alternating S)).toNativeLinearTransport i K ≃ₗ[ℝ]
      P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((alternating S)).toNativeLinearTransport i K :=
  P053RawPacket.packetEquiv (originalNativeAtlas S) (atlasLaws S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j))
    ((alternating S)).toNativeLinearTransport (P053RawPacket.alternatingLaws (originalNativeAtlas S) (atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (adjointLaws S) 2)
    (P053RawPacket.alternating_germ_of_colour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (colour_germ S) 2)
    (deck_local S)
    (P053RawPacket.alternating_two_overlap_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S))
    i K hK hKU

def selfDualPackets (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) :
    Submodule ℝ (P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j))
      ((alternating S)).toNativeLinearTransport i K) where
  carrier := {v | ∀ z, z ∈ ((originalNativeAtlas S)).domain i → ((RetainedHodge.hodgeTwo S hS)).star i z (v.val z) = v.val z}
  zero_mem' := by intro z hz; exact map_zero _
  add_mem' := by
    intro v w hv hw z hz
    change ((RetainedHodge.hodgeTwo S hS)).star i z (v.val z + w.val z) = v.val z + w.val z
    rw [map_add,hv z hz,hw z hz]
  smul_mem' := by
    intro c v hv z hz
    change ((RetainedHodge.hodgeTwo S hS)).star i z (c • v.val z) = c • v.val z
    rw [map_smul,hv z hz]

def alternatingSynthesisCore (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :
    P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((alternating S)).toNativeLinearTransport i K →ₗ[ℝ]
      NativeCompactCore.Core (originalNativeAtlas S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((alternating S)).toNativeLinearTransport :=
  (nativeChartStage ((alternating S)).toNativeLinearTransport i K).subtype.comp
    (alternatingPacketEquiv S i K hK hKU).symm.toLinearMap

def selfDualPacketSynthesis (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :
    selfDualPackets S hS i K →ₗ[ℝ]
      ActualNativeCores.SelfDual (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (alternating S) (RetainedHodge.hodgeTwo S hS) :=
  ((alternatingSynthesisCore S i K hK hKU).comp
    (selfDualPackets S hS i K).subtype).codRestrict
      (ActualNativeCores.selfDualSubmodule (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (alternating S) (RetainedHodge.hodgeTwo S hS)) (by
        intro v
        let u := (alternatingPacketEquiv S i K hK hKU).symm v.val
        apply P053.RawPacket.stage_selfDual_of_own (originalNativeAtlas S) (originalNativeAtlas_lift_complete S) (OriginalNativeColour S) (originalNativeAdjoint S) (alternating S) (RetainedHodge.hodgeTwo S hS)
          (RetainedHodge.hodgeLaws S hS) i K hKU u
        intro z hz
        have he : u.val.val i = v.val.val := congrArg Subtype.val
          ((alternatingPacketEquiv S i K hK hKU).apply_symm_apply v.val)
        rw [he]
        exact v.property z hz)

theorem selfDualPacketSynthesis_readback (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (v : selfDualPackets S hS i K) :
    (selfDualPacketSynthesis S hS i K hK hKU v).val.val i = v.val.val :=
  congrArg Subtype.val ((alternatingPacketEquiv S i K hK hKU).apply_symm_apply v.val)

theorem selfDualPacketSynthesis_support (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (v : selfDualPackets S hS i K) :
    ∀ j z, z ∈ ((originalNativeAtlas S)).domain j → ((originalNativeAtlas S)).projection j z ∉ ((originalNativeAtlas S)).projection i '' K →
      (selfDualPacketSynthesis S hS i K hK hKU v).val.val j z = 0 :=
  ((alternatingPacketEquiv S i K hK hKU).symm v.val).property.2

#print axioms alternatingPacketEquiv
#print axioms selfDualPacketSynthesis
#print axioms selfDualPacketSynthesis_readback
end P053.RetainedPacket
