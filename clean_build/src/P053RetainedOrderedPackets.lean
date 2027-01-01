import P053RawPacketStage
import P053RawPacketOrdered
import P053RetainedColourGerm
import P053RetainedDeckLocal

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
  (S : ASDSetup.Raw.{u} d n omega) [T2Space (Completion.Ambient d)]
local instance packetColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance packetColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance packetColourSpace : NormedSpace ℝ AdjointModel := inferInstance

abbrev ordered (q : ℕ) := GG29Construction.orderedData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) q
abbrev alternating := GG29Construction.alternatingData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 2

def orderedPacketEquiv (q : ℕ) (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :
    nativeChartStage (ordered S q).toNativeLinearTransport i K ≃ₗ[ℝ]
      P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
        (ordered S q).toNativeLinearTransport i K :=
  P053RawPacket.packetEquiv (originalNativeAtlas S) (atlasLaws S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
    (ordered S q).toNativeLinearTransport (P053RawPacket.orderedLaws (originalNativeAtlas S) (atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (adjointLaws S) q)
    (P053RawPacket.ordered_germ_of_colour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (colour_germ S) q)
    (deck_local S)
    (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q)
    i K hK hKU

def orderedPacketSynthesis (q : ℕ) (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i) :=
  (orderedPacketEquiv S q i K hK hKU).symm.toLinearMap

theorem orderedPacketSynthesis_readback (q : ℕ) (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (v : P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
      (ordered S q).toNativeLinearTransport i K) :
    (orderedPacketSynthesis S q i K hK hKU v).val.val i = v.val :=
  congrArg Subtype.val ((orderedPacketEquiv S q i K hK hKU).apply_symm_apply v)

theorem orderedPacketSynthesis_original (q : ℕ) (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (s : nativeChartStage (ordered S q).toNativeLinearTransport i K) :
    orderedPacketSynthesis S q i K hK hKU
      (P038NativePacket.packetRestriction (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
        (ordered S q).toNativeLinearTransport i K hK hKU s) = s :=
  (orderedPacketEquiv S q i K hK hKU).symm_apply_apply s

/-- Actual finite deck averaging turns any smooth compact packet into a
packet accepted by the literal original ordered stage. -/
def averagedOrderedPacket (q : ℕ) (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (hK : IsCompact K) (hKU : K ⊆ ((originalNativeAtlas S)).domain i)
    (hSat : ∀ g : ZMod (((originalNativeAtlas S)).order i), ((originalNativeAtlas S)).deck i g '' K = K)
    (v : NativeE 4 → NativeOrdered 4 q ((OriginalNativeColour S) i)) (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0) :
    P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
      (ordered S q).toNativeLinearTransport i K :=
  ⟨P038NativePacket.average (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j)) (ordered S q).toNativeLinearTransport i v,
    P053RawPacket.average_contDiff (originalNativeAtlas S) (atlasLaws S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
      (ordered S q).toNativeLinearTransport (P053RawPacket.orderedLaws (originalNativeAtlas S) (atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (adjointLaws S) q)
      (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q)
      i K hK hKU hSat v hv hs,
    P038NativePacket.average_zeroOutside (originalNativeAtlas S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
      (ordered S q).toNativeLinearTransport i K hSat v hs,
    P053RawPacket.average_deck (originalNativeAtlas S) (atlasLaws S) (fun j => NativeOrdered 4 q ((OriginalNativeColour S) j))
      (ordered S q).toNativeLinearTransport (P053RawPacket.orderedLaws (originalNativeAtlas S) (atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (adjointLaws S) q) i v⟩

#print axioms orderedPacketEquiv
#print axioms averagedOrderedPacket
end P053.RetainedPacket
