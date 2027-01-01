import P053RetainedTargetReconstructionData
import P053RawCutoffDeckPacket
import GeometrySelfDualCutoffPacket
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
namespace P053.RetainedTargetReconstruction
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
def reconstructJointPacket : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (reconstructionTransport S) i η.carrier :=
  RawCutoffDeckPacket.packet (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (reconstructionTransport S) (reconstructionTransportLaws S) (reconstructionTransport_smooth S) η (reconstructionInverse S hS i) (reconstructionInverse_smooth S hS i)

def reconstructScalarPacket : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeOrdered 4 0 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 0)).toNativeLinearTransport i η.carrier :=
  (P038.NativeProductTransport.packetFst (originalNativeAtlas S) (fun j => NativeOrdered 4 0 ((OriginalNativeColour S) j)) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 0)).toNativeLinearTransport ((RetainedPacket.alternating S)).toNativeLinearTransport
    i η.carrier).comp (reconstructJointPacket S hS η)

def reconstructAlternatingPacket : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    P038NativePacket.compactPackets (originalNativeAtlas S) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((RetainedPacket.alternating S)).toNativeLinearTransport i η.carrier :=
  (P038.NativeProductTransport.packetSnd (originalNativeAtlas S) (fun j => NativeOrdered 4 0 ((OriginalNativeColour S) j)) (fun j => NativeAlternating 4 2 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 0)).toNativeLinearTransport ((RetainedPacket.alternating S)).toNativeLinearTransport
    i η.carrier).comp (reconstructJointPacket S hS η)


def reconstructSelfDualPacket : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    RetainedPacket.selfDualPackets S hS i η.carrier :=
  (reconstructAlternatingPacket S hS η).codRestrict
    (RetainedPacket.selfDualPackets S hS i η.carrier)
    (fun φ z hz => P038.SelfDualCutoffPacket.field_selfDual (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedHodge.hodgeTwo S hS)
      (RetainedHodge.hodgeLaws S hS) η (reconstructionInverse S hS i)
      (reconstructionInverse_selfDual S hS i) φ z hz)

def reconstructTargetPackets :=
  (reconstructScalarPacket S hS η).prod
    (reconstructSelfDualPacket S hS η)

/-- Actual same-Q original target reconstruction, retaining the Hodge
selfduality proof before entry into the original compact core. -/
def reconstructCoreStage : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    P038.TargetChartCore.Stage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier :=
  (RetainedPacket.targetPacketSynthesis S hS
    i η.carrier η.compact_carrier η.carrier_subset).comp
    (reconstructTargetPackets S hS η)

theorem reconstructCoreStage_readback (φ : SchwartzMap (NativeE 4) (NativeE 12)) (z : (NativeE 4)) :
    P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
      (reconstructCoreStage S hS η φ) z =
    P038CutoffDeckPacket.field (originalNativeAtlas S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (reconstructionTransport S) η (reconstructionInverse S hS i) φ z := by
  rw [show P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
      (reconstructCoreStage S hS η φ) z =
      ((reconstructTargetPackets S hS η φ).1.val z,
       (reconstructTargetPackets S hS η φ).2.val.val z) from
    RetainedPacket.targetPacketSynthesis_readback S hS
      i η.carrier η.compact_carrier η.carrier_subset _ z]
  rfl


#print axioms reconstructSelfDualPacket
#print axioms reconstructCoreStage
#print axioms reconstructCoreStage_readback
end P053.RetainedTargetReconstruction
