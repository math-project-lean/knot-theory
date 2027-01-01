import P053RetainedOrderedPackets
import P053RawCutoffDeckPacket
import P053RetainedSourcePhysicalFrames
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
namespace P053.RetainedSourceReconstruction
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)

/-- Original compact stage with actual normalized inverse frame and native
finite deck averaging. -/
def reconstructCoreStage : SchwartzMap (NativeE 4) (NativeE 12) →ₗ[ℝ]
    nativeChartStage (RetainedPacket.ordered S 1).toNativeLinearTransport i η.carrier :=
  (RetainedPacket.orderedPacketSynthesis S 1 i η.carrier η.compact_carrier η.carrier_subset).comp
    (RawCutoffDeckPacket.packet (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
      (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j))
      (RetainedPacket.ordered S 1).toNativeLinearTransport
      (P053RawPacket.orderedLaws (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
        (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S) 1)
      (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S)
        (OriginalNativeColour S) (originalNativeAdjoint S) 1)
      η (RetainedFrame.originalPhysicalSourceInverse S hS i)
      (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i))

theorem reconstructCoreStage_readback (φ : SchwartzMap (NativeE 4) (NativeE 12)) :
    (reconstructCoreStage S hS η φ).val.val i =
      P038CutoffDeckPacket.field (originalNativeAtlas S)
        (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j))
        (RetainedPacket.ordered S 1).toNativeLinearTransport η
        (RetainedFrame.originalPhysicalSourceInverse S hS i) φ :=
  RetainedPacket.orderedPacketSynthesis_readback S 1 i η.carrier η.compact_carrier η.carrier_subset _

#print axioms reconstructCoreStage
#print axioms reconstructCoreStage_readback
end P053.RetainedSourceReconstruction
