import P053RetainedSourceReconstruction
import P053RetainedSourceMatrices
import P053RawCutoffDeckBound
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
namespace P053.RetainedSourceLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
/-- The norm comparison uses the unchanged Euclidean graph insertion of
this same deck-averaged physical packet. -/
theorem reconstructCoreStage_schwartz (φ : SchwartzMap (NativeE 4) (NativeE 12)) :
    P038.RawChartCore.schwartz (RetainedPacket.ordered S 1) i η.carrier η.compact_carrier η.carrier_subset (fixedCoordinates S hS i)
      (RetainedSourceReconstruction.reconstructCoreStage S hS η φ) =
      RawCutoffDeckPacket.schwartz (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 1)).toNativeLinearTransport (P053RawPacket.orderedLaws (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S) 1) (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) η (RetainedFrame.originalPhysicalSourceInverse S hS i) (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i) (fixedCoordinates S hS i) φ := by
  apply SchwartzMap.ext
  intro z
  change (fixedCoordinates S hS i) ((RetainedSourceReconstruction.reconstructCoreStage S hS η φ).val.val i z) =
    (fixedCoordinates S hS i) (P038CutoffDeckPacket.field (originalNativeAtlas S) (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 1)).toNativeLinearTransport η (RetainedFrame.originalPhysicalSourceInverse S hS i) φ z)
  exact congrArg (fixedCoordinates S hS i) (congrFun
    (RetainedSourceReconstruction.reconstructCoreStage_readback S hS η φ) z)

theorem reconstructCoreStage_graph (m : ℕ) (φ : SchwartzGraphCore 4 12 m) :
    rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m
      (RetainedSourceReconstruction.reconstructCoreStage S hS η φ) =
      RawCutoffDeckPacket.graph (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j)) ((RetainedPacket.ordered S 1)).toNativeLinearTransport (P053RawPacket.orderedLaws (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S) 1) (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) η (RetainedFrame.originalPhysicalSourceInverse S hS i) (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i) (fixedCoordinates S hS i) m φ :=
  congrArg (fun f : SchwartzMap (NativeE 4) (NativeE 12) =>
    ((show SchwartzGraphCore 4 12 m from f) : SchwartzGraphCompletion 4 12 m))
    (reconstructCoreStage_schwartz S hS η φ)


#print axioms reconstructCoreStage_graph
end P053.RetainedSourceLocalized
