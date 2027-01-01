import P053RetainedSourceReconstructionGraph
import P053RetainedSourceGlobalNorm
import GeometryReconstructionBoundTransfer
import P053ChartNormComposition

/-! The actual retained inverse-frame/deck packet is bounded from the
original Euclidean Hm test completion into the original physical Hm.
All bounds are derived from finite coefficients and the original norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedSourceLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
  (δ : NativeCutoff (originalNativeAtlas S) i η.carrier) (m : ℕ)

include δ in
 theorem reconstruction_global_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : SchwartzGraphCore 4 12 m,
    ‖coreInsertion (E29RetainedI13.orderedForm S hS 1 m)
      (RetainedSourceReconstruction.reconstructCoreStage S hS η φ).val‖ ≤
        B * ‖(φ : SchwartzGraphCompletion 4 12 m)‖ := by
  exact ChartNormComposition.reconstruction
    (RetainedSourceReconstruction.reconstructCoreStage S hS η)
    (rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m)
    (physicalInsertion S hS i η.carrier δ m)
    (fun s => coreInsertion (E29RetainedI13.orderedForm S hS 1 m) s.val)
    (RawCutoffDeckPacket.graph (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j))
    (RetainedPacket.ordered S 1).toNativeLinearTransport
    (P053RawPacket.orderedLaws (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
      (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S) 1)
    (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S)
      (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    η (RetainedFrame.originalPhysicalSourceInverse S hS i)
    (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i) (fixedCoordinates S hS i) m)
    (fun φ : SchwartzGraphCore 4 12 m => ‖(φ : SchwartzGraphCompletion 4 12 m)‖)
    1 (by norm_num)
    (raw_two_sided S hS i η.carrier η.compact_carrier η.carrier_subset δ m)
    (fun s => (physicalInsertion_global_norm S hS i η.carrier
      η.compact_carrier η.carrier_subset δ m s).symm.le.trans_eq (one_mul _).symm)
    (reconstructCoreStage_graph S hS η m)
    (RawCutoffDeckPacket.graph_bound (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (fun j => NativeOrdered 4 1 ((OriginalNativeColour S) j))
    (RetainedPacket.ordered S 1).toNativeLinearTransport
    (P053RawPacket.orderedLaws (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
      (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S) 1)
    (P053RawPacket.ordered_overlap_smooth (originalNativeAtlas S)
      (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    η (RetainedFrame.originalPhysicalSourceInverse S hS i)
    (RetainedFrame.originalPhysicalSourceInverse_smooth S hS i) (fixedCoordinates S hS i) m)

def reconstructGlobalCore : SchwartzGraphCore 4 12 m →ₗ[ℝ]
    completedCore (E29RetainedI13.orderedForm S hS 1 m) :=
  (coreInsertion (E29RetainedI13.orderedForm S hS 1 m)).comp
    ((Stage S i η.carrier).subtype.comp
      (RetainedSourceReconstruction.reconstructCoreStage S hS η))

/-- Extension of exactly that original core packet map. -/
def reconstructGlobal : SchwartzGraphCompletion 4 12 m →L[ℝ]
    completedCore (E29RetainedI13.orderedForm S hS 1 m) :=
  P038.OriginalReconstructionExtension.complete (reconstructGlobalCore S hS η m)

include δ in
 theorem reconstructGlobal_core (φ : SchwartzGraphCore 4 12 m) :
    reconstructGlobal S hS η m (φ : SchwartzGraphCompletion 4 12 m) =
      coreInsertion (E29RetainedI13.orderedForm S hS 1 m)
        (RetainedSourceReconstruction.reconstructCoreStage S hS η φ).val := by
  have h := reconstruction_global_bound S hS η δ m
  exact P038.OriginalReconstructionExtension.complete_core
    (reconstructGlobalCore S hS η m) h.choose h.choose_spec.2 φ

#print axioms reconstruction_global_bound
#print axioms reconstructGlobal_core
end P053.RetainedSourceLocalized
