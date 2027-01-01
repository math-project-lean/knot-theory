import NativePiece
import TransportTravels
noncomputable section
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open NativeFiniteJets NativeSobolevCompletion
open scoped RealInnerProductSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
variable (A : OriginalNativeAnalyticChannel)
  (B : NativeAdjointLaws A.atlas A.atlasLaws A.colour A.adjoint)

abbrev sourceForm := globalFiniteJetPreInner (R := A.ordered 1) A.atlasLaws
  A.connection A.metric A.reference_smooth A.lc_smooth A.actual_first_covariant 0 A.measure

abbrev targetForm := globalExteriorFiniteJetPreInner A.atlasLaws A.connection A.metric
  A.reference_smooth A.lc_smooth A.actual_first_covariant 0 A.measure
  (A.ordered 0) A.alternating2 (A.ordered 2) A.hodge

theorem source_read (a b : A.SourceCore) :
    ⟪(piece A B).J ((piece A B).src a), (piece A B).J ((piece A B).src b)⟫_ℝ =
      (sourceForm A).inner a b := by
  exact ((sourceCompletionTransport A 0).inner_map_map
    (coreInsertion (sourceForm A) a) (coreInsertion (sourceForm A) b)).trans
      (coreInsertion_inner (sourceForm A) a b)

theorem target_read (a b : A.TargetCore) :
    ⟪(piece A B).tgt a, (piece A B).tgt b⟫_ℝ = (targetForm A).inner a b := by
  exact ((targetCompletionTransport A 0).inner_map_map
    (coreInsertion (targetForm A) a) (coreInsertion (targetForm A) b)).trans
      (coreInsertion_inner (targetForm A) a b)

#print axioms source_read
#print axioms target_read
end Knot036.NativeGraph
end
