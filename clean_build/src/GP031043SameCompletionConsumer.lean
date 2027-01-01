import GP031043ActualOverlapV2
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Consumer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 Completion
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
universe u

theorem same_original_completion_overlap_readback
 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
 (S : ASDSetup.Raw.{u} d.disk n x.omega) :
 let G := S.completion
 letI := G.ambientCharts; letI := G.ambientManifold
 (∀q : GP031042Band.actualIncomingCapBand x d,
   (GP031043OverlapV2.physicalIncomingOverlapDiffeomorph x d G q).val = actualTwoCapOverlap x d G (Sum.inr q.val)) ∧
 (∀q : GP031043Outgoing.actualOutgoingCapBand x d,
   (GP031043OverlapV2.physicalOutgoingOverlapDiffeomorph x d G q).val = actualTwoCapOverlap x d G (Sum.inl q.val)) ∧
 (∀r : actualOriginalSideBand x d G false,
   Sum.inr ((GP031043OverlapV2.physicalIncomingOverlapDiffeomorph x d G).symm r).val = (actualTwoCapOverlap x d G).symm r.val) ∧
 (∀r : actualOriginalSideBand x d G true,
   Sum.inl ((GP031043OverlapV2.physicalOutgoingOverlapDiffeomorph x d G).symm r).val = (actualTwoCapOverlap x d G).symm r.val) := by
 exact ⟨GP031043OverlapV2.physicalIncomingOverlap_forward x d S.completion,
   GP031043OverlapV2.physicalOutgoingOverlap_forward x d S.completion,
   GP031043OverlapV2.physicalIncomingOverlap_inverse x d S.completion,
   GP031043OverlapV2.physicalOutgoingOverlap_inverse x d S.completion⟩
#print axioms same_original_completion_overlap_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalOutgoingOverlapDiffeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalOutgoingOverlap_source_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalOutgoingOverlap_forward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalOutgoingOverlap_inverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalIncomingOverlapDiffeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalIncomingOverlap_source_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalIncomingOverlap_forward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2.physicalIncomingOverlap_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Consumer
