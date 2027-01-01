import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalQuotientAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OrdinarySmoothGroupoid
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)

theorem outgoing_original_incidence (p : capAttachmentBall x d) (q : capAttachmentOriginalPiece x d G) :
    outgoingInclusion x d G p = rightInclusion (actualTwoCapOverlap x d G) q ↔
    ∃ u : actualOutgoingCapBand x d, u.val = p ∧ (P.outgoing u).val = q := by
  change leftInclusion _ (Sum.inl p) = rightInclusion _ q ↔ _
  rw [left_right_eq_iff]
  constructor
  · rintro ⟨hp,hq⟩
    let u : actualOutgoingCapBand x d := ⟨p,(P.outgoing_source p).mp hp⟩
    exact ⟨u,rfl,(P.outgoing_forward u).trans hq⟩
  · rintro ⟨u,rfl,hu⟩
    exact ⟨(P.outgoing_source u.val).mpr u.property,(P.outgoing_forward u).symm.trans hu⟩

theorem incoming_original_incidence (p : incomingCapBall) (q : capAttachmentOriginalPiece x d G) :
    incomingInclusion x d G p = rightInclusion (actualTwoCapOverlap x d G) q ↔
    ∃ u : actualIncomingCapBand x d, u.val = p ∧ (P.incoming u).val = q := by
  change leftInclusion _ (Sum.inr p) = rightInclusion _ q ↔ _
  rw [left_right_eq_iff]
  constructor
  · rintro ⟨hp,hq⟩
    let u : actualIncomingCapBand x d := ⟨p,(P.incoming_source p).mp hp⟩
    exact ⟨u,rfl,(P.incoming_forward u).trans hq⟩
  · rintro ⟨u,rfl,hu⟩
    exact ⟨(P.incoming_source u.val).mpr u.property,(P.incoming_forward u).symm.trans hu⟩

theorem distinct_cap_images (p : capAttachmentBall x d) (q : incomingCapBall) :
    outgoingInclusion x d G p ≠ incomingInclusion x d G q := by
  intro h
  have he := leftInclusion_injective (actualTwoCapOverlap x d G) h
  cases he

include P in
theorem ordinaryAtlas_allTransitions (a b : Piece x d G) :
    ContDiffOn ℝ ∞ ((actualPieceChart x d G a).symm.trans (actualPieceChart x d G b))
      ((actualPieceChart x d G a).symm.trans (actualPieceChart x d G b)).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let F := outgoingInclusion_open x d G
  let H := incomingInclusion_open x d G
  let J := rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)
  rcases a with (a|a)|a <;> rcases b with (b|b)|b
  · exact samePieceTransition_smooth F a b
  · exact disjointPiecesTransition_smooth F H a b (distinct_cap_images x d G)
  · exact identifiedPiecesTransition_forward_smooth F J a b _ _ P.outgoing
      (outgoing_original_incidence x d G P)
  · exact disjointPiecesTransition_smooth H F a b (fun q p => Ne.symm (distinct_cap_images x d G p q))
  · exact samePieceTransition_smooth H a b
  · exact identifiedPiecesTransition_forward_smooth H J a b _ _ P.incoming
      (incoming_original_incidence x d G P)
  · exact identifiedPiecesTransition_backward_smooth F J b a _ _ P.outgoing
      (outgoing_original_incidence x d G P)
  · exact identifiedPiecesTransition_backward_smooth H J b a _ _ P.incoming
      (incoming_original_incidence x d G P)
  · exact samePieceTransition_smooth J a b

include P in
def actualOrdinaryIsManifold :
    letI := actualPieceChartedSpace x d G
    IsManifold 𝓘(ℝ,V4) ∞ (ActualTwoCapAttachment x d G) := by
  letI := actualPieceChartedSpace x d G
  letI : HasGroupoid (ActualTwoCapAttachment x d G) (contDiffGroupoid ∞ 𝓘(ℝ,V4)) := by
    refine ⟨?_⟩
    intro e f he hf
    obtain ⟨a,rfl⟩ := he
    obtain ⟨b,rfl⟩ := hf
    apply mem_smoothGroupoid_of_euclidean
    · exact ordinaryAtlas_allTransitions x d G P a b
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
      exact ordinaryAtlas_allTransitions x d G P b a
  exact IsManifold.mk' _ _ _

#print axioms actualOrdinaryIsManifold
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
