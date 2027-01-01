import GP041071PhysicalOrientationSeamsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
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
variable (P : GP031044Record.GP01Data x d G)
local notation "pieceQ" => collarQuotient (actualTwoCapOverlap x d G)

include P in
theorem piecePositive_eq_of_same_quotient (a b : Piece x d G) (h : pieceQ a = pieceQ b)
    (w : Fin 4 → V4) : piecePositive x d G a w ↔ piecePositive x d G b w := by
  let := G.ambientCharts; let := G.ambientManifold
  rcases a with (a|a)|a <;> rcases b with (b|b)|b
  · have h' : Sum.inl a = (Sum.inl b : actualTwoCapPieces x d) :=
      leftInclusion_injective (actualTwoCapOverlap x d G) h
    have he := Sum.inl.inj h'
    subst b
    rfl
  · exact False.elim ((distinct_cap_images x d G a b) h)
  · obtain ⟨u,rfl,rfl⟩ := (outgoing_original_incidence x d G P a b).mp h
    exact outgoingPositive_agree x d G P u w
  · exact False.elim ((distinct_cap_images x d G b a) h.symm)
  · have h' : Sum.inr a = (Sum.inr b : actualTwoCapPieces x d) :=
      leftInclusion_injective (actualTwoCapOverlap x d G) h
    have he := Sum.inr.inj h'
    subst b
    rfl
  · obtain ⟨u,rfl,rfl⟩ := (incoming_original_incidence x d G P a b).mp h
    exact incomingPositive_agree x d G P u w
  · obtain ⟨u,rfl,rfl⟩ := (outgoing_original_incidence x d G P b a).mp h.symm
    exact (outgoingPositive_agree x d G P u w).symm
  · obtain ⟨u,rfl,rfl⟩ := (incoming_original_incidence x d G P b a).mp h.symm
    exact (incomingPositive_agree x d G P u w).symm
  · have h' : a = b := rightInclusion_injective (actualTwoCapOverlap x d G) h
    subst b
    rfl

/-- The positive frame ray on the literal ordinary quotient. Its readbacks
are proved on all three pieces, so it is independent of the representative. -/
def positiveQuotientFrame (q : ActualTwoCapAttachment x d G) (w : Fin 4 → V4) : Prop :=
  piecePositive x d G (collarRepresentative (actualTwoCapOverlap x d G) q) w

include P in
theorem positiveQuotientFrame_piece (a : Piece x d G) (w : Fin 4 → V4) :
    positiveQuotientFrame x d G (pieceQ a) w ↔ piecePositive x d G a w :=
  piecePositive_eq_of_same_quotient x d G P _ _ (collarRepresentative_spec _ _) w

#print axioms positiveQuotientFrame_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
