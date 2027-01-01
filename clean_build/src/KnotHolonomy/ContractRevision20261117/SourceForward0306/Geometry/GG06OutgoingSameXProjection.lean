import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingFullQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalQuotientAtlas
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceCapFullDiskTransition GP02
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (G : Completion.Geometry d.disk)
def outgoingFullPiece : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨(fun z => (capBranchedProjection x d n z).val) ⁻¹' (capAttachmentBall x d : Set E4),
    (capAttachmentBall x d).isOpen.preimage (continuous_subtype_val.comp (capBranchedProjection_continuous x d n))⟩
def outgoingPieceProj (r : outgoingFullPiece x d n) : capAttachmentBall x d :=
  ⟨(capBranchedProjection x d n r.val).val,r.property⟩
def outgoingSameXProj (r : outgoingFullPiece x d n) : ActualTwoCapAttachment x d G :=
  outgoingInclusion x d G (outgoingPieceProj x d n r)
theorem outgoingSameX_continuous : Continuous (outgoingSameXProj x d n G) :=
  (outgoingInclusion_open x d G).continuous.comp
    ((continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)).subtype_mk _)
theorem outgoingPieceProj_onto : Surjective (outgoingPieceProj x d n) := by
  intro q
  let b : ClosedBall4 := ⟨q.val,Metric.ball_subset_closedBall q.property⟩
  obtain ⟨r,hr⟩ := outgoingProjection_onto x d n b
  have eq := congrArg Subtype.val hr
  refine ⟨⟨r,?_⟩,Subtype.ext eq⟩
  change (capBranchedProjection x d n r).val ∈ (capAttachmentBall x d : Set E4)
  rw [eq]; exact q.property
theorem outgoingSameX_range : range (outgoingSameXProj x d n G) = range (outgoingInclusion x d G) := by
  change range (outgoingInclusion x d G ∘ outgoingPieceProj x d n) = _
  rw [range_comp,(outgoingPieceProj_onto x d n).range_eq,image_univ]
include hn in
theorem outgoingSameX_fibres (r s : outgoingFullPiece x d n) :
    outgoingSameXProj x d n G r = outgoingSameXProj x d n G s ↔
      ∃ k < n,(capFilledPositiveDeck x d n)^[k] r.val = s.val := by
  rw [←outgoingProjection_fibres x d n hn]
  constructor
  · intro eq
    exact Subtype.ext (congrArg (fun q : capAttachmentBall x d => q.val) ((outgoingInclusion_open x d G).injective eq))
  · intro eq
    exact congrArg (outgoingInclusion x d G) (Subtype.ext (congrArg (fun q : ClosedBall4 => q.val) eq))
#print axioms outgoingSameX_fibres
#print axioms outgoingSameX_range
#print axioms outgoingSameX_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
