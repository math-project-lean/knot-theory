import OriginalOutgoingPhysicalParameterWindow
import Incoming721HistoricalWindow
import IncomingAxisPunctureDense
import OriginalOutgoingCoverDomainReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u

open KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
open SourceActualIncomingAttachment001 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
theorem originalOutgoingCapBall_open_hasRegular (T:Set (capAttachmentBall x d)) (ot:IsOpen T)
    (q:capAttachmentBall x d) (hq:q∈T) :
    ∃ z∈T,z.val∉sourceCapDivisor x d := by
  let E0:=Subtype.val '' T
  have oE:IsOpen E0 := (capAttachmentBall x d).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ot
  let O:Set ClosedBall4:=Subtype.val ⁻¹' E0
  have oO:IsOpen O:=oE.preimage continuous_subtype_val
  have den:Dense (capPuncturedBallOpen x d:Set ClosedBall4):=by
    have dense := (SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d 1).denseRange.dense_image
      (capBranchedProjection_continuous x d 1) (SourceCapPuncturedDensity.capCoverInclusion_dense x d 1)
    apply dense.mono
    rintro y ⟨z,hz,rfl⟩
    rw [capCoverInclusion_range_eq_projection_complement] at hz
    exact hz
  have bn:q.val∈Metric.closedBall (0:E4) 1:=Metric.ball_subset_closedBall q.property
  have no:O.Nonempty := ⟨⟨q.val,bn⟩,q,hq,rfl⟩
  obtain ⟨y,hy,reg⟩:=(dense_iff_inter_open.mp den) O oO no
  obtain ⟨z,tz,zv⟩:=hy
  exact ⟨z,tz,by change y.val∉sourceCapDivisor x d at reg; rwa [zv]⟩

theorem historicalBothPostedWindows_nonempty (β γ:ℝ) (hb:0<β) (hg:0<γ) :
    let VC:=historicalIncomingParameterWindow x d β γ
    let VO:=historicalOutgoingParameterWindow x d β γ
    (incomingComplementInclusion x d G '' (Subtype.val ⁻¹' VC)).Nonempty ∧
    (outgoingComplementInclusion x d G '' (Subtype.val ⁻¹' VO)).Nonempty := by
  let a:=min (min β γ) (capAttachmentWidth x d)
  have ap:0<a:=lt_min (lt_min hb hg) (capAttachmentWidth_pos x d)
  let t:capAttachmentTimeOpen x d:=⟨a/2,by exact half_pos ap,by exact (half_lt_self ap).trans_le (min_le_right _ _)⟩
  let p:UnitS3 × capAttachmentTimeOpen x d:=(d.representative 1,t)
  have bt:p.2.val<min β γ:=(half_lt_self ap).trans_le (min_le_left _ _)
  obtain ⟨q,hq,hreg⟩:=originalIncoming_open_hasRegularPoint _ (historicalIncomingParameterWindow_open x d β γ)
    (incomingAttachmentCapPoint x d p) (historicalIncoming_postedWindow_mem x d β γ p bt)
  obtain ⟨r,hr,rreg⟩:=originalOutgoingCapBall_open_hasRegular x d _ (historicalOutgoingParameterWindow_open x d β γ)
    (capAttachmentCapPoint x d p) (historicalOutgoing_postedWindow_mem x d β γ p bt)
  refine ⟨⟨_,⟨q,hreg⟩,hq,rfl⟩,⟨_,⟨r,rreg⟩,hr,rfl⟩⟩
#print axioms originalOutgoingCapBall_open_hasRegular
#print axioms historicalBothPostedWindows_nonempty
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
