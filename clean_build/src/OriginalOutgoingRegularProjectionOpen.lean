import OriginalOutgoingOrdinaryCover
import GG02OriginalProjectionQuotient
import GG02OriginalFullProjectionFibers
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered SourceActualBallSmoothInclusion SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261110
open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement SourceActualCapAttachment

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledDeckSmooth SourceCapProjectionMatchingNeighborhood
theorem originalOutgoingProjection_openMap
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    IsOpenMap (capBranchedProjection x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let pr:=capBranchedProjection x d n
  let D:=capFilledPositiveDeck x d n
  intro U ou
  apply (originalCapProjection_isQuotientMap x d n hn).isOpen_preimage.mp
  have sat : pr ⁻¹' (pr '' U)=⋃ j:Fin n,(D^[j.val]) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨b,hb,e⟩
      obtain ⟨j,hj⟩:=(originalFullCapProjection_fiber_iff_orbit x d n hn b z).mp e
      exact mem_iUnion.mpr ⟨j,by change (capFilledPositiveDeck x d n)^[j.val] z∈U; rwa [←hj]⟩
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact ⟨(D^[j.val]) z,hj,(originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mpr ⟨j,rfl⟩⟩
  change IsOpen (pr ⁻¹' (pr '' U))
  rw [sat]
  exact isOpen_iUnion (fun j=>ou.preimage ((capFilledPositiveDeck_smooth x d n hn).continuous.iterate j.val))

theorem originalOutgoingOrdinaryProjection_openMap
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    IsOpenMap (originalOutgoingOrdinaryProjection x d n) := by
  let du:=originalOutgoingOrdinaryUpstairsOpen x d n
  let incl:=actualOutgoingClosedBallPoint x d
  let pi:=capBranchedProjection x d n
  let dn:=originalOutgoingOrdinaryProjection x d n
  have ei:IsOpenEmbedding incl:=(outgoingAttachmentClosedPoint_isOpenEmbedding x d).comp
    (outgoingComplementOpen x d).isOpen.isOpenEmbedding_subtypeVal
  intro U ou
  have eq:incl '' (dn '' U) = pi '' ((Subtype.val : du→CapFilledCarrier x d n) '' U) := by
    rw [image_image,image_image]
    rfl
  have op:IsOpen (incl '' (dn '' U)):=eq ▸ (originalOutgoingProjection_openMap x d n hn _ (du.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ou))
  have pre:=op.preimage ei.continuous
  rwa [preimage_image_eq _ ei.injective] at pre

theorem originalOutgoingOrdinaryProjection_surjective
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) :
    Surjective (originalOutgoingOrdinaryProjection x d n) := by
  intro q
  obtain ⟨a,ha⟩:=capBranchedProjection_surjective x d n (actualOutgoingClosedBallPoint x d q)
  have punct:a∈range (capCoverInclusion x d n):=by
    rw [capCoverInclusion_range_eq_projection_complement]
    change (capBranchedProjection x d n a).val∉sourceCapDivisor x d
    rw [ha]
    exact q.property
  have nm:‖(capBranchedProjection x d n a).val‖<1:=by
    rw [ha]
    have h:q.val.val∈Metric.ball (0:E4) 1:=q.val.property
    change ‖q.val.val‖<1
    simpa only [Metric.mem_ball,dist_zero_right] using h
  refine ⟨⟨a,punct,nm⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : ClosedBall4=>z.val) ha
#print axioms originalOutgoingProjection_openMap
#print axioms originalOutgoingOrdinaryProjection_openMap
#print axioms originalOutgoingOrdinaryProjection_surjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
