import Original829InverseRestriction

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing SourceActualIncomingAttachment001

def outgoing829_physical_ordinary_projection (z : ActualOutgoingFilledSeam x d n) : capAttachmentBall x d :=
  ⟨(capBranchedProjection x d n z.val.2).val,by rw [z.property]; exact (capAttachmentCapPoint x d z.val.1).property⟩

theorem outgoing829_physical_projection_readback (z : ActualOutgoingFilledSeam x d n) :
    outgoing829_physical_ordinary_projection x d n z=capAttachmentCapPoint x d z.val.1 :=
  Subtype.ext z.property

theorem outgoing829_full_attachment_readback (G : Completion.Geometry d.disk) (z : ActualOutgoingFilledSeam x d n) :
    leftInclusion (actualTwoCapOverlap x d G) (.inl (outgoing829_physical_ordinary_projection x d n z))=
      rightInclusion (actualTwoCapOverlap x d G) (capAttachmentOriginalPoint x d G z.val.1) := by
  rw [outgoing829_physical_projection_readback]
  exact actualTwoCapAttachment_outgoing_identification x d G z.val.1

theorem incoming829_full_attachment_readback (G : Completion.Geometry d.disk) (z : IncomingNativeFilledSeam x d n) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n z)))=
      rightInclusion (actualTwoCapOverlap x d G) (incomingAttachmentOriginalPoint x d G z.val.1) := by
  rw [incoming773LiftPoint_projection]
  exact actualTwoCapAttachment_incoming_identification x d G z.val.1

theorem outgoing829_regular_retained_readback (G : Completion.Geometry d.disk) (β : ℝ)
    (z : ActualOutgoingFilledSeam x d n) (hz : z.val.2∉range (capBranchInclusion x d n)) (below : z.val.1.2.val<β) :
    leftInclusion (actualTwoCapOverlap x d G) (.inl (outgoing829_physical_ordinary_projection x d n z))=
      (retainedOriginalComplementInclusion x d G β (outgoing755_retainedPoint x d G n β z hz below)).val := by
  exact outgoing829_full_attachment_readback x d n G z

theorem incoming829_regular_retained_readback (G : Completion.Geometry d.disk) (β : ℝ)
    (z : IncomingNativeFilledSeam x d n) (hz : z.val.2≠0) (below : z.val.1.2.val<β) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n z)))=
      (retainedOriginalComplementInclusion x d G β (incoming755_retainedPoint x d G n β z hz below)).val := by
  exact incoming829_full_attachment_readback x d n G z
#print axioms outgoing829_regular_retained_readback
#print axioms incoming829_regular_retained_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
