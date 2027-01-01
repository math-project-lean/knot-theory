import OriginalR013BothContinuousAttachmentTraces
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
set_option backward.isDefEq.respectTransparency false
open SourceActualTwoCapDivisor001 SourceActualIncomingAttachment001
open SourceActualSeifertCap
def originalFilledIncomingAttachmentPoint (G:Completion.Geometry d.disk) :
    incomingCapBall → ActualTwoCapAttachment x d G := leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr
def originalFilledOutgoingAttachmentPoint (G:Completion.Geometry d.disk) :
    capAttachmentBall x d → ActualTwoCapAttachment x d G := leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl

@[instance_reducible] def originalTopOfCheckedHausdorff {B:Type*} {t:TopologicalSpace B} (_h:@T2Space B t) : TopologicalSpace B := t
@[instance_reducible] def originalNativeFilledAttachmentTopology (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalTopOfCheckedHausdorff (actualTwoCapAttachment_t2Space x d G)
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

theorem filledIncomingAttachmentPoint_open (G:Completion.Geometry d.disk) :
    IsOpenEmbedding (originalFilledIncomingAttachmentPoint x d G) :=
  (leftInclusion_isOpenEmbedding _).comp IsOpenEmbedding.inr

theorem filledOutgoingAttachmentPoint_open (G:Completion.Geometry d.disk) :
    IsOpenEmbedding (originalFilledOutgoingAttachmentPoint x d G) :=
  (leftInclusion_isOpenEmbedding _).comp IsOpenEmbedding.inl

theorem filledIncomingCompletion_regularFibre (G:Completion.Geometry d.disk)
    (y:incomingCapBall) (z:ActualTwoCapComplement x d G) (eq:originalFilledIncomingAttachmentPoint x d G y=z.val) :
    ∃r:incomingComplementOpen,r.val=y ∧ incomingComplementInclusion x d G r=z := by
  have off:y∉incomingCapDivisor:=by
    intro h
    apply z.property
    rw [←eq]
    exact (actualTwoCapDivisor_incoming_readback x d G y).mpr h
  exact ⟨⟨y,off⟩,rfl,Subtype.ext eq⟩

theorem filledOutgoingCompletion_regularFibre (G:Completion.Geometry d.disk)
    (y:capAttachmentBall x d) (z:ActualTwoCapComplement x d G) (eq:originalFilledOutgoingAttachmentPoint x d G y=z.val) :
    ∃r:outgoingComplementOpen x d,r.val=y ∧ outgoingComplementInclusion x d G r=z := by
  have off:y.val∉sourceCapDivisor x d:=by
    intro h
    apply z.property
    rw [←eq]
    exact (actualTwoCapDivisor_outgoing_readback x d G y).mpr h
  exact ⟨⟨y,off⟩,rfl,Subtype.ext eq⟩
#print axioms filledIncomingCompletion_regularFibre
#print axioms filledOutgoingCompletion_regularFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
