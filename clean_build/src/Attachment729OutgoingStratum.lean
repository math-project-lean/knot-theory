import ExactR013Outgoing727ActualAxisNull
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

theorem attachment729_outgoing_divisor_mass (nu : Measure ClosedBall4)
    (hnu : nu ((capPuncturedBallOpen x d : Set ClosedBall4)ᶜ)=0) :
    actualOutgoingMeasureOnX x d S.completion nu
      (actualTwoCapDivisor x d S.completion)=0 := by
  rw [actualOutgoingMeasureOnX_apply]
  apply measure_mono_null _ hnu
  rintro _ ⟨a,ha,rfl⟩
  simpa [capPuncturedBallOpen, outgoingAttachmentClosedPoint] using
    (actualTwoCapDivisor_outgoing_readback x d S.completion a).mp ha

theorem attachment729_outgoing_restriction_null
    (mu : Measure (ActualTwoCapAttachment x d S.completion)) (nu : Measure ClosedBall4)
    (hmu : mu.restrict (actualMeasureOutgoing x d S.completion)=
      actualOutgoingMeasureOnX x d S.completion nu)
    (hnu : nu ((capPuncturedBallOpen x d : Set ClosedBall4)ᶜ)=0) :
    mu (actualTwoCapDivisor x d S.completion ∩
      actualMeasureOutgoing x d S.completion)=0 := by
  rw [← Measure.restrict_apply' (actualMeasureOutgoing_open x d S.completion).measurableSet,
    hmu]
  exact attachment729_outgoing_divisor_mass x d n S nu hnu

#print axioms attachment729_outgoing_divisor_mass
#print axioms attachment729_outgoing_restriction_null
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
