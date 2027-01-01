import Attachment733WholeSupport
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

theorem exactR013Attachment733_sameWitness_fullSupport
    (hS : S.GeometryConditions) (hn : 0 < n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nuOut : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4) (gamma : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      (ActualOutgoingPhysicalTuple x d n S hn k g sigma nuOut W V ∧
      0 < gamma ∧ gamma < capAttachmentWidth x d ∧
      gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) =
        actualOutgoingMeasureOnX x d S.completion nuOut ∧
      mu.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) =
        actualRetainedOriginalMeasureOnX x d S gamma ) ∧
      mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureOutgoing x d S.completion)=0 ∧
      mu (actualTwoCapDivisor x d S.completion ∩ actualMeasureIncoming x d S.completion)=0 ∧
      mu (actualTwoCapDivisor x d S.completion ∩
        (actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion))=0 ∧
      mu (actualTwoCapDivisor x d S.completion)=0 ∧ Measure.IsOpenPosMeasure mu ∧ Measure.IsOpenPosMeasure sigma ∧ Measure.IsOpenPosMeasure nuOut := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nuOut,W,V,gamma,gX,mu,h,ho,hi,hcaps,hwhole⟩ :=
    exactR013Attachment729_sameWitness_wholeDivisorNull x d n S hS hn k
  have np := exactR013Outgoing733_nu_open_pos x d n S hn k g sigma nuOut W V h.1
  refine ⟨g,sigma,nuOut,W,V,gamma,gX,mu,h,ho,hi,hcaps,hwhole,?_,?_,?_⟩
  · constructor
    intro U hU hne
    exact ne_of_gt (attachment733_whole_open_positive x d n S hS hn gamma h.2.1 nuOut np mu
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 U hU hne)
  · constructor
    intro U hU hne
    exact ne_of_gt (exactR013Outgoing733_sigma_open_pos x d n S hn k g sigma nuOut W V h.1 U hU hne)
  · constructor
    intro U hU hne
    exact ne_of_gt (np U hU hne)
#print axioms exactR013Attachment733_sameWitness_fullSupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
