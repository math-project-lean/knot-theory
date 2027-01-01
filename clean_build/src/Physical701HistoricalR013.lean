import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import Physical701HistoricalGG02FullCapTruncatedDistance
noncomputable section
set_option autoImplicit false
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem exact013PhysicalFullCapLocalDistance (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      (mu.restrict (actualMeasureOutgoing x d S.completion) = actualOutgoingMeasureOnX x d S.completion nu) ∧
      (mu.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)) ∧
      (mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) = actualRetainedOriginalMeasureOnX x d S gamma) ∧
      ∀ (p : CapFilledCarrier x d n) (U : Set (CapFilledCarrier x d n)), IsOpen U → p∈U →
        ∃ O : Set (CapFilledCarrier x d n), IsOpen O ∧ p∈O ∧ O⊆U ∧ ∃ eps : ℝ, 0<eps ∧ ∀ a∈O,∀ b,
        let X := ambientIntrinsic (𝓡∂ 4) g univ a b
        let Y := ambientIntrinsic (𝓡∂ 4) g U a b
        min X (ENNReal.ofReal eps)=min Y (ENNReal.ofReal eps) ∧ (X<ENNReal.ofReal eps → X=Y) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,mo,mi,mr⟩ :=
    exists_actualTwoCap_metric_measure_same_witness x d n S hS hn k
  exact ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,mo,mi,mr,
    trueOutgoingFullCapLocalDistance x d n hn g phys.2.1 phys.2.2.1⟩
#print axioms exact013PhysicalFullCapLocalDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
