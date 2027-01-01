import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import GG02Exact013OverlapCompetitors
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
open SourceCapBranchedTopology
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

theorem exact013OverlapQuotientMorphism (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      (∀ E : Set ClosedBall4, MeasurableSet E →
        (n : ℝ≥0∞) * nu E = sigma (capBranchedProjection x d n ⁻¹' E)) ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) = actualOutgoingMeasureOnX x d S.completion nu ∧
      mu.restrict (actualMeasureIncoming x d S.completion) = actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) = actualRetainedOriginalMeasureOnX x d S gamma ∧
      (∀ (cA : outgoingComplementOpen x d) (rA : retainedOriginalComplementOpen x d S.completion gamma)
        (Q : Set (ActualTwoCapComplement x d S.completion)),
        Q ⊆ range (outgoingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) →
        let C := overlapPieceCosts (outgoingComplementInclusion x d S.completion) (actualOutgoingMetricTensor x d n hn g) Q
        let R := overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) Q
        let X := overlapPieceCosts id gX.tensor Q
        C=X ∧ R=X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b)) ∧
      (∀ (cA : incomingComplementOpen) (rA : retainedOriginalComplementOpen x d S.completion gamma)
        (Q : Set (ActualTwoCapComplement x d S.completion)),
        Q ⊆ range (incomingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) →
        let C := overlapPieceCosts (incomingComplementInclusion x d S.completion) (incomingDownstairsTensor x d S hn) Q
        let R := overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) Q
        let X := overlapPieceCosts id gX.tensor Q
        C=X ∧ R=X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,hout,hin,hret⟩ :=
    exists_actualTwoCap_metric_measure_same_witness x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_,hout,hin,hret,?_,?_⟩
  · intro E hE
    obtain ⟨_,_,_,_,_,_,_,_,_,hscale,_⟩ := phys
    have he := congrArg (fun ρ : Measure ClosedBall4 => ρ E) hscale
    change ((n : ℝ≥0∞) • nu) E = (Measure.map (capBranchedProjection x d n) sigma) E at he
    rw [Measure.smul_apply, Measure.map_apply (capBranchedProjection_continuous x d n).measurable hE] at he
    exact he
  · intro cA rA Q hQ
    exact outgoingSameWitnessOverlapCompetitors x d n S gamma cA rA gX
      (actualOutgoingMetricTensor x d n hn g) res.1 res.2.2 Q hQ
  · intro cA rA Q hQ
    exact incomingSameWitnessOverlapCompetitors x d n S gamma cA rA gX
      (incomingDownstairsTensor x d S hn) res.2.1 res.2.2 Q hQ
#print axioms exact013OverlapQuotientMorphism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
