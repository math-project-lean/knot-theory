import Incoming787GivenPathCosts
import GivenFullCapCurveRecognition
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



open SourceActualIncomingNativeCapGauge001
theorem incoming787_given_upstairs_to_retained_C1 (hn : 0<n) (β : ℝ)
    (c : ℝ → incomingComplementOpen)
    (r : ℝ → retainedOriginalComplementOpen x d S.completion β)
    (post : ∀ t,incomingComplementInclusion x d S.completion (actualIncomingNativeCapProjection n (c t))=
      retainedOriginalComplementInclusion x d S.completion β (r t)) (t : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ c) t →
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 r t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hc
  have hc' : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t := by
    have eqv : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ c) Set.univ t ↔
        ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c Set.univ t :=
      ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff c Set.univ t
    exact contMDiffWithinAt_univ.mp (eqv.mp hc.contMDiffWithinAt)
  let o := actualIncomingNativeCapProjection n ∘ c
  have ho : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 o t :=
    ((Incoming715.actual_cover_contMDiffAt hn (c t)).of_le (by simp)).comp t hc'
  let eC := incomingPieceDiffeomorph x d S.completion (o 0)
  let eR := retainedPieceDiffeomorph x d S.completion β (r 0)
  apply originalPostedCurve_regularity eC eR
    (incomingPieceDiffeomorph_mem_source x d S.completion (o 0))
    (retainedPieceDiffeomorph_mem_source x d S.completion β (r 0)) o r _ t ho
  intro s
  rw [show eC (o s)=incomingComplementInclusion x d S.completion (o s) from incomingPieceDiffeomorph_apply x d S.completion (o 0) (o s),
    show eR (r s)=retainedOriginalComplementInclusion x d S.completion β (r s) from retainedPieceDiffeomorph_apply x d S.completion β (r 0) (r s)]
  exact post s
#print axioms incoming787_given_upstairs_to_retained_C1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
