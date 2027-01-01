import HistoricalActualSignedPostingV2
import ExactR013BothSlotConsumerCallsite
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

open GG01 GG25Canonical ASDNormalConventions
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem outgoing755_actual_R013_posted_cost_receiver (hn : 0<n) (hS : S.GeometryConditions)
    (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    (c0 : outgoingComplementOpen x d) (r0 : retainedOriginalComplementOpen x d S.completion β)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      let B : Set U := {v | v.val.val.1.2.val < β}
      let F := restricted755_homeomorph E B
      ∃ cap : (E ⁻¹' B) → outgoingComplementOpen x d,
      ∃ ret : B → retainedOriginalComplementOpen x d S.completion β,
        (∀ q,outgoingComplementInclusion x d S.completion (cap q)=
          retainedOriginalComplementInclusion x d S.completion β (ret (F q))) ∧
        BothPostedCurveCosts (actualOutgoingMetricTensor x d n hn g) (actualRetainedMetricTensor x d n S β) F cap ret ∧
        let D := range (outgoingComplementInclusion x d S.completion ∘ cap)
        D ⊆ range (outgoingComplementInclusion x d S.completion) ∩
          range (retainedOriginalComplementInclusion x d S.completion β) ∧
        overlapPieceCosts (outgoingComplementInclusion x d S.completion) (actualOutgoingMetricTensor x d n hn g) D =
          overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion β)
            (actualRetainedMetricTensor x d n S β) D := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro gX res
  obtain ⟨r,hr,U,hu,E,cap,ret,_,post⟩ := outgoing755_actual_signed_posting x d n S hn hS pos β p a ha hp
  exact ⟨r,hr,U,hu,E,cap,ret,post,
    (originalOutgoing728_atomicPosting_receiver x d n S hn β c0 r0 g _ cap ret post gX res)⟩

theorem incoming755_actual_R013_posted_cost_receiver (hn : 0<n) (hS : S.GeometryConditions)
    (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion false))
    (c0 : incomingComplementOpen) (r0 : retainedOriginalComplementOpen x d S.completion β)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      let B : Set U := {v | v.val.val.1.2.val < β}
      let F := restricted755_homeomorph E B
      ∃ cap : (E ⁻¹' B) → incomingComplementOpen,
      ∃ ret : B → retainedOriginalComplementOpen x d S.completion β,
        (∀ q,incomingComplementInclusion x d S.completion (cap q)=
          retainedOriginalComplementInclusion x d S.completion β (ret (F q))) ∧
        BothPostedCurveCosts (incomingDownstairsTensor x d S hn) (actualRetainedMetricTensor x d n S β) F cap ret ∧
        let D := range (incomingComplementInclusion x d S.completion ∘ cap)
        D ⊆ range (incomingComplementInclusion x d S.completion) ∩
          range (retainedOriginalComplementInclusion x d S.completion β) ∧
        overlapPieceCosts (incomingComplementInclusion x d S.completion) (incomingDownstairsTensor x d S hn) D =
          overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion β)
            (actualRetainedMetricTensor x d n S β) D := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro gX res
  obtain ⟨r,hr,U,hu,E,cap,ret,_,post⟩ := incoming755_actual_signed_posting x d n S hn hS pos β p a ha hp
  exact ⟨r,hr,U,hu,E,cap,ret,post,
    (originalIncoming728_atomicPosting_receiver x d n S hn β c0 r0 g _ cap ret post gX res)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
