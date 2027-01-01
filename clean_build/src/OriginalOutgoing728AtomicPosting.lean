import BothPostedCurveCosts
import GG02Exact013OverlapCompetitors

set_option maxHeartbeats 8000000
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

theorem originalOutgoing728_atomicPosting_receiver (hn : 0<n) (gamma : ℝ)
    (c0 : outgoingComplementOpen x d) (r0 : retainedOriginalComplementOpen x d S.completion gamma)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (E : P ≃ₜ Q) (cap : P → outgoingComplementOpen x d)
    (ret : Q → retainedOriginalComplementOpen x d S.completion gamma)
    (post : ∀ p,outgoingComplementInclusion x d S.completion (cap p)=
      retainedOriginalComplementInclusion x d S.completion gamma (ret (E p))) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g gamma gX →
    BothPostedCurveCosts (actualOutgoingMetricTensor x d n hn g) (actualRetainedMetricTensor x d n S gamma) E cap ret ∧
    let D := range (outgoingComplementInclusion x d S.completion ∘ cap)
    D⊆range (outgoingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) ∧
    overlapPieceCosts (outgoingComplementInclusion x d S.completion) (actualOutgoingMetricTensor x d n hn g) D =
      overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) D := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro gX res
  let eC := outgoingPieceDiffeomorph x d S.completion c0
  let eR := retainedPieceDiffeomorph x d S.completion gamma r0
  have fc : (eC : outgoingComplementOpen x d → _)=outgoingComplementInclusion x d S.completion :=
    funext (outgoingPieceDiffeomorph_apply x d S.completion c0)
  have fr : (eR : retainedOriginalComplementOpen x d S.completion gamma → _)=retainedOriginalComplementInclusion x d S.completion gamma :=
    funext (retainedPieceDiffeomorph_apply x d S.completion gamma r0)
  have cslot : ∀ q u v,gX.tensor (eC q) (mfderiv (𝓡 4) (𝓡 4) eC q u) (mfderiv (𝓡 4) (𝓡 4) eC q v)=(actualOutgoingMetricTensor x d n hn g) q u v := by
    rw [fc]
    exact res.1
  have rslot : ∀ q u v,gX.tensor (eR q) (mfderiv (𝓡 4) (𝓡 4) eR q u) (mfderiv (𝓡 4) (𝓡 4) eR q v)=actualRetainedMetricTensor x d n S gamma q u v := by
    rw [fr]
    exact res.2.2
  have pslot : ∀ p,eC (cap p)=eR (ret (E p)) := by rw [fc,fr]; exact post
  have curve := atomicPostingHomeomorph_curve_receiver eC eR
    (outgoingPieceDiffeomorph_mem_source x d S.completion c0)
    (retainedPieceDiffeomorph_mem_source x d S.completion gamma r0)
    (actualOutgoingMetricTensor x d n hn g) (actualRetainedMetricTensor x d n S gamma) gX.tensor cslot rslot E cap ret pslot
  refine ⟨curve,?_⟩
  let D := range (outgoingComplementInclusion x d S.completion ∘ cap)
  have sub : D⊆range (outgoingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) := by
    rintro z ⟨p,rfl⟩
    exact ⟨⟨cap p,rfl⟩,⟨ret (E p),(post p).symm⟩⟩
  obtain ⟨c,r,_⟩ := outgoingSameWitnessOverlapCompetitors x d n S gamma c0 r0 gX
    (actualOutgoingMetricTensor x d n hn g) res.1 res.2.2 D sub
  exact ⟨sub,c.trans r.symm⟩
#print axioms originalOutgoing728_atomicPosting_receiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
