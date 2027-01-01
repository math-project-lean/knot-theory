import SmoothGlobalLift
import Incoming773RegularLift
import OriginalOutgoingOrdinaryMetricLength
import OriginalOutgoingCoverDomainReadback
import OriginalPostedCurveTransfer
import BothPostedCurveCosts
import ExistingOverlapChainBridge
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



open SourceActualIncomingNativeCapGauge001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingMetricRestriction001
theorem incoming787_given_curve_C1 (hn : 0<n)
    (c : ℝ → incomingComplementOpen) (t : ℝ) (ct : ContinuousAt c t)
    (sm : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (actualIncomingNativeCapProjection n ∘ c) t) :
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t := by
  let e := actualIncomingOrdinaryProjectionChart n hn (c t)
  have hs := actualIncomingOrdinaryProjectionChart_source n hn (c t)
  have ht : actualIncomingNativeCapProjection n (c t) ∈ e.target := by
    rw [←actualIncomingOrdinaryProjectionChart_apply n hn (c t)]
    exact e.map_source hs
  have reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (e.symm ∘ (actualIncomingNativeCapProjection n ∘ c)) t :=
    (((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)).comp t sm
  have eq : (e.symm ∘ (actualIncomingNativeCapProjection n ∘ c)) =ᶠ[𝓝 t] c := by
    filter_upwards [ct.preimage_mem_nhds (e.open_source.mem_nhds hs)] with s h
    change e.symm (actualIncomingNativeCapProjection n (c s))=c s
    rw [←actualIncomingOrdinaryProjectionChart_apply n hn (c t)]
    exact e.left_inv h
  exact reg.congr_of_eventuallyEq eq.symm

theorem incoming787_given_paths_same_length (hn : 0<n) (β : ℝ)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (c : ℝ → incomingComplementOpen) (o : ℝ → incomingComplementOpen)
    (r : ℝ → retainedOriginalComplementOpen x d S.completion β)
    (ct : ∀ t∈Icc (0:ℝ) 1,ContinuousAt c t)
    (proj : actualIncomingNativeCapProjection n ∘ c=o)
    (post : ∀ t,incomingComplementInclusion x d S.completion (o t)=retainedOriginalComplementInclusion x d S.completion β (r t)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 r t) →
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) ∧
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn) c t)=
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) r t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro gX res reg
  let eC := incomingPieceDiffeomorph x d S.completion (o 0)
  let eR := retainedPieceDiffeomorph x d S.completion β (r 0)
  have fc : (eC : incomingComplementOpen → _)=incomingComplementInclusion x d S.completion :=
    funext (incomingPieceDiffeomorph_apply x d S.completion (o 0))
  have fr : (eR : retainedOriginalComplementOpen x d S.completion β → _)=retainedOriginalComplementInclusion x d S.completion β :=
    funext (retainedPieceDiffeomorph_apply x d S.completion β (r 0))
  have cp : ∀ q u v,gX.tensor (eC q) (mfderiv (𝓡 4) (𝓡 4) eC q u) (mfderiv (𝓡 4) (𝓡 4) eC q v)=incomingDownstairsTensor x d S hn q u v := by
    rw [fc]; exact res.2.1
  have rp : ∀ q u v,gX.tensor (eR q) (mfderiv (𝓡 4) (𝓡 4) eR q u) (mfderiv (𝓡 4) (𝓡 4) eR q v)=actualRetainedMetricTensor x d n S β q u v := by
    rw [fr]; exact res.2.2
  obtain ⟨oreg,cost⟩ := originalPostedCurve_sameLength eR eC
    (retainedPieceDiffeomorph_mem_source x d S.completion β (r 0))
    (incomingPieceDiffeomorph_mem_source x d S.completion (o 0))
    (actualRetainedMetricTensor x d n S β) (incomingDownstairsTensor x d S hn) gX.tensor rp cp
    r o (by rw [fr,fc]; exact fun t=>(post t).symm) reg
  have creg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t := by
    intro t ht
    apply incoming787_given_curve_C1 n hn c t (ct t ht)
    rw [proj]
    exact oreg t ht
  refine ⟨creg,?_⟩
  rw [cost]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have pc := Incoming715.actual_cover_speed x d S hn c t (creg t ht')
  rw [proj] at pc
  exact pc.symm
#print axioms incoming787_given_paths_same_length
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
