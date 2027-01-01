import GivenFullCapCurveRecognition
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



theorem outgoing775_given_paths_same_length (hn : 0<n) (β : ℝ)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (deck : originalOutgoingDeckMetricInvariant x d n hn g)
    (c : ℝ → CapFilledCarrier x d n) (o : ℝ → outgoingComplementOpen x d)
    (r : ℝ → retainedOriginalComplementOpen x d S.completion β)
    (off : ∀ t,c t∉range (capBranchInclusion x d n))
    (ct : ∀ t∈Icc (0:ℝ) 1,ContinuousAt c t)
    (proj : capBranchedProjection x d n ∘ c=actualOutgoingClosedBallPoint x d ∘ o)
    (post : ∀ t,outgoingComplementInclusion x d S.completion (o t)=retainedOriginalComplementInclusion x d S.completion β (r t)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
    ActualSameCapMetricRestrictions x d n S hn g β gX →
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 r t) →
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t) ∧
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g c t)=
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualRetainedMetricTensor x d n S β) r t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro gX res reg
  let eC := outgoingPieceDiffeomorph x d S.completion (o 0)
  let eR := retainedPieceDiffeomorph x d S.completion β (r 0)
  have fc : (eC : outgoingComplementOpen x d → _)=outgoingComplementInclusion x d S.completion :=
    funext (outgoingPieceDiffeomorph_apply x d S.completion (o 0))
  have fr : (eR : retainedOriginalComplementOpen x d S.completion β → _)=retainedOriginalComplementInclusion x d S.completion β :=
    funext (retainedPieceDiffeomorph_apply x d S.completion β (r 0))
  have cp : ∀ q u v,gX.tensor (eC q) (mfderiv (𝓡 4) (𝓡 4) eC q u) (mfderiv (𝓡 4) (𝓡 4) eC q v)=actualOutgoingMetricTensor x d n hn g q u v := by
    rw [fc]; exact res.1
  have rp : ∀ q u v,gX.tensor (eR q) (mfderiv (𝓡 4) (𝓡 4) eR q u) (mfderiv (𝓡 4) (𝓡 4) eR q v)=actualRetainedMetricTensor x d n S β q u v := by
    rw [fr]; exact res.2.2
  obtain ⟨oreg,cost⟩ := originalPostedCurve_sameLength eR eC
    (retainedPieceDiffeomorph_mem_source x d S.completion β (r 0))
    (outgoingPieceDiffeomorph_mem_source x d S.completion (o 0))
    (actualRetainedMetricTensor x d n S β) (actualOutgoingMetricTensor x d n hn g) gX.tensor rp cp
    r o (by rw [fr,fc]; exact fun t=>(post t).symm) reg
  have mem (t) : c t∈range (capCoverInclusion x d n) := by
    rw [originalOutgoingPuncture_range_readback]; exact off t
  have creg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t := by
    intro t ht
    apply Outgoing717.original775_given_cap_curve_C1 x d n hn c t (mem t) (ct t ht)
    rw [proj]
    exact ((actualOutgoingClosedBallPoint_smooth x d).of_le (by simp) (o t)).comp t (oreg t ht)
  refine ⟨creg,?_⟩
  rw [cost]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have pc := originalOutgoingProjection_speed x d n hn g deck c t (mem t) (creg t ht')
  have po := originalOutgoingOrdinary_speed x d n hn g o t (oreg t ht')
  rw [proj] at pc
  exact pc.symm.trans po
#print axioms outgoing775_given_paths_same_length
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
