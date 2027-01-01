import P015OutgoingAcceptedRegularParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceSmoothTensorPullback
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (p : M → UnitS3 × capAttachmentTimeOpen x d)
  (hreg : ∀ z, (p z).1 ∉ range d.representative)

/-- The same original quotient restrictions determine the physical metric on
the whole accepted regular collar, without any extra matching-window bound. -/
theorem outgoingAcceptedOrdinary_metric {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (β : ℝ)
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hβ : ∀ z, (p z).2.val < β)
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    ∀ (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (hres : ActualSameCapMetricRestrictions x d n S hn g β gX),
    smoothTensorPullback I (𝓡 4) (outgoingAcceptedOrdinaryPoint x d p hreg)
      (actualOutgoingMetricTensor x d n hn g) =
    smoothTensorPullback I (𝓡 4)
      (actualRetainedOriginalPoint x d n S β ∘
        outgoingAcceptedRetainedPoint x d p hreg S.completion β hβ)
      S.metricData.metric.tensor := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  intro gX hres
  let o := outgoingAcceptedOrdinaryPoint x d p hreg
  let r := outgoingAcceptedRetainedPoint x d p hreg S.completion β hβ
  let iC := outgoingComplementInclusion x d S.completion
  let iR := retainedOriginalComplementInclusion x d S.completion β
  have ho := (outgoingAcceptedOrdinaryPoint_smooth x d I p hreg hp).mdifferentiable (by simp)
  have hr := (outgoingAcceptedRetainedPoint_smooth x d I p hreg S.completion β hβ hp).mdifferentiable (by simp)
  have hiC := (outgoingComplementInclusion_smooth x d S.completion).mdifferentiable (by simp)
  have hiR : MDifferentiable (𝓡 4) (𝓡 4) iR :=
    ((originalComplementInclusion_smooth x d S.completion).comp
      (contMDiff_subtype_val (U:=retainedOriginalComplementOpen x d S.completion β))).mdifferentiable (by simp)
  have hC : actualOutgoingMetricTensor x d n hn g =
      smoothTensorPullback (𝓡 4) (𝓡 4) iC gX.tensor := by
    funext q
    ext a b
    exact (hres.1 q a b).symm
  have hR : smoothTensorPullback (𝓡 4) (𝓡 4) iR gX.tensor =
      actualRetainedMetricTensor x d n S β := by
    funext q
    ext a b
    exact hres.2.2 q a b
  calc
    _ = smoothTensorPullback I (𝓡 4) o
        (smoothTensorPullback (𝓡 4) (𝓡 4) iC gX.tensor) := by rw [hC]
    _ = smoothTensorPullback I (𝓡 4) (iC ∘ o) gX.tensor :=
      smoothTensorPullback_comp I (𝓡 4) (𝓡 4) o iC _ ho hiC
    _ = smoothTensorPullback I (𝓡 4) (iR ∘ r) gX.tensor := by
      rw [outgoingAcceptedParameter_identification x d p hreg S.completion β hβ]
    _ = smoothTensorPullback I (𝓡 4) r
        (smoothTensorPullback (𝓡 4) (𝓡 4) iR gX.tensor) :=
      (smoothTensorPullback_comp I (𝓡 4) (𝓡 4) r iR _ hr hiR).symm
    _ = smoothTensorPullback I (𝓡 4) r (actualRetainedMetricTensor x d n S β) := by rw [hR]
    _ = _ := smoothTensorPullback_comp I (𝓡 4) (𝓡 4) r
      (actualRetainedOriginalPoint x d n S β) S.metricData.metric.tensor hr
      ((actualRetainedOriginalPoint_smooth x d n S β).mdifferentiable (by simp))

#print axioms outgoingAcceptedOrdinary_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
