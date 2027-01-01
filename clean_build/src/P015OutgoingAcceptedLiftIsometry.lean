import P015OutgoingRawParameterIsometry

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
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Genuine lifts with the same physical boundary and translated raw clocks
preserve the original upstairs tensor throughout the same accepted interval.
The only metric inputs are the original deck law and same-witness restrictions. -/
theorem outgoingAcceptedLifts_affine_metric
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
    (β : ℝ) (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p₀ p₁ : M → UnitS3 × capAttachmentTimeOpen x d)
    (hr₀ : ∀ z, (p₀ z).1 ∉ range d.representative)
    (hr₁ : ∀ z, (p₁ z).1 ∉ range d.representative)
    (hp₀ : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p₀)
    (hp₁ : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p₁)
    (hb₀ : ∀ z, (p₀ z).2.val<β) (hb₁ : ∀ z, (p₁ z).2.val<β)
    (c : ℝ) (hb : ∀ z, (p₁ z).1=(p₀ z).1)
    (ht : ∀ z, (p₁ z).2.val=(p₀ z).2.val+c)
    (f₀ f₁ : M → CapFilledCarrier x d n)
    (hphysical₀ : ∀ z, capBranchedProjection x d n (f₀ z) =
      actualOutgoingClosedBallPoint x d (outgoingAcceptedOrdinaryPoint x d p₀ hr₀ z))
    (hphysical₁ : ∀ z, capBranchedProjection x d n (f₁ z) =
      actualOutgoingClosedBallPoint x d (outgoingAcceptedOrdinaryPoint x d p₁ hr₁ z)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    ∀ (hf₀ : ContMDiff I (𝓡∂ 4) ∞ f₀) (hf₁ : ContMDiff I (𝓡∂ 4) ∞ f₁)
      (hdeck : ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
      (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (hres : ActualSameCapMetricRestrictions x d n S hn g β gX),
    smoothTensorPullback I (𝓡∂ 4) f₁ g = smoothTensorPullback I (𝓡∂ 4) f₀ g := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  intro hf₀ hf₁ hdeck gX hres
  have hL₀ := outgoingRegularLift_ordinary_metric x d n hn I p₀ hr₀ g f₀ hphysical₀ hp₀ hf₀ hdeck
  have hL₁ := outgoingRegularLift_ordinary_metric x d n hn I p₁ hr₁ g f₁ hphysical₁ hp₁ hf₁ hdeck
  have hO₀ := outgoingAcceptedOrdinary_metric x d I p₀ hr₀ S hn β g hb₀ hp₀ gX hres
  have hO₁ := outgoingAcceptedOrdinary_metric x d I p₁ hr₁ S hn β g hb₁ hp₁ gX hres
  rw [outgoingAcceptedRetainedPoint_original x d p₀ hr₀ S β hb₀] at hO₀
  rw [outgoingAcceptedRetainedPoint_original x d p₁ hr₁ S β hb₁] at hO₁
  have hP := outgoingOriginalEndParameter_affine_metric I x d p₀ p₁ hr₀ hr₁ hp₀ hp₁ c hb ht S hS
  exact (hL₁.trans hO₁).trans (hP.trans (hL₀.trans hO₀).symm)

#print axioms outgoingAcceptedLifts_affine_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
