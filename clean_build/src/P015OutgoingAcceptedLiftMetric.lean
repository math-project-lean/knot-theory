import P015OutgoingAcceptedRegularMetric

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
open SourceCapPuncturedProjection SourceActualBallSmoothInclusion
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open GG41Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (p : M → UnitS3 × capAttachmentTimeOpen x d)
  (hreg : ∀ z, (p z).1 ∉ range d.representative)

/-- The original deck-normalized downstairs tensor pulls back to the same
upstairs g along every genuine regular lift, with both actual derivative slots. -/
theorem outgoingRegularLift_ordinary_metric
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (f : M → CapFilledCarrier x d n)
    (hphysical : ∀ z, capBranchedProjection x d n (f z) =
      actualOutgoingClosedBallPoint x d (outgoingAcceptedOrdinaryPoint x d p hreg z))
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff I (𝓡∂ 4) ∞ f)
      (hdeck : ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v),
    smoothTensorPullback I (𝓡∂ 4) f g =
      smoothTensorPullback I (𝓡 4) (outgoingAcceptedOrdinaryPoint x d p hreg)
        (actualOutgoingMetricTensor x d n hn g) := by
  letI := capFilledChartedSpace x d n hn
  intro hf hdeck
  let o := outgoingAcceptedOrdinaryPoint x d p hreg
  have ho := outgoingAcceptedOrdinaryPoint_smooth x d I p hreg hp
  have hfun : actualOutgoingClosedBallPoint x d ∘ o = capBranchedProjection x d n ∘ f :=
    funext (fun z => (hphysical z).symm)
  funext z
  ext u v
  have hcover : f z ∈ range (capCoverInclusion x d n) := by
    apply capRegular_has_cover x d n
    rw [hphysical z]
    exact originalAttachmentParameter_offAxis x d p hreg z
  obtain ⟨e,he⟩ := hcover
  have hπ : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (f z) := by
    apply ContMDiffAt.mdifferentiableAt (n:=∞) _ (by simp)
    apply (actualBall_contMDiffAt_iff_ambient (𝓡∂ 4) (capBranchedProjection x d n) (f z)).mpr
    rw [← he]
    exact capBranchedProjection_ambient_smoothAt_cover x d n hn e
  have hDc := mfderiv_comp z
    (((actualOutgoingClosedBallPoint_smooth x d) (o z)).mdifferentiableAt (by simp))
    ((ho z).mdifferentiableAt (by simp))
  have hDp := mfderiv_comp z hπ ((hf z).mdifferentiableAt (by simp))
  rw [hfun] at hDc
  have hD := hDc.symm.trans hDp
  have hDu : mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) (o z)
      (mfderiv I (𝓡 4) o z u) =
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (f z)
      (mfderiv I (𝓡∂ 4) f z u) := congrArg (fun L => L u) hD
  have hDv : mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) (o z)
      (mfderiv I (𝓡 4) o z v) =
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (f z)
      (mfderiv I (𝓡∂ 4) f z v) := congrArg (fun L => L v) hD
  change g (f z) (mfderiv I (𝓡∂ 4) f z u) (mfderiv I (𝓡∂ 4) f z v) =
    actualOutgoingMetricTensor x d n hn g (o z)
      (mfderiv I (𝓡 4) o z u) (mfderiv I (𝓡 4) o z v)
  rw [actualOutgoingMetricTensor_apply,← hphysical z]
  have h := capDownstairsMetric_actual_pullback x d n hn g hdeck e
    (mfderiv I (𝓡∂ 4) f z u) (mfderiv I (𝓡∂ 4) f z v)
  rw [he] at h
  have hC := congrArg₂
    (fun a b : E4 => capDownstairsMetric x d n hn g (capBranchedProjection x d n (f z)) a b)
    hDu hDv
  exact h.symm.trans hC.symm

#print axioms outgoingRegularLift_ordinary_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
