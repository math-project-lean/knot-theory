import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescentPhysical001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingSeam001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricAssembly001

/-!
The actual descended incoming metric agrees with the original retained
metric in the SAME two-cap quotient. The already constructed uniform
incoming width puts every retained overlap in the physical outer collar.
The original collar map, inclusion derivatives and physical metric are
used throughout. This supplies the incoming matching obligation of the
existing actual two-cap metric assembly; it does not assert an index result.

NEW_UNBUILT. Same-source build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingMetricGlue001
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapPieceDiffeomorph001 SourceActualTwoCapMetricPieces001
open SourceActualTwoCapMetricAssembly001 SourceActualTwoCapIncomingSeam001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricWindows001
open SourceActualIncomingMetricDescent001 SourceActualIncomingMetricDescentPhysical001
open SourcePartialMetricPullback001 SourcePartialMetricCompatibility001 SourceOpenInclusionSmooth001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
  (hS : S.GeometryConditions) (hn : 0 < n) (gamma : ℝ)
  (hgamma : gamma ≤ incomingMetricUniformWidth x d)

include hS hgamma in
theorem actualIncomingRetained_common_metric :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (a : retainedOriginalComplementOpen x d S.completion gamma),
      smoothTensorPullback (𝓡 4) (𝓡 4)
        (Subtype.val : actualIncomingRetainedOverlapOpen x d n S gamma a → incomingComplementOpen)
        (incomingDownstairsTensor x d S hn) =
      smoothTensorPullback (𝓡 4) (𝓡 4) (actualIncomingRetainedToRetained x d n S gamma a)
        (actualRetainedMetricTensor x d n S gamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a
  let f := actualIncomingRetainedToCollar x d n S gamma a
  let r := actualIncomingRetainedToRetained x d n S gamma a
  have hfo : incomingMetricCollarToOrdinary x d ∘ f =
      (Subtype.val : actualIncomingRetainedOverlapOpen x d n S gamma a → incomingComplementOpen) := rfl
  have hfr : incomingOriginalMeasurePoint x d S.completion ∘ f =
      actualRetainedOriginalPoint x d n S gamma ∘ r :=
    funext (actualIncomingRetainedToCollar_original x d n S gamma a)
  have hf := (actualIncomingRetainedToCollar_smooth x d n S gamma a).mdifferentiable (by simp)
  have hr := (actualIncomingRetainedToRetained_smooth x d n S gamma a).mdifferentiable (by simp)
  calc
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) f
        (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d)
          (incomingDownstairsTensor x d S hn)) := by
      rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) f
        (incomingMetricCollarToOrdinary x d) _ hf
        ((incomingMetricCollarToOrdinary_smooth x d).mdifferentiable (by simp)), hfo]
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) f
        (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingOriginalMeasurePoint x d S.completion)
          S.metricData.metric.tensor) := by
      funext q
      ext u v
      exact incomingDownstairsTensor_original_metric x d S hS hn (f q)
        (le_of_lt (actualIncomingRetainedToCollar_outer x d n S gamma hgamma a q))
        (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)
    _ = smoothTensorPullback (𝓡 4) (𝓡 4)
        (incomingOriginalMeasurePoint x d S.completion ∘ f) S.metricData.metric.tensor :=
      smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) f
        (incomingOriginalMeasurePoint x d S.completion) S.metricData.metric.tensor hf
        ((incomingOriginalMeasurePoint_smooth x d S.completion).mdifferentiable (by simp))
    _ = smoothTensorPullback (𝓡 4) (𝓡 4)
        (actualRetainedOriginalPoint x d n S gamma ∘ r) S.metricData.metric.tensor := by rw [hfr]
    _ = smoothTensorPullback (𝓡 4) (𝓡 4) r (actualRetainedMetricTensor x d n S gamma) :=
      (smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4) r
        (actualRetainedOriginalPoint x d n S gamma) S.metricData.metric.tensor hr
        ((actualRetainedOriginalPoint_smooth x d n S gamma).mdifferentiable (by simp))).symm

include hS hgamma in
theorem actualIncomingRetainedInverseMetric_agree :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (a : incomingComplementOpen)
      (b : retainedOriginalComplementOpen x d S.completion gamma)
      (p : ActualTwoCapComplement x d S.completion),
      p ∈ (incomingPieceDiffeomorph x d S.completion a).target →
      p ∈ (retainedPieceDiffeomorph x d S.completion gamma b).target →
      partialInverseMetric (𝓡 4) (incomingPieceDiffeomorph x d S.completion a)
          (incomingDownstairsTensor x d S hn) p =
        partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
          (actualRetainedMetricTensor x d n S gamma) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a b p hp hp'
  let e := incomingPieceDiffeomorph x d S.completion a
  let e' := retainedPieceDiffeomorph x d S.completion gamma b
  let f : actualIncomingRetainedOverlapOpen x d n S gamma b → incomingComplementOpen := Subtype.val
  let f' := actualIncomingRetainedToRetained x d n S gamma b
  have hq : incomingComplementInclusion x d S.completion (e.symm p) = p :=
    (incomingPieceDiffeomorph_apply x d S.completion a (e.symm p)).symm.trans (e.right_inv hp)
  let q : actualIncomingRetainedOverlapOpen x d n S gamma b :=
    ⟨e.symm p, by
      change incomingComplementInclusion x d S.completion (e.symm p) ∈ e'.target
      rw [hq]
      exact hp'⟩
  have hpoint (r : actualIncomingRetainedOverlapOpen x d n S gamma b) : e (f r) = e' (f' r) := by
    rw [incomingPieceDiffeomorph_apply, retainedPieceDiffeomorph_apply]
    exact actualIncomingRetained_quotient x d n S gamma b r
  have hmetric (r : actualIncomingRetainedOverlapOpen x d n S gamma b)
      (u v : TangentSpace (𝓡 4) r) :
      incomingDownstairsTensor x d S hn (f r)
          (mfderiv (𝓡 4) (𝓡 4) f r u) (mfderiv (𝓡 4) (𝓡 4) f r v) =
        actualRetainedMetricTensor x d n S gamma (f' r)
          (mfderiv (𝓡 4) (𝓡 4) f' r u) (mfderiv (𝓡 4) (𝓡 4) f' r v) :=
    congrArg (fun A => A r u v)
      (actualIncomingRetained_common_metric x d n S hS hn gamma hgamma b)
  let De : E4 ≃L[ℝ] E4 :=
    (e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (incomingPieceDiffeomorph_mem_source x d S.completion a (f q))).mfderivToContinuousLinearEquiv
        (by simp)
  let Df : E4 ≃L[ℝ] E4 :=
    ((openInclusion_isLocalDiffeomorph_smooth (𝓡 4)
      (actualIncomingRetainedOverlapOpen x d n S gamma b)) q).mfderivToContinuousLinearEquiv
        (by simp)
  have heSmooth : MDifferentiableAt (𝓡 4) (𝓡 4)
      (e : incomingComplementOpen → ActualTwoCapComplement x d S.completion) (f q) :=
    ((e.contMDiffOn_toFun (f q)
      (incomingPieceDiffeomorph_mem_source x d S.completion a (f q))).contMDiffAt
        (e.open_source.mem_nhds
          (incomingPieceDiffeomorph_mem_source x d S.completion a (f q)))).mdifferentiableAt (by simp)
  have hfSmooth : MDifferentiableAt (𝓡 4) (𝓡 4) f q :=
    (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞ f).mdifferentiable (by simp) q
  have honto : Surjective (mfderiv (𝓡 4) (𝓡 4)
      ((e : incomingComplementOpen → ActualTwoCapComplement x d S.completion) ∘ f) q) := by
    intro w
    obtain ⟨v, hv⟩ := De.surjective w
    obtain ⟨u, hu⟩ := Df.surjective v
    refine ⟨u, ?_⟩
    have hchain := congrArg (fun A : E4 →L[ℝ] E4 => A u)
      (mfderiv_comp q heSmooth hfSmooth)
    exact hchain.trans ((congrArg (fun z : E4 => De z) hu).trans hv)
  have h := partialInverseMetric_eq_of_common_pullback (𝓡 4) e e'
    (incomingDownstairsTensor x d S hn) (actualRetainedMetricTensor x d n S gamma)
    f f' contMDiff_subtype_val (actualIncomingRetainedToRetained_smooth x d n S gamma b)
    (fun r => incomingPieceDiffeomorph_mem_source x d S.completion a (f r))
    (fun r => retainedPieceDiffeomorph_mem_source x d S.completion gamma b (f' r))
    hpoint hmetric q honto
  change partialInverseMetric (𝓡 4) e (incomingDownstairsTensor x d S hn) (e (e.symm p)) =
    partialInverseMetric (𝓡 4) e' (actualRetainedMetricTensor x d n S gamma) (e (e.symm p)) at h
  have hep : e (e.symm p) = p := e.right_inv hp
  have hleft : @Eq (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (partialInverseMetric (𝓡 4) e (incomingDownstairsTensor x d S hn) (e (e.symm p)))
      (partialInverseMetric (𝓡 4) e (incomingDownstairsTensor x d S hn) p) := by
    exact congrArg (β := E4 →L[ℝ] E4 →L[ℝ] ℝ) (fun z : ActualTwoCapComplement x d S.completion =>
      (partialInverseMetric (𝓡 4) e (incomingDownstairsTensor x d S hn) z :
        E4 →L[ℝ] E4 →L[ℝ] ℝ)) hep
  have hright : @Eq (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (partialInverseMetric (𝓡 4) e' (actualRetainedMetricTensor x d n S gamma) (e (e.symm p)))
      (partialInverseMetric (𝓡 4) e' (actualRetainedMetricTensor x d n S gamma) p) := by
    exact congrArg (β := E4 →L[ℝ] E4 →L[ℝ] ℝ) (fun z : ActualTwoCapComplement x d S.completion =>
      (partialInverseMetric (𝓡 4) e' (actualRetainedMetricTensor x d n S gamma) z :
        E4 →L[ℝ] E4 →L[ℝ] ℝ)) hep
  exact hleft.symm.trans (h.trans hright)

include hgamma in
theorem incomingDownstairsMetric_retained_agreement :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    IncomingRetainedMetricAgreement x d n S gamma (incomingDownstairsMetric x d S hS hn) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualIncomingRetainedInverseMetric_agree x d n S hS hn gamma hgamma

#print axioms actualIncomingRetained_common_metric
#print axioms actualIncomingRetainedInverseMetric_agree
#print axioms incomingDownstairsMetric_retained_agreement
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingMetricGlue001
