import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescent001

/-!
Physical readback of the actual DOWNSTAIRS incoming metric. The covered
collar Q is the original C_n restricted to the same collar. We first
identify its two pullbacks and then cancel its actual bijective tangent
derivative. Surjectivity and radius preservation remove the cover from
the physical point itself: the final point is incomingOriginalMeasurePoint q.

NEW_UNBUILT. No new SOURCE supplier hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescentPhysical001
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001
open SourceActualIncomingMetricDescent001 SourcePartialMetricPullback001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingMetricCollarToOrdinary (q : incomingOriginalMeasureCollarOpen x d) :
    incomingComplementOpen := ⟨q.val, q.property.2⟩

theorem incomingMetricCollarToOrdinary_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingMetricCollarToOrdinary x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
  exact (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
    (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall))

theorem incomingMetricCollarToOrdinary_cover (n : ℕ) :
    (actualIncomingNativeCapProjection n : incomingComplementOpen → incomingComplementOpen) ∘
      incomingMetricCollarToOrdinary x d =
        incomingMetricCollarToOrdinary x d ∘ incomingMetricCoveredProjection x d n := rfl

theorem incomingMetricCollarToOrdinary_inclusion :
    (Subtype.val : incomingComplementOpen → incomingCapBall) ∘ incomingMetricCollarToOrdinary x d =
      (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) := rfl

theorem incomingMetricCoveredProjection_norm (n : ℕ)
    (q : incomingOriginalMeasureCollarOpen x d) :
    ‖(incomingMetricCoveredProjection x d n q).val.val‖ = ‖q.val.val‖ :=
  incomingNativeCover_norm n q.val.val

theorem incomingMetricCoveredProjection_surjective_norm (n : ℕ) (hn : 0 < n)
    (q : incomingOriginalMeasureCollarOpen x d) :
    ∃ p : incomingOriginalMeasureCollarOpen x d,
      incomingMetricCoveredProjection x d n p = q ∧ ‖p.val.val‖ = ‖q.val.val‖ := by
  obtain ⟨p, hp⟩ := actualIncomingNativeCapProjection_surjective n hn
    (incomingMetricCollarToOrdinary x d q)
  have hv : incomingNativeCover n p.val.val = q.val.val :=
    congrArg (fun y : incomingComplementOpen => y.val.val) hp
  have hr : ‖p.val.val‖ = ‖q.val.val‖ := by
    rw [← incomingNativeCover_norm n p.val.val, hv]
  have hc : p.val ∈ incomingOriginalMeasureCollarOpen x d := by
    apply (incomingOriginalMeasureCollarOpen_iff x d p.val).mpr
    refine ⟨?_, p.property⟩
    rw [hr]
    exact ((incomingOriginalMeasureCollarOpen_iff x d q.val).mp q.property).1
  refine ⟨⟨p.val, hc⟩, ?_, hr⟩
  exact Subtype.ext (congrArg (fun y : incomingComplementOpen => y.val) hp)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

theorem incomingDownstairsTensor_collared_cover_formula :
    smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCoveredProjection x d nu)
      (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d)
        (incomingDownstairsTensor x d S hnu)) =
      smoothTensorPullback (𝓡 4) (𝓡 4)
        (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall)
        (incomingGlobalTensor x d S hnu) := by
  have hQ := (incomingMetricCoveredProjection_smooth x d nu hnu).mdifferentiable (by simp)
  have hj := (incomingMetricCollarToOrdinary_smooth x d).mdifferentiable (by simp)
  have hπ := (actualIncomingNativeCapProjection_smooth nu).mdifferentiable (by simp)
  have hJ := (contMDiff_subtype_val : ContMDiff (𝓡 4) (𝓡 4) ∞
    (Subtype.val : incomingComplementOpen → incomingCapBall)).mdifferentiable (by simp)
  rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricCoveredProjection x d nu) (incomingMetricCollarToOrdinary x d)
    (incomingDownstairsTensor x d S hnu) hQ hj]
  rw [← incomingMetricCollarToOrdinary_cover]
  rw [← smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricCollarToOrdinary x d) (actualIncomingNativeCapProjection nu)
    (incomingDownstairsTensor x d S hnu) hj hπ]
  rw [incomingDownstairsTensor_pullback]
  change smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d)
    (smoothTensorPullback (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall)
      (incomingGlobalTensor x d S hnu)) = _
  rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricCollarToOrdinary x d) (Subtype.val : incomingComplementOpen → incomingCapBall)
    (incomingGlobalTensor x d S hnu) hj hJ]
  rfl

include hS in
theorem incomingDownstairsTensor_collared_cover_physical
    (p : incomingOriginalMeasureCollarOpen x d) (hp : (3 / 4 : ℝ) ≤ ‖p.val.val‖) :
    smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCoveredProjection x d nu)
      (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d)
        (incomingDownstairsTensor x d S hnu)) p = incomingMetricCoveredTensor x d S p := by
  rw [incomingDownstairsTensor_collared_cover_formula]
  ext u v
  rw [smoothTensorPullback_apply, incomingGlobalTensor_physical x d S hS hnu p.val hp p.property.2]
  change partialInverseMetric (𝓡 4) (incomingMetricCollarInclusion x d)
    (incomingMetricCoveredTensor x d S) p.val
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) p u)
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) p v) = _
  have he : (incomingMetricCollarInclusion x d : incomingOriginalMeasureCollarOpen x d →
      incomingCapBall) = Subtype.val := rfl
  rw [← he]
  exact partialInverseMetric_actual_readback (𝓡 4) (incomingMetricCollarInclusion x d)
    (incomingMetricCoveredTensor x d S) p (mem_univ _) u v

include hnu in
theorem incomingOriginalMetric_collared_cover :
    smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCoveredProjection x d nu)
      (smoothTensorPullback (𝓡 4) (𝓡 4) (incomingOriginalMeasurePoint x d S.completion)
        S.metricData.metric.tensor) = incomingMetricCoveredTensor x d S := by
  rw [smoothTensorPullback_comp (𝓡 4) (𝓡 4) (𝓡 4)
    (incomingMetricCoveredProjection x d nu) (incomingOriginalMeasurePoint x d S.completion)
    S.metricData.metric.tensor
    ((incomingMetricCoveredProjection_smooth x d nu hnu).mdifferentiable (by simp))
    ((incomingOriginalMeasurePoint_smooth x d S.completion).mdifferentiable (by simp))]
  rfl

/- The final ordinary physical point has no residual C_n. -/
include hS in
theorem incomingDownstairsTensor_original_metric
    (q : incomingOriginalMeasureCollarOpen x d) (hq : (3 / 4 : ℝ) ≤ ‖q.val.val‖)
    (u v : TangentSpace (𝓡 4) q) :
    incomingDownstairsTensor x d S hnu (incomingMetricCollarToOrdinary x d q)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d) q u)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCollarToOrdinary x d) q v) =
      S.metricData.metric.tensor (incomingOriginalMeasurePoint x d S.completion q)
        (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalMeasurePoint x d S.completion) q u)
        (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalMeasurePoint x d S.completion) q v) := by
  obtain ⟨p, hp, hr⟩ := incomingMetricCoveredProjection_surjective_norm x d nu hnu q
  subst q
  obtain ⟨u', rfl⟩ := (incomingMetricCoveredProjection_derivative_bijective x d nu hnu p).2 u
  obtain ⟨v', rfl⟩ := (incomingMetricCoveredProjection_derivative_bijective x d nu hnu p).2 v
  have hpo : (3 / 4 : ℝ) ≤ ‖p.val.val‖ := by rwa [hr]
  have h₁ := congrArg (fun T => T u' v')
    (incomingDownstairsTensor_collared_cover_physical x d S hS hnu p hpo)
  have h₂ := congrArg (fun T => T p u' v')
    (incomingOriginalMetric_collared_cover x d S hnu)
  exact h₁.trans h₂.symm

#print axioms incomingMetricCoveredProjection_surjective_norm
#print axioms incomingDownstairsTensor_collared_cover_physical
#print axioms incomingDownstairsTensor_original_metric
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescentPhysical001
