import OutgoingSpeedContinuity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetricSmooth001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)


theorem original_outgoing_downstairs_leg_lift
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (T : Set ClosedBall4) (hT : T ⊆ capPuncturedBallOpen x d)
    (c : ℝ → ClosedBall4) (stay : MapsTo c (Icc (0:ℝ) 1) T)
    (a : CapFilledCarrier x d n) (ha : capBranchedProjection x d n a=c 0) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>g z.proj z.2 z.2) →
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t) →
    ∃ b,capBranchedProjection x d n b=c 1 ∧
      ambientPathLength (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' T) a b
        (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) c t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth reg
  have normalizedStay : ∀ t,smoothReparam c t∈capPuncturedBallOpen x d :=
    fun t=> hT (stay ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩)
  have h0 : capBranchedProjection x d n a=smoothReparam c 0 := by
    simpa only [smoothReparam,Function.comp_apply,Real.smoothTransition.zero] using ha
  obtain ⟨L,start,proj,smL⟩ := original_outgoing_global_smooth_lift x d n hn
    (smoothReparam c) normalizedStay a h0 (smoothReparam_globalC1 (𝓡∂ 4) c reg)
  have ep : (capBranchedProjection x d n ∘ L)=smoothReparam c := funext proj
  have mem (t : ℝ) : L t ∈ range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement]
    change capBranchedProjection x d n (L t)∈capPuncturedBallOpen x d
    rw [proj]; exact normalizedStay t
  have cs := original_outgoing_downstairs_speed_continuous x d n hn g hdeck c
    (fun t ht=>hT (stay ht)) smooth reg
  have costs : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g L t) =
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) c t := by
    rw [←smoothReparam_speedContinuous_length_eq (𝓡∂ 4) (capDownstairsMetric x d n hn g) c reg cs]
    apply intervalIntegral.integral_congr
    intro t _
    have e := originalOutgoingProjection_speed x d n hn g hdeck L t (mem t) (smL t)
    rw [ep] at e
    exact e.symm
  refine ⟨L 1,?_,?_⟩
  · simpa only [smoothReparam,Function.comp_apply,Real.smoothTransition.one] using proj 1
  · have inside : MapsTo L (Icc (0:ℝ) 1) (capBranchedProjection x d n ⁻¹' T) := by
      intro t _
      change capBranchedProjection x d n (L t) ∈ T
      rw [proj]
      exact stay ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
    have leg := ambientPathLength.leg (I:=𝓡∂ 4) (G:=g) L (fun t _=>smL t) inside
    rwa [start,costs] at leg

theorem original_outgoing_downstairs_joined_lift
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (T : Set ClosedBall4) (hT : T ⊆ capPuncturedBallOpen x d)
    (b c : ClosedBall4) (l : ℝ) (a : CapFilledCarrier x d n)
    (ha : capBranchedProjection x d n a=b) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>g z.proj z.2 z.2) →
    ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) T b c l →
    ∃ z,capBranchedProjection x d n z=c ∧
      ambientPathLength (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' T) a z l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth path
  induction path generalizing a with
  | leg c reg stay => exact original_outgoing_downstairs_leg_lift x d n hn g hdeck T hT c stay a ha smooth reg
  | join _ _ ih jh =>
    obtain ⟨z,hz,pz⟩ := ih a ha
    obtain ⟨w,hw,pw⟩ := jh z hz
    exact ⟨w,hw,pz.join pw⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
