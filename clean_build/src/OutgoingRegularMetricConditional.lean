import OutgoingPuncturedFiniteDistance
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


/-- Conditional assembly only: the global deletion hypothesis must be separately proved. -/
theorem original_outgoing_quotient_eq_regular_of_global_deletion
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (M : MetricSpace ClosedBall4)
    (a b : CapFilledCarrier x d n)
    (ha : a∈range (capCoverInclusion x d n)) (hb : b∈range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>g z.proj z.2 z.2) →
    (∀ u v,M.toEMetricSpace.edist (capBranchedProjection x d n u) (capBranchedProjection x d n v)=
      finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g univ) u v) →
    (∀ u v,u∈range (capCoverInclusion x d n) → v∈range (capCoverInclusion x d n) →
      ambientIntrinsic (𝓡∂ 4) g (range (capCoverInclusion x d n)) u v=
        ambientIntrinsic (𝓡∂ 4) g univ u v) →
    M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
      ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capPuncturedBallOpen x d)
        (capBranchedProjection x d n a) (capBranchedProjection x d n b) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth pull deletion
  rw [pull,original_outgoing_punctured_finite_distance x d n hn g hdeck
    (capPuncturedBallOpen x d) (fun _ h=>h) a b smooth]
  unfold finiteDeckDistance
  apply iInf_congr
  intro j
  have proj : capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[j.val] b)=capBranchedProjection x d n b :=
    (originalFullCapProjection_fiber_iff_orbit x d n hn _ b).2 ⟨j,rfl⟩
  have mem : (capFilledPositiveDeck x d n)^[j.val] b∈range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement] at hb ⊢
    change capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[j.val] b)∈capPuncturedBallOpen x d
    rw [proj]
    exact hb
  rw [←capCoverInclusion_range_eq_projection_complement]
  exact (deletion a _ ha mem).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
