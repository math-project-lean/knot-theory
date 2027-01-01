import GG02OriginalFullProjectionFibers
import OutgoingGlobalJoinedLift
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


theorem originalOutgoing752_orbit_cost_iff
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (T : Set ClosedBall4) (hT : T⊆capPuncturedBallOpen x d)
    (a b : CapFilledCarrier x d n) (L : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    (ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) T
      (capBranchedProjection x d n a) (capBranchedProjection x d n b) L ↔
     ∃ j : Fin n,ambientPathLength (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' T)
       a ((capFilledPositiveDeck x d n)^[j.val] b) L) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth
  constructor
  · intro path
    obtain ⟨z,hz,pz⟩ := original_outgoing_downstairs_joined_lift x d n hn g hdeck T hT
      (capBranchedProjection x d n a) (capBranchedProjection x d n b) L a rfl smooth path
    obtain ⟨j,eq⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn z b).mp hz
    exact ⟨j,eq ▸ pz⟩
  · rintro ⟨j,path⟩
    have sub : capBranchedProjection x d n ⁻¹' T ⊆ range (capCoverInclusion x d n) := by
      intro q hq
      rw [capCoverInclusion_range_eq_projection_complement]
      exact hT hq
    have pp := originalOutgoingProjection_joinedLength x d n hn g hdeck _ sub a _ L path
    have projected := ambientPathLength_mono (𝓡∂ 4)
      (show capBranchedProjection x d n '' (capBranchedProjection x d n ⁻¹' T) ⊆ T from image_preimage_subset _ _) pp
    have eq := (originalFullCapProjection_fiber_iff_orbit x d n hn _ b).mpr ⟨j,rfl⟩
    rwa [eq] at projected

theorem originalOutgoing752_orbit_cost_set
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (T : Set ClosedBall4) (hT : T⊆capPuncturedBallOpen x d)
    (a b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    {L : ℝ | ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) T
      (capBranchedProjection x d n a) (capBranchedProjection x d n b) L} =
    {L : ℝ | ∃ j : Fin n,ambientPathLength (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' T)
       a ((capFilledPositiveDeck x d n)^[j.val] b) L} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth
  ext L
  exact originalOutgoing752_orbit_cost_iff x d n hn g hdeck T hT a b L smooth
#print axioms originalOutgoing752_orbit_cost_iff
#print axioms originalOutgoing752_orbit_cost_set
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
