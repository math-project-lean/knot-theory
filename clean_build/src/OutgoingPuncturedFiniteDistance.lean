import OutgoingGlobalJoinedLift
import GG02OriginalFullProjectionFibers
import FiniteDeckOrbitDistance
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


theorem original_outgoing_punctured_finite_distance
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (T : Set ClosedBall4) (hT : T ⊆ capPuncturedBallOpen x d)
    (a b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>g z.proj z.2 z.2) →
    ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) T
      (capBranchedProjection x d n a) (capBranchedProjection x d n b) =
    finiteDeckDistance n (capFilledPositiveDeck x d n)
      (ambientIntrinsic (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' T)) a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth
  let prj := capBranchedProjection x d n
  let D := capFilledPositiveDeck x d n
  have sub : prj ⁻¹' T ⊆ range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement]
    exact fun z hz=>hT hz
  apply le_antisymm
  · apply le_iInf
    intro j
    apply le_iInf
    intro path
    have forward := originalOutgoingProjection_joinedLength x d n hn g hdeck
      (prj ⁻¹' T) sub a (D^[j.val] b) path.val path.property
    have proj : prj (D^[j.val] b)=prj b :=
      (originalFullCapProjection_fiber_iff_orbit x d n hn _ b).2 ⟨j,rfl⟩
    have mapped := ambientPathLength_mono (𝓡∂ 4) (image_preimage_subset prj T) forward
    change ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) T (prj a) (prj (D^[j.val] b)) path.val at mapped
    rw [proj] at mapped
    exact iInf_le (fun l : {l:ℝ // ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) T (prj a) (prj b) l} => ENNReal.ofReal l.val) ⟨path.val,mapped⟩
  · apply le_iInf
    intro path
    obtain ⟨z,hz,up⟩ := original_outgoing_downstairs_joined_lift x d n hn g hdeck T hT
      (prj a) (prj b) path.val a rfl smooth path.property
    obtain ⟨j,hj⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn z b).1 hz
    calc
      finiteDeckDistance n D (ambientIntrinsic (𝓡∂ 4) g (prj ⁻¹' T)) a b ≤
        ambientIntrinsic (𝓡∂ 4) g (prj ⁻¹' T) a (D^[j.val] b) := iInf_le _ j
      _ = ambientIntrinsic (𝓡∂ 4) g (prj ⁻¹' T) a z := congrArg _ hj.symm
      _ ≤ ENNReal.ofReal path.val := iInf_le (fun q : {l:ℝ // ambientPathLength (𝓡∂ 4) g (prj ⁻¹' T) a z l} => ENNReal.ofReal q.val) ⟨path.val,up⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
