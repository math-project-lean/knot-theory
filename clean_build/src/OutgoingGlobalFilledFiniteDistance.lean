import OutgoingPuncturedFiniteDistance
import Outgoing720ActualGlobalAxisDistance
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


open SourceActualCapNormalCharts SourceCapBranchedTopology

theorem original_outgoing_global_filled_finite_distance
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (pos : ∀ z v,v≠0 → 0<g z v v)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (V : Set ClosedBall4) (hV : IsOpen V)
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>g z.proj z.2 z.2) →
    ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (V∩capPuncturedBallOpen x d)
      (capBranchedProjection x d n a) (capBranchedProjection x d n b) =
    finiteDeckDistance n (capFilledPositiveDeck x d n)
      (ambientIntrinsic (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' V)) a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro smooth
  let prj := capBranchedProjection x d n
  let D := capFilledPositiveDeck x d n
  have eqdomain : prj ⁻¹' (V∩capPuncturedBallOpen x d) =
      (prj ⁻¹' V) \ range (capBranchInclusion x d n) := by
    rw [preimage_inter, ←capCoverInclusion_range_eq_projection_complement,
      originalOutgoingPuncture_range_readback]
    rfl
  rw [original_outgoing_punctured_finite_distance x d n hn g hdeck
    (V∩capPuncturedBallOpen x d) inter_subset_right a b smooth]
  unfold finiteDeckDistance
  apply iInf_congr
  intro j
  have proj : prj (D^[j.val] b)=prj b :=
    (originalFullCapProjection_fiber_iff_orbit x d n hn _ b).2 ⟨j,rfl⟩
  have branchFree : D^[j.val] b∉range (capBranchInclusion x d n) := by
    have read := originalOutgoingPuncture_range_readback x d n
    rw [←mem_compl_iff, ←read,capCoverInclusion_range_eq_projection_complement]
    change prj (D^[j.val] b)∈capPuncturedBallOpen x d
    rw [proj]
    have bfree : b∈range (capCoverInclusion x d n) := by rwa [read]
    rw [capCoverInclusion_range_eq_projection_complement] at bfree
    exact bfree
  have eq := outgoing720_actual_global_axisDistance x d n hn g pos
    ⟨prj ⁻¹' V,hV.preimage (capBranchedProjection_continuous x d n)⟩
    a (D^[j.val] b) ha branchFree smooth.continuous
  change ambientIntrinsic (𝓡∂ 4) g (prj ⁻¹' (V∩capPuncturedBallOpen x d)) a (D^[j.val] b)=_
  rw [eqdomain]
  exact eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
