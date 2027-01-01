import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorMembership
import KnotHolonomy.ContractRevision20261109.SourceCapMetricBoundaryCoverage

/-! The intrinsic boundary of the SAME full cap is exactly its
original projected unit-sphere boundary. Both the branch and the
punctured points use their actual already-constructed charts. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapBoundaryIdentification
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledTubeDiffeomorph
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapInteriorModel SourceCapPuncturedProjection
open SourceActualBallSmoothAtlas SourceActualCapInteriorMembership SourceCapMetricBoundaryCoverage

theorem actualBall_norm_lt_one_of_isInteriorPoint (p : ClosedBall4)
    (hp : (𝓡∂ 4).IsInteriorPoint p) : ‖p.val‖<1 := by
  have hpos : 0 < ((actualBallAmbientChart p).ambient p.val) 0 := by
    change (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) p p)∈interior (range (𝓡∂ 4)) at hp
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hp
    change 0 < (chartAt (EuclideanHalfSpace 4) p p).val 0 at hp
    rw [actualBall_chart_value p p (mem_chart_source (EuclideanHalfSpace 4) p)] at hp
    exact hp
  let e := (actualBallAmbientChart p).ambient
  have hopen : IsOpen (e.source ∩ e ⁻¹' {w:E4 | 0<w 0}) :=
    e.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
  have hsub : e.source ∩ e ⁻¹' {w:E4 | 0<w 0} ⊆ closedBall (0:E4) 1 := by
    intro q hq
    exact ((actualBallAmbientChart p).cut q hq.1).mpr (le_of_lt hq.2)
  have hin : p.val ∈ interior (closedBall (0:E4) 1) :=
    interior_maximal hsub hopen ⟨actualBallAmbientChart_source p,hpos⟩
  rw [interior_closedBall (0:E4) (by norm_num)] at hin
  simpa only [mem_ball,dist_zero_right] using hin

theorem actualBall_isInteriorPoint_iff_norm_lt_one (p : ClosedBall4) :
    (𝓡∂ 4).IsInteriorPoint p ↔ ‖p.val‖<1 :=
  ⟨actualBall_norm_lt_one_of_isInteriorPoint p,actualBall_isInteriorPoint_of_norm_lt_one p⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capBranch_isInteriorPoint_iff (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    (𝓡∂ 4).IsInteriorPoint (capBranchInclusion x d n p) ↔ boundaryModel.IsInteriorPoint p := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine ⟨?_,capBranch_isInteriorPoint x d n hn p⟩
  intro hp
  let a : CapSmoothFullDomain x d p :=
    (capContractibleChartPoint x d p,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)
  have he : ((capFilledTubeDiffeomorph x d n hn p) a).val=capBranchInclusion x d n p :=
    capFullChartMap_axis x d n p (capContractibleChartPoint x d p)
  have ht : (𝓡∂ 4).IsInteriorPoint ((capFilledTubeDiffeomorph x d n hn p) a) := by
    apply (𝓡∂ 4).isInteriorPoint_iff_isInteriorPoint_val.mpr
    rwa [he]
  have ha : NativeCapProductModel.IsInteriorPoint a :=
    (((capFilledTubeDiffeomorph x d n hn p).isLocalDiffeomorph a).isInteriorPoint_iff
      (by simp)).mpr ht
  have hbase : boundaryModel.IsInteriorPoint a.1 := by
    change a∈NativeCapProductModel.interior (CapSmoothFullDomain x d p) at ha
    rw [ModelWithCorners.interior_prod] at ha
    exact ha.1
  have hbaseval : boundaryModel.IsInteriorPoint a.1.val :=
    (boundaryModel.isInteriorPoint_iff_isInteriorPoint_val (x := a.1)).mp hbase
  exact hbaseval

theorem capFilled_isInteriorPoint_iff_norm_lt_one (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    (𝓡∂ 4).IsInteriorPoint z ↔ ‖(capBranchedProjection x d n z).val‖<1 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine ⟨?_,capFilled_isInteriorPoint_of_norm_lt_one x d n hn z⟩
  intro hz
  cases z with
  | inl e =>
    have hs : capCoverInclusion x d n e∈(capProjectionLocalDiffeomorph x d n hn e).source := by
      rw [capProjectionLocalDiffeomorph_source]
      exact capFilledCoverChart_mem_source x d n e
    have h := (((capProjectionLocalDiffeomorph x d n hn e).isLocalDiffeomorphAt
      (𝓡∂ 4) (𝓡∂ 4) ∞ hs).isInteriorPoint_iff (by simp)).mp hz
    rw [capProjectionLocalDiffeomorph_value x d n hn e _
      (capFilledCoverChart_mem_source x d n e)] at h
    exact actualBall_norm_lt_one_of_isInteriorPoint _ h
  | inr p =>
    exact ((sourceCap x d).norm_lt_one_iff p).mpr ((capBranch_isInteriorPoint_iff x d n hn p).mp hz)

theorem capProjectedBoundary_eq_intrinsic :
    letI := capFilledChartedSpace x d n hn
    capProjectedBoundary x d n=(𝓡∂ 4).boundary (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  ext z
  change ‖(capBranchedProjection x d n z).val‖=1 ↔ (𝓡∂ 4).IsBoundaryPoint z
  rw [(𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint,
    capFilled_isInteriorPoint_iff_norm_lt_one x d n hn z]
  have hle : ‖(capBranchedProjection x d n z).val‖≤1 := by
    simpa only [mem_closedBall,dist_zero_right] using (capBranchedProjection x d n z).property
  constructor
  · intro h
    rw [h]
    exact lt_irrefl _
  · intro h
    exact le_antisymm hle (le_of_not_gt h)

#print axioms actualBall_isInteriorPoint_iff_norm_lt_one
#print axioms capProjectedBoundary_eq_intrinsic
end KnotHolonomy.ContractRevision20261109.SourceCapBoundaryIdentification
