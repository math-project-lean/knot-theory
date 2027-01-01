import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedOverlapReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas



theorem actualHalfspaceOverlap_inverse_det
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (hS : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T.symm T.target)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T.symm (T z)).toLinearMap.det *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.det = 1 := by
  let I := modelWithCornersEuclideanHalfSpace 4
  have ht := ((hT z hz).contMDiffAt (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hs := ((hS (T z) (T.map_source hz)).contMDiffAt
    (T.open_target.mem_nhds (T.map_source hz))).mdifferentiableAt (by simp)
  have hc := hs.hasMFDerivAt.comp z ht.hasMFDerivAt
  have he : (fun y : EuclideanHalfSpace 4 => y) =ᶠ[𝓝 z] (fun y => T.symm (T y)) := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact (T.left_inv hy).symm
  have hh := (hc.congr_of_eventuallyEq he).mfderiv
  have hl : (LinearMap.id : E4 →ₗ[ℝ] E4) =
      (mfderiv I I T.symm (T z)).toLinearMap.comp (mfderiv I I T z).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun L => L v) hh
    have hi : mfderiv I I (fun y : EuclideanHalfSpace 4 => y) z =
        ContinuousLinearMap.id ℝ E4 := mfderiv_id
    have hiv := congrArg (fun L => L v) hi
    exact hiv.symm.trans hv
  have hd := congrArg LinearMap.det hl
  have hid : (LinearMap.id : E4 →ₗ[ℝ] E4).det = 1 := LinearMap.det_id
  exact (LinearMap.det_comp _ _).symm.trans (hd.symm.trans hid)

theorem calibrated_inverse_positive (a b s t : ℝ)
    (ha : a^2=1) (hb : b^2=1) (hst : s*t=1) (hp : 0 < b*t*a) :
    0 < a*s*b := by
  have he : (b*t*a)*(a*s*b)=1 := by
    calc
      _ = a^2*b^2*(s*t) := by ring
      _ = _ := by rw [ha,hb,hst]; norm_num
  by_contra hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)
  rw [he] at hm
  norm_num at hm

#print axioms actualHalfspaceOverlap_inverse_det
#print axioms calibrated_inverse_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
