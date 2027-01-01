import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverAmbientDifferential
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




theorem actualCoverCoverTransition_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source)
    (v : E4) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z) v =
    (fderiv ℝ (actualCoverOverlapAmbient x d n e f) ((modelWithCornersEuclideanHalfSpace 4) z)) v := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)
  have ht := ((capCoverChartTransition_smoothOn x d n e f z hz).contMDiffAt
    (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi : ContMDiff I (modelWithCornersSelf ℝ E4) ∞ I := I.contMDiff
  have hl := ((hi (T z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z ht.hasMFDerivAt
  have hg := (actualCoverOverlapAmbient_smoothAt x d n e f z hz).differentiableAt (by simp)
  have hr := hg.hasFDerivAt.hasMFDerivAt.comp z
    ((hi z).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (fun y => I (T y)) =ᶠ[𝓝 z]
      (fun y => actualCoverOverlapAmbient x d n e f (I y)) := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact actualCoverCoverTransition_ambient_value x d n e f y hy
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq he).mfderiv
  have hil := congrArg (fun L => L ((mfderiv I I T z) v))
    (actualModelInclusion_tangent I (T z))
  have hir := congrArg
    (fun L => (fderiv ℝ (actualCoverOverlapAmbient x d n e f) (I z)) (L v))
    (actualModelInclusion_tangent I z)
  exact hil.symm.trans ((hleft.symm.trans hright).trans hir)

theorem actualCoverCoverTransition_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z).toLinearMap.det =
    (fderiv ℝ (actualCoverOverlapAmbient x d n e f) ((modelWithCornersEuclideanHalfSpace 4) z)).toLinearMap.det := by
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  exact actualCoverCoverTransition_tangent x d n e f z hz v

#print axioms actualCoverCoverTransition_tangent
#print axioms actualCoverCoverTransition_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
