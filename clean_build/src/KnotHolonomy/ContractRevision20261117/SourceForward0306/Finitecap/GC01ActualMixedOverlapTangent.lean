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


theorem actualAxisCoverTransition_tangent_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source)
    (v : E4) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z) v =
    (fderiv ℝ (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
      (actualModelProjectionAmbient x d n p z)) ((actualModelProjectionLinear x d n p z) v) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)
  let A := actualBallAmbientChart (capCoverBallProjection x d n e)
  have ht := ((capAxisCoverTransition_smoothOn x d n hn p e z hz).contMDiffAt
    (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi : ContMDiff I (modelWithCornersSelf ℝ E4) ∞ I := I.contMDiff
  have hl := ((hi (T z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z ht.hasMFDerivAt
  have hs : z ∈ (capFullModelChart x d p).target := by
    have hs := hz.1
    change z ∈ (capFilledAxisChart x d n hn p).target at hs
    rwa [capFilledAxisChart_target] at hs
  have hp := (actualModelProjection_smoothAt x d n p z hs
    (capAxisCoverTransition_nonzero x d n hn p e z hz)).mdifferentiableAt (by simp)
  have hA := ((A.smooth _ (actualAxisCoverTransition_ambient_source x d n hn p e z hz)).contDiffAt
    (A.ambient.open_source.mem_nhds (actualAxisCoverTransition_ambient_source x d n hn p e z hz)))
  have hr := ((hA.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt.comp z hp.hasMFDerivAt
  have he : (fun y => I (T y)) =ᶠ[𝓝 z]
      (fun y => A.ambient (actualModelProjectionAmbient x d n p y)) := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact actualAxisCoverTransition_ambient_value x d n hn p e y hy
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq he).mfderiv
  have hil := congrArg (fun L => L ((mfderiv I I T z) v))
    (actualModelInclusion_tangent I (T z))
  exact hil.symm.trans (hleft.symm.trans hright)

#print axioms actualAxisCoverTransition_tangent_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
