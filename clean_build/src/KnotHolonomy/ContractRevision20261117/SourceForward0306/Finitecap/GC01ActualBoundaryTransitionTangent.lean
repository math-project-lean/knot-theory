import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTransitionReadback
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





open SourceCapCoverAxisCompatibility




/-- Exact original boundary derivative is the tangential restriction of the
actual original full-chart derivative. The identity is proved by differentiating
the original coordinate readback, not by choosing an abstract isomorphism. -/
theorem actualBoundaryTransition_full_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) (v : Fin 3 → ℝ) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u)) (tangentialInsertCLM4 v) =
    tangentialInsertCLM4
      ((fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn q)) u) v) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let T := (capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  have hs := actualBoundaryTransition_full_source x d n hn p q u hu
  have ht := ((actualFilledChartAt_transition_smooth x d n hn p.val q.val _ hs).contMDiffAt
    (T.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hb : DifferentiableAt ℝ B u :=
    ((actualBoundaryPartialChart_transition_smooth x d n hn p q u hu).contDiffAt
      (B.open_source.mem_nhds hu)).differentiableAt (by simp)
  have hl := ht.hasMFDerivAt.comp u
    ((actualBoundaryModelInsert_smooth u).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr := ((actualBoundaryModelInsert_smooth (B u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    hb.hasFDerivAt.hasMFDerivAt
  have he : (fun y => T (actualBoundaryModelInsert y)) =ᶠ[𝓝 u]
      (fun y => actualBoundaryModelInsert (B y)) := by
    filter_upwards [B.open_source.mem_nhds hu] with y hy
    exact actualBoundaryTransition_full_value x d n hn p q y hy
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq he).mfderiv
  have hlin := congrArg (fun w => (mfderiv I I T (actualBoundaryModelInsert u)) w)
    (actualBoundaryModelInsert_tangent u v)
  have hri := actualBoundaryModelInsert_tangent (B u) ((fderiv ℝ B u) v)
  exact hlin.symm.trans ((hleft.symm.trans hright).trans hri)

#print axioms actualBoundaryTransition_full_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
