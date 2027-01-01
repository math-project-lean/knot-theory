import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTransitionMinor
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


theorem actualBoundaryTransition_normal_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    0 < actualHalfspaceJacobianMatrix
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u) 0 0 := by
  let T := (capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)
  have hs := actualBoundaryTransition_full_source x d n hn p q u hu
  have ht0 : (T (actualBoundaryModelInsert u)).val.ofLp 0 = 0 :=
    congrArg (fun z : EuclideanHalfSpace 4 => z.val.ofLp 0)
      (actualBoundaryTransition_full_value x d n hn p q u hu)
  rw [actualHalfspaceJacobianMatrix_normal_row]
  exact actualHalfspaceNormalCovector_positive T
    (actualFilledChartAt_transition_smooth x d n hn p.val q.val)
    (actualFilledChartAt_transition_smooth x d n hn q.val p.val)
    (actualBoundaryModelInsert u) hs rfl ht0

theorem actualBoundaryTransition_det_factor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u)).toLinearMap.det =
    actualHalfspaceJacobianMatrix
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u) 0 0 *
    (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)) u).toLinearMap.det := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  let A := actualHalfspaceJacobianMatrix T (actualBoundaryModelInsert u)
  have hs := actualBoundaryTransition_full_source x d n hn p q u hu
  have ht0 : (T (actualBoundaryModelInsert u)).val.ofLp 0 = 0 :=
    congrArg (fun z : EuclideanHalfSpace 4 => z.val.ofLp 0)
      (actualBoundaryTransition_full_value x d n hn p q u hu)
  have hrow : ∀ j : Fin 3, A 0 j.succ = 0 :=
    actualHalfspaceJacobianMatrix_normal_tangent_zero T
      (actualFilledChartAt_transition_smooth x d n hn p.val q.val)
      (actualBoundaryModelInsert u) hs rfl ht0
  have hm := congrArg Matrix.det (actualBoundaryTransition_matrix_minor x d n hn p q u hu)
  have hb := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) (fderiv ℝ B u).toLinearMap
  exact (actualHalfspaceJacobianMatrix_det T (actualBoundaryModelInsert u)).symm.trans
    ((normalFirstMatrix_det A hrow).trans (congrArg (fun r : ℝ => A 0 0 * r) (hm.trans hb)))

#print axioms actualBoundaryTransition_normal_positive
#print axioms actualBoundaryTransition_det_factor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
