import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTransitionTangent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTangentRow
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

theorem tangentialInsert_single (j : Fin 3) :
    tangentialInsertCLM4 (Pi.single j 1) = WithLp.toLp 2 (Pi.single j.succ 1) := by
  ext k
  cases k using Fin.cases <;> simp [tangentialInsertCLM4,tangentialInsert4,Pi.single_apply]

/-- Actual boundary derivative matrix is exactly the ordered tangential
minor of the original full derivative, including its original coordinates. -/
theorem actualBoundaryTransition_matrix_minor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    (actualHalfspaceJacobianMatrix
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u)).submatrix Fin.succ (0 : Fin 4).succAbove =
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
      (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn q)) u).toLinearMap := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  ext i j
  have hj : (0 : Fin 4).succAbove j = j.succ := by fin_cases j <;> rfl
  have h := congrArg (fun w : E4 => w.ofLp i.succ)
    (actualBoundaryTransition_full_tangent x d n hn p q u hu (Pi.single j 1))
  rw [tangentialInsert_single] at h
  simp only [tangentialInsert4_succ] at h
  simp only [Matrix.submatrix_apply,hj]
  simp [actualHalfspaceJacobianMatrix,LinearMap.toMatrix_apply,actualHalfspaceJacobianCoordinates]
  exact h

#print axioms tangentialInsert_single
#print axioms actualBoundaryTransition_matrix_minor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
