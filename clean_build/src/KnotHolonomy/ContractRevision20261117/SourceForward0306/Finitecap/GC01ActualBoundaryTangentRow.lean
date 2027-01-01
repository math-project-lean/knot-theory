import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryNormalRow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryOrientationMinor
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





theorem actualHalfspaceNormalCovector_tangent_zero
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source)
    (hz0 : z.val.ofLp 0 = 0) (ht0 : (T z).val.ofLp 0 = 0)
    (v : E4) (hv : v.ofLp 0 = 0) : actualHalfspaceNormalCovector T z v = 0 := by
  have hp := actualHalfspaceNormalCovector_nonneg T hT z hz hz0 ht0 v (by rw [hv])
  have hm := actualHalfspaceNormalCovector_nonneg T hT z hz hz0 ht0 (-v) (by
    change 0 ≤ -(v.ofLp 0)
    rw [hv,neg_zero])
  rw [map_neg] at hm
  linarith

def actualHalfspaceJacobianCoordinates
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (z : EuclideanHalfSpace 4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap.comp
    ((mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap)

def actualHalfspaceJacobianMatrix
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (z : EuclideanHalfSpace 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) (actualHalfspaceJacobianCoordinates T z)

theorem actualHalfspaceJacobianMatrix_normal_row
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (z : EuclideanHalfSpace 4) (j : Fin 4) :
    actualHalfspaceJacobianMatrix T z 0 j =
      actualHalfspaceNormalCovector T z (WithLp.toLp 2 (Pi.single j 1)) := by
  simp [actualHalfspaceJacobianMatrix,LinearMap.toMatrix_apply,
    actualHalfspaceJacobianCoordinates,actualHalfspaceNormalCovector]
  rfl

theorem actualHalfspaceJacobianMatrix_det
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (z : EuclideanHalfSpace 4) :
    (actualHalfspaceJacobianMatrix T z).det =
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.det := by
  have hm := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) (actualHalfspaceJacobianCoordinates T z)
  have hc := LinearMap.det_conj
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ))
  exact hm.trans hc

theorem actualHalfspaceJacobianMatrix_normal_tangent_zero
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (hT : ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source)
    (z : EuclideanHalfSpace 4) (hz : z ∈ T.source)
    (hz0 : z.val.ofLp 0 = 0) (ht0 : (T z).val.ofLp 0 = 0) (j : Fin 3) :
    actualHalfspaceJacobianMatrix T z 0 j.succ = 0 := by
  rw [actualHalfspaceJacobianMatrix_normal_row]
  exact actualHalfspaceNormalCovector_tangent_zero T hT z hz hz0 ht0 _ (by simp)

#print axioms actualHalfspaceNormalCovector_tangent_zero
#print axioms actualHalfspaceJacobianMatrix_normal_row
#print axioms actualHalfspaceJacobianMatrix_det
#print axioms actualHalfspaceJacobianMatrix_normal_tangent_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
