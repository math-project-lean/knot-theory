import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOverlapInverseJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedOverlapOrientation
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

theorem actualCoverAxisTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    let S := (capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)
    0 < actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm (S z)) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) S z).toLinearMap.det *
      actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let S := (capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)
  let T := (capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)
  have ht : S z ∈ T.source := S.map_source hz
  have hp := actualAxisCoverTransition_calibrated_positive x d n hn p e (S z) ht
  have hback : (capFilledAxisChart x d n hn p).symm (S z) =
      (capFilledCoverChart x d n e).symm z := (capFilledAxisChart x d n hn p).left_inv hz.2
  rw [hback] at hp
  have hd := actualHalfspaceOverlap_inverse_det S
    (capCoverAxisTransition_smoothOn x d n hn p e)
    (capAxisCoverTransition_smoothOn x d n hn p e) z hz
  have hds : (mfderiv I I S z).toLinearMap.det *
      (mfderiv I I T (S z)).toLinearMap.det = 1 := by
    exact (mul_comm _ _).trans hd
  have ha : actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm (S z)) ^ 2 = 1 := by
    unfold actualAxisChartCalibration
    rw [mul_pow,jacobianCalibration_sq]
    have h := jacobianCalibration_sq (actualTubeAmbientJacobian x d p
      (capFullLocalProductCover x d n p ((capFullModelChart x d p).symm (S z))))
    exact (congrArg (fun r : ℝ => r*1) h).trans (mul_one 1)
  have hb : actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z) ^ 2 = 1 :=
    jacobianCalibration_sq _
  exact calibrated_inverse_positive _ _ _ _ ha hb hds hp

#print axioms actualCoverAxisTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
