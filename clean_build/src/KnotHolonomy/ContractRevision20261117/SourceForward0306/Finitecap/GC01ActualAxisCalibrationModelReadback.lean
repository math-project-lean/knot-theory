import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelTubeJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelNormalIndependence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisOrientedOverlap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility

theorem jacobianCalibration_product (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    jacobianCalibration (a*b) = jacobianCalibration a * jacobianCalibration b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [jacobianCalibration,not_lt_of_gt ha,not_lt_of_gt hb,mul_pos_of_neg_of_neg ha hb]
  · simp [jacobianCalibration,not_lt_of_gt ha,hb,not_lt_of_gt (mul_neg_of_neg_of_pos ha hb)]
  · simp [jacobianCalibration,ha,not_lt_of_gt hb,not_lt_of_gt (mul_neg_of_pos_of_neg ha hb)]
  · simp [jacobianCalibration,ha,hb,mul_pos ha hb]

/-- Exact original calibration in ordinary model coordinates, evaluated at
original covered point. The axis is included without differentiating q_n. -/
theorem actualAxisCalibration_model_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualAxisChartCalibration x d n p a = jacobianCalibration
      (actualModelTubeLinear x d p
        (capFullModelEmbedding x d p (capFullLocalProductCover x d n p a))).det := by
  unfold actualAxisChartCalibration actualFilledChartCalibration actualTubeAmbientCalibration
  rw [←actualModelTube_det_factor x d p (capFullLocalProductCover x d n p a)]
  rw [jacobianCalibration_product _ _
    (actualModelTube_det_ne_zero x d p (capFullLocalProductCover x d n p a))
    (actualFullModelJacobian_ne_zero x d p (capFullLocalProductCover x d n p a))]
  rw [actualFullModelLinear_cover_invariant]
  have hs := jacobianCalibration_sq (actualFullModelLinear x d p a).det
  calc
    _ = jacobianCalibration
        (actualModelTubeLinear x d p
          (capFullModelEmbedding x d p (capFullLocalProductCover x d n p a))).det *
          jacobianCalibration (actualFullModelLinear x d p a).det ^ 2 := by ring
    _ = _ := by rw [hs,mul_one]

#print axioms actualAxisCalibration_model_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
