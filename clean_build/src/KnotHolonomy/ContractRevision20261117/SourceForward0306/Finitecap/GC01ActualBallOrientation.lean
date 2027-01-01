import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01JacobianCalibration
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeTangent
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas

def actualBallChartJacobian (p : ClosedBall4) (z : E4) : ℝ :=
  (fderiv ℝ (actualBallAmbientChart p).ambient z).toLinearMap.det

def actualBallChartCalibration (p : ClosedBall4) (z : E4) : ℝ :=
  jacobianCalibration (actualBallChartJacobian p z)

/-- Canonical reference is the ORIGINAL ambient ordered E4 orientation.
The actual chosen halfspace chart may have either sign; invertibility is
proved from its existing genuine ambient inverse. -/
theorem actualBallChartJacobian_ne_zero (p : ClosedBall4) (z : E4)
    (hz : z ∈ (actualBallAmbientChart p).ambient.source) :
    actualBallChartJacobian p z ≠ 0 :=
  smoothLocalChart_det_ne_zero (actualBallAmbientChart p).ambient
    (actualBallAmbientChart p).smooth (actualBallAmbientChart p).smooth_symm z hz

theorem actualBallChart_calibration_positive (p : ClosedBall4) (z : E4)
    (hz : z ∈ (actualBallAmbientChart p).ambient.source) :
    0 < actualBallChartCalibration p z * actualBallChartJacobian p z :=
  jacobianCalibration_mul_pos _ (actualBallChartJacobian_ne_zero p z hz)

theorem actualBallChart_calibration_locallyConstant (p : ClosedBall4) (z : E4)
    (hz : z ∈ (actualBallAmbientChart p).ambient.source) :
    ∀ᶠ y in 𝓝 z, actualBallChartCalibration p y = actualBallChartCalibration p z := by
  have h := smoothLocalChart_positiveSign_locallyConstant (actualBallAmbientChart p).ambient
    (actualBallAmbientChart p).smooth (actualBallAmbientChart p).smooth_symm z hz
  filter_upwards [h] with y hy
  change (if 0 < actualBallChartJacobian p y then (1 : ℝ) else -1) =
    (if 0 < actualBallChartJacobian p z then (1 : ℝ) else -1)
  change (0 < actualBallChartJacobian p y ↔ 0 < actualBallChartJacobian p z) at hy
  by_cases hzpos : 0 < actualBallChartJacobian p z
  · simp only [if_pos hzpos,if_pos (hy.mpr hzpos)]
  · have hyneg : ¬ 0 < actualBallChartJacobian p y := fun h => hzpos (hy.mp h)
    simp only [if_neg hzpos,if_neg hyneg]

/-- Concrete original ball-chart cocycle, calibrated against the same
ambient E4 volume. Positivity is an OUTPUT of actual Jacobian signs. -/
theorem actualBall_overlap_calibrated_positive (p q z : ClosedBall4)
    (hp : z ∈ (chartAt (EuclideanHalfSpace 4) p).source)
    (hq : z ∈ (chartAt (EuclideanHalfSpace 4) q).source) :
    0 < actualBallChartCalibration q z.val *
      (fderiv ℝ (fun u => (actualBallAmbientChart q).ambient
        ((actualBallAmbientChart p).ambient.symm u))
        ((actualBallAmbientChart p).ambient z.val)).toLinearMap.det *
      actualBallChartCalibration p z.val := by
  have hpa : z.val ∈ (actualBallAmbientChart p).ambient.source := by
    rwa [actualBall_chart_source] at hp
  have hqa : z.val ∈ (actualBallAmbientChart q).ambient.source := by
    rwa [actualBall_chart_source] at hq
  exact calibrated_transition_positive _ _ _
    (actualBallChartJacobian_ne_zero p z.val hpa)
    (actualBallChartJacobian_ne_zero q z.val hqa)
    (smoothLocalCharts_transition_det (actualBallAmbientChart p).ambient
      (actualBallAmbientChart q).ambient (actualBallAmbientChart p).smooth
      (actualBallAmbientChart p).smooth_symm (actualBallAmbientChart q).smooth z.val hpa hqa)

#print axioms actualBallChartJacobian_ne_zero
#print axioms actualBallChart_calibration_positive
#print axioms actualBallChart_calibration_locallyConstant
#print axioms actualBall_overlap_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
