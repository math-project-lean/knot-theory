import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FirstCopyJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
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





/-- Interior-chart calibration for F union -F in the SAME standard double
charts already constructed. Seam extension is a separate remaining law. -/
def actualDoubleInteriorCanonicalCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (side : Bool) (p : CapFilledCarrier x d n) (u : E4) : ℝ :=
  (if side then (1 : ℝ) else -1) *
    actualFilledCoordinateCalibration x d n p ((modelWithCornersEuclideanHalfSpace 4).symm u)

theorem actualDoubleInteriorCanonicalCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (side : Bool) (p : CapFilledCarrier x d n) (u : E4) :
    actualDoubleInteriorCanonicalCalibration x d n side p u ^ 2 = 1 := by
  unfold actualDoubleInteriorCanonicalCalibration
  rw [mul_pow,actualFilledCoordinateCalibration_sq]
  cases side <;> norm_num

/-- The previously verified literal first-copy Jacobian +1 is now calibrated
against the canonical original FULL-F orientation, not an arbitrary chart sign.
This is the actual interior inclusion; full seam extension is not claimed. -/
theorem actualFirstCopy_canonical_interior_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ u ∈ (extChartAt I p).target ∩ {z : E4 | 0 < z.ofLp 0},
      0 < actualDoubleInteriorCanonicalCalibration x d n true p
          (originalFirstCopyCoordinateMap x d n hn p u) *
        (fderiv ℝ (originalFirstCopyCoordinateMap x d n hn p) u).toLinearMap.det *
        actualFilledCoordinateCalibration x d n p (I.symm u) := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro u hu
  rw [originalFirstCopyCoordinateMap_eq_id x d n hn p u hu,
    originalFirstCopyCoordinateMap_det_pos x d n hn p u hu]
  change 0 < (1 * actualFilledCoordinateCalibration x d n p (I.symm u)) * 1 *
    actualFilledCoordinateCalibration x d n p (I.symm u)
  have hs := actualFilledCoordinateCalibration_sq x d n p (I.symm u)
  nlinarith

#print axioms actualDoubleInteriorCanonicalCalibration_sq
#print axioms actualFirstCopy_canonical_interior_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
