import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryLiftOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamPairOrientation
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/





def actualDoubleRawInteriorCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (side : Bool)
    (q : CapFilledCarrier x d n) (u : (Fin 3 → ℝ) × ℝ) : ℝ :=
  (if side then 1 else -1) * actualFilledCoordinateCalibration x d n q
    ((modelWithCornersEuclideanHalfSpace 4).symm (tangentNormalSplit4.symm u))

theorem actualDoubleRawInteriorCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (side : Bool)
    (q : CapFilledCarrier x d n) (u : (Fin 3 → ℝ) × ℝ) :
    actualDoubleRawInteriorCalibration x d n side q u ^ 2 = 1 := by
  unfold actualDoubleRawInteriorCalibration
  rw [mul_pow,actualFilledCoordinateCalibration_sq]
  cases side <;> norm_num

theorem actualDoubleRawInteriorCalibration_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (q y : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    actualDoubleRawInteriorCalibration x d n side q
      (tangentNormalSplit4 (extChartAt (modelWithCornersEuclideanHalfSpace 4) q y)) =
      (if side then 1 else -1) * actualFilledPointCalibration x d n hn q y := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  unfold actualDoubleRawInteriorCalibration actualFilledPointCalibration
  rw [tangentNormalSplit4.symm_apply_apply]
  change (if side then 1 else -1) * actualFilledCoordinateCalibration x d n q
    (I.symm (I (SourceCapFilledChartedSpace.capFilledChartAt x d n hn q y))) = _
  rw [I.left_inv]

theorem actualSeamCalibration_inverseBase (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ)
    (hu : u.1 ∈ (actualBoundaryPartialChart x d n hn p).target) :
    actualSeamCoordinateCalibration x d n hn p u =
      actualFilledPointCalibration x d n hn p.val
        ((actualBoundaryPartialChart x d n hn p).symm u.1).val := by
  have h := actualBoundaryCalibration_point_readback x d n hn p
    ((actualBoundaryPartialChart x d n hn p).symm u.1)
    ((actualBoundaryPartialChart x d n hn p).map_target hu)
  rw [(actualBoundaryPartialChart x d n hn p).right_inv hu] at h
  exact h

#print axioms actualDoubleRawInteriorCalibration_sq
#print axioms actualDoubleRawInteriorCalibration_readback
#print axioms actualSeamCalibration_inverseBase
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
