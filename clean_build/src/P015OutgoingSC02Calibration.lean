import P015OutgoingNativeCertificate
import P015OutgoingProjectionCalibration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceInteriorEuclideanCharts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The sign stored by the original D5 is definitionally the unchanged GC01
calibration in the same original native coordinate, including the divisor. -/
theorem outgoingSC02_same_original_calibration
    (p : capInteriorOpen x d n hn) (z : E4) :
    GG02.Native911.sc02ChartSign x d n hn p z =
      GC01.actualFilledCoordinateCalibration x d n p.val
        ((modelWithCornersEuclideanHalfSpace 4).symm z) := rfl

/-- Readback at the actual original native coordinate of the same cap point. -/
theorem outgoingSC02_at_original_native_coordinate
    (p : capInteriorOpen x d n hn) (q : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    GG02.Native911.sc02ChartSign x d n hn p
      (extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val q) =
        GC01.actualFilledPointCalibration x d n hn p.val q := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  change GC01.actualFilledCoordinateCalibration x d n p.val
    (I.symm (I (capFilledChartAt x d n hn p.val q))) =
      GC01.actualFilledCoordinateCalibration x d n p.val (capFilledChartAt x d n hn p.val q)
  rw [I.left_inv]

/-- The preferred actual Euclidean interior chart uses exactly that native
coordinate, so its outgoing physical sign is the original negative SC02 sign. -/
theorem outgoingSC02_at_actual_euclidean_chart
    (p : capInteriorOpen x d n hn) (q : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    GG02.Native911.sc02ChartSign x d n hn p
      (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p.val q) =
        GC01.actualFilledPointCalibration x d n hn p.val q :=
  outgoingSC02_at_original_native_coordinate x d n hn p q

theorem outgoingD5_target_sign_same_GC01
    (p : capInteriorOpen x d n hn) (q : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    Neg.neg (GG02.Native911.sc02ChartSign x d n hn p
      (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p.val q)) =
        Neg.neg (GC01.actualFilledPointCalibration x d n hn p.val q) := by
  letI := capFilledChartedSpace x d n hn
  rw [outgoingSC02_at_actual_euclidean_chart]

#print axioms outgoingSC02_same_original_calibration
#print axioms outgoingSC02_at_actual_euclidean_chart
#print axioms outgoingD5_target_sign_same_GC01
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
