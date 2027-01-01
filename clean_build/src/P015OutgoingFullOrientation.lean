import P015OutgoingRegularOrientationAlgebra
import P015OutgoingFixedPhysicalVolume
import P015OutgoingSC02Calibration

/-! Actual original outgoing product orientation. The literal native fixed
parameter has negative signed Jacobian relative to the positive cap atlas,
and positive signed Jacobian relative to the original outgoing negative SC02
calibration. The proof includes all native sheets and ramification axes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceInteriorEuclideanCharts
open SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41Product GG41ProductMeasure GG41OutgoingPhysicalMeasure GC01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
include hS

theorem outgoingFixedSignedJacobian_negative_regular
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source)
    (hr : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w∈
      range (capCoverInclusion x d n)) :
    outgoingFixedSignedJacobian x d n S hn anchor B i p w < 0 := by
  letI := capFilledChartedSpace x d n hn
  let u := (originalProductCoordinates w).1
  let s := (originalProductCoordinates w).2
  let q := outgoingBoundaryPhysicalParameter x d n hn i u
  let V := physicalFourVolume (Fin.cons q (fun j : Fin 3 =>
    fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u ((Pi.basisFun ℝ (Fin 3)) j)))
  let a := (outgoingPhysicalFlowTangent x d q s).toLinearMap.det / 2
  let b := outgoingBoundaryOrientation x d n hn i.val u
  have hwr : w∈(outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source := hw.1
  have hbound := outgoingFixedCapParameter_boundary_regular x d n S hn anchor B i w hwr hr
  have hwf : w∈outgoingFixedParameterSource x d n hn B.gamma i := by
    rwa [outgoingFixedCapParameter_source] at hwr
  have hu := (outgoingFixedParameterSource_mem x d n hn B.gamma i ⟨w,hwf⟩).1
  have hsign : b*V<0 := outgoingFixedBoundary_physical_calibration x d n hn i u hu hbound
  have hvol := outgoingFixedCapParameter_physical_volume x d n hn
    B.gamma B.gamma_pos B.gamma_lt_width.le i w hw.1 hbound
  have hdet : (fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w).toLinearMap.det = a*V :=
    (physicalFourVolume_det (fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w)).symm.trans hvol
  have ha : 0<a := div_pos (outgoingPhysicalFlowTangent_det_pos x d q s) (by norm_num)
  apply outgoingFixedSignedJacobian_negative_of_physical x d n S hn anchor B hS i p w hw hr
  rw [hdet]
  change b*(a*V)<0
  calc
    b*(a*V)=a*(b*V) := by ring
    _ < 0 := mul_neg_of_pos_of_neg ha hsign

/-- The literal full native outgoing product parameter carries the original
inward-normal-first boundary orientation with raw time last to the negative
of the original positive cap orientation, on the whole accepted interval. -/
theorem outgoingFixedSignedJacobian_negative
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source) :
    outgoingFixedSignedJacobian x d n S hn anchor B i p w < 0 := by
  apply outgoingFixedSignedJacobian_negative_of_regular x d n S hn anchor B hS i p
    (fun z hz hr => outgoingFixedSignedJacobian_negative_regular x d n S hn anchor B hS i p z hz hr) w hw

/-- Explicit positive signed Jacobian relative to the original outgoing
negative cap orientation. This is the actual fixed native coordinate map. -/
theorem outgoingFixedCapParameter_negativeCap_orientation
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source) :
    0 < -GC01.actualFilledCoordinateCalibration x d n p
      (capFilledChartAt x d n hn p
        (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w)) *
      (fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w).toLinearMap.det *
      outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1 := by
  have h := outgoingFixedSignedJacobian_negative x d n S hn anchor B hS i p w hw
  change 0 < -_ * _ * _
  simpa only [outgoingFixedSignedJacobian,neg_mul] using neg_pos.mpr h

/-- The full product orientation equals the sign required by the actual
original D5 receiver: literal negative SC02 calibration in the same chart. -/
theorem outgoingFixedCapParameter_originalSC02_orientation
    (i : OutgoingChartIndex x d n hn) (p : capInteriorOpen x d n hn) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p.val).source) :
    letI := capFilledChartedSpace x d n hn
    0 < -(GG02.Native911.sc02ChartSign x d n hn p
      (outgoingFixedOrientationChart x d n S hn anchor B i p.val w)) *
      (fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p.val) w).toLinearMap.det *
      outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1 := by
  letI := capFilledChartedSpace x d n hn
  change 0 < -(GG02.Native911.sc02ChartSign x d n hn p
    (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p.val
      (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w))) * _ * _
  rw [outgoingSC02_at_actual_euclidean_chart]
  exact outgoingFixedCapParameter_negativeCap_orientation x d n S hn anchor B hS i p.val w hw

#print axioms outgoingFixedSignedJacobian_negative
#print axioms outgoingFixedCapParameter_originalSC02_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
