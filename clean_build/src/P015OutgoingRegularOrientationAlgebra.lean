import P015OutgoingFixedProjectionDerivative
import P015OutgoingBoundaryPhysicalCalibration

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
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure GG41OutgoingPhysicalMeasure GC01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

theorem outgoingFixedCapParameter_boundary_regular
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w∈(outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source)
    (hr : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w∈
      range (capCoverInclusion x d n)) :
    outgoingBoundaryParameter x d n hn i (originalProductCoordinates w).1∈range (capCoverInclusion x d n) := by
  have hwf : w∈outgoingFixedParameterSource x d n hn B.gamma i := by
    rwa [outgoingFixedCapParameter_source] at hw
  let a : outgoingFixedParameterSource x d n hn B.gamma i := ⟨w,hwf⟩
  have he := outgoingFixedCapParameter_apply x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i a
  have hrp : outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
      (outgoingFixedParameterProduct x d n hn B.gamma i a)∈range (capCoverInclusion x d n) := by
    change outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i a.val∈_ at hr
    rw [he] at hr
    exact hr
  have hy := (outgoingAcceptedProductCap_regular_iff x d n B.gamma B.gamma_lt_width.le
    (outgoingFixedParameterProduct x d n hn B.gamma i a)).mp hrp
  exact outgoingRegularBoundary_has_cover x d n ⟨_,hy⟩

include hS

/-- The actual physical determinant sign is exactly the actual native signed
Jacobian sign, by the original target projection calibration. -/
theorem outgoingFixedSignedJacobian_negative_of_physical
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source)
    (hr : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w∈
      range (capCoverInclusion x d n))
    (hneg : outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1 *
      (fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w).toLinearMap.det < 0) :
    outgoingFixedSignedJacobian x d n S hn anchor B i p w < 0 := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let C := capFilledChartAt x d n hn p
  let z := C (e w)
  let a := actualFilledCoordinateCalibration x d n p z
  let b := outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1
  let D := mfderiv I (𝓡 4) (outgoingPhysicalChartInverse x d n hn p) z
  let J := fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w
  have hc : e w∈(euclideanChart I p).source := hw.2
  rw [euclideanChart_source] at hc
  have hz : z∈C.target := C.map_source hc.1
  have hzreg : C.symm z∈range (capCoverInclusion x d n) := by
    dsimp only [z]
    rwa [C.left_inv hc.1]
  have hp : 0<a*D.toLinearMap.det :=
    outgoingPhysicalChartInverse_calibrated_positive x d n hn p z hz hzreg
  have ha : a^2=1 := actualFilledCoordinateCalibration_sq x d n p z
  have hdet := outgoingFixedPhysicalParameter_coordinate_det x d n S hn anchor B hS i p w hw hr
  have heq : (a*D.toLinearMap.det)*outgoingFixedSignedJacobian x d n S hn anchor B i p w =
      b*(fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w).toLinearMap.det := by
    rw [hdet]
    change (a*D.toLinearMap.det)*(a*J.toLinearMap.det*b)=b*(D.toLinearMap.det*J.toLinearMap.det)
    calc
      _ = a^2*(b*(D.toLinearMap.det*J.toLinearMap.det)) := by ring
      _ = _ := by rw [ha,one_mul]
  exact neg_of_mul_neg_right (heq ▸ hneg) hp.le

#print axioms outgoingFixedCapParameter_boundary_regular
#print axioms outgoingFixedSignedJacobian_negative_of_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
