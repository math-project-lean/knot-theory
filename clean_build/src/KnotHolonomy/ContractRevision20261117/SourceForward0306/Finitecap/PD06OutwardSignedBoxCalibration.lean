import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TrueCollarInnerJacobian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02
theorem innerDifferential_det (r ε : ℝ) : (innerDifferential r ε).det = -(r^3*(ε/4)) := by
  have inverse : normalFirstToLast.symm.toContinuousLinearMap.det = -1 := by
    have eq := LinearMap.det_comp normalFirstToLast.toContinuousLinearMap.toLinearMap normalFirstToLast.symm.toContinuousLinearMap.toLinearMap
    have ids : normalFirstToLast.toContinuousLinearMap.toLinearMap.comp normalFirstToLast.symm.toContinuousLinearMap.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro y
      exact normalFirstToLast.apply_symm_apply y
    rw [ids] at eq
    change LinearMap.det (LinearMap.id : V 4 →ₗ[ℝ] V 4) = normalFirstToLast.toContinuousLinearMap.det * normalFirstToLast.symm.toContinuousLinearMap.det at eq
    rw [LinearMap.det_id,normalFirstToLast_det] at eq;linarith
  change LinearMap.det (normalFirstToLast.symm.toContinuousLinearMap.toLinearMap.comp (collarDiag r (ε/4)).toLinearMap) = _
  rw [LinearMap.det_comp]
  change normalFirstToLast.symm.toContinuousLinearMap.det * (collarDiag r (ε/4)).det = _
  rw [inverse,collarDiag_det,neg_one_mul]
def signInteger (s : ℝ) : ℤ := if 0 < s then 1 else -1
theorem cast_signInteger (s : ℝ) (h : s^2 = 1) : (signInteger s : ℝ) = s := by
  have h' : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h' with a|a
  · have : s=1 := by linarith
    subst s;norm_num [signInteger]
  · have : s= -1 := by linarith
    subst s;norm_num [signInteger]
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
theorem actual_box_calibration (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (p : actualBoundary x d n hn) (u : Raw3) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    0 < (fderiv ℝ (trueSeamClock u r ε) 0).det *
      actualDoubleGeneratorCalibration x d n hn (.inr p) (u,ε/4) * (signInteger (SC09.outwardBoundarySign x d n hn p u) : ℝ) := by
  rw [(innerDifferential_atZero u r ε).fderiv,innerDifferential_det,cast_signInteger _ (SC09.outwardBoundarySign_square x d n hn p u)]
  let s := actualBoundaryCoordinateCalibration x d n hn p u
  change 0 < -(r^3*(ε/4)) * s * (-s)
  have eq : s^2 = 1 := actualSeamCoordinateCalibration_sq x d n hn p (u,ε/4)
  have p0 : 0 < r^3*(ε/4) := by positivity
  rw [show -(r^3*(ε/4))*s*(-s) = (r^3*(ε/4))*s^2 by ring,eq,mul_one]
  exact p0
#print axioms actual_box_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
