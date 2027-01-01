import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TimeFirstBoxLocalIntegralDegree
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualOrientedPointChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
def correctedClockAxes (s : ℝ) (h : s^2=1) : V 4 ≃L[ℝ] V 4 :=
  tangentNormalSplit4.trans ((PD05.actualPointOrientationCorrectionIso s h).trans tangentNormalSplit4.symm)
theorem correctedClockAxes_det (s : ℝ) (h : s^2=1) : (correctedClockAxes s h).toLinearMap.det = (PD05.actualPointOrientationCorrection s).det := by
  change LinearMap.det (tangentNormalSplit4.symm.toLinearMap.comp ((PD05.actualPointOrientationCorrectionIso s h).toLinearMap.comp tangentNormalSplit4.toLinearMap)) = _
  exact LinearMap.det_conj (PD05.actualPointOrientationCorrection s).toLinearMap tangentNormalSplit4.symm.toLinearEquiv
theorem correctedClockAxes_recovers_unit (s : ℝ) (h : s^2=1) :
    let J := correctedClockAxes s h
    integralRelativeHomologyMap 4 (J : C(V 4,V 4)) (PD05.linearPreservesPuncture J) (signInteger (-s) • (-literalFourClass)) = literalFourClass := by
  let J := correctedClockAxes s h
  have deg := integralRelativeHomologyMap_linearEquiv_eq_det_sign J
  have dim : Module.finrank ℝ (V 4) = 4 := by simp [V]
  rw [dim] at deg
  have pos : 0 < J.toLinearMap.det * s := (correctedClockAxes_det s h).symm ▸ PD05.actualPointOrientationCorrection_det_pos s h
  have sq : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp sq with hp|hn
  · have e : s=1 := by linarith
    have dj : 0<J.toLinearMap.det := by simpa [e] using pos
    rw [sign_pos dj] at deg
    change integralRelativeHomologyMap 4 (J : C(V 4,V 4)) _ _ = _
    rw [deg];simp [signInteger,e]
  · have e : s= -1 := by linarith
    have dj : J.toLinearMap.det<0 := by rw [e] at pos;linarith
    rw [sign_neg dj] at deg
    change integralRelativeHomologyMap 4 (J : C(V 4,V 4)) _ _ = _
    rw [deg];simp [signInteger,e]
theorem genuine_signed_box_integral_unit (s : ℝ) (h : s^2=1) (r ε : ℝ) (hr : 0<r) (he : 0<ε) (p : V 4) (hp : ∀ i,|p i|<1) :
    let J := correctedClockAxes s h
    let g := centeredTimeFirstBox r ε hr he p
    let m := (PD05.linearPreservesPuncture (innerBoxEquiv r ε hr he)).comp (centeredClamp_avoids p hp)
    integralRelativeHomologyMap 4 ((J : C(V 4,V 4)).comp g) ((PD05.linearPreservesPuncture J).comp m)
      (signInteger (-s) • wallCubeClass) = literalFourClass := by
  let J := correctedClockAxes s h
  let g := centeredTimeFirstBox r ε hr he p
  let m := (PD05.linearPreservesPuncture (innerBoxEquiv r ε hr he)).comp (centeredClamp_avoids p hp)
  have comp := integralRelativeHomologyMap_comp 4 g (J : C(V 4,V 4)) m (PD05.linearPreservesPuncture J)
  have eq := LinearMap.congr_fun comp (signInteger (-s) • wallCubeClass)
  change _ = integralRelativeHomologyMap 4 (J : C(V 4,V 4)) _ (integralRelativeHomologyMap 4 g m (signInteger (-s) • wallCubeClass)) at eq
  have raw := signedTimeFirstBox_localClass r ε hr he p hp
  change integralRelativeHomologyMap 4 g m wallCubeClass = -literalFourClass at raw
  let F := integralRelativeHomologyMap 4 g m
  have v : F (signInteger (-s) • wallCubeClass) = signInteger (-s) • (-literalFourClass) :=
    (map_zsmul F _ _).trans (congrArg (fun u => signInteger (-s) • u) raw)
  exact eq.trans ((congrArg (integralRelativeHomologyMap 4 (J : C(V 4,V 4)) (PD05.linearPreservesPuncture J)) v).trans (correctedClockAxes_recovers_unit s h))
#print axioms genuine_signed_box_integral_unit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
