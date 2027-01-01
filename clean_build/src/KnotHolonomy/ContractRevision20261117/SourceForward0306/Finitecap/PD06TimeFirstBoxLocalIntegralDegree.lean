import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06WallClampHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OutwardSignedBoxCalibration
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
def innerBoxEquiv (r ε : ℝ) (hr : 0<r) (he : 0<ε) : V 4 ≃L[ℝ] V 4 := by
  let L := innerDifferential r ε
  have det : L.det ≠ 0 := by
    rw [show L.det = _ from innerDifferential_det r ε]
    exact neg_ne_zero.mpr (mul_pos (pow_pos hr 3) (div_pos he (by norm_num))).ne'
  have ker : L.ker = ⊥ := by
    by_contra bad;exact det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr bad)
  exact ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
theorem clockDifference_exact (u : Raw3) (r ε : ℝ) (p y : V 4) (hp : ∀ i,|p i|<1) :
    trueSeamClock u r ε y - trueSeamClock u r ε p = innerDifferential r ε (centeredClamp p y) := by
  have eq (i : Fin 4) : unitClamp (p i) = p i := unitClamp_eq _ ⟨(abs_lt.mp (hp i)).1.le,(abs_lt.mp (hp i)).2.le⟩
  apply normalFirstToLast.injective;rw [map_sub]
  change nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm _)) -
    nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm _)) =
    normalFirstToLast (normalFirstToLast.symm (collarDiag r (ε/4) (centeredClamp p y)))
  simp only [ContinuousLinearEquiv.apply_symm_apply];ext i;fin_cases i
  · change (u 0 + r*unitClamp (y 0))-(u 0+r*unitClamp (p 0))= r*(unitClamp (y 0)-p 0);rw [eq];ring
  · change (u 1 + r*unitClamp (y 1))-(u 1+r*unitClamp (p 1))= r*(unitClamp (y 1)-p 1);rw [eq];ring
  · change (u 2 + r*unitClamp (y 2))-(u 2+r*unitClamp (p 2))= r*(unitClamp (y 2)-p 2);rw [eq];ring
  · change ε/4*(unitClamp (y 3)+1)-ε/4*(unitClamp (p 3)+1)= ε/4*(unitClamp (y 3)-p 3);rw [eq];ring
def centeredTimeFirstBox (r ε : ℝ) (hr : 0<r) (he : 0<ε) (p : V 4) : C(V 4,V 4) :=
  ((innerBoxEquiv r ε hr he : V 4 ≃L[ℝ] V 4) : C(V 4,V 4)).comp (centeredClamp p)
theorem centeredTimeFirstBox_eq_clock (u : Raw3) (r ε : ℝ) (hr : 0<r) (he : 0<ε) (p y : V 4) (hp : ∀ i,|p i|<1) :
    centeredTimeFirstBox r ε hr he p y = trueSeamClock u r ε y - trueSeamClock u r ε p := (clockDifference_exact u r ε p y hp).symm
theorem signedTimeFirstBox_localClass (r ε : ℝ) (hr : 0<r) (he : 0<ε) (p : V 4) (hp : ∀ i,|p i|<1) :
    let L := innerBoxEquiv r ε hr he
    let m := (PD05.linearPreservesPuncture L).comp (centeredClamp_avoids p hp)
    integralRelativeHomologyMap 4 (centeredTimeFirstBox r ε hr he p) m wallCubeClass = -literalFourClass := by
  let L := innerBoxEquiv r ε hr he
  let m := (PD05.linearPreservesPuncture L).comp (centeredClamp_avoids p hp)
  have c := integralRelativeHomologyMap_comp 4 (centeredClamp p) (L : C(V 4,V 4)) (centeredClamp_avoids p hp) (PD05.linearPreservesPuncture L)
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign L
  have hd : Module.finrank ℝ (V 4) = 4 := by simp [V]
  have neg : LinearMap.det L.toLinearMap < 0 := by
    change (innerDifferential r ε).det < 0;rw [innerDifferential_det];exact neg_neg_of_pos (mul_pos (pow_pos hr 3) (div_pos he (by norm_num)))
  rw [hd,sign_neg neg] at h
  have hc := LinearMap.congr_fun c wallCubeClass
  change integralRelativeHomologyMap 4 (centeredTimeFirstBox r ε hr he p) m wallCubeClass =
    integralRelativeHomologyMap 4 (L : C(V 4,V 4)) (PD05.linearPreservesPuncture L) (integralRelativeHomologyMap 4 (centeredClamp p) (centeredClamp_avoids p hp) wallCubeClass) at hc
  rw [actualClamp_literalFourClass p hp] at hc
  exact hc.trans (by simpa using LinearMap.congr_fun h literalFourClass)
#print axioms centeredTimeFirstBox_eq_clock
#print axioms signedTimeFirstBox_localClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
