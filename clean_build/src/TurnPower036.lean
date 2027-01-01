import PhaseGauge036

noncomputable section

open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def pairComplex : Axis2 ≃L[ℝ] ℂ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm)

theorem pairComplex_real (z : Axis2) : (pairComplex z).re = z 0 := rfl

theorem pairComplex_imag (z : Axis2) : (pairComplex z).im = z 1 := rfl

theorem pairComplex_turn (z : Axis2) :
    pairComplex (planeTurn z) = Complex.I * pairComplex z := by
  apply Complex.ext
  · simp [pairComplex_real, pairComplex_imag, (planeTurn_coord z).1, Complex.mul_re]
  · simp [pairComplex_real, pairComplex_imag, (planeTurn_coord z).2, Complex.mul_im]

theorem pairComplex_norm (z : Axis2) : ‖pairComplex z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, ← normTwo_sq z]
  simp only [Complex.normSq_apply, pairComplex_real, pairComplex_imag, normTwo, pow_two]

private def turnFactor (m : ℕ) (Q : Axis2 →L[ℝ] Axis2) : ℂ :=
  (pairComplex (Q (axialBasis 0))) ^ m

private theorem turnFactor_norm (m : ℕ) (Q : Axis2 →L[ℝ] Axis2)
    (h : ‖Q (axialBasis 0)‖ = 1) : ‖turnFactor m Q‖ = 1 := by
  rw [turnFactor, norm_pow, pairComplex_norm, h, one_pow]

private def axisRank (i : Fin 2) : Axis2 →L[ℝ] (Axis2 →L[ℝ] Axis2) :=
  ContinuousLinearMap.smulRightL ℝ Axis2 Axis2 (EuclideanSpace.proj i)

private theorem axisRank_apply (i : Fin 2) (u z : Axis2) :
    axisRank i u z = z i • u := rfl

def turnPower (m : ℕ) (Q : Axis2 →L[ℝ] Axis2) : Axis2 →L[ℝ] Axis2 :=
  axisRank 0 (pairComplex.symm (turnFactor m Q)) +
    axisRank 1 (pairComplex.symm (turnFactor m Q * (Complex.I * (Q.det : ℂ))))

theorem turnPower_read (m : ℕ) (Q : Axis2 →L[ℝ] Axis2) (z : Axis2) :
    pairComplex (turnPower m Q z) =
      (pairComplex (Q (axialBasis 0))) ^ m *
        ((z 0 : ℂ) + Complex.I * (Q.det : ℂ) * (z 1 : ℂ)) := by
  simp only [turnPower, ContinuousLinearMap.add_apply, axisRank_apply, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Complex.real_smul, turnFactor]
  ring

private theorem acw_pairComplex (u v : Axis2) :
    acw u v = (pairComplex u).re * (pairComplex v).im -
      (pairComplex u).im * (pairComplex v).re := by
  simp only [acw, pairComplex_real, pairComplex_imag]

theorem turnPower_det (m : ℕ) (Q : Axis2 →L[ℝ] Axis2) (h : ‖Q (axialBasis 0)‖ = 1) :
    (turnPower m Q).det = Q.det := by
  let p := turnFactor m Q
  have h₀ : pairComplex (turnPower m Q (axialBasis 0)) = p := by
    rw [turnPower_read]
    simp [p, turnFactor, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  have h₁ : pairComplex (turnPower m Q (axialBasis 1)) = p * (Complex.I * (Q.det : ℂ)) := by
    rw [turnPower_read]
    simp [p, turnFactor, axialBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  have hp : Complex.normSq p = 1 := by
    rw [Complex.normSq_eq_norm_sq, show ‖p‖ = 1 from turnFactor_norm m Q h, one_pow]
  have hRead : acw (turnPower m Q (axialBasis 0)) (turnPower m Q (axialBasis 1)) =
      Complex.normSq p * Q.det := by
    rw [acw_pairComplex, h₀, h₁, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
    ring
  rw [← acw_det (turnPower m Q), hRead, hp, one_mul]

theorem turnPower_norm (m : ℕ) (Q : Axis2 →L[ℝ] Axis2) (h : ‖Q (axialBasis 0)‖ = 1)
    (hd : Q.det * Q.det = 1) (z : Axis2) : ‖turnPower m Q z‖ = ‖z‖ := by
  let w : ℂ := (z 0 : ℂ) + Complex.I * (Q.det : ℂ) * (z 1 : ℂ)
  have hre : w.re = z 0 := by simp [w, Complex.mul_re, Complex.mul_im]
  have him : w.im = Q.det * z 1 := by simp [w, Complex.mul_re, Complex.mul_im]
  have hw : ‖w‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, ← normTwo_sq z, Complex.normSq_apply, hre, him, normTwo]
    calc
      _ = (z 0) ^ 2 + (Q.det * Q.det) * (z 1) ^ 2 := by ring
      _ = _ := by rw [hd, one_mul]
  calc
    _ = ‖pairComplex (turnPower m Q z)‖ := (pairComplex_norm _).symm
    _ = ‖turnFactor m Q * w‖ :=
      congrArg (fun c : ℂ => ‖c‖) (turnPower_read m Q z)
    _ = _ := by rw [norm_mul, turnFactor_norm m Q h, one_mul, hw]

theorem turnPower_smooth (m : ℕ) : ContDiff ℝ ∞ (turnPower m) := by
  have hEval (i : Fin 2) : ContDiff ℝ ∞ (fun Q : Axis2 →L[ℝ] Axis2 => Q (axialBasis i)) :=
    (ContinuousLinearMap.apply ℝ Axis2 (axialBasis i)).contDiff
  have hCoord (i j : Fin 2) :
      ContDiff ℝ ∞ (fun Q : Axis2 →L[ℝ] Axis2 => Q (axialBasis i) j) :=
    (EuclideanSpace.proj j : Axis2 →L[ℝ] ℝ).contDiff.comp (hEval i)
  have hDet : ContDiff ℝ ∞ (fun Q : Axis2 →L[ℝ] Axis2 => Q.det) := by
    have he : (fun Q : Axis2 →L[ℝ] Axis2 => Q.det) =
        (fun Q => acw (Q (axialBasis 0)) (Q (axialBasis 1))) :=
      funext (fun Q => (acw_det Q).symm)
    rw [he]
    exact ((hCoord 0 0).mul (hCoord 1 1)).sub ((hCoord 0 1).mul (hCoord 1 0))
  have hComplexDet : ContDiff ℝ ∞ (fun Q : Axis2 →L[ℝ] Axis2 => (Q.det : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hDet
  have hPower : ContDiff ℝ ∞ (turnFactor m) :=
    (pairComplex.toContinuousLinearMap.contDiff.comp (hEval 0)).pow m
  have hImag : ContDiff ℝ ∞ (fun Q : Axis2 →L[ℝ] Axis2 => Complex.I * (Q.det : ℂ)) :=
    contDiff_const.mul hComplexDet
  have hFirst := (axisRank 0).contDiff.comp
    (pairComplex.symm.toContinuousLinearMap.contDiff.comp hPower)
  have hSecond := (axisRank 1).contDiff.comp
    (pairComplex.symm.toContinuousLinearMap.contDiff.comp (hPower.mul hImag))
  exact hFirst.add hSecond

#print axioms pairComplex
#print axioms pairComplex_real
#print axioms pairComplex_imag
#print axioms pairComplex_turn
#print axioms pairComplex_norm
#print axioms turnPower
#print axioms turnPower_read
#print axioms turnPower_det
#print axioms turnPower_norm
#print axioms turnPower_smooth

end Knot036.Chart

end

