import TurnDifferential036

noncomputable section

open scoped ContDiff ComplexConjugate

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def complexPower (m : ℕ) (v : Axis2) : Axis2 :=
  pairComplex.symm ((pairComplex v) ^ m)

theorem power_complex (m : ℕ) (v : Axis2) :
    pairComplex (complexPower m v) = pairComplex v ^ m :=
  pairComplex.apply_symm_apply _

theorem power_zero (m : ℕ) (hm : 0 < m) : complexPower m 0 = 0 := by
  apply pairComplex.injective
  rw [power_complex, map_zero, zero_pow hm.ne']

theorem power_real (m : ℕ) (r : ℝ) (v : Axis2) :
    complexPower m (r • v) = r ^ m • complexPower m v := by
  apply pairComplex.injective
  simp only [power_complex, map_smul, Complex.real_smul, mul_pow, Complex.ofReal_pow]

theorem power_smooth (m : ℕ) : ContDiff ℝ ∞ (complexPower m) :=
  pairComplex.symm.toContinuousLinearMap.contDiff.comp
    (pairComplex.toContinuousLinearMap.contDiff.pow m)

theorem power_surj (m : ℕ) (hm : 0 < m) : Function.Surjective (complexPower m) := by
  intro v
  let q := (pairComplex v) ^ ((m : ℂ)⁻¹)
  refine ⟨pairComplex.symm q, pairComplex.injective ?_⟩
  rw [power_complex, ContinuousLinearEquiv.apply_symm_apply]
  exact Complex.cpow_nat_inv_pow (pairComplex v) hm.ne'

private theorem signed_axes_pos (v : Axis2) :
    (v 0 : ℂ) + Complex.I * (1 : ℂ) * (v 1 : ℂ) = pairComplex v := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pairComplex_real, pairComplex_imag]

private theorem signed_axes_neg (v : Axis2) :
    (v 0 : ℂ) + Complex.I * (-(1 : ℂ)) * (v 1 : ℂ) = conj (pairComplex v) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pairComplex_real, pairComplex_imag]

theorem power_orthogonal (m : ℕ) (Q : Axis2 →L[ℝ] Axis2)
    (hn : ∀ z, ‖Q z‖ = ‖z‖) (hd : Q.det * Q.det = 1) (z : Axis2) :
    complexPower m (Q z) = turnPower m Q (complexPower m z) := by
  apply pairComplex.injective
  rw [power_complex, orthogonal_read Q hn z, turnPower_read]
  have hm : (Q.det - 1) * (Q.det + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hm with hp | hp
  · have he : Q.det = 1 := sub_eq_zero.mp hp
    simp only [he, Complex.ofReal_one, signed_axes_pos, power_complex, mul_pow]
  · have he : Q.det = -1 := by linarith only [hp]
    simp only [he, Complex.ofReal_neg, Complex.ofReal_one, signed_axes_neg, power_complex,
      mul_pow, map_pow]

#print axioms complexPower
#print axioms power_complex
#print axioms power_zero
#print axioms power_real
#print axioms power_smooth
#print axioms power_surj
#print axioms power_orthogonal

end Knot036.Chart

end

