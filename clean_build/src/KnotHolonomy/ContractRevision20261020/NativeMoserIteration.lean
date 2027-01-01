import KnotHolonomy.ContractRevision20261020.NativeMoserConstants

/-! Quantitative Moser iteration for the SAME scalar norm and derivative.
Only previously bounded moments enter each step. The final AE bound is
obtained from a uniform moment bound along exponents tending to infinity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMoserIteration
open NativeMoserExponents NativeMoserMomentBounds NativeMoserScaling NativeMoserConstants

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
  (N D : X → ℝ≥0∞) (hN : AEMeasurable N mu) (hD : AEMeasurable D mu)
  (B : ℝ≥0∞) (hB : B < ⊤)
  (h2 : (∫⁻ x, N x^(2 : ℕ) ∂mu) ≤ 1)
  (h8 : (∫⁻ x, N x^(8 : ℕ) ∂mu) ≤ 1)
  (hD8 : (∫⁻ x, D x^(8 : ℕ) ∂mu) ≤ 1)
  (hpower : ∀ m : ℕ, (∫⁻ x, N x^(4*(m+1)) ∂mu) ≤ B *
    (∫⁻ x, N x^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
      N x^(2*m) * D x^(2 : ℕ) ∂mu)^2)

include hN hD hB h2 h8 hD8 hpower in
theorem nativeMoser_unit_moment_bound (n : ℕ) :
    (∫⁻ x, N x^(4*nativeMoserPower n) ∂mu) ≤
      (nativeMoserScale B n)^(4*nativeMoserPower n) := by
  induction n with
  | zero => simpa only [nativeMoserPower,nativeMoserScale,nativeMoserExponentSum,
      ENNReal.rpow_zero,one_pow] using h8
  | succ n ih =>
    let A := nativeMoserScale B n
    have hA0 : A ≠ 0 := nativeMoserScale_ne_zero B n
    have hAt : A ≠ ⊤ := (nativeMoserScale_lt_top B hB n).ne
    have hA1 : 1 ≤ A := nativeMoserScale_one_le B n
    have hA2 : (1 : ℝ≥0∞) ≤ A^(2 : ℕ) := by
      simpa only [one_pow] using (ENNReal.pow_le_pow_left hA1 : (1 : ℝ≥0∞)^2 ≤ A^2)
    have hA8 : (1 : ℝ≥0∞) ≤ A^(8 : ℕ) := by
      simpa only [one_pow] using (ENNReal.pow_le_pow_left hA1 : (1 : ℝ≥0∞)^8 ≤ A^8)
    have hunit2 := nativeMoment_normalize mu N hN A hA0 hAt 2 (h2.trans hA2)
    have hunitq := nativeMoment_normalize mu N hN A hA0 hAt (4*nativeMoserPower n) ih
    have hunitD := nativeMoment_normalize mu D hD A hA0 hAt 8 (hD8.trans hA8)
    have hunit := nativeMoserNext_unit_power_bound mu (fun x => A⁻¹*N x) (fun x => A⁻¹*D x)
      (aemeasurable_const.mul hN) (aemeasurable_const.mul hD) n B hunit2 hunitq hunitD
      (nativePowerInequality_scale mu N D hN hD B A⁻¹ hpower)
    have hscaled := hunit.trans (nativeMoserNext_coefficient_bound B n)
    have h := nativeMoment_unnormalize mu N hN A hA0 hAt (4*nativeMoserPower (n+1))
      ((nativeMoserConstant B)^(n+2)) hscaled
    exact h.trans_eq (nativeMoserScale_succ_power B hB n)

include hN hD hB h2 h8 hD8 hpower in
theorem nativeMoser_unit_ae_bound : ∀ᵐ x ∂mu, N x ≤ (nativeMoserConstant B)^2 := by
  have hp : Tendsto (fun n => 4*nativeMoserPower n) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) nativeMoserPower_tendsto
    omega
  have hM0 := (nativeMoserConstant_pos B).ne'
  have hMt := (nativeMoserConstant_lt_top B hB).ne
  apply nativeAE_le_of_moment_bounds mu N hN (fun n => 4*nativeMoserPower n) hp
    ((nativeMoserConstant B)^2) (pow_ne_zero _ hM0) (by finiteness)
  intro n
  exact (nativeMoser_unit_moment_bound mu N D hN hD B hB h2 h8 hD8 hpower n).trans
    (ENNReal.pow_le_pow_left (nativeMoserScale_bound B n))

omit h2 h8 hD8 in
include hN hD hB hpower in
theorem nativeMoser_ae_bound_of_three_moments (H : ℝ≥0∞) (hH : H < ⊤)
    (hN2 : (∫⁻ x, N x^(2 : ℕ) ∂mu) ≤ H^2)
    (hN8 : (∫⁻ x, N x^(8 : ℕ) ∂mu) ≤ H^8)
    (hD8' : (∫⁻ x, D x^(8 : ℕ) ∂mu) ≤ H^8) :
    ∀ᵐ x ∂mu, N x ≤ (nativeMoserConstant B)^2 * H := by
  by_cases hH0 : H = 0
  · have hz : (∫⁻ x, N x^(2 : ℕ) ∂mu) = 0 := by
      have hzle : (∫⁻ x, N x^(2 : ℕ) ∂mu) ≤ (0 : ℝ≥0∞) := by
        simpa only [hH0,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hN2
      exact le_antisymm hzle zero_le
    have hae := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero
      (by norm_num : (0 : ℝ) ≤ 2) hN (by simpa only [ENNReal.rpow_ofNat] using hz)
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply] at hx
    simp only [hx,hH0,mul_zero,le_refl]
  · have hscaled := nativeMoser_unit_ae_bound mu (fun x => H⁻¹*N x) (fun x => H⁻¹*D x)
      (aemeasurable_const.mul hN) (aemeasurable_const.mul hD) B hB
      (nativeMoment_normalize mu N hN H hH0 hH.ne 2 hN2)
      (nativeMoment_normalize mu N hN H hH0 hH.ne 8 hN8)
      (nativeMoment_normalize mu D hD H hH0 hH.ne 8 hD8')
      (nativePowerInequality_scale mu N D hN hD B H⁻¹ hpower)
    filter_upwards [hscaled] with x hx
    calc
      N x = H*(H⁻¹*N x) := by rw [← mul_assoc,ENNReal.mul_inv_cancel hH0 hH.ne,one_mul]
      _ ≤ H*(nativeMoserConstant B)^2 := _root_.mul_le_mul_right hx H
      _ = _ := mul_comm _ _

end KnotHolonomy.ContractRevision20261020.NativeMoserIteration
