import KnotHolonomy.ContractRevision20261020.NativeMoserIteration
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Quantitative L4-to-L8 and L2/L8-to-Linfinity consumers for the actual
power-energy inequality. These statements preserve the SAME norm and
derivative functions; all inputs will be actual adjacent original jets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativePowerLpEstimates
open NativeMoserScaling NativeMoserIteration NativeMoserConstants

def nativeLpEightConstant (B : ℝ≥0∞) : ℝ≥0∞ := 1+25*B

theorem nativeLpEightConstant_lt_top (B : ℝ≥0∞) (hB : B < ⊤) : nativeLpEightConstant B < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top (by norm_num) hB⟩

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem nativeGradientMoment_L4_unit (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu)
    (hN4 : (∫⁻ x, N x^(4 : ℕ) ∂mu) ≤ 1)
    (hD4 : (∫⁻ x, D x^(4 : ℕ) ∂mu) ≤ 1) :
    (∫⁻ x, N x^(2 : ℕ) * D x^(2 : ℕ) ∂mu) ≤ 1 := by
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq mu hpq
    (hN.pow_const (2 : ℕ)) (hD.pow_const (2 : ℕ))
  norm_num only [Pi.mul_apply,ENNReal.rpow_ofNat,← pow_mul] at h
  have hn := ENNReal.rpow_le_one hN4 (by norm_num : (0 : ℝ) ≤ 1/2)
  have hd := ENNReal.rpow_le_one hD4 (by norm_num : (0 : ℝ) ≤ 1/2)
  exact h.trans (by
    calc
      _ ≤ 1 * (∫⁻ x, D x^(4 : ℕ) ∂mu)^(1/2 : ℝ) := _root_.mul_le_mul_left hn _
      _ ≤ 1*1 := _root_.mul_le_mul_right hd 1
      _ = 1 := one_mul _)

theorem nativeEighthMoment_of_power_energy (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu) (B H : ℝ≥0∞) (hH : H < ⊤)
    (hN4 : (∫⁻ x, N x^(4 : ℕ) ∂mu) ≤ H^4)
    (hD4 : (∫⁻ x, D x^(4 : ℕ) ∂mu) ≤ H^4)
    (hpower : ∀ m : ℕ, (∫⁻ x, N x^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, N x^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        N x^(2*m) * D x^(2 : ℕ) ∂mu)^2) :
    (∫⁻ x, N x^(8 : ℕ) ∂mu) ≤ (nativeLpEightConstant B * H)^8 := by
  by_cases hH0 : H = 0
  · have hz : (∫⁻ x, N x^(4 : ℕ) ∂mu) = 0 := by
      have hzle : (∫⁻ x, N x^(4 : ℕ) ∂mu) ≤ (0 : ℝ≥0∞) := by
        simpa only [hH0,zero_pow (by decide : (4 : ℕ) ≠ 0)] using hN4
      exact le_antisymm hzle zero_le
    have hae := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero
      (by norm_num : (0 : ℝ) ≤ 4) hN (by simpa only [ENNReal.rpow_ofNat] using hz)
    have heq : (∫⁻ x, N x^(8 : ℕ) ∂mu) = 0 := by
      have hfun : (fun x => N x^(8 : ℕ)) =ᵐ[mu] (fun _ => (0 : ℝ≥0∞)) := by
        filter_upwards [hae] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        simp only [hx,zero_pow (by decide : (8 : ℕ) ≠ 0)]
      rw [lintegral_congr_ae hfun,lintegral_zero]
    rw [heq]
    exact bot_le
  · let U := fun x => H⁻¹*N x
    let V := fun x => H⁻¹*D x
    have hU : AEMeasurable U mu := aemeasurable_const.mul hN
    have hV : AEMeasurable V mu := aemeasurable_const.mul hD
    have hU4 := nativeMoment_normalize mu N hN H hH0 hH.ne 4 hN4
    have hV4 := nativeMoment_normalize mu D hD H hH0 hH.ne 4 hD4
    have hUV := nativeGradientMoment_L4_unit mu U V hU hV hU4 hV4
    have he : (∫⁻ x, U x^4 + 4 * U x^2 * V x^2 ∂mu) ≤ 5 := by
      calc
        _ = (∫⁻ x, U x^4 ∂mu) + 4 * ∫⁻ x, U x^2 * V x^2 ∂mu := by
          rw [lintegral_add_left' (hU.pow_const (4 : ℕ))]
          simp only [mul_assoc]
          congr 1
          exact lintegral_const_mul'' 4 (show AEMeasurable (fun x => U x^2*V x^2) mu from
            (hU.pow_const (2 : ℕ)).mul (hV.pow_const (2 : ℕ)))
        _ ≤ 1+4*1 := add_le_add hU4 (_root_.mul_le_mul_right hUV 4)
        _ = 5 := by norm_num
    have hp := nativePowerInequality_scale mu N D hN hD B H⁻¹ hpower 1
    norm_num at hp
    have hunit : (∫⁻ x, U x^(8 : ℕ) ∂mu) ≤ 25*B := by
      have h := hp.trans (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left he) B)
      convert h using 1 <;> ring
    have hR1 : 1 ≤ nativeLpEightConstant B := le_self_add
    have hR : 25*B ≤ (nativeLpEightConstant B)^8 := by
      calc
        _ ≤ nativeLpEightConstant B := le_add_self
        _ = (nativeLpEightConstant B)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right' hR1 (by decide)
    have h := nativeMoment_unnormalize mu N hN H hH0 hH.ne 8
      ((nativeLpEightConstant B)^8) (hunit.trans hR)
    simpa only [mul_pow,mul_comm] using h

variable {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]

theorem nativeLpEight_bound_of_power_energy (a : X → A) (da : X → F)
    (ha : AEStronglyMeasurable a mu) (hda : AEStronglyMeasurable da mu)
    (ha4 : MemLp a 4 mu) (hda4 : MemLp da 4 mu) (B : ℝ≥0∞)
    (hpower : ∀ m : ℕ, (∫⁻ x, ‖a x‖ₑ^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, ‖a x‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖a x‖ₑ^(2*m) * ‖da x‖ₑ^(2 : ℕ) ∂mu)^2) :
    eLpNorm a 8 mu ≤ nativeLpEightConstant B * (eLpNorm a 4 mu + eLpNorm da 4 mu) := by
  let H := eLpNorm a 4 mu + eLpNorm da 4 mu
  have hH : H < ⊤ := ENNReal.add_lt_top.mpr ⟨ha4.eLpNorm_lt_top,hda4.eLpNorm_lt_top⟩
  have h4a : (eLpNorm a 4 mu)^4 = ∫⁻ x, ‖a x‖ₑ^(4 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) ha
  have h4da : (eLpNorm da 4 mu)^4 = ∫⁻ x, ‖da x‖ₑ^(4 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) hda
  have h8a : (eLpNorm a 8 mu)^8 = ∫⁻ x, ‖a x‖ₑ^(8 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (8 : ℝ≥0)) (by norm_num) ha
  apply (ENNReal.pow_le_pow_left_iff (n := 8) (by decide)).mp
  rw [h8a]
  exact nativeEighthMoment_of_power_energy mu (fun x => ‖a x‖ₑ) (fun x => ‖da x‖ₑ)
    ha.enorm hda.enorm B H hH
    (by rw [← h4a]; exact ENNReal.pow_le_pow_left (show eLpNorm a 4 mu ≤ H from le_self_add))
    (by rw [← h4da]; exact ENNReal.pow_le_pow_left (show eLpNorm da 4 mu ≤ H from le_add_self)) hpower

theorem nativeLpTop_bound_of_power_energy (a : X → A) (da : X → F)
    (ha : AEStronglyMeasurable a mu) (hda : AEStronglyMeasurable da mu)
    (ha2 : MemLp a 2 mu) (ha8 : MemLp a 8 mu) (hda8 : MemLp da 8 mu)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hpower : ∀ m : ℕ, (∫⁻ x, ‖a x‖ₑ^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, ‖a x‖ₑ^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖a x‖ₑ^(2*m) * ‖da x‖ₑ^(2 : ℕ) ∂mu)^2) :
    eLpNorm a ⊤ mu ≤ (nativeMoserConstant B)^2 *
      (eLpNorm a 2 mu + eLpNorm a 8 mu + eLpNorm da 8 mu) := by
  let H := eLpNorm a 2 mu + eLpNorm a 8 mu + eLpNorm da 8 mu
  have hH : H < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ha2.eLpNorm_lt_top,ha8.eLpNorm_lt_top⟩,hda8.eLpNorm_lt_top⟩
  have h2a : (eLpNorm a 2 mu)^2 = ∫⁻ x, ‖a x‖ₑ^(2 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) ha
  have h8a : (eLpNorm a 8 mu)^8 = ∫⁻ x, ‖a x‖ₑ^(8 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (8 : ℝ≥0)) (by norm_num) ha
  have h8da : (eLpNorm da 8 mu)^8 = ∫⁻ x, ‖da x‖ₑ^(8 : ℕ) ∂mu := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (8 : ℝ≥0)) (by norm_num) hda
  have hN2 : (∫⁻ x, ‖a x‖ₑ^(2 : ℕ) ∂mu) ≤ H^2 := by
    rw [← h2a]
    exact ENNReal.pow_le_pow_left
      ((show eLpNorm a 2 mu ≤ eLpNorm a 2 mu+eLpNorm a 8 mu from le_self_add).trans le_self_add)
  have hN8 : (∫⁻ x, ‖a x‖ₑ^(8 : ℕ) ∂mu) ≤ H^8 := by
    rw [← h8a]
    exact ENNReal.pow_le_pow_left
      ((show eLpNorm a 8 mu ≤ eLpNorm a 2 mu+eLpNorm a 8 mu from le_add_self).trans le_self_add)
  have hD8 : (∫⁻ x, ‖da x‖ₑ^(8 : ℕ) ∂mu) ≤ H^8 := by
    rw [← h8da]
    exact ENNReal.pow_le_pow_left (show eLpNorm da 8 mu ≤ H from le_add_self)
  rw [eLpNorm_exponent_top ha]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    (nativeMoser_ae_bound_of_three_moments mu (fun x => ‖a x‖ₑ) (fun x => ‖da x‖ₑ)
      ha.enorm hda.enorm B hB hpower H hH hN2 hN8 hD8)

end KnotHolonomy.ContractRevision20261020.NativePowerLpEstimates
