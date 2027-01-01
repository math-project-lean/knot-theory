import KnotHolonomy.ContractRevision20261020.NativeGlobalSobolevNormBound

/-! Convert a local L4 norm estimate to the quadratic restricted-energy
inequality used by the actual finite and countable slab gluing. All powers
and integrals are those of the SAME zero and first jets. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped Topology ENNReal NNReal
namespace KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy

theorem nativeENNReal_sum_sq_le_four_energy (a b : ℝ≥0∞) :
    (a+b)^2 ≤ 4*(a^2+b^2) := by
  simpa only [ENNReal.rpow_two,show (2 : ℝ≥0∞)^2 = 4 by norm_num] using
    ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow a b (by norm_num : (0 : ℝ) ≤ 2)

theorem nativeLocalEnergy_bound_of_L4_norm_bound
    {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : Measure X) (a : X → A) (da : X → B)
    (ha : AEStronglyMeasurable a μ) (hda : AEStronglyMeasurable da μ)
    (U V : Set X) (L : ℝ≥0∞)
    (hbound : eLpNorm a 4 (μ.restrict U) ≤
      L * (eLpNorm a 2 (μ.restrict V) + eLpNorm da 2 (μ.restrict V))) :
    (∫⁻ x in U, ‖a x‖ₑ^4 ∂μ) ≤
      (16*L^4) * (∫⁻ x in V, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ)^2 := by
  let x := eLpNorm a 2 (μ.restrict V)
  let y := eLpNorm da 2 (μ.restrict V)
  have h4 : (eLpNorm a 4 (μ.restrict U))^4 = ∫⁻ z in U, ‖a z‖ₑ^(4 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) ha.restrict
  have h2a : x^2 = ∫⁻ z in V, ‖a z‖ₑ^(2 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) ha.restrict
  have h2da : y^2 = ∫⁻ z in V, ‖da z‖ₑ^(2 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hda.restrict
  have henergy : (∫⁻ z in V, ‖a z‖ₑ^2 + ‖da z‖ₑ^2 ∂μ) = x^2+y^2 := by
    rw [lintegral_add_left' (ha.restrict.enorm.pow_const 2),← h2a,← h2da]
  calc
    _ = (eLpNorm a 4 (μ.restrict U))^4 := h4.symm
    _ ≤ (L*(x+y))^4 := ENNReal.pow_le_pow_left hbound
    _ = L^4*((x+y)^2)^2 := by ring
    _ ≤ L^4*(4*(x^2+y^2))^2 := mul_le_mul_right
      (ENNReal.pow_le_pow_left (nativeENNReal_sum_sq_le_four_energy x y)) _
    _ = _ := by rw [henergy]; ring

theorem nativeLocalEnergyConstant_lt_top (L : ℝ≥0∞) (hL : L < ⊤) :
    16*L^4 < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hL)

end KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy
