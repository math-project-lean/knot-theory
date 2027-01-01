import KnotHolonomy.ContractRevision20261020.NativeGlobalLp4Gluing

/-! A quantitative global norm estimate from actual restricted patch
energies.  Its finite constant depends only on the local geometric constant
and overlap multiplicity, and therefore precedes every original core tensor. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace KnotHolonomy.ContractRevision20261020.NativeGlobalSobolevNormBound
open NativeCountableSobolevGluing

theorem nativeENNReal_two_sq_le_sum_sq (a b : ℝ≥0∞) :
    a^2 + b^2 ≤ (a+b)^2 := by
  calc
    _ ≤ a*(a+b) + b*(a+b) := add_le_add
      (by simpa only [pow_two] using mul_le_mul_right (show a ≤ a+b from le_self_add) a)
      (by simpa only [pow_two] using mul_le_mul_right (show b ≤ a+b from le_add_self) b)
    _ = _ := by ring

theorem nativeL4_norm_bound_of_countable_local_energy
    {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedAddCommGroup B] (μ : Measure X)
    (a : X → A) (da : X → B)
    (ha : AEStronglyMeasurable a μ) (hda : AEStronglyMeasurable da μ)
    (U V : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) (hcover : ∀ x, ∃ n, x ∈ U n)
    (C M : ℝ≥0∞)
    (hoverlap : ∀ᵐ x ∂μ, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M)
    (hlocal : ∀ n, (∫⁻ x in U n, ‖a x‖ₑ^4 ∂μ) ≤
      C * (∫⁻ x in V n, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ)^2) :
    eLpNorm a 4 μ ≤ (1+C+M) * (eLpNorm a 2 μ + eLpNorm da 2 μ) := by
  let R : ℝ≥0∞ := 1+C+M
  let Y : ℝ≥0∞ := eLpNorm a 2 μ + eLpNorm da 2 μ
  have h4 : (eLpNorm a 4 μ)^4 = ∫⁻ x, ‖a x‖ₑ^(4 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0)) (by norm_num) ha
  have h2a : (eLpNorm a 2 μ)^2 = ∫⁻ x, ‖a x‖ₑ^(2 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) ha
  have h2da : (eLpNorm da 2 μ)^2 = ∫⁻ x, ‖da x‖ₑ^(2 : ℕ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hda
  have henergy : (∫⁻ x, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ) ≤ Y^2 := by
    rw [lintegral_add_left' (ha.enorm.pow_const 2),← h2a,← h2da]
    exact nativeENNReal_two_sq_le_sum_sq _ _
  have hRC : C ≤ R := (show C ≤ 1+C from le_add_self).trans le_self_add
  have hRM : M ≤ R := le_add_self
  have hR1 : 1 ≤ R := (show (1 : ℝ≥0∞) ≤ 1+C from le_self_add).trans le_self_add
  have hcoeff : C*M^2 ≤ R^4 := by
    calc
      _ ≤ R*R^2 := (mul_le_mul_left hRC (M^2)).trans
        (mul_le_mul_right (ENNReal.pow_le_pow_left hRM) R)
      _ = R^3 := by ring
      _ ≤ R^4 := pow_le_pow_right' hR1 (by decide)
  apply (ENNReal.pow_le_pow_left_iff (n := 4) (by decide)).mp
  rw [h4]
  calc
    _ ≤ C * (M * ∫⁻ x, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ)^2 :=
      nativeGlobalIntegral_bound_of_local_quadratic μ U V hU hV hcover
        (fun x => ‖a x‖ₑ^4) (fun x => ‖a x‖ₑ^2 + ‖da x‖ₑ^2)
        (ha.enorm.pow_const 4) ((ha.enorm.pow_const 2).add (hda.enorm.pow_const 2))
        C M hoverlap hlocal
    _ ≤ C * (M * Y^2)^2 := mul_le_mul_right
      (ENNReal.pow_le_pow_left (mul_le_mul_right henergy M)) C
    _ = (C*M^2)*Y^4 := by ring
    _ ≤ R^4*Y^4 := mul_le_mul_left hcoeff (Y^4)
    _ = (R*Y)^4 := by rw [mul_pow]

theorem nativeGlobalSobolevConstant_lt_top (C M : ℝ≥0∞) (hC : C < ⊤) (hM : M < ⊤) :
    1+C+M < ⊤ := ENNReal.add_lt_top.mpr
  ⟨ENNReal.add_lt_top.mpr ⟨by simp,hC⟩,hM⟩

end KnotHolonomy.ContractRevision20261020.NativeGlobalSobolevNormBound
