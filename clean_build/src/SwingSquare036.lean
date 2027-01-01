import Collared036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

namespace Knot036.Tail

open MeasureTheory
open Set

/-- The squared norm of an initial value plus an integral is controlled
by its initial squared norm and the integrated squared speed. -/
theorem swing_square (t : ℝ) (ht : 0 ≤ t) (b : ℂ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc 0 t)) :
    ‖b + ∫ u in Icc (0 : ℝ) t, f u‖ ^ 2 ≤
      2 * ‖b‖ ^ 2 + 2 * t * (∫ u in Icc (0 : ℝ) t, ‖f u‖ ^ 2) := by
  by_cases hzero : t = 0
  · subst t
    have hIntZero : (∫ u in Icc (0 : ℝ) 0, f u) = 0 := by
      rw [integral_Icc_eq_integral_Ioc, Ioc_self, Measure.restrict_empty, integral_zero_measure]
    simp only [hIntZero, add_zero, mul_zero, zero_mul]
    nlinarith only [sq_nonneg ‖b‖]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 t)
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr
      ((isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).measure_lt_top (μ := volume)).ne
  have hMass : μ.real univ = t := by
    unfold μ
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le ht, sub_zero]
  let A : ℂ := ∫ u, f u ∂μ
  let g (u : ℝ) : ℝ := ‖f u‖
  let I : ℝ := ∫ u, g u ∂μ
  let J : ℝ := ∫ u, g u ^ 2 ∂μ
  let c := I / t
  have hc : c * t = I := div_mul_cancel₀ I htpos.ne'
  have hg : Integrable g μ := hf.norm.integrableOn_compact isCompact_Icc
  have hg₂ : Integrable (fun u => g u ^ 2) μ :=
    (hf.norm.pow 2).integrableOn_compact isCompact_Icc
  have hVariance : (∫ u, (g u - c) ^ 2 ∂μ) = J - (2 * c) * I + t * c ^ 2 := by
    calc
      _ = ∫ u, (g u ^ 2 - (2 * c) * g u) + c ^ 2 ∂μ := by
        congr 1
        funext u
        ring
      _ = _ := by
        have hmul : Integrable (fun u => (2 * c) * g u) μ := hg.const_mul (2 * c)
        have hsub : Integrable (fun u => g u ^ 2 - (2 * c) * g u) μ := hg₂.sub hmul
        rw [integral_add hsub (integrable_const (c ^ 2)), integral_sub hg₂ hmul,
          integral_const_mul, integral_const, hMass, smul_eq_mul]
  have hScale : t * c ^ 2 = c * I := by
    calc
      _ = c * (c * t) := by ring
      _ = _ := by rw [hc]
  have hNonneg : 0 ≤ ∫ u, (g u - c) ^ 2 ∂μ := integral_nonneg fun u => sq_nonneg (g u - c)
  have hle : c * I ≤ J := by
    rw [hVariance, hScale] at hNonneg
    linarith only [hNonneg]
  have hCS : I ^ 2 ≤ t * J := by
    calc
      _ = t * (c * I) := by rw [← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle ht
  have hA : ‖A‖ ≤ I := norm_integral_le_integral_norm _
  have hA₂ : ‖A‖ ^ 2 ≤ t * J :=
    (pow_le_pow_left₀ (norm_nonneg A) hA 2).trans hCS
  change ‖b + A‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * t * J
  calc
    _ ≤ (‖b‖ + ‖A‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le b A) 2
    _ ≤ 2 * ‖b‖ ^ 2 + 2 * ‖A‖ ^ 2 := by nlinarith only [sq_nonneg (‖b‖ - ‖A‖)]
    _ ≤ _ := by nlinarith only [hA₂]

#print axioms swing_square

end Knot036.Tail
