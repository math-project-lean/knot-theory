import KnotHolonomy.Dots.Development.SphereIntegration.ChartRange
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual radius-first volume decomposition and the exact radial integral
that cancels the dimension-four factor in the constructed sphere measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration

/-- The literal split of the four coordinate functions into radius and three angles. -/
def radialSplit : R4 ≃ᵐ ℝ × R3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

@[simp] theorem radialSplit_apply (y : R4) : radialSplit y = (radialPart y, angularPart y) := by
  rfl

/-- This is the existing Pi-volume product theorem, not an assumed coordinate measure. -/
theorem radialSplit_measurePreserving : MeasurePreserving radialSplit :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

theorem radialSlab_measurableSet : MeasurableSet radialSlab :=
  radialPart.continuous.measurable measurableSet_Ioo

/-- Exact real radius integration on the actual interval. -/
theorem radius_abs_cube_integral : (∫ r in Ioo (0 : ℝ) 1, |r| ^ 3) = 1 / 4 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ r in (0 : ℝ)..1, |r| ^ 3) = ∫ r in (0 : ℝ)..1, r ^ 3 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      change |r| ^ 3 = r ^ 3
      rw [abs_of_nonneg hr.1]
    _ = 1 / 4 := by norm_num

/-- Exact nonnegative radius integration, suitable for Tonelli without extra integrability hypotheses. -/
theorem radius_abs_cube_lintegral :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (|r| ^ 3)) = (4 : ENNReal)⁻¹ := by
  have hc : Continuous (fun r : ℝ => |r| ^ 3) := continuous_abs.pow 3
  have hi : IntegrableOn (fun r : ℝ => |r| ^ 3) (Ioo (0 : ℝ) 1) :=
    (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun r => pow_nonneg (abs_nonneg r) 3)), radius_abs_cube_integral]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- The actual radius-first source integral factors with the required coefficient 1/4. -/
theorem radialSlab_lintegral_factor (G : R3 → ENNReal) (hG : Measurable G) :
    (∫⁻ y in radialSlab, ENNReal.ofReal (|radialPart y| ^ 3) * G (angularPart y)) =
      (4 : ENNReal)⁻¹ * ∫⁻ x : R3, G x := by
  have hprod : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (|p.1| ^ 3) * G p.2) := by
    fun_prop
  have he : radialSplit ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3)) = radialSlab := by
    ext y
    simp [radialSplit_apply, radialSlab]
  have h := radialSplit_measurePreserving.setLIntegral_comp_preimage
    (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3))
    (measurableSet_Ioo.prod MeasurableSet.univ) hprod
  rw [he] at h
  change (∫⁻ y in radialSlab, ENNReal.ofReal (|radialPart y| ^ 3) * G (angularPart y)) =
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3), ENNReal.ofReal (|p.1| ^ 3) * G p.2 at h
  rw [h]
  change (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3),
    ENNReal.ofReal (|p.1| ^ 3) * G p.2 ∂((volume : Measure ℝ).prod (volume : Measure R3))) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [lintegral_prod_mul
    (f := fun r : ℝ => ENNReal.ofReal (|r| ^ 3)) (g := G)
    (μ := (volume : Measure ℝ).restrict (Ioo 0 1)) (ν := (volume : Measure R3))
    (by fun_prop) hG.aemeasurable, radius_abs_cube_lintegral]

end KnotHolonomy.Dots.Development.SphereIntegration
