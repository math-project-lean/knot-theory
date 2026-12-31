import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactSquareRatio
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual cutoff and square signs, retaining the fixed curvature convention -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupRadialCutoff_bounds (b t : ℝ) : -1 ≤ blowupRadialCutoff b t ∧ blowupRadialCutoff b t ≤ 0 := by
  have h0 := Real.smoothTransition.nonneg (2 * t / b - 1)
  have h1 := Real.smoothTransition.le_one (2 * t / b - 1)
  unfold blowupRadialCutoff
  constructor <;> linarith

theorem blowupRadialCutoff_monotone (b : ℝ) (hb : 0 < b) : Monotone (blowupRadialCutoff b) := by
  intro r s hrs
  unfold blowupRadialCutoff
  apply sub_le_sub_right
  apply Real.smoothTransition.monotone
  gcongr

theorem blowupRadialCutoff_deriv_nonneg (b : ℝ) (hb : 0 < b) (t : ℝ) :
    0 ≤ deriv (blowupRadialCutoff b) t := (blowupRadialCutoff_monotone b hb).deriv_nonneg

theorem blowupCutoff_product_nonpos (b : ℝ) (hb : 0 < b) (t : ℝ) :
    blowupRadialCutoff b t * deriv (blowupRadialCutoff b) t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (blowupRadialCutoff_bounds b t).2 (blowupRadialCutoff_deriv_nonneg b hb t)

theorem blowupSquareRadialRatio_nonpos (b : ℝ) (hb : 0 < b) (t : ℝ) :
    blowupSquareRadialRatio b t ≤ 0 := by
  unfold blowupSquareRadialRatio
  have h := blowupCutoff_product_nonpos b hb t
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · exact sq_nonneg _

theorem blowupCompactSquareCoefficient_nonpos (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    blowupCompactSquareCoefficient b v ≤ 0 := by
  rw [blowupCompactSquareCoefficient_density_factor]
  exact mul_nonpos_of_nonpos_of_nonneg (blowupSquareRadialRatio_nonpos b hb _) (canonicalBlowupDensity_pos v).le

end KnotHolonomy.Dots.Development.ImmersedCobordism
