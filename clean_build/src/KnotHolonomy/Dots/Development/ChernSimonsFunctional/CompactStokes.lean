import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Newly reconstructed. Actual compact-support integration
by parts in coordinate space using genuine Frechet derivatives and Haar integral. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem compactDirectionalDerivative_integrable {f : E → V}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ :=
  ((hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)

theorem integral_compactDirectionalDerivative_eq_zero {f : E → V}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (f' := fun _ : E => (0 : ℝ))
    (g := f) (g' := fun x => fderiv ℝ f x v) (v := v)
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp)
    (by simpa using compactDirectionalDerivative_integrable (μ := μ) hf hs v)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v)
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  simpa using h

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
