import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine integrability and CompleteSpace Bochner conversion for the actual
patched cone measure, with no finiteness inferred from a totalized integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped ENNReal Manifold

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem patchedConeMeasure_integrable_iff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (f : Complement K → V) :
    Integrable f (patchedConeMeasure K nu) ↔
      Integrable (fun p => patchedConeVolumeRatio K nu z₀ p • f p) (complementMeasure K) := by
  rw [patchedConeMeasure_eq_withDensity K nu z₀,
    integrable_withDensity_iff_integrable_smul'
      (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (patchedConeVolumeRatio_pos K hnu z₀ _).le]

/-- Actual integrability of both sides together with the exact Bochner equality. -/
theorem patchedConeMeasure_integral_of_integrable [CompleteSpace V]
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (f : Complement K → V)
    (hf : Integrable f (patchedConeMeasure K nu)) :
    Integrable (fun p => patchedConeVolumeRatio K nu z₀ p • f p) (complementMeasure K) ∧
      (∫ p, f p ∂patchedConeMeasure K nu) =
        ∫ p, patchedConeVolumeRatio K nu z₀ p • f p ∂complementMeasure K := by
  refine ⟨(patchedConeMeasure_integrable_iff K hnu z₀ f).mp hf, ?_⟩
  rw [patchedConeMeasure_eq_withDensity K nu z₀,
    integral_withDensity_eq_integral_toReal_smul
      (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (patchedConeVolumeRatio_pos K hnu z₀ _).le]

end KnotHolonomy.Dots.Development.SphereIntegration
