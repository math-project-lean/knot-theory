import KnotHolonomy.Dots.Development.SphereIntegration.RadialMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A radial fiber of an actual point of S3 lies in its one-dimensional ambient
span. Its four-dimensional volume is zero, proving that the constructed surface
measure gives every point, including each omitted chart pole, zero mass. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

/-- The actual radial fiber, including the totalized zero input when applicable,
lies in the genuine ambient line through the sphere point. -/
theorem radialDirection_fiber_subset_span (p : S3) :
    radialDirection ⁻¹' {p} ⊆ (Submodule.span ℝ {(p : E4)} : Set E4) := by
  intro x hx
  change radialDirection x = p at hx
  by_cases hx0 : x = 0
  · rw [hx0]
    exact Submodule.zero_mem _
  · have he : ‖x‖⁻¹ • x = (p : E4) := by
      rw [← radialDirection_coe_of_ne_zero hx0, hx]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨‖x‖, ?_⟩
    rw [← he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]

/-- A sphere-point span is a proper line in the actual four-dimensional ambient space. -/
theorem spherePoint_span_ne_top (p : S3) : Submodule.span ℝ {(p : E4)} ≠ ⊤ := by
  have hp : ‖(p : E4)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hp0 : (p : E4) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  intro htop
  have hdim := finrank_span_singleton (K := ℝ) hp0
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim
  norm_num at hdim

/-- The relevant ambient radial fiber has zero actual four-dimensional volume. -/
theorem radialDirection_fiber_volume_zero (p : S3) :
    (volume : Measure E4) (radialDirection ⁻¹' {p}) = 0 :=
  measure_mono_null (radialDirection_fiber_subset_span p)
    (Measure.addHaar_submodule volume _ (spherePoint_span_ne_top p))

/-- Every actual point has zero constructed sphere-surface mass. -/
theorem sphereSurfaceMeasure_singleton (p : S3) : sphereSurfaceMeasure {p} = 0 := by
  have hz : unitBallVolume (radialDirection ⁻¹' {p}) = 0 := by
    rw [unitBallVolume, Measure.restrict_apply (radialDirection_measurable (measurableSet_singleton p))]
    exact measure_mono_null inter_subset_left (radialDirection_fiber_volume_zero p)
  rw [sphereSurfaceMeasure, Measure.smul_apply,
    Measure.map_apply radialDirection_measurable (measurableSet_singleton p), hz]
  simp

instance sphereSurfaceMeasure_nullSingleton : NullSingletonClass sphereSurfaceMeasure where
  measure_singleton := sphereSurfaceMeasure_singleton

/-- Removing an actual pole does not alter this finite sphere-surface measure. -/
theorem sphereSurfaceMeasure_restrict_compl_singleton (p : S3) :
    sphereSurfaceMeasure.restrict {p}ᶜ = sphereSurfaceMeasure :=
  (countable_singleton p).measure_restrict_compl sphereSurfaceMeasure

end KnotHolonomy.Dots.Development.SphereIntegration
