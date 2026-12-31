import Pro002Resume.SignChartTangent
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.SignCoordinateVolume

open Pro002Resume.SignChartTangent

/-- Exact density transport by a measurable equivalence. No global
measurability of the density is added: the measurable-embedding integral
identity applies to the same literal density. -/
theorem measurableEquiv_map_withDensity
    {P E : Type*} [MeasurableSpace P] [MeasurableSpace E]
    (e : P ≃ᵐ E) (μ : Measure P) (ρ : P → ℝ≥0∞) :
    Measure.map e (μ.withDensity ρ) =
      (Measure.map e μ).withDensity (fun z => ρ (e.symm z)) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA,
    withDensity_apply _ (e.measurable hA), withDensity_apply _ hA]
  symm
  calc
    (∫⁻ z in A, ρ (e.symm z) ∂Measure.map e μ) =
        ∫⁻ z, A.indicator (fun z => ρ (e.symm z)) z ∂Measure.map e μ :=
      (lintegral_indicator hA (fun z => ρ (e.symm z))).symm
    _ = ∫⁻ x, A.indicator (fun z => ρ (e.symm z)) (e x) ∂μ :=
      e.measurableEmbedding.lintegral_map _
    _ = ∫⁻ x, (e ⁻¹' A).indicator ρ x ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ A <;> simp [hx]
    _ = ∫⁻ x in e ⁻¹' A, ρ x ∂μ := lintegral_indicator (e.measurable hA) ρ

/-- Either actual sign chart preserves four-dimensional Euclidean volume. -/
theorem signHomeomorph_preserves_euclidean_volume (b : Bool) :
    MeasurePreserving (signHomeomorph (E := EuclideanSpace ℝ (Fin 4)) b)
      volume volume := by
  cases b
  · simpa [signHomeomorph, sign, Function.id_def] using
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin 4))))
  · simpa [signHomeomorph, sign] using
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 4))))

/-- The exact anchored sign change transports a restricted physical density.
Only a fixed anchor sign is used here, not measurability of the pointwise
selector which chose that sign. -/
theorem sign_pushforward_restricted_density
    (b : Bool) (V : Set (EuclideanSpace ℝ (Fin 4)))
    (ρ : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞) :
    Measure.map (fun z : EuclideanSpace ℝ (Fin 4) => sign b • z)
        ((volume.restrict V).withDensity ρ) =
      (volume.restrict ((fun z : EuclideanSpace ℝ (Fin 4) => sign b • z) '' V)).withDensity
        (fun z => ρ (sign b • z)) := by
  let e := (signHomeomorph (E := EuclideanSpace ℝ (Fin 4)) b).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := signHomeomorph_preserves_euclidean_volume b
  have hMap := (he.restrict_image_emb e.measurableEmbedding V).map_eq
  change Measure.map e ((volume.restrict V).withDensity ρ) =
    (volume.restrict (e '' V)).withDensity (fun z => ρ (e.symm z))
  rw [measurableEquiv_map_withDensity, hMap]

end Pro002Resume.SignCoordinateVolume
