import KnotHolonomy.Dots.Development.SphereIntegration.ComplementMeasure

/-! Measurable zero extension from the literal knot complement. The restricted
native integral is identified without assuming that the knot is null. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Zero extension along the actual open-subtype inclusion. -/
def complementExtendZero (K : Representative) (f : Complement K → ENNReal) : S3 → ENNReal :=
  Function.extend (fun p : Complement K => (p : S3)) f (fun _ => 0)

@[simp] theorem complementExtendZero_coe (K : Representative) (f : Complement K → ENNReal)
    (p : Complement K) : complementExtendZero K f (p : S3) = f p :=
  (complementInclusion_measurableEmbedding K).injective.extend_apply f (fun _ => 0) p

theorem complementExtendZero_measurable (K : Representative) (f : Complement K → ENNReal)
    (hf : Measurable f) : Measurable (complementExtendZero K f) :=
  (complementInclusion_measurableEmbedding K).measurable_extend hf measurable_const

theorem complementExtendZero_support_subset (K : Representative) (f : Complement K → ENNReal) :
    Function.support (complementExtendZero K f) ⊆ (range K)ᶜ := by
  intro p hp
  by_contra h
  apply hp
  apply Function.extend_apply'
  rintro ⟨q, rfl⟩
  exact h q.property

/-- Exact restriction transfer for an arbitrary measurable sphere set. -/
theorem complementMeasure_setLIntegral_extendZero (K : Representative)
    (S : Set S3) (hS : MeasurableSet S) (f : Complement K → ENNReal) (hf : Measurable f) :
    (∫⁻ p in (fun p : Complement K => (p : S3)) ⁻¹' S, f p ∂complementMeasure K) =
      ∫⁻ p in S, complementExtendZero K f p ∂(volume : Measure E4).toSphere := by
  have he := setLIntegral_map (μ := complementMeasure K) hS
    (complementExtendZero_measurable K f hf) (complementInclusion_measurableEmbedding K).measurable
  simp only [complementExtendZero_coe] at he
  rw [← he, complementMeasure_map_inclusion, Measure.restrict_comm hS]
  exact setLIntegral_eq_of_support_subset (complementExtendZero_support_subset K f)

end KnotHolonomy.Dots.Development.SphereIntegration
