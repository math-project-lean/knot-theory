import ExactR013Outgoing725SmoothDensity
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem positive725_density_null_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X→ℝ≥0∞) (hf : AEMeasurable f μ)
    (pos : ∀ᵐ x ∂μ,f x≠0) (B : Set X) : (μ.withDensity f) B=0 ↔ μ B=0 := by
  constructor
  · intro h
    have hae : ∀ᵐ x ∂μ.withDensity f,x∉B := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h
    have hif := (ae_withDensity_iff' hf).mp hae
    have out : ∀ᵐ x ∂μ,x∉B := by
      filter_upwards [pos,hif] with x hp hx
      exact hx hp
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using out
  · intro h; exact withDensity_absolutelyContinuous μ f h
#print axioms positive725_density_null_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
