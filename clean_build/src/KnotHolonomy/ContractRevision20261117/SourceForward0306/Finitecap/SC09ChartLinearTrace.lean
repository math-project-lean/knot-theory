import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ChartWeightIntegral
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- A single finite chart term: linearity is of the actual Bochner
integral and uses proved integrability of its exact weighted coefficients. -/
def chartLinearTrace {A E : Type*} [AddCommMonoid A] [Module ℂ A] [MeasurableSpace E]
    (μ : Measure E) (U : Set E)
    (coeff : A →ₗ[ℂ] E → ℂ) (h : ∀ a, IntegrableOn (coeff a) U μ) : A →ₗ[ℂ] ℂ where
  toFun a := ∫ z in U, coeff a z ∂μ
  map_add' a b := by
    rw [map_add]
    exact integral_add (h a) (h b)
  map_smul' c a := by
    rw [map_smul]
    exact integral_smul c (coeff a)

theorem chartLinearTrace_apply {A E : Type*} [AddCommMonoid A] [Module ℂ A] [MeasurableSpace E]
    (μ : Measure E) (U : Set E)
    (coeff : A →ₗ[ℂ] E → ℂ) (h : ∀ a, IntegrableOn (coeff a) U μ) (a : A) :
    chartLinearTrace μ U coeff h a = ∫ z in U, coeff a z ∂μ := rfl

#print axioms chartLinearTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
