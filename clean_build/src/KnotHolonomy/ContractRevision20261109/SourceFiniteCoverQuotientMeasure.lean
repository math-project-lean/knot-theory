import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The literal normalized pushforward of a finite cover measure.
No local degree, geometric volume identity or original physical measure
comparison is inferred from the definition. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def normalizedCoverMeasure (n : ℕ) (π : X → Y) (σ : Measure X) : Measure Y :=
  (n : ℝ≥0∞)⁻¹ • Measure.map π σ

theorem normalizedCoverMeasure_scale (n : ℕ) (hn : 0<n) (π : X → Y) (σ : Measure X) :
    (n : ℝ≥0∞) • normalizedCoverMeasure n π σ=Measure.map π σ := by
  have hn0 : (n : ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold normalizedCoverMeasure
  rw [smul_smul,ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n),one_smul]

theorem normalizedCoverMeasure_finite (n : ℕ) (hn : 0<n) (π : X → Y)
    (σ : Measure X) [IsFiniteMeasure σ] : IsFiniteMeasure (normalizedCoverMeasure n π σ) := by
  letI := Measure.isFiniteMeasure_map σ π
  have hn0 : (n : ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  exact Measure.smul_finite (Measure.map π σ) (ENNReal.inv_ne_top.mpr hn0)

theorem normalizedCoverMeasure_lintegral (n : ℕ) (π : X → Y) (hπ : Measurable π)
    (σ : Measure X) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y,f y ∂normalizedCoverMeasure n π σ)=
      (n : ℝ≥0∞)⁻¹ * ∫⁻ z,f (π z) ∂σ := by
  unfold normalizedCoverMeasure
  rw [lintegral_smul_measure,lintegral_map hf hπ]
  rfl

theorem normalizedCoverMeasure_lintegral_scale (n : ℕ) (hn : 0<n)
    (π : X → Y) (hπ : Measurable π) (σ : Measure X)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (n : ℝ≥0∞) * (∫⁻ y,f y ∂normalizedCoverMeasure n π σ)=
      ∫⁻ z,f (π z) ∂σ := by
  have hn0 : (n : ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [normalizedCoverMeasure_lintegral n π hπ σ f hf,←mul_assoc,
    ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n),one_mul]

theorem normalizedCoverMeasure_restrict (n : ℕ) (π : X → Y) (hπ : Measurable π)
    (σ : Measure X) (U : Set Y) (hU : MeasurableSet U) :
    (normalizedCoverMeasure n π σ).restrict U=
      normalizedCoverMeasure n π (σ.restrict (π⁻¹' U)) := by
  unfold normalizedCoverMeasure
  rw [Measure.restrict_smul,Measure.restrict_map hπ hU]

theorem normalizedCoverMeasure_setLIntegral (n : ℕ) (π : X → Y) (hπ : Measurable π)
    (σ : Measure X) (U : Set Y) (hU : MeasurableSet U)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in U,f y ∂normalizedCoverMeasure n π σ)=
      (n : ℝ≥0∞)⁻¹ * ∫⁻ z in π⁻¹' U,f (π z) ∂σ := by
  rw [normalizedCoverMeasure_restrict n π hπ σ U hU]
  exact normalizedCoverMeasure_lintegral n π hπ _ f hf

#print axioms normalizedCoverMeasure_finite
#print axioms normalizedCoverMeasure_lintegral_scale
end KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure
