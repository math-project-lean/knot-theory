import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy

universe u v

theorem the_weighted_chart_transfers_the_original_local_energy_with_exactly_one_degree_factor :
  ∀ {X : Type u} {Z : Type v} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (μ₀ : Measure Z) (W : Set X) (Ω K : Set Z)
    (q : Z → X) (ρ : Z → ℝ) (A : X → ℝ) (raw : Z → ℝ) (ν : ℕ),
    K ⊆ Ω → MeasurableSet K → Measurable q → Measurable ρ → (∀ z, 0 ≤ ρ z) →
    Integrable A μ → (∀ x, 0 ≤ A x) →
    let η := (μ₀.restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
    Measure.map q η = μ.restrict W →
    (∀ᵐ z ∂μ₀.restrict K, raw z = (ν : ℝ) * ρ z * A (q z)) →
    IntegrableOn raw K μ₀ ∧
    (∫ z in K, raw z ∂μ₀) = (ν : ℝ) * ∫ z in K, A (q z) ∂η ∧
    (∫ z in K, raw z ∂μ₀) ≤ (ν : ℝ) * ∫ x in W, A x ∂μ ∧
    (∫ z in K, raw z ∂μ₀) ≤ (ν : ℝ) * ∫ x, A x ∂μ ∧
    (K = Ω → (∫ z in K, raw z ∂μ₀) = (ν : ℝ) * ∫ x in W, A x ∂μ) := by
  intro X Z _ _ μ μ₀ W Ω K q ρ A raw ν hsub hK hq hρ hρ0 hA hA0 η hmap hraw
  have hpush : Integrable A (Measure.map q η) := by
    rw [hmap]
    exact hA.restrict
  have hchart : Integrable (fun z => A (q z)) η := hpush.comp_measurable hq
  have hfull : (∫ z, A (q z) ∂η) = ∫ x in W, A x ∂μ := by
    rw [← integral_map hq.aemeasurable hpush.aestronglyMeasurable, hmap]
  let f := fun z => ENNReal.ofReal (ρ z)
  have hf : Measurable f := hρ.ennreal_ofReal
  have hfin : ∀ᵐ z ∂μ₀.restrict K, f z < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hres : η.restrict K = (μ₀.restrict K).withDensity f := by
    unfold η
    rw [restrict_withDensity hK, Measure.restrict_restrict_of_subset hsub]
  let B := fun z => (f z).toReal • A (q z)
  have hB : Integrable B (μ₀.restrict K) := by
    have hi : Integrable (fun z => A (q z)) (η.restrict K) := hchart.restrict
    rw [hres] at hi
    exact (integrable_withDensity_iff_integrable_smul' hf hfin).mp hi
  have heq : raw =ᵐ[μ₀.restrict K] (fun z => (ν : ℝ) * B z) := by
    filter_upwards [hraw] with z hz
    simp only [hz, B, f, ENNReal.toReal_ofReal (hρ0 z), smul_eq_mul, mul_assoc]
  have hlocal : (∫ z in K, raw z ∂μ₀) = (ν : ℝ) * ∫ z in K, A (q z) ∂η := by
    rw [integral_congr_ae heq, integral_const_mul, hres,
      integral_withDensity_eq_integral_toReal_smul hf hfin]
  have hW : (∫ z in K, raw z ∂μ₀) ≤ (ν : ℝ) * ∫ x in W, A x ∂μ := by
    rw [hlocal, ← hfull]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hchart (Eventually.of_forall fun z => hA0 (q z)))
      (Nat.cast_nonneg ν)
  refine ⟨(hB.const_mul (ν : ℝ)).congr heq.symm, hlocal, hW, hW.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hA (Eventually.of_forall hA0)) (Nat.cast_nonneg ν)
  · intro hKO
    have hη : η.restrict K = η := hres.trans (congrArg (fun s => (μ₀.restrict s).withDensity f) hKO)
    rw [hlocal, hη, hfull]

end KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy
