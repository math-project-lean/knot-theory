import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import Mathlib.Analysis.Calculus.BumpFunction.Normed
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace Knot036.Bands

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mul_restrict_le (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ)
    (b : α → ℝ) (hb : Measurable b) (A : Set α) (hA : MeasurableSet A)
    (K : ℝ) (hK : 0 ≤ K) (h0 : ∀ x, x ∉ A → b x = 0)
    (hbound : ∀ x, |b x| ≤ K) :
    lpNorm (fun x => b x • f x) 2 μ ≤ K * lpNorm f 2 (μ.restrict A) := by
  have hMeas : AEStronglyMeasurable (fun x => b x • f x) μ :=
    hb.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hDom : ∀ᵐ x ∂μ, ‖b x • f x‖ ≤ K * ‖A.indicator f x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    · simp [Set.indicator_of_notMem hx, h0 x hx]
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMeas hDom 2
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA] at he
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.restrict A).eLpNorm_ne_top) he
  change (eLpNorm (fun x => b x • f x) 2 μ).toReal ≤
    K * (eLpNorm f 2 (μ.restrict A)).toReal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using hr

theorem restrict_le_mul (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ)
    (b : α → ℝ) (hb : Measurable b) (hbound : ∀ x, |b x| ≤ 1)
    (A : Set α) (hA : MeasurableSet A) (h1 : ∀ x ∈ A, b x = 1) :
    lpNorm f 2 (μ.restrict A) ≤ lpNorm (fun x => b x • f x) 2 μ := by
  have hMeas : AEStronglyMeasurable (fun x => b x • f x) μ :=
    hb.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hMul : MemLp (fun x => b x • f x) 2 μ := by
    apply hf.mono hMeas
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)).trans_eq (one_mul _)
  have hEq : f =ᵐ[μ.restrict A] (fun x => b x • f x) := by
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [h1 x hx, one_smul]
  change (eLpNorm f 2 (μ.restrict A)).toReal ≤ (eLpNorm (fun x => b x • f x) 2 μ).toReal
  exact ENNReal.toReal_mono hMul.eLpNorm_ne_top
    ((eLpNorm_congr_ae hEq).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self))

theorem restrict_le_of_subset (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ)
    {A B : Set α} (h : A ⊆ B) :
    lpNorm f 2 (μ.restrict A) ≤ lpNorm f 2 (μ.restrict B) := by
  change (eLpNorm f 2 (μ.restrict A)).toReal ≤ (eLpNorm f 2 (μ.restrict B)).toReal
  exact ENNReal.toReal_mono (hf.restrict B).eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl))

#print axioms mul_restrict_le
#print axioms restrict_le_mul
#print axioms restrict_le_of_subset

end Knot036.Bands
end
