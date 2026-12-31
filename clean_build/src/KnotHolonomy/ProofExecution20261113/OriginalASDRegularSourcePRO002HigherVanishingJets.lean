import TauCeti.Analysis.Calculus.Sard.IntermediateStratum
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure Module
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherVanishingJets

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- The locus where an actual iterated derivative vanishes and its next
derivative does not is null. The proof uses the fixed implicit-function
parametrization of that same locus and its strictly smaller dimension. -/
theorem same_iterated_derivative_transition_locus_is_null
    (f : E → F) (U : Set E) (i : ℕ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ (1 + i : ℕ) f x) :
    μ {x | x ∈ U ∧ iteratedFDeriv ℝ i f x = 0 ∧
      iteratedFDeriv ℝ (i + 1) f x ≠ 0} = 0 := by
  classical
  refine measure_null_of_locally_null _ ?_
  intro a ha
  obtain ⟨g, g', θ, -, -, -, -, -, hθ, -, hcover, hrank⟩ :=
    TauCeti.exists_parametrization_iteratedFDeriv_eq_zero
      (r := 1) (hf a ha.1) (by decide) ha.2.1 ha.2.2
  obtain ⟨w, hw, hθw⟩ := hθ.contDiffOn (m := (1 : ℕ∞ω)) le_rfl (by simp)
  have hwmem : interior w ∈ 𝓝 (0 : ↥g'.ker) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hw)
  refine ⟨_ ∩ {x | iteratedFDeriv ℝ i f x = 0 → x ∈ θ '' interior w},
    inter_mem_nhdsWithin _ (hcover _ hwmem), ?_⟩
  have hν : μ ≪ (μH[(finrank ℝ E : ℝ)] : Measure E) :=
    absolutelyContinuous_isAddHaarMeasure μ _
  have himage : μ (θ '' interior w) = 0 := by
    apply measure_zero_of_dimH_lt (d := (finrank ℝ E : ℝ≥0)) hν
    have hd : dimH (θ '' interior w) ≤ dimH (interior w) :=
      ((hθw.mono interior_subset).differentiableOn one_ne_zero).dimH_image_le
    have hdim : dimH (interior w) ≤ (finrank ℝ ↥g'.ker : ℝ≥0∞) := by
      simpa only [Real.dimH_univ_eq_finrank] using dimH_mono (subset_univ (interior w))
    apply (hd.trans hdim).trans_lt
    have hr : finrank ℝ ↥g'.ker < finrank ℝ E := by omega
    exact_mod_cast hr
  exact measure_mono_null (fun x hx => hx.2 hx.1.2.1) himage

/-- On the same zero set of a smooth function, all of its actual iterated
Fréchet derivatives vanish almost everywhere. No measurable replacement of
the function or of its derivatives occurs in this statement. -/
theorem same_smooth_function_has_all_derivatives_zero_ae_on_its_zero_set
    (f : E → F) (U : Set E)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∀ᵐ x ∂μ, x ∈ U → f x = 0 → ∀ i : ℕ, iteratedFDeriv ℝ i f x = 0 := by
  classical
  have hstep (i : ℕ) :
      ∀ᵐ x ∂μ, x ∈ U → iteratedFDeriv ℝ i f x = 0 →
        iteratedFDeriv ℝ (i + 1) f x = 0 := by
    apply ae_iff.mpr
    simpa only [not_imp] using
      same_iterated_derivative_transition_locus_is_null μ f U i
        (fun x hx => (hf x hx).of_le (by simp))
  have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, x ∈ U → iteratedFDeriv ℝ i f x = 0 →
      iteratedFDeriv ℝ (i + 1) f x = 0 := ae_all_iff.2 hstep
  filter_upwards [hall] with x hx
  intro hxU hfx i
  induction i with
  | zero =>
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero, hfx, norm_zero]
  | succ i hi => exact hx i hxU hi

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherVanishingJets
