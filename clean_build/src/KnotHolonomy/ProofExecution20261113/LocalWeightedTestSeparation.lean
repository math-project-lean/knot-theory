import KnotHolonomy.ProofExecution20261113.LocalWeightedLpTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space

open Set Function MeasureTheory Filter
open scoped ContDiff InnerProductSpace ENNReal Classical
run_cmd do let e ← IO.getStderr; e.putStrLn "B48:BEGIN:NOT_PASS"; e.flush
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.LocalWeightedTestSeparation

universe u

theorem memLp_locallyIntegrableOn {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (f : EuclideanSpace ℝ (Fin n) → F)
    (hf : MemLp f (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U ρ)) :
    LocallyIntegrableOn f U (LocalWeightedMatrixIBP.localWeightedVolume U ρ) := by
  let μ := LocalWeightedMatrixIBP.localWeightedVolume U ρ
  intro x hx
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  have hfinite : μ K < (⊤ : ℝ≥0∞) :=
    LocalWeightedLpTests.compact_localWeightedVolume_lt_top U ρ hU hρ K hK hKU
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hfinite.ne
  refine ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hxK), ?_⟩
  exact (hf.restrict K).integrable (by norm_num)

run_cmd do let e ← IO.getStderr; e.putStrLn "B48:LOCAL_L1:NOT_PASS"; e.flush

theorem ae_eq_zero_of_smooth_tests {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (f : EuclideanSpace ℝ (Fin n) → F)
    (hf : MemLp f (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U ρ))
    (h : ∀ ψ : EuclideanSpace ℝ (Fin n) → F,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, inner ℝ (f x) (ψ x) ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ)) = 0) :
    ∀ᵐ x ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ), f x = 0 := by
  let μ := LocalWeightedMatrixIBP.localWeightedVolume U ρ
  have hloc : LocallyIntegrableOn f U μ := memLp_locallyIntegrableOn U ρ hU hρ f hf
  have hlocal : ∀ᵐ x ∂μ, x ∈ U → f x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hφc hφs
    let K := tsupport φ
    have hK : IsCompact K := hφc
    have hfinite : μ K < (⊤ : ℝ≥0∞) :=
      LocalWeightedLpTests.compact_localWeightedVolume_lt_top U ρ hU hρ K hK hφs
    letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hfinite.ne
    have hfK : IntegrableOn f K μ := (hf.restrict K).integrable (by norm_num)
    have hvec : Integrable (fun x => φ x • f x) μ := by
      have hind : K.indicator (fun x => φ x • f x) = (fun x => φ x • f x) := by
        apply indicator_eq_self.2
        apply support_subset_iff'.2
        intro x hx
        simp [K, image_eq_zero_of_notMem_tsupport hx]
      rw [← hind, indicator_smul]
      apply Integrable.smul_of_top_right
      · exact (integrable_indicator_iff hK.measurableSet).2 hfK
      · exact hφ.continuous.memLp_top_of_hasCompactSupport hφc μ
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hvec
    intro v
    have ht := h (fun x => φ x • v) (hφ.smul_const v) (by
      change HasCompactSupport (φ • (fun _ : EuclideanSpace ℝ (Fin n) => v))
      exact hφc.smul_right) ((tsupport_smul_subset_left φ (fun _ => v)).trans hφs)
    convert ht using 1 <;> congr 1 <;> funext x
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm v (f x)]
  have hUae : ∀ᵐ x ∂μ, x ∈ U := by
    apply (withDensity_absolutelyContinuous (volume.restrict U) _).ae_le
    exact ae_restrict_mem hU.measurableSet
  filter_upwards [hlocal, hUae] with x hx hxU
  exact hx hxU

run_cmd do let e ← IO.getStderr; e.putStrLn "B48:AE_ZERO:NOT_PASS"; e.flush

theorem lp_eq_zero_of_smooth_tests {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (f : Lp F (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U ρ))
    (h : ∀ ψ : EuclideanSpace ℝ (Fin n) → F,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, inner ℝ (f x) (ψ x) ∂(LocalWeightedMatrixIBP.localWeightedVolume U ρ)) = 0) :
    f = 0 := by
  apply Lp.ext
  filter_upwards [ae_eq_zero_of_smooth_tests U ρ hU hρ f (Lp.memLp f) h,
    Lp.coeFn_zero F (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U ρ)] with x hx hz
  exact hx.trans hz.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B48:LP_ZERO:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.LocalWeightedTestSeparation
run_cmd do let e ← IO.getStderr; e.putStrLn "B48:SOURCE_EOF:NOT_PASS"; e.flush
