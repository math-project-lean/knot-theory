import KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.Algebra.SMul

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open MeasureTheory
open scoped ContDiff Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout

run_cmd Lean.logInfo "SOURCE_SMOOTH_TESTS:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceSmoothTestSeparation

universe v

theorem ae_eq_zero_of_native_smooth_hilbert_tests
    (K : Representative) (nu : ℝ) (hnu : 0 < nu)
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : Complement K → F) (hf : MemLp f 2 (patchedConeMeasure K nu))
    (h : ∀ ψ : Complement K → F,
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ψ → HasCompactSupport ψ →
        (∫ x, ⟪f x, ψ x⟫_ℝ ∂patchedConeMeasure K nu) = 0) :
    ∀ᵐ x ∂patchedConeMeasure K nu, f x = 0 := by
  letI : SecondCountableTopology (Complement K) := sourceSecondCountable K
  letI : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  letI : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  have hloc : LocallyIntegrable f (patchedConeMeasure K nu) :=
    hf.locallyIntegrable (by norm_num)
  apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3) hloc
  intro φ hφ hφc
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
    (hloc.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
  intro v
  have ht := h (fun x => φ x • v) (hφ.smul contMDiff_const) (by
    change HasCompactSupport (φ • (fun _ : Complement K => v))
    exact hφc.smul_right)
  convert ht using 1 <;> congr 1 <;> funext x
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm v (f x)]

end KnotHolonomy.ProofExecution20261113.SourceSmoothTestSeparation
run_cmd Lean.logInfo "SOURCE_SMOOTH_TESTS:SOURCE_EOF_NOT_PASS"
