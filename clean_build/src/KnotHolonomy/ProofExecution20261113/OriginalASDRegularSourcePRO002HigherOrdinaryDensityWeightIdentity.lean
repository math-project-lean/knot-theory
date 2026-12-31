import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryDensityWeightIdentity

/-- The positive density remains fixed.  This auxiliary argument to the
universal analytic bootstrap has exactly the original physical weight after
the parent's explicit division by its square root. -/
theorem same_original_weight_is_recovered_with_the_same_positive_density
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (hU : IsOpen U) (φ ρ : V → ℝ)
    (hρ : ∀ x ∈ U, 0 < ρ x) :
    let auxiliary := fun x => φ x * Real.sqrt (ρ x)
    let quotient := fun x => auxiliary x / Real.sqrt (ρ x)
    ∀ x ∈ U, quotient x = φ x ∧ fderiv ℝ quotient x = fderiv ℝ φ x := by
  intro auxiliary quotient x hx
  have hSame (z : V) (hz : z ∈ U) : quotient z = φ z := by
    dsimp [quotient,auxiliary]
    exact mul_div_cancel_right₀ (φ z) (Real.sqrt_pos.2 (hρ z hz)).ne'
  have hGerm : quotient =ᶠ[𝓝 x] φ :=
    Filter.Eventually.mono (hU.mem_nhds hx) (fun z hz => hSame z hz)
  exact ⟨hSame x hx,hGerm.fderiv_eq⟩

/-- Smoothness and positivity of the original functions supply the analytic
auxiliary weight.  No Raw, native measure, physical read, or SOURCE assumption
is modified by this elementary identity. -/
theorem same_original_smooth_positive_data_supply_the_density_auxiliary_argument
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (φ ρ : V → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hφpos : ∀ x ∈ U, 0 < φ x) (hρpos : ∀ x ∈ U, 0 < ρ x) :
    ContDiffOn ℝ ∞ (fun x => φ x * Real.sqrt (ρ x)) U ∧
      ∀ x ∈ U, 0 < φ x * Real.sqrt (ρ x) := by
  exact ⟨hφ.mul (hρ.sqrt (fun x hx => (hρpos x hx).ne')),
    fun x hx => mul_pos (hφpos x hx) (Real.sqrt_pos.2 (hρpos x hx))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryDensityWeightIdentity
