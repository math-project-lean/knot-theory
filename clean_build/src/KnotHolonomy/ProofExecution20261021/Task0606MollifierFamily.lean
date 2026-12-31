import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecificLimits.Basic

/-!
One actual normalized scalar smooth compact mollifier family on real time.
All functions, integrals, supports and derivatives use R and Lebesgue volume.
The pinned bump API supplies the analytic properties; no convergence or
operator-domain conclusion is assumed. Source-only until registered/checked.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0606MollifierFamily

/-- A genuine shrinking bump, not an assumed family of approximate identities. -/
def scalarBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2)
    positivity

/-- The same scalar rho_n is used for smoothing and all derivative kernels. -/
def rho (n : ℕ) : ℝ → ℝ := (scalarBump n).normed (volume : Measure ℝ)

theorem rho_contDiff (n : ℕ) : ContDiff ℝ ∞ (rho n) :=
  (scalarBump n).contDiff_normed

theorem rho_continuous (n : ℕ) : Continuous (rho n) :=
  (rho_contDiff n).continuous

theorem rho_hasCompactSupport (n : ℕ) : HasCompactSupport (rho n) :=
  (scalarBump n).hasCompactSupport_normed

theorem rho_nonneg (n : ℕ) (t : ℝ) : 0 ≤ rho n t :=
  (scalarBump n).nonneg_normed t

theorem rho_integral_one (n : ℕ) : (∫ t : ℝ, rho n t) = 1 :=
  (scalarBump n).integral_normed

/-- The exact support shrinks with the selected bump's outer radius. -/
theorem rho_support (n : ℕ) :
    support (rho n) = Metric.ball (0 : ℝ) (2 / ((n : ℝ) + 1)) :=
  (scalarBump n).support_normed_eq

theorem scalarBump_radius_tendsto :
    Tendsto (fun n : ℕ => (scalarBump n).rOut) atTop (𝓝 (0 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [scalarBump, div_eq_mul_inv, one_mul, mul_zero] using ht.const_mul (2 : ℝ)

theorem rho_support_tendsto :
    Tendsto (fun n : ℕ => support (rho n)) atTop (𝓝 (0 : ℝ)).smallSets :=
  ContDiffBump.tendsto_support_normed_smallSets (μ := (volume : Measure ℝ))
    scalarBump_radius_tendsto

theorem rho_deriv_hasCompactSupport (n : ℕ) : HasCompactSupport (deriv (rho n)) :=
  (rho_hasCompactSupport n).deriv

theorem rho_deriv_contDiff (n : ℕ) : ContDiff ℝ ∞ (deriv (rho n)) := by
  apply ContDiff.deriv'
  simpa using rho_contDiff n

theorem rho_deriv_continuous (n : ℕ) : Continuous (deriv (rho n)) :=
  (rho_deriv_contDiff n).continuous

/-- All four families of hypotheses of pointConvolutionClass_tendsto refer to
this same rho, and the derivative kernel satisfies the signed-kernel API. -/
theorem rho_family :
    (∀ n : ℕ, ContDiff ℝ ∞ (rho n) ∧ HasCompactSupport (rho n) ∧
      (∀ t : ℝ, 0 ≤ rho n t) ∧ (∫ t : ℝ, rho n t) = 1 ∧
      HasCompactSupport (deriv (rho n)) ∧ ContDiff ℝ ∞ (deriv (rho n))) ∧
    Tendsto (fun n : ℕ => support (rho n)) atTop (𝓝 (0 : ℝ)).smallSets :=
  ⟨fun n => ⟨rho_contDiff n, rho_hasCompactSupport n, rho_nonneg n,
    rho_integral_one n, rho_deriv_hasCompactSupport n, rho_deriv_contDiff n⟩,
    rho_support_tendsto⟩

/-- A concrete witness supplies the whole scalar family, including derivative
regularity. No desired Young bound or domain/adjoint regularity is a premise. -/
theorem exists_mollifier_family :
    ∃ r : ℕ → ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ ∞ (r n) ∧ HasCompactSupport (r n) ∧
        (∀ t : ℝ, 0 ≤ r n t) ∧ (∫ t : ℝ, r n t) = 1 ∧
        HasCompactSupport (deriv (r n)) ∧ Continuous (deriv (r n))) ∧
      Tendsto (fun n : ℕ => support (r n)) atTop (𝓝 (0 : ℝ)).smallSets :=
  ⟨rho, fun n => ⟨rho_contDiff n, rho_hasCompactSupport n, rho_nonneg n,
    rho_integral_one n, rho_deriv_hasCompactSupport n, rho_deriv_continuous n⟩,
    rho_support_tendsto⟩

end KnotHolonomy.ProofExecution20261021.Task0606MollifierFamily
