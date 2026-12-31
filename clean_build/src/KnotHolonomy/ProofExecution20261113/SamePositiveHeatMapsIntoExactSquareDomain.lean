import KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SamePositiveHeatMapsIntoExactSquareDomain

universe u v

open Set LinearMap Module Complex Submodule
open scoped _root_.Topology ENNReal InnerProductSpace NNReal

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B486:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SQUARE_HEAT_WEIGHT_BOUND_START"

private theorem square_heat_weight_norm_le (t eigenvalue : ℝ) (ht : 0 < t) :
    ‖(eigenvalue : ℂ) ^ 2 * (Real.exp (-t * eigenvalue ^ 2) : ℂ)‖ ≤ t⁻¹ := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), ← one_div]
  apply (le_div_iff₀ ht).mpr
  calc
    (eigenvalue ^ 2 * Real.exp (-t * eigenvalue ^ 2)) * t =
        (t * eigenvalue ^ 2) * Real.exp (-(t * eigenvalue ^ 2)) := by
      rw [neg_mul]
      ring
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

run_cmd recordBoundary "SQUARE_HEAT_WEIGHT_BOUND_END"
run_cmd recordBoundary "PUBLIC_SAME_HEAT_SQUARE_GRAPH_START"

theorem original_same_positive_time_heat_maps_into_actual_dirac_square_domain :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
  (P : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
  (∀ x y : H, (x,y) ∈ P.graph ↔
    ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) →
  (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
    (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) →
  ∀ t : ℝ≥0, 0 < t →
    ∃ U : H →L[ℂ] H,
      ‖U‖ ≤ ((t : ℝ)⁻¹) ∧
      (∀ x : H, (T t x,U x) ∈ P.graph) ∧
      (∀ (x : H) (j : I), b.repr (U x) j =
        ((ev j : ℂ) ^ 2 * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) := by
  intro H _ _ _ I b ev P T hGraph hHeat t ht
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let k : I → ℂ := fun j =>
    (ev j : ℂ) ^ 2 * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)
  obtain ⟨U, hNorm, hCoeff, _, _, _⟩ :=
    ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
      H I b k ((t : ℝ)⁻¹) (inv_nonneg.mpr htR.le)
      (fun j => square_heat_weight_norm_le (t : ℝ) (ev j) htR)
  refine ⟨U, hNorm, ?_, hCoeff⟩
  intro x
  apply (hGraph (T t x) (U x)).mpr
  intro j
  rw [hCoeff x j, hHeat t x j]
  exact mul_assoc _ _ _

run_cmd recordBoundary "PUBLIC_SAME_HEAT_SQUARE_GRAPH_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SamePositiveHeatMapsIntoExactSquareDomain
