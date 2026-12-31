import KnotHolonomy.ProofExecution20261113.ExactHilbertBasisBoundedDiagonalMultiplier
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameDiracExactPositiveHeatMultiplierSemigroup

universe u v

open Set LinearMap Module Complex Submodule
open scoped _root_.Topology ENNReal InnerProductSpace NNReal

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B479:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "EXACT_HEAT_WEIGHTS_START"

private def heatWeight (t : ℝ≥0) (eigenvalue : ℝ) : ℂ :=
  (Real.exp (-(t : ℝ) * eigenvalue ^ 2) : ℂ)

private theorem heatWeight_norm_le_one (t : ℝ≥0) (eigenvalue : ℝ) :
    ‖heatWeight t eigenvalue‖ ≤ 1 := by
  change ‖(Real.exp (-(t : ℝ) * eigenvalue ^ 2) : ℂ)‖ ≤ 1
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property) (sq_nonneg eigenvalue)

private theorem heatWeight_add (s t : ℝ≥0) (eigenvalue : ℝ) :
    heatWeight (s + t) eigenvalue = heatWeight s eigenvalue * heatWeight t eigenvalue := by
  have hExponents : -((s : ℝ) + (t : ℝ)) * eigenvalue ^ 2 =
      -(s : ℝ) * eigenvalue ^ 2 + -(t : ℝ) * eigenvalue ^ 2 := by ring
  simp only [heatWeight, NNReal.coe_add, hExponents, Real.exp_add, Complex.ofReal_mul]

run_cmd recordBoundary "EXACT_HEAT_WEIGHTS_END"
run_cmd recordBoundary "PUBLIC_SAME_BASIS_HEAT_SEMIGROUP_START"

theorem original_same_eigenbasis_exact_positive_heat_multiplier_semigroup :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ),
  ∃ T : ℝ≥0 → H →L[ℂ] H,
    (∀ t : ℝ≥0, ‖T t‖ ≤ 1 ∧ (T t).IsPositive ∧ (T t).adjoint = T t) ∧
    (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (T t x) j =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) ∧
    (∀ (t : ℝ≥0) (j : I), T t (b j) =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j) ∧
    T 0 = ContinuousLinearMap.id ℂ H ∧
    ∀ s t : ℝ≥0, T (s + t) = (T s).comp (T t) := by
  classical
  intro H _ _ _ I b ev
  let k : ℝ≥0 → I → ℂ := fun t j => heatWeight t (ev j)
  have hExists (t : ℝ≥0) :=
    ExactHilbertBasisBoundedDiagonalMultiplier.original_hilbert_exact_bounded_diagonal_multiplier
      H I b (k t) 1 zero_le_one (fun j => heatWeight_norm_le_one t (ev j))
  choose T hT using hExists
  have hCoeff (t : ℝ≥0) (x : H) (j : I) : b.repr (T t x) j = k t j * b.repr x j :=
    (hT t).2.1 x j
  have hBasis (t : ℝ≥0) (j : I) : T t (b j) = k t j • b j :=
    (hT t).2.2.1 j
  have hUnique (t : ℝ≥0) (B : H →L[ℂ] H)
      (hB : ∀ (x : H) (j : I), b.repr (B x) j = k t j * b.repr x j) : B = T t :=
    (hT t).2.2.2.2 B hB
  have hAdj (t : ℝ≥0) : (T t).adjoint = T t := by
    apply hUnique
    intro x j
    have hStar : star (k t j) = k t j := by
      simpa only [k, heatWeight, starRingEnd_apply] using
        Complex.conj_ofReal (Real.exp (-(t : ℝ) * (ev j) ^ 2))
    rw [(hT t).2.2.2.1 x j, hStar]
  have hZero : T 0 = ContinuousLinearMap.id ℂ H := by
    symm
    apply hUnique
    intro x j
    change b.repr x j = k 0 j * b.repr x j
    simp [k, heatWeight]
  have hAdd (s t : ℝ≥0) : T (s + t) = (T s).comp (T t) := by
    symm
    apply hUnique
    intro x j
    change b.repr (T s (T t x)) j = k (s + t) j * b.repr x j
    have hk : k (s + t) j = k s j * k t j := heatWeight_add s t (ev j)
    rw [hCoeff s (T t x) j, hCoeff t x j, hk, mul_assoc]
  have hPositive (t : ℝ≥0) : (T t).IsPositive := by
    have h := (T (t / 2)).isPositive_adjoint_comp_self
    rw [hAdj (t / 2), ← hAdd (t / 2) (t / 2), add_halves t] at h
    exact h
  exact ⟨T, fun t => ⟨(hT t).1, hPositive t, hAdj t⟩, hCoeff, hBasis, hZero, hAdd⟩

run_cmd recordBoundary "PUBLIC_SAME_BASIS_HEAT_SEMIGROUP_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameDiracExactPositiveHeatMultiplierSemigroup
