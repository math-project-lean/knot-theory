import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameHeatSpectralFamilyStrongContinuous

universe u v

open Set LinearMap Module Complex Submodule Filter
open scoped _root_.Topology ENNReal InnerProductSpace NNReal BigOperators

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B480:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "FINITE_BASIS_SUM_CONTINUITY_START"

private theorem continuous_heat_on_finite_basis_sum
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} (b : HilbertBasis I ℂ H) (ev : I → ℝ) (T : ℝ≥0 → H →L[ℂ] H)
    (hBasis : ∀ (t : ℝ≥0) (j : I), T t (b j) =
      (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j)
    (s : Finset I) (a : I → ℂ) :
    Continuous (fun t : ℝ≥0 => T t (∑ j ∈ s, a j • b j)) := by
  have hFormula : (fun t : ℝ≥0 => T t (∑ j ∈ s, a j • b j)) =
      (fun t : ℝ≥0 => ∑ j ∈ s, a j • ((Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j)) := by
    funext t
    simp only [map_sum, map_smul, hBasis]
  rw [hFormula]
  apply continuous_finsetSum s
  intro j _
  have hExponent : Continuous (fun t : ℝ≥0 => -(t : ℝ) * (ev j) ^ 2) :=
    NNReal.continuous_coe.neg.mul continuous_const
  have hWeight : Continuous (fun t : ℝ≥0 => (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hExponent)
  exact continuous_const.smul (hWeight.smul continuous_const)

run_cmd recordBoundary "FINITE_BASIS_SUM_CONTINUITY_END"
run_cmd recordBoundary "PUBLIC_STRONG_HEAT_CONTINUITY_START"

theorem original_same_spectral_heat_family_is_strongly_continuous :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
  (T : ℝ≥0 → H →L[ℂ] H),
  (∀ t : ℝ≥0, ‖T t‖ ≤ 1) →
  (∀ (t : ℝ≥0) (j : I), T t (b j) =
    (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j) →
  ∀ x : H, Continuous (fun t : ℝ≥0 => T t x) := by
  classical
  intro H _ _ _ I b ev T hNorm hBasis x
  have hDist (t : ℝ≥0) (y z : H) : dist (T t y) (T t z) ≤ dist y z := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖T t‖ * ‖y - z‖ := (T t).le_opNorm _
      _ ≤ ‖y - z‖ := mul_le_of_le_one_left (norm_nonneg _) (hNorm t)
  have hSum : Tendsto (fun s : Finset I => ∑ j ∈ s, b.repr x j • b j) atTop (𝓝 x) :=
    b.hasSum_repr x
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp hSum) (ε / 3) hThird).exists
  let y : H := ∑ j ∈ s, b.repr x j • b j
  have hy : dist y x < ε / 3 := hs
  have hy' : dist x y < ε / 3 := (dist_comm x y).trans_lt hy
  have hFin : Continuous (fun t : ℝ≥0 => T t y) :=
    continuous_heat_on_finite_basis_sum b ev T hBasis s (fun j => b.repr x j)
  obtain ⟨δ, hδ, hδFin⟩ := (Metric.continuousAt_iff.mp hFin.continuousAt) (ε / 3) hThird
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  calc
    dist (T t x) (T t₀ x) ≤
        dist (T t x) (T t y) + dist (T t y) (T t₀ y) + dist (T t₀ y) (T t₀ x) :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 :=
      add_lt_add (add_lt_add ((hDist t x y).trans_lt hy') (hδFin ht))
        ((hDist t₀ y x).trans_lt hy)
    _ = ε := by ring

run_cmd recordBoundary "PUBLIC_STRONG_HEAT_CONTINUITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameHeatSpectralFamilyStrongContinuous
