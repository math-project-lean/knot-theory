import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FiniteReadoutReconstructionGraphRankApproximation

universe u v w

open Set
open LinearMap
open Module
open Submodule
open Complex
open scoped BigOperators
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

run_cmd Lean.logInfo "B489_LITERAL_COORDINATE_RECONSTRUCTION_CONTEXT"

theorem original_finite_chart_actual_reconstruction_rank_and_error :
    ∀ (G : Type u) (H : Type v) (W : Type w)
      [NormedAddCommGroup G] [NormedSpace ℂ G]
      [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedAddCommGroup W] [NormedSpace ℂ W]
      (m : ℕ) (j : G →L[ℂ] H) (R : Fin m → G →L[ℂ] W) (E : Fin m → W →L[ℂ] H)
      (P : W →L[ℂ] W) [FiniteDimensional ℂ P.range] (ε : Fin m → ℝ),
      (∀ i, 0 ≤ ε i) →
      (∀ z : G, j z = ∑ i : Fin m, E i (R i z)) →
      (∀ i (z : G), ‖R i z - P (R i z)‖ ≤ ε i * ‖z‖) →
      ∃ A : G →L[ℂ] H,
        (∀ z : G, A z = ∑ i : Fin m, E i (P (R i z))) ∧
        FiniteDimensional ℂ A.range ∧
        Module.finrank ℂ A.range ≤ m * Module.finrank ℂ P.range ∧
        ∀ z : G, ‖j z - A z‖ ≤ (∑ i : Fin m, ‖E i‖ * ε i) * ‖z‖ := by
  intro G H W _ _ _ _ _ _ m j R E P _ ε _hε hReconstruction hError
  let A : G →L[ℂ] H := ∑ i : Fin m, (E i).comp (P.comp (R i))
  have hEval (z : G) : A z = ∑ i : Fin m, E i (P (R i z)) := by
    simp only [A, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  let C := Fin m → P.range
  let restore : C →ₗ[ℂ] H :=
    ∑ i : Fin m, (E i).toLinearMap.comp (P.range.subtype.comp (LinearMap.proj i))
  have hRestore (x : C) : restore x = ∑ i : Fin m, E i (x i : W) := by
    simp only [restore, LinearMap.sum_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
    rfl
  have hRange : A.range ≤ restore.range := by
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    change A z ∈ restore.range
    let x : C := fun i => ⟨P (R i z), ⟨R i z, rfl⟩⟩
    exact ⟨x, (hRestore x).trans (hEval z).symm⟩
  have hFinite : FiniteDimensional ℂ A.range := Submodule.finiteDimensional_of_le hRange
  have hDim : Module.finrank ℂ C = m * Module.finrank ℂ P.range := by
    change Module.finrank ℂ (Fin m → P.range) = _
    rw [Module.finrank_pi_fintype ℂ]
    simp
  have hRank : Module.finrank ℂ A.range ≤ m * Module.finrank ℂ P.range :=
    (Submodule.finrank_mono hRange).trans ((LinearMap.finrank_range_le restore).trans_eq hDim)
  refine ⟨A, hEval, hFinite, hRank, ?_⟩
  intro z
  have hDifference : j z - A z = ∑ i : Fin m, E i (R i z - P (R i z)) := by
    rw [hReconstruction z, hEval z, ← Finset.sum_sub_distrib]
    simp only [map_sub]
  calc
    ‖j z - A z‖ = ‖∑ i : Fin m, E i (R i z - P (R i z))‖ := congrArg norm hDifference
    _ ≤ ∑ i : Fin m, ‖E i (R i z - P (R i z))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ‖E i‖ * (ε i * ‖z‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact ((E i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hError i z) (norm_nonneg _))
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]

end KnotHolonomy.ProofExecution20261113.FiniteReadoutReconstructionGraphRankApproximation

run_cmd Lean.logInfo "B489_SOURCE_EOF"
