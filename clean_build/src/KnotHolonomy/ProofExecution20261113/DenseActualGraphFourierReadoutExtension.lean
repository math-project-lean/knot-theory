import KnotHolonomy.ProofExecution20261113.FiniteReadoutReconstructionGraphRankApproximation
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.DenseActualGraphFourierReadoutExtension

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
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B501:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fd243de53463_B501_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B501" then
    IO.FS.withFile "B501_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem original_finite_fourier_readouts_and_error_extend_from_same_dense_graph :
  ∀ (G : Type u) (H : Type v) (W : Type w)
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (S : Submodule ℂ G), Dense (S : Set G) →
    ∀ (m : ℕ) (j : G →L[ℂ] H) (R₀ : Fin m → S →L[ℂ] W) (E : Fin m → W →L[ℂ] H),
    (∀ z : S, j (z : G) = ∑ i : Fin m, E i (R₀ i z)) →
      ∃ R : Fin m → G →L[ℂ] W,
        (∀ i (z : S), R i (z : G) = R₀ i z) ∧
        (∀ z : G, j z = ∑ i : Fin m, E i (R i z)) ∧
        ∀ (P : W →L[ℂ] W) [FiniteDimensional ℂ P.range] (ε : Fin m → ℝ),
          (∀ i, 0 ≤ ε i) →
          (∀ i (z : S), ‖R₀ i z - P (R₀ i z)‖ ≤ ε i * ‖z‖) →
          ∃ A : G →L[ℂ] H,
            (∀ z : G, A z = ∑ i : Fin m, E i (P (R i z))) ∧
            FiniteDimensional ℂ A.range ∧
            Module.finrank ℂ A.range ≤ m * Module.finrank ℂ P.range ∧
            ∀ z : G, ‖j z - A z‖ ≤ (∑ i : Fin m, ‖E i‖ * ε i) * ‖z‖ := by
  intro G H W _ _ _ _ _ _ _ S hS m j R₀ E hCore
  let R : Fin m → G →L[ℂ] W := fun i => (R₀ i).extend S.subtypeL
  have hd : DenseRange S.subtypeL := denseRange_subtype_val.2 hS
  have hu : IsUniformInducing S.subtypeL :=
    (isometry_subtype_coe : Isometry (Subtype.val : S → G)).isUniformInducing
  have hOn (i : Fin m) (z : S) : R i (z : G) = R₀ i z :=
    (R₀ i).extend_eq hd hu z
  run_tac do
    liftM (recordBoundary "EXACT_DENSE_EXTENSION")
  have hContinuous : Continuous (fun z : G => ∑ i : Fin m, E i (R i z)) :=
    continuous_finsetSum _ (fun i _ => (E i).continuous.comp (R i).continuous)
  have hReconstruction (z : G) : j z = ∑ i : Fin m, E i (R i z) := by
    refine hd.induction_on z (isClosed_eq j.continuous hContinuous) ?_
    intro x
    change j (x : G) = ∑ i : Fin m, E i (R i (x : G))
    simpa only [hOn] using hCore x
  refine ⟨R, hOn, hReconstruction, ?_⟩
  intro P _ ε hε hCoreError
  have hError (i : Fin m) (z : G) : ‖R i z - P (R i z)‖ ≤ ε i * ‖z‖ := by
    have hLeft : Continuous (fun x : G => ‖R i x - P (R i x)‖) :=
      ((R i).continuous.sub (P.continuous.comp (R i).continuous)).norm
    have hRight : Continuous (fun x : G => ε i * ‖x‖) :=
      continuous_const.mul continuous_norm
    refine hd.induction_on z (isClosed_le hLeft hRight) ?_
    intro x
    change ‖R i (x : G) - P (R i (x : G))‖ ≤ ε i * ‖(x : G)‖
    rw [hOn i x]
    exact hCoreError i x
  run_tac do
    liftM (recordBoundary "EXACT_CLOSED_RECONSTRUCTION_AND_ERROR")
  exact FiniteReadoutReconstructionGraphRankApproximation.original_finite_chart_actual_reconstruction_rank_and_error
      G H W m j R E P ε hε hReconstruction hError

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.DenseActualGraphFourierReadoutExtension
