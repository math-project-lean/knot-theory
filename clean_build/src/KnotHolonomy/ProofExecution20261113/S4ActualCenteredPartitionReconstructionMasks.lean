import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredFourierPartition
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.S4ActualCenteredPartitionReconstructionMasks

universe u

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped Topology
open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B505:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_483371c34222_B505_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B505" then
    IO.FS.withFile "B505_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def originalChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) : (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem sphereMap_open (c : Bool) : IsOpenMap (sphereMap c) := by
  intro V hV
  have hSymm : (originalChart c).symm = sphereMap c := funext (chart_inverse c)
  rw [← hSymm]
  apply (originalChart c).isOpen_image_symm_of_subset_target hV
  rw [chart_target]
  exact Set.subset_univ _

run_cmd recordBoundary "ACTUAL_CHART_OPEN"

theorem original_native_centered_partition_actual_reconstruction_masks :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    let U := fun a : S4 => S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a;
    ∃ (n : ℕ) (a : Fin n → S4) (c : Fin n → Bool) (x₀ : Fin n → E4)
        (r : Fin n → ℝ) (ψ : Fin n → S4 → ℝ),
        (∀ i : Fin n,
          0 < r i ∧ Metric.closedBall (x₀ i) (r i) ⊆ sphereMap (c i) ⁻¹' U (a i) ∧ r i < 1 ∧
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ i) ∧
          tsupport (ψ i) ⊆ sphereMap (c i) '' Metric.ball (x₀ i) (r i) ∧
          ContDiff ℝ ∞ (fun x : E4 => ψ i (sphereMap (c i) x)) ∧
          HasCompactSupport (fun x : E4 => ψ i (sphereMap (c i) x)) ∧
          tsupport (fun x : E4 => ψ i (sphereMap (c i) x)) ⊆ Metric.ball (x₀ i) (r i)) ∧
        (∀ (i : Fin n) (p : S4), 0 ≤ ψ i p) ∧
        (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          (∑ i : Fin n, 2 * ψ i p * mvfderiv (𝓡 4) (ψ i) p v) = 0) ∧
        (∀ i : Fin n, Metric.closedBall (0 : E4) (r i) ⊆
          {y : E4 | ∀ j, WithLp.ofLp y j ∈ Set.Ioc (-Real.pi) Real.pi}) ∧
  (∀ i : Fin n,
          let p := fun y : E4 => ψ i (sphereMap (c i) (y + x₀ i));
          ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
            tsupport p ⊆ Metric.ball (0 : E4) (r i)) ∧
        ∃ χ : Fin n → S4 → ℝ,
          (∀ i : Fin n,
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
            (∀ p : S4, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
            Function.support (χ i) = sphereMap (c i) '' Metric.ball (x₀ i) (r i) ∧
            tsupport (χ i) ⊆ sphereMap (c i) '' Metric.closedBall (x₀ i) (r i) ∧
            (∀ p ∈ tsupport (ψ i), χ i p = 1)) ∧
          ∀ p : S4, (∑ i : Fin n, χ i p * (ψ i p) ^ 2) = 1 := by
  intro E U
  obtain ⟨n, a, c, x₀, r, ψ, hLocal, hNonnegative, hSquares, hDerivative, hBox, hCentered⟩ :=
    S4ActualCenteredFourierPartition.original_native_small_common_partition_in_actual_centered_fourier_boxes E
  run_tac do
    liftM (recordBoundary "SAME_ACTUAL_PARTITION")
  have hMasks (i : Fin n) : ∃ f : S4 → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ p : S4, 0 ≤ f p ∧ f p ≤ 1) ∧
      Function.support f = sphereMap (c i) '' Metric.ball (x₀ i) (r i) ∧
      tsupport f ⊆ sphereMap (c i) '' Metric.closedBall (x₀ i) (r i) ∧
      (∀ p ∈ tsupport (ψ i), f p = 1) := by
    have hOpen : IsOpen (sphereMap (c i) '' Metric.ball (x₀ i) (r i)) :=
      sphereMap_open (c i) _ Metric.isOpen_ball
    have hClosed : IsClosed (sphereMap (c i) '' Metric.closedBall (x₀ i) (r i)) :=
      ((isCompact_closedBall (x₀ i) (r i)).image (sphereMap_smooth (c i) ∞).continuous).isClosed
    have hSupport : tsupport (ψ i) ⊆ sphereMap (c i) '' Metric.ball (x₀ i) (r i) :=
      (hLocal i).2.2.2.2.1
    obtain ⟨f, hSmooth, hRange, hExactSupport, hPlateau⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (𝓡 4) (n := (⊤ : ℕ∞))
        hOpen isClosed_closure hSupport
    refine ⟨f, hSmooth, (fun p => hRange ⟨p, rfl⟩), hExactSupport, ?_, ?_⟩
    · apply closure_minimal _ hClosed
      rw [hExactSupport]
      exact Set.image_mono Metric.ball_subset_closedBall
    · intro p hp
      exact (hPlateau p).mp hp
  choose χ hχ using hMasks
  run_tac do
    liftM (recordBoundary "ACTUAL_SMOOTH_CHART_MASKS")
  refine ⟨n, a, c, x₀, r, ψ, hLocal, hNonnegative, hSquares, hDerivative, hBox, hCentered,
    χ, hχ, ?_⟩
  intro p
  calc
    ∑ i : Fin n, χ i p * (ψ i p) ^ 2 = ∑ i : Fin n, (ψ i p) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hZero : ψ i p = 0
      · simp [hZero]
      · have hSupport : p ∈ Function.support (ψ i) := hZero
        have hOne : χ i p = 1 := (hχ i).2.2.2.2 p (subset_closure hSupport)
        rw [hOne, one_mul]
    _ = 1 := hSquares p

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCenteredPartitionReconstructionMasks
