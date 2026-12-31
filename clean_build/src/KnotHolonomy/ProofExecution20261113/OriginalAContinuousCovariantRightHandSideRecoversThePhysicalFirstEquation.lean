import KnotHolonomy.ProofExecution20261113.OriginalTheMovingWeakQuaternionHasItsActualContinuousInteriorValue
import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousMovingQuaternionReadsItsCovariantEquationEverywhere

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096

open Set MeasureTheory
open scoped ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalTheMovingWeakQuaternionHasItsActualContinuousInteriorValue
  (the_moving_weak_quaternion_has_its_actual_continuous_interior_value)
open OriginalTheSameContinuousMovingQuaternionReadsItsCovariantEquationEverywhere
  (the_same_continuous_moving_quaternion_reads_its_covariant_equation_everywhere)

namespace KnotHolonomy.ProofExecution20261113.OriginalAContinuousCovariantRightHandSideRecoversThePhysicalFirstEquation

-- The weak equation on O uses R. Only after choosing W on the interior
-- ball do we use the continuous representative T of the same residual.
theorem a_continuous_covariant_right_hand_side_recovers_the_physical_first_equation :
∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 64 * r * L ≤ 1 →
    Metric.closedBall x (2 * r) ⊆ O →
    ∀ (f : E4 → Quaternion ℝ) (B C R T : Fin 4 → E4 → Quaternion ℝ),
      let g := fun i z => R i z - B i z * f z + f z * C i z
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      (∀ i, ContinuousOn (B i) (Metric.ball x r) ∧ ContinuousOn (C i) (Metric.ball x r) ∧
        ContinuousOn (T i) (Metric.ball x r)) →
      (∀ i, T i =ᵐ[volume.restrict (Metric.ball x r)] R i) →
      ∃ W : E4 → Quaternion ℝ, W =ᵐ[volume.restrict (Metric.ball x r)] f ∧
        ContDiffOn ℝ 1 W (Metric.ball x r) ∧
        (∀ i z, z ∈ Metric.ball x r →
          fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ)) =
            T i z - B i z * W z + W z * C i z) ∧
        ∀ V : E4 → Quaternion ℝ, ContinuousOn V (Metric.ball x r) →
          V =ᵐ[volume.restrict (Metric.ball x r)] f → EqOn V W (Metric.ball x r) := by
  intro O hO hOB x r L hr hL hsmall hKO f B C R T g hf hg hbound hcont hT
  obtain ⟨W, hW, heq, _⟩ :=
    the_moving_weak_quaternion_has_its_actual_continuous_interior_value
      O hO hOB x r L hr hL hsmall hKO f g hf hg hbound
  have hsub : Metric.ball x r ⊆ O := by
    have hle : r ≤ 2 * r := by linarith
    exact (Metric.ball_subset_ball hle).trans (Metric.ball_subset_closedBall.trans hKO)
  refine ⟨W, heq, ?_⟩
  exact the_same_continuous_moving_quaternion_reads_its_covariant_equation_everywhere
    O (Metric.ball x r) Metric.isOpen_ball hsub f B C R T W
    (fun i => (hg i).2) hcont hW heq hT

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O → O ⊆ Ball →
  ∀ (x : E4) (r L : ℝ), 0 < r → 0 ≤ L → 64 * r * L ≤ 1 →
    Metric.closedBall x (2 * r) ⊆ O →
    ∀ (f : E4 → Quaternion ℝ) (B C R T : Fin 4 → E4 → Quaternion ℝ),
      let g := fun i z => R i z - B i z * f z + f z * C i z
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      (∀ i, ∀ᵐ z ∂volume.restrict O, ‖g i z‖ ≤ L * (1 + ‖f z‖)) →
      (∀ i, ContinuousOn (B i) (Metric.ball x r) ∧ ContinuousOn (C i) (Metric.ball x r) ∧
        ContinuousOn (T i) (Metric.ball x r)) →
      (∀ i, T i =ᵐ[volume.restrict (Metric.ball x r)] R i) →
      ∃ W : E4 → Quaternion ℝ, W =ᵐ[volume.restrict (Metric.ball x r)] f ∧
        ContDiffOn ℝ 1 W (Metric.ball x r) ∧
        (∀ i z, z ∈ Metric.ball x r →
          fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ)) =
            T i z - B i z * W z + W z * C i z) ∧
        ∀ V : E4 → Quaternion ℝ, ContinuousOn V (Metric.ball x r) →
          V =ᵐ[volume.restrict (Metric.ball x r)] f → EqOn V W (Metric.ball x r) := a_continuous_covariant_right_hand_side_recovers_the_physical_first_equation

end KnotHolonomy.ProofExecution20261113.OriginalAContinuousCovariantRightHandSideRecoversThePhysicalFirstEquation
