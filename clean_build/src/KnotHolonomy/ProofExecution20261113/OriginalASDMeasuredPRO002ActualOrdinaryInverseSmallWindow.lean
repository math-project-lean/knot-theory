import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

noncomputable section
open Set Filter Function
open scoped Topology Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryInverseSmallWindow

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev G4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Shrink the given normalized ordinary window before the final retained
cell family is chosen. The Gram function and its affine frame are unchanged;
the inverse-entry tolerance is the caller's already fixed positive number. -/
theorem same_given_normalized_ordinary_gram_has_a_smaller_inverse_entry_window
    (g : V → G4) (U : Set V) (hU : IsOpen U) (hZero : (0 : V) ∈ U)
    (hG : ContinuousOn g U) (hGZero : g 0 = 1)
    (delta : ℝ) (hDelta : 0 < delta) :
    ∃ U' : Set V,
      IsOpen U' ∧ (0 : V) ∈ U' ∧ IsCompact (closure U') ∧ closure U' ⊆ U ∧
      ∀ x ∈ closure U', ∀ i j : Fin 4,
        |(1 : G4) i j - (g x)⁻¹ i j| < delta := by
  have hGAt : ContinuousAt g (0 : V) := hG.continuousAt (hU.mem_nhds hZero)
  have hInvOne : ContinuousAt (Inv.inv : G4 → G4) (1 : G4) :=
    continuousAt_matrix_inv (1 : G4) (by
      simpa only [Matrix.det_one,Ring.inverse_eq_inv'] using
        (continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num)))
  have hInvAt : ContinuousAt (fun x : V => (g x)⁻¹) (0 : V) := by
    have hInv : ContinuousAt (Inv.inv : G4 → G4) (g 0) := by
      rw [hGZero]
      exact hInvOne
    exact hInv.comp hGAt
  have hEntry (i j : Fin 4) :
      ∀ᶠ x in 𝓝 (0 : V), |(1 : G4) i j - (g x)⁻¹ i j| < delta := by
    have hEval : Continuous (fun A : G4 => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have hContinuous : ContinuousAt
        (fun x : V => |(1 : G4) i j - (g x)⁻¹ i j|) (0 : V) :=
      (continuousAt_const.sub (hEval.continuousAt.comp hInvAt)).abs
    have hAtZero : |(1 : G4) i j - (g 0)⁻¹ i j| < delta := by
      simpa only [hGZero,inv_one,sub_self,abs_zero] using hDelta
    exact hContinuous.eventually (Iio_mem_nhds hAtZero)
  have hSmall : ∀ᶠ x in 𝓝 (0 : V),
      ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| < delta :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hEntry i j))
  have hGood : (U ∩ {x : V | ∀ i j : Fin 4,
      |(1 : G4) i j - (g x)⁻¹ i j| < delta}) ∈ 𝓝 (0 : V) :=
    inter_mem (hU.mem_nhds hZero) hSmall
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hGood
  let U' : Set V := Metric.ball (0 : V) (r/2)
  have hClosure : closure U' ⊆ Metric.ball (0 : V) r := by
    intro x hx
    have hClosed : x ∈ Metric.closedBall (0 : V) (r/2) :=
      Metric.closure_ball_subset_closedBall hx
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hClosed).trans_lt (by linarith)
  have hCompact : IsCompact (closure U') :=
    (isCompact_closedBall (0 : V) (r/2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  refine ⟨U',Metric.isOpen_ball,Metric.mem_ball_self (by linarith),hCompact,?_,?_⟩
  · intro x hx
    exact (hBall (hClosure hx)).1
  · intro x hx i j
    exact (hBall (hClosure hx)).2 i j

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryInverseSmallWindow

end
