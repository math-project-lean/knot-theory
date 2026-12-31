import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4NativeRegularityBallSquaredPartition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option linter.ambiguousOpen false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4ActualCenteredFourierPartition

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

private abbrev CommonBase (E : ASDSectors.NativeSU2Bundle.{u} S4) (a : S4) : Set S4 :=
  S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a

private theorem common_base_open (E : ASDSectors.NativeSU2Bundle.{u} S4) (a : S4) :
    IsOpen (CommonBase E a) := by
  exact ((S4LocalTwistedCharts.plusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet).inter
    ((S4LocalTwistedCharts.minusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet)

private theorem has_small_closed_ball (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (c : Bool) (x₀ : E4) (hx₀ : sphereMap c x₀ ∈ CommonBase E a) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹' CommonBase E a ∧ r < 1 := by
  have hOpen := (common_base_open E a).preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hOpen x₀ hx₀
  refine ⟨min (ρ / 2) (1 / 2), lt_min (by positivity) (by norm_num), ?_,
    (min_le_right _ _).trans_lt (by norm_num)⟩
  intro y hy
  have hDist := (Metric.mem_closedBall.mp hy).trans (min_le_left (ρ / 2) (1 / 2))
  exact hBall (Metric.mem_ball.mpr (hDist.trans_lt (by linarith only [hρ])))

run_cmd Lean.logInfo "B496_ACTUAL_COMMON_CHART_SMALL_BALL"

private theorem centered_closed_ball_subset_box (r : ℝ) (hr : r < 1) :
    Metric.closedBall (0 : E4) r ⊆ {y : E4 | ∀ j, WithLp.ofLp y j ∈ Set.Ioc (-Real.pi) Real.pi} := by
  intro y hy j
  have hCoord : |WithLp.ofLp y j| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y j)
  have hNorm : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
  have hPi : (1 : ℝ) < Real.pi := (by norm_num : (1 : ℝ) < 3).trans Real.pi_gt_three
  have hAbs := ((hCoord.trans hNorm).trans_lt hr).trans hPi
  exact ⟨(abs_lt.mp hAbs).1, (abs_lt.mp hAbs).2.le⟩

private theorem centered_cutoff (f : E4 → ℝ) (x₀ : E4) (r : ℝ)
    (hf : ContDiff ℝ ∞ f) (hSupport : tsupport f ⊆ Metric.ball x₀ r) :
    ContDiff ℝ ∞ (fun y : E4 => f (y + x₀)) ∧
      HasCompactSupport (fun y : E4 => f (y + x₀)) ∧
      tsupport (fun y : E4 => f (y + x₀)) ⊆ Metric.ball (0 : E4) r := by
  have hShift : ContDiff ℝ ∞ (fun y : E4 => y + x₀) := contDiff_id.add contDiff_const
  have hPreimage : tsupport (fun y : E4 => f (y + x₀)) ⊆
      (fun y : E4 => y + x₀) ⁻¹' tsupport f := by
    apply closure_minimal
    · intro y hy
      exact subset_closure (show y + x₀ ∈ Function.support f from hy)
    · exact isClosed_closure.preimage hShift.continuous
  have hCentered : tsupport (fun y : E4 => f (y + x₀)) ⊆ Metric.ball (0 : E4) r := by
    intro y hy
    have hDist : dist (y + x₀) x₀ < r := Metric.mem_ball.mp (hSupport (hPreimage hy))
    exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using hDist)
  exact ⟨hf.comp hShift,
    (isCompact_closedBall (0 : E4) r).of_isClosed_subset isClosed_closure
      (hCentered.trans Metric.ball_subset_closedBall), hCentered⟩

run_cmd Lean.logInfo "B496_TRANSLATED_SUPPORT_AND_FOURIER_BOX"

theorem original_native_small_common_partition_in_actual_centered_fourier_boxes :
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
          ∀ i : Fin n,
            let p := fun y : E4 => ψ i (sphereMap (c i) (y + x₀ i));
            ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
              tsupport p ⊆ Metric.ball (0 : E4) (r i) := by
  intro E U
  obtain ⟨n, a, c, x₀, r, ψ, hLocal, hNonnegative, hSquares, hDerivative⟩ :=
    S4NativeRegularityBallSquaredPartition.exists_native_regular_ball_squared_partition E
      (fun _ _ _ r => r < 1) (has_small_closed_ball E)
  refine ⟨n, a, c, x₀, r, ψ, hLocal, hNonnegative, hSquares, hDerivative, ?_, ?_⟩
  · intro i
    exact centered_closed_ball_subset_box (r i) (hLocal i).2.2.1
  · intro i
    obtain ⟨_, _, _, _, _, hSmooth, _, hSupport⟩ := hLocal i
    exact centered_cutoff (fun x : E4 => ψ i (sphereMap (c i) x)) (x₀ i) (r i) hSmooth hSupport

end KnotHolonomy.ProofExecution20261113.S4ActualCenteredFourierPartition

run_cmd Lean.logInfo "B496_SOURCE_EOF"
