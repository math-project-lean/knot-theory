import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallDensityPreservesItsActualCriticalLpSlots

universe u


open private density_comparison compare_lp from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem the_same_unit_ball_density_preserves_its_actual_critical_lp_slots :
  let E4 := S4StereographicMetric.E4
  let Ball := Metric.ball (0 : E4) 1
  let ClosedBall := Metric.closedBall (0 : E4) 1
  let μ := (volume : Measure E4).restrict Ball
  ∀ (ρ : E4 → ℝ), ContDiff ℝ ∞ ρ → (∀ x ∈ ClosedBall, 0 < ρ x) →
    let μρ := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
    ∃ (m M : ℝ), 0 < m ∧ 0 < M ∧
      (∀ x ∈ ClosedBall, m ≤ ρ x ∧ ρ x ≤ M) ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
        ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 12 →
          ∃ T : Lp V p μρ ≃L[ℝ] Lp V p μ,
            (∀ f : Lp V p μρ, (fun x : E4 => T f x) =ᵐ[μ] fun x => f x) ∧
            (∀ f : Lp V p μ, (fun x : E4 => T.symm f x) =ᵐ[μρ] fun x => f x) ∧
            ‖T.toContinuousLinearMap‖ ≤ m⁻¹ ^ (p.toReal)⁻¹ ∧
            ‖T.symm.toContinuousLinearMap‖ ≤ M ^ (p.toReal)⁻¹ := by
  intro E4 Ball ClosedBall μ ρ hρ hPositive μρ
  have hCompact : IsCompact ClosedBall := isCompact_closedBall (0 : E4) 1
  have hNonempty : ClosedBall.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨xMin, hxMin, hMin⟩ := hCompact.exists_isMinOn hNonempty hρ.continuous.continuousOn
  obtain ⟨xMax, hxMax, hMax⟩ := hCompact.exists_isMaxOn hNonempty hρ.continuous.continuousOn
  have hm : 0 < ρ xMin := hPositive xMin hxMin
  have hM : 0 < ρ xMax := hPositive xMax hxMax
  have hBounds (x : E4) (hx : x ∈ ClosedBall) : ρ xMin ≤ ρ x ∧ ρ x ≤ ρ xMax :=
    ⟨hMin hx, hMax hx⟩
  have hBall : MeasurableSet Ball := Metric.isOpen_ball.measurableSet
  have hAe : ∀ᵐ x ∂μ, ρ xMin ≤ ρ x ∧ ρ x ≤ ρ xMax :=
    (ae_restrict_mem hBall).mono fun x hx => hBounds x (Metric.ball_subset_closedBall hx)
  obtain ⟨hLower, hUpper⟩ := density_comparison μ ρ hm hAe
  refine ⟨ρ xMin, ρ xMax, hm, hM, hBounds, ?_⟩
  intro V _ _ _ p _ _
  simpa only [one_div] using compare_lp (V := V) p hm hM.le hLower hUpper

#print axioms the_same_unit_ball_density_preserves_its_actual_critical_lp_slots

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallDensityPreservesItsActualCriticalLpSlots
