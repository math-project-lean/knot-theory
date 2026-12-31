import KnotHolonomy.ProofExecution20261113.UniformPhysicalSmallBallsFromSubsequentialPointMassExclusion
import KnotHolonomy.ProofExecution20261113.OriginalChartCutoffsDeliverEverySubsequenceAndEveryRegion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal NNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open KnotHolonomy.ProofExecution20261113.OriginalMaximalPhysicalClockHasItsFiniteSeparatorTree
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open KnotHolonomy.ProofExecution20261113.UniformPhysicalSmallBallsFromSubsequentialPointMassExclusion
open KnotHolonomy.ProofExecution20261113.OriginalChartCutoffsDeliverEverySubsequenceAndEveryRegion

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartHasUniformVanishingEnergyOnShrinkingBalls

theorem the_original_physical_curvature_energy_vanishes_on_all_moving_shrinking_balls :
  ∀ (m : ℕ) (_basis : OrthonormalBasis (Fin m) ℝ V)
    (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M E₀ R : ℝ) (source : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
    let W := Metric.closedBall x₀ R
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    g x₀ = 1 → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 < R → W ⊆ U →
    E₀ < 4 * Real.pi^2 →
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ (n : ℕ) (y : E4) (s : ℝ), s + dist y x₀ ≤ r →
        (∫ x in Metric.closedBall y s, raw n x) < ε) ∧
    ∀ (f : ℕ → ℕ) (y : ℕ → E4) (r : ℕ → ℝ),
      Tendsto y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun n => ∫ x in Metric.closedBall (y n) (r n), raw (f n) x) atTop (𝓝 0) := by
  intro m basis x₀ K₀ O U θ g A J M E₀ R source raw W
    hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
    hE₀ hbudget hR hW hsmall
  obtain ⟨pad, _, hread, hsub⟩ :=
    the_actual_chart_density_supplies_all_padded_measures_and_every_subsequence
      m basis x₀ K₀ O U θ g A J M E₀ R source
      hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
      hE₀ hbudget hR hW hsmall
  have hballs :=
    (the_subsequential_exclusion_of_one_point_mass_gives_uniform_physical_small_balls
      x₀ pad hsub).1
  have hu : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ (n : ℕ) (y : E4) (s : ℝ), s + dist y x₀ ≤ r →
        (∫ x in Metric.closedBall y s, raw n x) < ε := by
    intro ε hε
    obtain ⟨a, ha, hbound⟩ := hballs (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨min a R, lt_min ha hR, min_le_right _ _, ?_⟩
    intro n y s hs
    have hsa : Metric.closedBall y s ⊆ Metric.closedBall x₀ a :=
      Metric.closedBall_subset_closedBall' (hs.trans (min_le_left _ _))
    have hsW : Metric.closedBall y s ⊆ W :=
      Metric.closedBall_subset_closedBall' (hs.trans (min_le_right _ _))
    have hb := lt_of_le_of_lt (measure_mono hsa) (hbound n)
    rw [hread n _ Metric.isClosed_closedBall.measurableSet hsW] at hb
    exact lt_of_not_ge fun h => hb.not_ge (ENNReal.ofReal_le_ofReal h)
  refine ⟨hu, ?_⟩
  intro f y r hy hr
  have ht : Tendsto (fun n => r n + dist (y n) x₀) atTop (𝓝 0) := by
    simpa only [zero_add] using hr.add (tendsto_iff_dist_tendsto_zero.mp hy)
  have hnn (n : ℕ) (x : E4) : 0 ≤ raw n x := by
    unfold raw nativeObservedEnergyDensity
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun ε hε => ?_⟩
  · exact Eventually.of_forall fun n => hb.trans_le (integral_nonneg (hnn (f n)))
  · obtain ⟨a, ha, _, hbound⟩ := hu ε hε
    exact (ht.eventually (gt_mem_nhds ha)).mono fun n hn =>
      hbound (f n) (y n) (r n) (le_of_lt (show r n + dist (y n) x₀ < a from hn))

end KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalChartHasUniformVanishingEnergyOnShrinkingBalls
