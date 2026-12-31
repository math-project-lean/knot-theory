import KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalCoulombBranchAbsorbsItsActualQuadraticCurvature

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (FieldJet BoundaryTrace values curl traceNormal metricDelta sameTraceRead)
open OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts (bracket)

abbrev Curvature (p : ℝ≥0∞) := Fin 4 → Fin 4 → Lp V p μ

def ExpectedActualSmallBranchGainOnNormalGraph : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (I : X₃ →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ η ε : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X₃ ∧
    sameTraceRead tr₂ tr₃ I ∧
    0 < A₂ ∧ 0 < A₃ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₁₂ ∧ 0 < η ∧ 0 < ε ∧
    ∀ g : MetricField, (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) →
      ∃ (ρ : E4 → ℝ) (β : Sphere → ℝ) (G : MetricField) (n : Sphere → Fin 4 → ℝ),
        physicalCoefficientRows g ρ G n ∧ Measurable β ∧
        (∀ θ : Sphere,
          let x : E4 := θ
          let u := fun i : Fin 4 => x i
          let t := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
          0 < β θ ∧ β θ = ρ x * t ∧
          ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
        ∀ η₀ η₁ : ℝ, 0 ≤ η₀ → 0 ≤ η₁ →
          49 * A₂ * (η₀ + η₁) ≤ 1 / 2 → (1 + 3 * C₃) * A₃ * (η₀ + η₁) ≤ 1 / 2 →
          (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
          (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
            |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁) →
          ∀ (a : Fin 4 → X₃) (a₄ : Fin 4 → Lp V 4 μ) (F₂ : Curvature 2) (F₃ : Curvature 3),
            let a₂ := fun j : Fin 4 => I (a j)
            let j₂ : FieldJet 2 := fun j => (a₂ j).val
            let j₃ : FieldJet 3 := fun j => (a j).val
            traceNormal tr₃ n a =ᵐ[σ] (0 : Sphere → V) →
            metricDelta ρ G j₃ =ᵐ[μ] (0 : E4 → V) →
            (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => values j₃ j x) →
            ‖a₄‖ ≤ η →
            (∀ i j, (fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => F₃ i j x) →
            (∀ i j, (fun x : E4 => F₂ i j x) =ᵐ[μ]
              fun x => curl j₃ i j x + bracket (a₄ i x) (a₄ j x)) →
            traceNormal tr₂ n a₂ =ᵐ[σ] (0 : Sphere → V) ∧
            ∃ (a₁₂ : Fin 4 → Lp V 12 μ) (Q₂ : Curvature 2) (Q₃ : Curvature 3),
              (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => values j₃ j x) ∧
              (∀ i j, ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => bracket (a₄ i x) (a₄ j x)) ∧
                ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => Q₃ i j x)) ∧
              curl j₂ = F₂ - Q₂ ∧ curl j₃ = F₃ - Q₃ ∧
              ‖j₂‖ + ‖a₄‖ ≤ (96 * (1 + C₄) ^ 2) * ‖F₂‖ ∧
              ‖j₃‖ + ‖a₁₂‖ ≤ (4 * C₃ * (1 + C₁₂) ^ 2) * (‖F₃‖ + ‖values j₃‖) ∧
              (‖F₂‖ < ε → ‖a₄‖ < η / 2)

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem density_abs_bound (ρ : E4 → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ClosedBall, |ρ x| ≤ M := by
  have hCompact : IsCompact ClosedBall := isCompact_closedBall (0 : E4) 1
  obtain ⟨M, hM⟩ := (hCompact.image hρ.continuous.abs).bddAbove
  exact ⟨max M 0, le_max_right M 0, fun x hx =>
    (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)⟩

private theorem branch_gain
    (hGraph : OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.ExpectedSamePhysicalNormalGraphsAndCriticalValues)
    (hAbsorb : OriginalCoulombBranchAbsorbsItsActualQuadraticCurvature.ExpectedActualSameCurvatureCriticalAbsorption) :
    ExpectedActualSmallBranchGainOnNormalGraph := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X₂, tr₂, X₃, tr₃, I, A₂, A₃, C₃, C₄, C₁₂,
    hGraph₂, hGraph₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, _, _, hRead,
    hA₂, hA₃, hC₃, hC₄, hC₁₂, hMetrics⟩ := hGraph
  obtain ⟨η, ε, hη, hε, hGain⟩ := hAbsorb
    (48 * (1 + C₄)) (2 * C₃ * (1 + C₁₂)) C₄ C₁₂
    (by positivity) (by positivity) hC₄ hC₁₂
  refine ⟨X₂, tr₂, X₃, tr₃, I, A₂, A₃, C₃, C₄, C₁₂, η, ε,
    hGraph₂, hGraph₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hRead,
    hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, hε, ?_⟩
  intro g hg hPos
  obtain ⟨ρ, β, G, n, hPhysical, hMeasurable, hBoundary, hEstimate⟩ := hMetrics g hg hPos
  obtain ⟨M, hM, hBound⟩ := density_abs_bound ρ hPhysical.1
  refine ⟨ρ, β, G, n, hPhysical, hMeasurable, hBoundary, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hSmall₂ hSmall₃ hValue hDerivative a a₄ F₂ F₃
  let j₂ : FieldJet 2 := fun j => (I (a j)).val
  let j₃ : FieldJet 3 := fun j => (a j).val
  dsimp only
  intro hNormal hDelta hRep₄ hCap hCross hCurvature
  obtain ⟨hNormal₂, δ₂, δ₃, v₄, v₁₂, hδ₂₃, hδ₃, hCurl, hv₄, hv₁₂,
    hEmbed₄, hEmbed₁₂, hProtected⟩ :=
    hEstimate η₀ η₁ hη₀ hη₁ hSmall₂ hSmall₃ hValue hDerivative a hNormal
  have hδ₃_zero : δ₃ = 0 :=
    Lp.ext ((hδ₃.trans hDelta).trans (Lp.coeFn_zero V 3 μ).symm)
  have hδ₂_zero : δ₂ = 0 :=
    Lp.ext (((hδ₂₃.trans hδ₃).trans hDelta).trans (Lp.coeFn_zero V 2 μ).symm)
  have hv₄_eq : v₄ = a₄ :=
    funext fun j => Lp.ext ((hv₄ j).trans (hRep₄ j).symm)
  rw [hv₄_eq] at hEmbed₄
  obtain ⟨hJ₂, hJ₃⟩ := hProtected M hM hBound
  have hJet₂ : ‖j₂‖ ≤ (48 * (1 + C₄)) * ‖curl j₂‖ := by
    have hTotal : ‖j₂‖ + ‖v₄‖ ≤ (48 * (1 + C₄)) * ‖curl j₂‖ := by
      simpa only [hδ₂_zero, Lp.norm_zero, mul_zero, zero_add] using hJ₂
    exact (le_add_of_nonneg_right (norm_nonneg v₄)).trans hTotal
  have hJet₃ : ‖j₃‖ ≤ (2 * C₃ * (1 + C₁₂)) * (‖curl j₃‖ + ‖values j₃‖) := by
    have hTotal : ‖j₃‖ + ‖v₁₂‖ ≤ (2 * C₃ * (1 + C₁₂)) * (‖curl j₃‖ + ‖values j₃‖) := by
      simpa only [hδ₃_zero, Lp.norm_zero, mul_zero, zero_add] using hJ₃
    exact (le_add_of_nonneg_right (norm_nonneg v₁₂)).trans hTotal
  have hCurvature₂ : ∀ i j, (fun x : E4 => F₂ i j x) =ᵐ[μ]
      fun x => curl j₂ i j x + bracket (a₄ i x) (a₄ j x) := by
    intro i j
    refine (hCurvature i j).trans ?_
    filter_upwards [hCurl i j] with x hx
    exact congrArg (fun v : V => v + bracket (a₄ i x) (a₄ j x)) hx.symm
  obtain ⟨Q₂, Q₃, hProducts, hEquation₂, hEquation₃, hBound₂, hBound₃, hStrict⟩ :=
    hGain μ j₂ j₃ a₄ v₁₂ F₂ F₃
      (fun j => ⟨hRead.1 (a j), (hRep₄ j).trans (hRead.1 (a j)).symm, hv₁₂ j⟩)
      (fun i j => ⟨hRead.2.1 (a j) i, hCross i j⟩)
      hCurvature₂ hJet₂ hJet₃ hEmbed₄ hEmbed₁₂ hCap
  refine ⟨hNormal₂, v₁₂, Q₂, Q₃, hv₁₂, hProducts, hEquation₂, hEquation₃, ?_, ?_, hStrict⟩
  · have hFactor : 2 * (48 * (1 + C₄)) * (1 + C₄) = 96 * (1 + C₄) ^ 2 := by ring
    simpa only [hFactor] using hBound₂
  · have hFactor : 2 * (2 * C₃ * (1 + C₁₂)) * (1 + C₁₂) =
        4 * C₃ * (1 + C₁₂) ^ 2 := by ring
    rw [hFactor] at hBound₃
    exact hBound₃

theorem the_same_actual_normal_zero_coulomb_branch_has_its_strict_critical_gain :
    ExpectedActualSmallBranchGainOnNormalGraph :=
  branch_gain
    OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.the_same_physical_metric_normal_graphs_share_trace_curl_delta_and_critical_values
    OriginalCoulombBranchAbsorbsItsActualQuadraticCurvature.the_same_coulomb_branch_absorbs_its_actual_quadratic_curvature

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain
