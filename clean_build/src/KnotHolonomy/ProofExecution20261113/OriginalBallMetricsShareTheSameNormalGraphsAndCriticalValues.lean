import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroP3GraphHasItsActualCriticalEstimate
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows physicalDelta)

abbrev FieldJet (p : ℝ≥0∞) := Fin 4 → Jet p
abbrev BoundaryTrace (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Submodule ℝ (Jet p)) :=
  X →L[ℝ] Lp V p σ

def values {p : ℝ≥0∞} (a : FieldJet p) : Fin 4 → Lp V p μ := fun j => (a j).1

def curl {p : ℝ≥0∞} (a : FieldJet p) : Fin 4 → Fin 4 → Lp V p μ :=
  fun i j => (a j).2 i - (a i).2 j

def traceNormal {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Submodule ℝ (Jet p)}
    (tr : BoundaryTrace p X) (n : Sphere → Fin 4 → ℝ)
    (a : Fin 4 → X) (θ : Sphere) : V :=
  ∑ j : Fin 4, n θ j • tr (a j) θ

def metricDelta {p : ℝ≥0∞} (ρ : E4 → ℝ) (G : MetricField)
    (a : FieldJet p) : E4 → V :=
  physicalDelta ρ G (fun j x => (a j).1 x) (fun i j x => (a j).2 i x)

def sameTraceRead
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (3 : ℝ≥0∞))]
    {X₂ : Submodule ℝ (Jet 2)} {X₃ : Submodule ℝ (Jet 3)}
    (tr₂ : BoundaryTrace 2 X₂) (tr₃ : BoundaryTrace 3 X₃) (I : X₃ →L[ℝ] X₂) : Prop :=
  (∀ v : X₃, (fun x : E4 => (I v).val.1 x) =ᵐ[μ] fun x => v.val.1 x) ∧
  (∀ (v : X₃) (i : Fin 4), (fun x : E4 => (I v).val.2 i x) =ᵐ[μ] fun x => v.val.2 i x) ∧
  (∀ v : X₃, (fun θ : Sphere => tr₂ (I v) θ) =ᵐ[σ] fun θ => tr₃ v θ) ∧
  ∀ (a : Fin 4 → X₃) (n : Sphere → Fin 4 → ℝ),
    traceNormal tr₂ n (fun j => I (a j)) =ᵐ[σ] traceNormal tr₃ n a

def ExpectedSamePhysicalNormalGraphsAndCriticalValues : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (I : X₃ →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X₃ ∧
    (∀ a b : X₂, a.val.1 = b.val.1 → a = b) ∧ (∀ a b : X₃, a.val.1 = b.val.1 → a = b) ∧
    sameTraceRead tr₂ tr₃ I ∧
    0 < A₂ ∧ 0 < A₃ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₁₂ ∧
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
          ∀ a : Fin 4 → X₃, traceNormal tr₃ n a =ᵐ[σ] (0 : Sphere → V) →
            let a₂ := fun j : Fin 4 => I (a j)
            let j₂ : FieldJet 2 := fun j => (a₂ j).val
            let j₃ : FieldJet 3 := fun j => (a j).val
            traceNormal tr₂ n a₂ =ᵐ[σ] (0 : Sphere → V) ∧
            ∃ (δ₂ : Lp V 2 μ) (δ₃ : Lp V 3 μ)
              (v₄ : Fin 4 → Lp V 4 μ) (v₁₂ : Fin 4 → Lp V 12 μ),
              (fun x : E4 => δ₂ x) =ᵐ[μ] (fun x => δ₃ x) ∧
              (fun x : E4 => δ₃ x) =ᵐ[μ] metricDelta ρ G j₃ ∧
              (∀ i j, (fun x : E4 => curl j₂ i j x) =ᵐ[μ] fun x => curl j₃ i j x) ∧
              (∀ j, (fun x : E4 => v₄ j x) =ᵐ[μ] fun x => values j₃ j x) ∧
              (∀ j, (fun x : E4 => v₁₂ j x) =ᵐ[μ] fun x => values j₃ j x) ∧
              ‖v₄‖ ≤ C₄ * ‖j₂‖ ∧ ‖v₁₂‖ ≤ C₁₂ * ‖j₃‖ ∧
              ∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                ‖j₂‖ + ‖v₄‖ ≤ (48 * (1 + C₄)) * (M * ‖δ₂‖ + ‖curl j₂‖) ∧
                ‖j₃‖ + ‖v₁₂‖ ≤ (2 * C₃ * (1 + C₁₂)) *
                  (M * ‖δ₃‖ + ‖curl j₃‖ + ‖values j₃‖)

open OriginalMetricNormalZeroGraphHasItsActualCriticalValues
  (the_same_actual_curved_normal_zero_p2_graph_has_its_critical_values)
open OriginalMetricNormalZeroP3GraphHasItsActualCriticalEstimate
  (the_same_actual_curved_normal_zero_p3_graph_has_its_critical_estimate)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
  (the_same_p3_first_jets_descend_to_their_actual_p2_trace)
open OriginalBallMetricChoicesShareTheirActualFirstRows
  (the_same_actual_ball_metric_choices_share_their_first_rows_and_delta)

set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

private theorem curl_reads_agree {p q : ℝ≥0∞} (a : FieldJet p) (b : FieldJet q)
    (h : ∀ i j : Fin 4, (fun x : E4 => (a j).2 i x) =ᵐ[μ] fun x => (b j).2 i x)
    (i j : Fin 4) : (fun x : E4 => curl a i j x) =ᵐ[μ] fun x => curl b i j x := by
  filter_upwards [Lp.coeFn_sub ((a j).2 i) ((a i).2 j),
    Lp.coeFn_sub ((b j).2 i) ((b i).2 j), h i j, h j i] with x ha hb h₁ h₂
  change ((a j).2 i - (a i).2 j) x = (a j).2 i x - (a i).2 j x at ha
  change ((b j).2 i - (b i).2 j) x = (b j).2 i x - (b i).2 j x at hb
  change (a j).2 i x = (b j).2 i x at h₁
  change (a i).2 j x = (b i).2 j x at h₂
  unfold curl
  rw [ha, hb, h₁, h₂]

set_option backward.isDefEq.respectTransparency false in
theorem the_same_physical_metric_normal_graphs_share_trace_curl_delta_and_critical_values :
    ExpectedSamePhysicalNormalGraphsAndCriticalValues := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X₂, tr₂, hWeak₂, hClosed₂, hComplete₂, hUnique₂, hTrace₂, hDense₂,
    A₂, C₄, hA₂, hC₄, hMetric₂⟩ :=
    the_same_actual_curved_normal_zero_p2_graph_has_its_critical_values
  obtain ⟨X₃, tr₃, hWeak₃, hClosed₃, hComplete₃, hUnique₃, hTrace₃, hDense₃,
    A₃, C₃, C₁₂, hA₃, hC₃, hC₁₂, hMetric₃⟩ :=
    the_same_actual_curved_normal_zero_p3_graph_has_its_critical_estimate
  have hGraph₂ : actualTraceGraph X₂ tr₂ := ⟨hWeak₂, hTrace₂, hDense₂⟩
  have hGraph₃ : actualTraceGraph X₃ tr₃ := ⟨hWeak₃, hTrace₃, hDense₃⟩
  obtain ⟨I, hRead, hNormalRead⟩ :=
    the_same_p3_first_jets_descend_to_their_actual_p2_trace X₂ tr₂ X₃ tr₃ hGraph₂ hGraph₃
  have hSame : sameTraceRead tr₂ tr₃ I :=
    ⟨fun a => (hRead a).1, fun a => (hRead a).2.1, fun a => (hRead a).2.2, hNormalRead⟩
  refine ⟨X₂, tr₂, X₃, tr₃, I, A₂, A₃, C₃, C₄, C₁₂, hGraph₂, hGraph₃,
    hClosed₂, hClosed₃, hComplete₂, hComplete₃, hUnique₂, hUnique₃, hSame,
    hA₂, hA₃, hC₃, hC₄, hC₁₂, ?_⟩
  intro g hSmooth hPositive
  obtain ⟨ρ₂, _, G₂, n₂, _, hSmoothρ₂, _, hSmoothG₂, hPhysical₂, hBoundary₂, _, _, hEstimate₂⟩ :=
    hMetric₂ g hSmooth hPositive
  obtain ⟨ρ₃, β₃, G₃, n₃, _, hSmoothρ₃, hβ₃, hSmoothG₃, hPhysical₃, hBoundary₃, _, _, hEstimate₃⟩ :=
    hMetric₃ g hSmooth hPositive
  have hRows₂ : physicalCoefficientRows g ρ₂ G₂ n₂ :=
    ⟨hSmoothρ₂, hSmoothG₂, hPhysical₂, fun θ => (hBoundary₂ θ).2.2.1⟩
  have hRows₃ : physicalCoefficientRows g ρ₃ G₃ n₃ :=
    ⟨hSmoothρ₃, hSmoothG₃, hPhysical₃, fun θ => (hBoundary₃ θ).2.2.1⟩
  obtain ⟨hρEqual, hGEqual, hnEqual, hDEqual, hDeltaEqual⟩ :=
    the_same_actual_ball_metric_choices_share_their_first_rows_and_delta
      g ρ₂ ρ₃ G₂ G₃ n₂ n₃ hRows₂ hRows₃
  subst n₂
  refine ⟨ρ₃, β₃, G₃, n₃, hRows₃, hβ₃,
    fun θ => ⟨(hBoundary₃ θ).1, (hBoundary₃ θ).2.1, (hBoundary₃ θ).2.2.2⟩, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hAbsorb₂ hAbsorb₃ hSmallG hSmallD a hZero₃ a₂ j₂ j₃
  have hSmallG₂ (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) : |(G₂ x - 1) i j| ≤ η₀ := by
    rw [hGEqual hx]
    exact hSmallG x hx i j
  have hSmallD₂ (x : E4) (hx : x ∈ ClosedBall) (i j k : Fin 4) :
      |fderiv ℝ (fun y => G₂ y i j) x (S4StereographicMetric.basis k)| ≤ η₁ := by
    rw [hDEqual i j hx]
    exact hSmallD x hx i j k
  have hZero₂ : traceNormal tr₂ n₃ a₂ =ᵐ[σ] (0 : Sphere → V) :=
    (hSame.2.2.2 a n₃).trans hZero₃
  obtain ⟨δ₂, hDelta₂, _, _, _, v₄, hv₄, hValue₄, hCombined₄⟩ :=
    hEstimate₂ η₀ η₁ hη₀ hη₁ hAbsorb₂ hSmallG₂ hSmallD₂ a₂ hZero₂
  obtain ⟨δ₃, hDelta₃, _, _, _, v₁₂, hv₁₂, hValue₁₂, hCombined₁₂⟩ :=
    hEstimate₃ η₀ η₁ hη₀ hη₁ hAbsorb₃ hSmallG hSmallD a hZero₃
  have hValueRead (j : Fin 4) :
      (fun x : E4 => values j₂ j x) =ᵐ[μ] fun x => values j₃ j x :=
    hSame.1 (a j)
  have hSlopeRead (i j : Fin 4) :
      (fun x : E4 => (j₂ j).2 i x) =ᵐ[μ] fun x => (j₃ j).2 i x :=
    hSame.2.1 (a j) i
  have hDeltaRead : metricDelta ρ₂ G₂ j₂ =ᵐ[μ] metricDelta ρ₃ G₃ j₃ :=
    hDeltaEqual (fun j x => (j₂ j).1 x) (fun j x => (j₃ j).1 x)
      (fun i j x => (j₂ j).2 i x) (fun i j x => (j₃ j).2 i x) hValueRead hSlopeRead
  have hδ₂ : (fun x : E4 => δ₂ x) =ᵐ[μ] metricDelta ρ₂ G₂ j₂ := hDelta₂
  have hδ₃ : (fun x : E4 => δ₃ x) =ᵐ[μ] metricDelta ρ₃ G₃ j₃ := hDelta₃
  refine ⟨hZero₂, δ₂, δ₃, v₄, v₁₂, hδ₂.trans (hDeltaRead.trans hδ₃.symm), hδ₃,
    curl_reads_agree j₂ j₃ hSlopeRead, fun j => (hv₄ j).trans (hValueRead j), hv₁₂,
    hValue₄, hValue₁₂, ?_⟩
  intro M hM hDensityBound
  have hDensityBound₂ (x : E4) (hx : x ∈ ClosedBall) : |ρ₂ x| ≤ M := by
    rw [hρEqual hx]
    exact hDensityBound x hx
  exact ⟨hCombined₄ M hM hDensityBound₂, hCombined₁₂ M hM hDensityBound⟩

#print axioms the_same_physical_metric_normal_graphs_share_trace_curl_delta_and_critical_values

end KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
