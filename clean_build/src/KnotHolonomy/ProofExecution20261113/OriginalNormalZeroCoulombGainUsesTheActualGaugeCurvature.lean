import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGainUsesTheActualGaugeCurvature

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (FieldJet BoundaryTrace values curl traceNormal metricDelta sameTraceRead)
open OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts (bracket)
open OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain (Curvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (Gram metricTwoSquare)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

def ExpectedActualGaugeCurvatureSmallBranchGain : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (I : X₃ →L[ℝ] X₂)
    (A₂ A₃ C₃ C₄ C₁₂ η ε : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X₃ ∧ sameTraceRead tr₂ tr₃ I ∧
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
          ∀ (a : Fin 4 → X₃) (a₄ : Fin 4 → Lp V 4 μ)
            (U : E4 → SU2) (raw : E4 → Fin 4 → V) (J : E4 → Fin 4 → Fin 4 → V)
            (P : E4 → Fin 4 → Matrix2) (K : E4 → Fin 4 → Fin 4 → Matrix2)
            (R₂ : Curvature 2) (R₃ : Curvature 3),
            let a₂ := fun j : Fin 4 => I (a j)
            let j₂ : FieldJet 2 := fun j => (a₂ j).val
            let j₃ : FieldJet 3 := fun j => (a j).val
            let av := fun x j => values j₃ j x
            let aj := fun x i j => (j₃ j).2 i x
            let Fraw := fun x => curvatureRow (raw x) (J x)
            let f := fun x => curvatureRow (av x) (aj x)
            traceNormal tr₃ n a =ᵐ[σ] (0 : Sphere → V) →
            metricDelta ρ G j₃ =ᵐ[μ] (0 : E4 → V) →
            (∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => av x j) →
            ‖a₄‖ ≤ η →
            (∀ i j, (fun x : E4 => R₂ i j x) =ᵐ[μ] fun x => Fraw x i j) →
            (∀ i j, (fun x : E4 => R₃ i j x) =ᵐ[μ] fun x => Fraw x i j) →
            (∀ᵐ x ∂μ, actualGaugeRows (U x) (raw x) (J x) (P x) (K x) (av x) (aj x)) →
            traceNormal tr₂ n a₂ =ᵐ[σ] (0 : Sphere → V) ∧
            (∀ H : E4 → Gram,
              (fun x => metricTwoSquare (H x) (f x)) =ᵐ[μ]
                fun x => metricTwoSquare (H x) (Fraw x)) ∧
            ∃ (F₂ : Curvature 2) (F₃ : Curvature 3)
              (a₁₂ : Fin 4 → Lp V 12 μ) (Q₂ : Curvature 2) (Q₃ : Curvature 3),
              (∀ i j, ((fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => f x i j) ∧
                ((fun x : E4 => F₃ i j x) =ᵐ[μ] fun x => f x i j) ∧
                ((fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => actualAd (U x) (R₂ i j x))) ∧
              ‖F₂‖ = ‖R₂‖ ∧ ‖F₃‖ = ‖R₃‖ ∧
              (∀ j, (fun x : E4 => a₁₂ j x) =ᵐ[μ] fun x => av x j) ∧
              (∀ i j, ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => bracket (a₄ i x) (a₄ j x)) ∧
                ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => Q₃ i j x)) ∧
              curl j₂ = F₂ - Q₂ ∧ curl j₃ = F₃ - Q₃ ∧
              ‖j₂‖ + ‖a₄‖ ≤ (96 * (1 + C₄) ^ 2) * ‖R₂‖ ∧
              ‖j₃‖ + ‖a₁₂‖ ≤ (4 * C₃ * (1 + C₁₂) ^ 2) * (‖R₃‖ + ‖values j₃‖) ∧
              (‖R₂‖ < ε → ‖a₄‖ < η / 2)

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem curvature_aestronglyMeasurable (jet : FieldJet 3) (i j : Fin 4) :
    AEStronglyMeasurable
      (fun x : E4 => curvatureRow (fun k => values jet k x)
        (fun k l => (jet l).2 k x) i j) μ := by
  unfold curvatureRow
  exact ((Lp.aestronglyMeasurable ((jet j).2 i)).sub
    (Lp.aestronglyMeasurable ((jet i).2 j))).add
    (bracket.aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable (values jet i))
      (Lp.aestronglyMeasurable (values jet j)))

private theorem curvature_norm_congr {p : ℝ≥0∞} [Fact (1 ≤ p)] {F R : Curvature p}
    (h : ∀ i j, ‖F i j‖ = ‖R i j‖) : ‖F‖ = ‖R‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg R)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg R)).2
    intro j
    rw [h i j]
    exact (norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).2
    intro j
    rw [← h i j]
    exact (norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)

private theorem curvature_lp_representative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (R : Curvature p) (Fraw f : E4 → Fin 4 → Fin 4 → V) (U : E4 → SU2)
    (hRaw : ∀ i j, (fun x : E4 => R i j x) =ᵐ[μ] fun x => Fraw x i j)
    (hCov : ∀ i j, (fun x => f x i j) =ᵐ[μ] fun x => actualAd (U x) (Fraw x i j))
    (hMeas : ∀ i j, AEStronglyMeasurable (fun x => f x i j) μ)
    (hSize : ∀ i j, eLpNorm (fun x => f x i j) p μ = eLpNorm (fun x => Fraw x i j) p μ) :
    ∃ F : Curvature p,
      (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x => f x i j) ∧ ‖F‖ = ‖R‖ := by
  have hMem (i j : Fin 4) : MemLp (fun x => f x i j) p μ := by
    apply (Lp.memLp (R i j)).congr_norm (hMeas i j)
    filter_upwards [hRaw i j, hCov i j] with x hR hf
    rw [hR, hf, LinearIsometryEquiv.norm_map]
  let F : Curvature p := fun i j => (hMem i j).toLp (fun x => f x i j)
  refine ⟨F, fun i j => (hMem i j).coeFn_toLp, curvature_norm_congr ?_⟩
  intro i j
  calc
    ‖F i j‖ = (eLpNorm (fun x => f x i j) p μ).toReal := Lp.norm_toLp _ _
    _ = (eLpNorm (fun x => Fraw x i j) p μ).toReal := congrArg ENNReal.toReal (hSize i j)
    _ = ‖R i j‖ := by rw [Lp.norm_def, eLpNorm_congr_ae (hRaw i j)]

private theorem curvature_reads_curl_add_bracket (jet : FieldJet 3) (a₄ : Fin 4 → Lp V 4 μ)
    (hRep : ∀ j, (fun x : E4 => a₄ j x) =ᵐ[μ] fun x => values jet j x) (i j : Fin 4) :
    (fun x : E4 => curvatureRow (fun k => values jet k x)
      (fun k l => (jet l).2 k x) i j) =ᵐ[μ]
      fun x => curl jet i j x + bracket (a₄ i x) (a₄ j x) := by
  filter_upwards [Lp.coeFn_sub ((jet j).2 i) ((jet i).2 j), hRep i, hRep j] with x hCurl hi hj
  exact congrArg₂ (· + ·) hCurl.symm (congrArg₂ (fun v w : V => bracket v w) hi.symm hj.symm)

theorem the_same_actual_gauge_curvature_supplies_the_small_branch_gain :
    ExpectedActualGaugeCurvatureSmallBranchGain := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X₂, tr₂, X₃, tr₃, I, A₂, A₃, C₃, C₄, C₁₂, η, ε,
    hGraph₂, hGraph₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hTrace,
    hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, hε, hBranch⟩ :=
    OriginalNormalZeroCoulombGraphHasItsActualSmallBranchGain.the_same_actual_normal_zero_coulomb_branch_has_its_strict_critical_gain
  refine ⟨X₂, tr₂, X₃, tr₃, I, A₂, A₃, C₃, C₄, C₁₂, η, ε,
    hGraph₂, hGraph₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hTrace,
    hA₂, hA₃, hC₃, hC₄, hC₁₂, hη, hε, ?_⟩
  intro g hg hPos
  obtain ⟨ρ, β, G, n, hPhysical, hMeasurable, hBoundary, hGain⟩ := hBranch g hg hPos
  refine ⟨ρ, β, G, n, hPhysical, hMeasurable, hBoundary, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hSmall₂ hSmall₃ hValue hDerivative a a₄ U raw J P K R₂ R₃
  let j₃ : FieldJet 3 := fun j => (a j).val
  let av := fun x j => values j₃ j x
  let aj := fun x i j => (j₃ j).2 i x
  let Fraw := fun x => curvatureRow (raw x) (J x)
  let f := fun x => curvatureRow (av x) (aj x)
  dsimp only
  intro hNormal hDelta hRep₄ hCap hRaw₂ hRaw₃ hRows
  have hCovariance := fun H : E4 → Gram =>
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_same_weak_gauge_curvature_preserves_its_physical_norms
      μ U raw av J aj P K H hRows
  obtain ⟨hCov, _, _, hCoordinateSizes⟩ := hCovariance (fun _ => 0)
  have hMeasF (i j : Fin 4) : AEStronglyMeasurable (fun x => Fraw x i j) μ :=
    (Lp.aestronglyMeasurable (R₂ i j)).congr (hRaw₂ i j)
  have hMeasf (i j : Fin 4) : AEStronglyMeasurable (fun x => f x i j) μ :=
    curvature_aestronglyMeasurable j₃ i j
  have hSizes (p : ℝ≥0∞) (i j : Fin 4) :
      eLpNorm (fun x => f x i j) p μ = eLpNorm (fun x => Fraw x i j) p μ :=
    hCoordinateSizes i j (hMeasf i j) (hMeasF i j) p
  obtain ⟨F₂, hF₂, hNorm₂⟩ :=
    curvature_lp_representative R₂ Fraw f U hRaw₂ hCov hMeasf (hSizes 2)
  obtain ⟨F₃, hF₃, hNorm₃⟩ :=
    curvature_lp_representative R₃ Fraw f U hRaw₃ hCov hMeasf (hSizes 3)
  have hAd₂ (i j : Fin 4) :
      (fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => actualAd (U x) (R₂ i j x) := by
    refine (hF₂ i j).trans ((hCov i j).trans ?_)
    filter_upwards [hRaw₂ i j] with x hx
    exact congrArg (actualAd (U x)) hx.symm
  obtain ⟨hNormal₂, a₁₂, Q₂, Q₃, hRep₁₂, hProducts, hCurl₂, hCurl₃,
    hBound₂, hBound₃, hStrict⟩ :=
    hGain η₀ η₁ hη₀ hη₁ hSmall₂ hSmall₃ hValue hDerivative a a₄ F₂ F₃
      hNormal hDelta hRep₄ hCap (fun i j => (hF₂ i j).trans (hF₃ i j).symm)
      (fun i j => (hF₂ i j).trans (curvature_reads_curl_add_bracket j₃ a₄ hRep₄ i j))
  rw [hNorm₂] at hBound₂ hStrict
  rw [hNorm₃] at hBound₃
  exact ⟨hNormal₂, fun H => (hCovariance H).2.1, F₂, F₃, a₁₂, Q₂, Q₃,
    fun i j => ⟨hF₂ i j, hF₃ i j, hAd₂ i j⟩, hNorm₂, hNorm₃, hRep₁₂,
    hProducts, hCurl₂, hCurl₃, hBound₂, hBound₃, hStrict⟩

#print axioms the_same_actual_gauge_curvature_supplies_the_small_branch_gain


end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroCoulombGainUsesTheActualGaugeCurvature
