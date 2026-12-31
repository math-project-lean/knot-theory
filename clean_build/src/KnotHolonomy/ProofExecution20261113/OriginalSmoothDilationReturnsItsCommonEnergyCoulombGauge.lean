import KnotHolonomy.ProofExecution20261113.OriginalDilationKeepsItsCommonDensityEnergyMargin
import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows curvatureRow)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature originalBallCurvatureEnergy)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)

def ExpectedActualSmoothDilationReturnsItsCommonEnergyCoulombGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℝ), 0 < m →
  ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
    (X : Submodule ℝ (Jet 3)) (tr : BoundaryTrace 3 X) (I : X →L[ℝ] X₂)
    (η δ ε C : ℝ),
    actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X tr ∧
    IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X : Set (Jet 3)) ∧
    CompleteSpace X₂ ∧ CompleteSpace X ∧ sameTraceRead tr₂ tr I ∧ 0 < η ∧ 0 < δ ∧ 0 < ε ∧ 0 < C ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      (∀ x ∈ ClosedBall, m ≤ ρ x) →
        ∀ (Γ : Type u) [Finite Γ] (rot : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2),
          (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
              rotationEntry (rot γ) i a * G x a b * rotationEntry (rot γ) j b) →
          ∀ (A : Fin 4 → E4 → V), (∀ i, ContDiff ℝ ∞ (A i)) →
            (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i : Fin 4, A i x =
              ∑ j : Fin 4, rotationEntry (rot γ) j i • actualAd (τ γ)⁻¹ (A j (rot γ x))) →
            originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
            ∃ (v : GaugeJet) (U : E4 → SU2) (a : Fin 4 → X)
              (a₄ : Fin 4 → Lp V 4 μ) (a₁₂ : Fin 4 → Lp V 12 μ),
              weakJet v ∧ Measurable U ∧
              ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
              (∀ γ, (fun x : E4 => U (rot γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹) ∧
              (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x)
                (fun k i => direction (A i) k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
                (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)) ∧
              traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
              traceNormal tr₂ n (fun j => I (a j)) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
              (∀ i, ((fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                ((fun x : E4 => a₁₂ i x) =ᵐ[μ] fun x => (a i).val.1 x)) ∧
              ‖a₄‖ < δ ∧
              ‖(fun j => (I (a j)).val)‖ + ‖a₄‖ ≤
                C * Real.sqrt (originalBallCurvatureEnergy g ρ A 1).toReal ∧
              ∀ᵐ x ∂μ,
                let F := curvatureRow (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
                (∀ i j, F i j = actualAd (U x) (originalCurvature A i j x)) ∧
                metricTwoSquare (g x)⁻¹ F = metricTwoSquare (g x)⁻¹ (fun i j => originalCurvature A i j x)


set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalDilationKeepsItsCommonDensityEnergyMargin
  (originalCommonEnergyCutoff ExpectedActualCoulombBranchKeepsItsCommonDensityMargin
    the_same_actual_coulomb_branch_keeps_its_common_density_margin)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Radius Curvature)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (derivative the_same_metric_dilation_has_its_operator_continuous_signed_residual)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyOpen
  (the_same_small_energy_coulomb_dilation_branch_is_actually_open)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed
  (DilationWitness the_same_uniform_coulomb_branch_is_closed_and_contains_zero)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (the_same_actual_second_weak_graph_is_closed_and_complete)

open private inverse_entries_continuous_on_closed_ball from
  KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots
open private actual_neumann_inputs absorption_at_same_cutoff energyMultiple WitnessEstimates
  branch_open_with_same_inverse one_from_open_closed radiusOne unit_rows_from_same_dilation_witness
  NeumannInputs.Tr NeumannInputs.completeTrace NeumannInputs.κ NeumannInputs.κ_pos
  NeumannInputs.ε NeumannInputs.ε_pos NeumannInputs.defect NeumannInputs.traceRows NeumannInputs.defectRead from
  KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge

set_option maxHeartbeats 14000000 in
private theorem assemble_with_common_energy
    (provider : ExpectedActualCoulombBranchKeepsItsCommonDensityMargin) :
    ExpectedActualSmoothDilationReturnsItsCommonEnergyCoulombGauge.{u} := by
  intro m hm
  obtain ⟨X₂, tr₂, X, tr, I, A₂, A₃, C₃, C₄, _, cut, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hA₂, hA₃, hC₃, hC₄, _, hCut, hCommon⟩ := provider
  obtain ⟨inv⟩ := actual_neumann_inputs X tr hGraph
  obtain ⟨Y, hY, _, hCompleteY, _, _, _⟩ :=
    the_same_actual_second_weak_graph_is_closed_and_complete Matrix2
  let _ : CompleteSpace Y := hCompleteY
  let _ : CompleteSpace (NeumannInputs.Tr inv) := (NeumannInputs.completeTrace inv)
  let B₂ : ℝ := 49 * A₂
  let B₃ : ℝ := (1 + 3 * C₃) * A₃
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; positivity
  have hB₃ : 0 < B₃ := by dsimp only [B₃]; positivity
  let η : ℝ := min (NeumannInputs.κ inv) (min (1 / (4 * B₂)) (1 / (4 * B₃)))
  have hη : 0 < η := lt_min (NeumannInputs.κ_pos inv) <| lt_min
    (div_pos one_pos (mul_pos (by norm_num) hB₂))
    (div_pos one_pos (mul_pos (by norm_num) hB₃))
  let δ : ℝ := min cut (NeumannInputs.ε inv)
  have hδ : 0 < δ := lt_min hCut (NeumannInputs.ε_pos inv)
  have hSmall₂ : B₂ * (η + η) ≤ 1 / 2 :=
    absorption_at_same_cutoff hB₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₃ : B₃ * (η + η) ≤ 1 / 2 :=
    absorption_at_same_cutoff hB₃ ((min_le_right _ _).trans (min_le_right _ _))
  let ε := originalCommonEnergyCutoff m (96 * (1 + C₄) ^ 2) δ
  obtain ⟨hε, hEnergy⟩ := hCommon m δ hm hδ (min_le_left _ _)
  have hC : 0 < energyMultiple C₄ m := by unfold energyMultiple; positivity
  refine ⟨X₂, tr₂, X, tr, I, η, δ, ε, energyMultiple C₄ m, hGraph₂, hGraph, hClosed₂,
    hClosed, hComplete₂, hComplete, hTrace, hη, hδ, hε, hC, ?_⟩
  intro g G ρ n hg hPos hCoeff hNearInv hNear hDeriv hDensity Γ _ rot τ hDeck A hA hDeckA hSmall
  have hInv := inverse_entries_continuous_on_closed_ball g hg hPos
  obtain ⟨R, hContinuousR, hRowsR⟩ :=
    the_same_metric_dilation_has_its_operator_continuous_signed_residual X tr (NeumannInputs.Tr inv) (NeumannInputs.defect inv)
      hGraph (NeumannInputs.traceRows inv) (NeumannInputs.defectRead inv) G hCoeff.2.1
  obtain ⟨F₂, F₃, N, hN, _, _, hRead⟩ :=
    hEnergy (NeumannInputs.Tr inv) (NeumannInputs.defect inv) g G ρ n R η η (NeumannInputs.traceRows inv) hCoeff hRowsR hg hPos hNearInv hη.le hη.le
      hSmall₂ hSmall₃ hNear hDeriv hDensity A hA hSmall
  have hWitness : WitnessEstimates rot τ tr I Y R g G ρ A δ C₄ N F₂ F₃ := by
    intro t
    refine ⟨(hRead t).1, (hRead t).2.1, ?_⟩
    intro b
    obtain ⟨hNormal, hDelta, _, hBound₂, hStrict, a₁₂, _, _, hRep, hBound, _⟩ :=
      (hRead t).2.2 b.physical b.critical b.gauge
        (fun x i => b.gaugeJet.val.2.1 i x) (fun x k i => b.gaugeJet.val.2.2 i k x)
        b.residualZero b.criticalRead b.cutoff b.physicalRead
    exact ⟨hNormal, hDelta, hStrict, hBound₂, a₁₂, hRep, hBound⟩
  obtain ⟨hClosedRadii, hStart⟩ :=
    the_same_uniform_coulomb_branch_is_closed_and_contains_zero Γ rot τ X tr Y hGraph hY
      (NeumannInputs.Tr inv) (NeumannInputs.defect inv) G R (NeumannInputs.traceRows inv) hCoeff.2.1 hRowsR A hA δ N hδ.le hN
      (fun t b => ((hWitness t).2.2 b).2.2.2.2)
  have hNearκ (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      |(G x - 1) i j| ≤ (NeumannInputs.κ inv) := (hNear x hx i j).trans (min_le_left _ _)
  have hDerivκ (x : E4) (hx : x ∈ ClosedBall) (i j k : Fin 4) :
      |derivative (fun y => G y i j) k x| ≤ (NeumannInputs.κ inv) := (hDeriv x hx i j k).trans (min_le_left _ _)
  have hOpenRadii := branch_open_with_same_inverse
    the_same_small_energy_coulomb_dilation_branch_is_actually_open.{u}
    Γ rot τ X tr I hGraph inv Y hY g G ρ n hg hPos hCoeff hNearκ hDerivκ R hRowsR
    hContinuousR hDeck A hA hDeckA δ C₄ N hδ (min_le_right _ _) F₂ F₃ hWitness
  have hUnit := one_from_open_closed hOpenRadii hClosedRadii hStart
  change Nonempty (DilationWitness rot τ Y R A δ radiusOne) at hUnit
  obtain ⟨b⟩ := hUnit
  exact unit_rows_from_same_dilation_witness rot τ tr₂ tr I hTrace Y hY R
    g G ρ n hCoeff m hm hDensity hInv hNearInv A δ C₄ N F₂ F₃ hWitness b

theorem the_same_actual_smooth_dilation_returns_its_common_energy_coulomb_gauge :
    ExpectedActualSmoothDilationReturnsItsCommonEnergyCoulombGauge.{u} :=
  assemble_with_common_energy the_same_actual_coulomb_branch_keeps_its_common_density_margin

end KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
