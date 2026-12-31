import KnotHolonomy.ProofExecution20261113.OriginalCoulombW16KeepsItsUniformStageBounds
import KnotHolonomy.ProofExecution20261113.OriginalH1DeckConnectionHasItsCommonCoulombGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16


open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd curvatureRow)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph3 Graph6)

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge)

open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)

def ExpectedActualOriginalDeckCoulombKeepsItsCommonEnergyAndW16 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (d₀ D : ℝ), 0 < d₀ → 0 ≤ D →
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η ηNear δ δW ε C E Q C₃ C₆ C_sec : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
    0 < η ∧ 0 < ηNear ∧ 0 < δ ∧ 0 < δW ∧ 0 < ε ∧ 0 < C ∧
    0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      (∀ x ∈ ClosedBall, ‖g x - 1‖ < ηNear) →
      (∀ x ∈ ClosedBall, d₀ ≤ ρ x) →
      (∀ x ∈ Ball, ∀ i j k : Fin 4, ‖fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)‖ ≤ D) →
        ∀ (ν ell : ℕ) [NeZero ν],
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) →
          ∀ (A : Fin 4 → X),
            (∀ (k : ℤ) i, (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ ((A j).val.1 (integerDeck ν k x))) →
            ∃ F : Curvature 2,
              (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
                curvatureRow (fun k => (A k).val.1 x) (fun k j => (A j).val.2 k x) i j) ∧
              actualWeakBallCurvatureEnergy g ρ F ≠ ⊤ ∧
              (actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε ^ 2) →
                ∃ (v : GaugeSecondJet) (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                  weakMatrixSecond v ∧ Measurable U ∧
                  ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
                  (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
                    fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
                  (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
                    (U x : Matrix2) * matrixRead ((A i).val.1 x) -
                      matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
                  traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
                  metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
                  (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                  ‖a₄‖ < δ ∧ ‖a₄‖ ≤ δW ∧
                  ‖(fun j => (a j).val)‖ + ‖a₄‖ ≤
                    C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal ∧
                  ((∀ᵐ x ∂μ, ∀ i j,
                    curvatureRow (fun k => (a k).val.1 x) (fun k j => (a j).val.2 k x) i j =
                      actualAd (U x) (F i j x)) ∧
                    ∀ (ξ : E4 → PairValues) (M : ℝ), 0 ≤ M →
                      (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ∧
                        eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
                      (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
                        positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
                      SamePhysicalLocalW16 b a a₄ ρ E (8 * D) Q C₃ C₆ C_sec M))

theorem the_same_actual_original_deck_coulomb_keeps_its_common_energy_and_w16 :
    ExpectedActualOriginalDeckCoulombKeepsItsCommonEnergyAndW16 := by
  have hGauge :=
    OriginalH1DeckConnectionHasItsCommonCoulombGauge.the_same_actual_integer_deck_connection_has_its_common_energy_coulomb_gauge
  have hRegularity :=
    OriginalCoulombW16KeepsItsUniformStageBounds.the_same_actual_coulomb_w16_has_its_uniform_physical_stage_constants
  intro m b d₀ D hd₀ hD
  obtain ⟨X, tr, η, δ, ε_H, C, hGraph, hClosed, hComplete, hη, hδ, hε_H, hC, hGaugeForMetric⟩ :=
    hGauge d₀ hd₀
  obtain ⟨ηNear, δW, E, Q, C₃, C₆, C_sec, hηNear, hδW, hE, hQ, hC₃, hC₆, hC_sec,
      hRegularityForMetric⟩ := hRegularity m b D hD
  let ε : ℝ := min ε_H (δW / C)
  have hε : 0 < ε := lt_min hε_H (div_pos hδW hC)
  have hεLe : ε ≤ ε_H := min_le_left _ _
  have hCε : C * ε ≤ δW := by
    have hεW : ε ≤ δW / C := min_le_right _ _
    simpa only [mul_comm ε C] using (le_div_iff₀ hC).mp hεW
  refine ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hC_sec, ?_⟩
  intro g G ρ n hSmooth hPos hRows hInverse hMetric hMetricDerivative hNear hDensity
    hDerivativeBound ν ell hν hDeckMetric A hDeckConnection
  have hRegularityForField :=
    hRegularityForMetric X tr g G ρ n hGraph hSmooth hPos hRows hNear hDerivativeBound
  obtain ⟨F, hF, hFinite, hGaugeForEnergy⟩ :=
    hGaugeForMetric g G ρ n hSmooth hPos hRows hInverse hMetric hMetricDerivative hDensity
      ν ell hDeckMetric A hDeckConnection
  refine ⟨F, hF, hFinite, ?_⟩
  intro hSmall
  have hSmallH : actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε_H ^ 2) :=
    hSmall.trans_le (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hεLe 2))
  obtain ⟨v, U, a, a₄, hWeak, hMeas, hValue, hDeck, hDerivative, hNormal, hDelta,
      hRead₄, hNorm₄, hBound, hCurvature⟩ := hGaugeForEnergy hSmallH
  have hEnergyReal : (actualWeakBallCurvatureEnergy g ρ F).toReal < ε ^ 2 := by
    have hCompare := (ENNReal.toReal_lt_toReal hFinite ENNReal.ofReal_ne_top).mpr hSmall
    simpa only [ENNReal.toReal_ofReal (sq_nonneg ε)] using hCompare
  have hSqrt : Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal < ε := by
    simpa only [Real.sqrt_sq hε.le] using Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hEnergyReal
  have hNorm₄W : ‖a₄‖ ≤ δW := by
    calc
      ‖a₄‖ ≤ ‖(fun j => (a j).val)‖ + ‖a₄‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal := hBound
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hSqrt.le hC.le
      _ ≤ δW := hCε
  refine ⟨v, U, a, a₄, hWeak, hMeas, hValue, hDeck, hDerivative, hNormal, hDelta,
    hRead₄, hNorm₄, hNorm₄W, hBound, hCurvature, ?_⟩
  intro ξ M hM hForcing hProjected
  exact hRegularityForField a a₄ (fun i j x => F i j x) U ξ M hMeas hM hNorm₄W
    hRead₄ hDelta hForcing hProjected hCurvature

end KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16
