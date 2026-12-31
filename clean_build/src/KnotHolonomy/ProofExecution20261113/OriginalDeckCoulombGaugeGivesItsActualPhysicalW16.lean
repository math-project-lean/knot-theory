import KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16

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

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16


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

def SamePhysicalLocalW16 {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (ρ : E4 → ℝ) (E Z Q C₃ C₆ C_sec M : ℝ) : Prop :=
  let O₁ := Metric.ball (0 : E4) (1 / 2)
  let O₂ := Metric.ball (0 : E4) (1 / 4)
  let μ₀ : Measure E4 := volume
  let u := fieldColor b a
  let J := derivativeColor b a
  let M_u := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * ‖a₄‖)
  let R₃ := C₃ * (2 * M + (1 + E + Z) * M_u)
  let R₆ := C₆ * (2 * M + (1 + E + Z) * R₃ + Q * R₃ ^ 2)
  ∃ (hu₁ : ∀ c i, MemLp (u c i) 12 (μ₀.restrict O₁))
    (hJ₁ : ∀ c j i, MemLp (J c j i) 3 (μ₀.restrict O₁))
    (hu₂ : ∀ c i, MemLp (u c i) 6 (μ₀.restrict O₂))
    (hJ₂ : ∀ c j i, MemLp (J c j i) 6 (μ₀.restrict O₂)),
    (∀ c i, ‖(hu₁ c i).toLp (u c i)‖ ≤ R₃) ∧
    (∀ c j i, ‖(hJ₁ c j i).toLp (J c j i)‖ ≤ R₃) ∧
    (∀ c i, ‖(hu₂ c i).toLp (u c i)‖ ≤ C_sec * R₃) ∧
    (∀ c j i, ‖(hJ₂ c j i).toLp (J c j i)‖ ≤ R₆) ∧
    (∀ c i, MemLp (u c i) 12 (physicalVolume O₁ ρ)) ∧
    (∀ c j i, MemLp (J c j i) 3 (physicalVolume O₁ ρ)) ∧
    (∀ c i, MemLp (u c i) 6 (physicalVolume O₂ ρ)) ∧
    (∀ c j i, MemLp (J c j i) 6 (physicalVolume O₂ ρ)) ∧
    ∃ (v₃ : Fin m → Graph3) (v₆ : Fin m → Graph6),
      ‖v₃‖ ≤ R₃ ∧
      (∀ c i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x) =ᵐ[μ₀.restrict O₁] u c i) ∧
      (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x) =ᵐ[μ₀.restrict O₁] J c j i) ∧
      (∀ c i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).1 i x) =ᵐ[μ₀.restrict O₂] u c i) ∧
      (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).2 j i x) =ᵐ[μ₀.restrict O₂] J c j i)

def ExpectedActualOriginalDeckCoulombGaugeGivesItsPhysicalW16 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η ηNear δ E Q : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
    0 < η ∧ 0 < ηNear ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      (∀ x ∈ ClosedBall, ‖g x - 1‖ < ηNear) →
      ∃ (ε C Z C₃ C₆ C_sec : ℝ), 0 < ε ∧ 0 < C ∧ 0 ≤ Z ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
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
                  ‖a₄‖ < δ ∧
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
                      SamePhysicalLocalW16 b a a₄ ρ E Z Q C₃ C₆ C_sec M))


theorem the_same_actual_original_deck_coulomb_gauge_gives_its_physical_w16 :
    ExpectedActualOriginalDeckCoulombGaugeGivesItsPhysicalW16 := by
  have hGauge :=
    OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge.the_same_original_deck_connection_has_its_actual_small_energy_coulomb_gauge
  have hRegularity :=
    OriginalCoulombGaugeSuppliesItsActualLocalW16.the_same_actual_small_coulomb_field_has_its_local_w16
  intro m b
  obtain ⟨X, tr, η, δH1, hGraph, hClosed, hComplete, hη, hδH1, hGaugeForMetric⟩ := hGauge
  obtain ⟨ηNear, δW, E, Q, hηNear, hδW, hE, hQ, hRegularityForMetric⟩ := hRegularity m b
  refine ⟨X, tr, η, ηNear, δH1, E, Q, hGraph, hClosed, hComplete, hη, hηNear, hδH1, hE, hQ, ?_⟩
  intro g G ρ n hSmooth hPos hRows hInverse hMetric hFirstRows hNear
  obtain ⟨εH1, C, hεH1, hC, hGaugeForDeck⟩ :=
    hGaugeForMetric g G ρ n hSmooth hPos hRows hInverse hMetric hFirstRows
  obtain ⟨Z, C₃, C₆, C_sec, hZ, hC₃, hC₆, hC_sec, hRegularityForField⟩ :=
    hRegularityForMetric X tr g G ρ n hGraph hSmooth hPos hRows hNear
  let ε : ℝ := min εH1 (δW / 2 / C)
  have hε : 0 < ε := lt_min hεH1 (div_pos (half_pos hδW) hC)
  have hεLe : ε ≤ εH1 := min_le_left _ _
  have hCE : C * ε ≤ δW / 2 := by
    have hεW : ε ≤ δW / 2 / C := min_le_right _ _
    simpa only [mul_comm ε C] using (le_div_iff₀ hC).mp hεW
  refine ⟨ε, C, Z, C₃, C₆, C_sec, hε, hC, hZ, hC₃, hC₆, hC_sec, ?_⟩
  intro ν ell hν hDeckMetric A hDeckConnection
  obtain ⟨F, hF, hFinite, hGaugeForEnergy⟩ :=
    hGaugeForDeck ν ell hDeckMetric A hDeckConnection
  refine ⟨F, hF, hFinite, ?_⟩
  intro hSmall
  have hSmallH1 : actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (εH1 ^ 2) :=
    hSmall.trans_le (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hεLe 2))
  obtain ⟨v, U, a, a₄, hWeak, hMeas, hValue, hDeck, hDerivative, hNormal, hDelta,
      hRead₄, hNorm₄, hBound, hCurvature⟩ := hGaugeForEnergy hSmallH1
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
      _ ≤ δW / 2 := hCE
      _ ≤ δW := half_le_self hδW.le
  refine ⟨v, U, a, a₄, hWeak, hMeas, hValue, hDeck, hDerivative, hNormal, hDelta,
    hRead₄, hNorm₄, hBound, hCurvature, ?_⟩
  intro ξ M hM hForcing hProjected
  exact hRegularityForField a a₄ (fun i j x => F i j x) U ξ M hMeas hM hNorm₄W
    hRead₄ hDelta hForcing hProjected hCurvature

end KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16
