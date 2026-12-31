import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSmoothsItsSameWholeBallWeakASDLimit
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInfinityInteriorW16
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBoundsItsSameSmoothAxisGaugeRows
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet onAmbient)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open ASDGeometry (pairFirst pairSecond complementaryPair)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection originalCurvature originalBallCurvatureEnergy)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (normalFromGram)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

def ExpectedActualObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (ν ell : ℕ) [NeZero ν] (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (M E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (raw n x))
    let cutoffMeasure := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g₀ →
    (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀ ∧ ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
      eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∃ (XAtlas : Submodule ℝ (Jet 2)) (trAtlas : BoundaryTrace 2 XAtlas)
      (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas : ℝ),
      actualTraceGraph XAtlas trAtlas ∧ IsClosed (XAtlas : Set (Jet 2)) ∧ CompleteSpace XAtlas ∧
      0 < εAtlas ∧ 0 < δAtlas ∧ 0 < EAtlas ∧ 0 ≤ QAtlas ∧ 0 < C₃Atlas ∧ 0 < C₆Atlas ∧ 0 < C_secAtlas ∧
    ∀ (x₀ : E4) (a₀ budget : ℝ) (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      x₀ ∈ U → g₀ x₀ = 1 → 0 < a₀ → 0 < budget →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
      (∃ᶠ n in atTop, ENNReal.ofReal a₀ ≤ observed n (Metric.closedBall (z₀ n) (r₀ n))) →
    (∀ n, EqOn (e n) (raw n) U) ∧
    ∃ (s₀ : ℕ → ℕ) (mass : Measure E4) (N : ℕ)
      (cover : Finset E4) (α R : ℝ) (y : ℕ → E4) (ρ : ℕ → ℝ),
      let baseIndex := fun n => s₀ (n + N)
      let baseMap := fun n (x : E4) => y n + ρ n • x
      let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (baseMap n x)
      let window := Metric.closedBall (0 : E4) 8
      StrictMono s₀ ∧ IsFiniteMeasure mass ∧
      mass K₀ᶜ = 0 ∧ mass Set.univ ≤ ENNReal.ofReal E₀ ∧ ENNReal.ofReal a₀ ≤ mass {x₀} ∧
      (∀ φ : E4 →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x ∂(cutoffMeasure (s₀ n)))
        atTop (𝓝 (∫ x, φ x ∂mass))) ∧
      0 < α ∧ α < εAtlas^2 ∧ α < (mass {x₀}).toReal ∧ 0 < R ∧ (cover.card : ℝ) * α < budget ∧
      (cover : Set E4) ⊆ window ∧ (∀ x ∈ window, ∃ z ∈ cover, x ∈ Metric.ball z 1) ∧
      Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, y n ∈ Metric.closedBall x₀ R ∧ 0 < ρ n ∧ ρ n ≤ R ∧
        Metric.closedBall (y n) (ρ n) ⊆ U ∧
        (∫ x in Metric.closedBall (y n) (ρ n), e (baseIndex n) x) = α ∧
        ∀ w ∈ Metric.closedBall x₀ R, ∀ h ≤ ρ n,
          cutoffMeasure (baseIndex n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) ∧
      (∀ n, Integrable (baseEnergy n) (volume : Measure E4)) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        (∫ x in Q, baseEnergy n x) = (∫ x in baseMap n '' Q, e (baseIndex n) x)) ∧
      (∀ᶠ n in atTop, ∀ x ∈ window, baseMap n x ∈ Metric.closedBall x₀ R) ∧
      (∀ᶠ n in atTop, ∀ z ∈ window, ∀ h : ℝ, h ≤ 1 →
        (∫ x in Metric.closedBall z h, baseEnergy n x) ≤ α) ∧
      (∀ᶠ n in atTop, (∫ x in window, baseEnergy n x) ≤ (cover.card : ℝ) * α) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        let base := baseMap
        let l := fun n c => ρ n * radius c
        let ψ := fun n c (x : E4) => base n c + l n c • x
        let eChart := fun n c x => (l n c)^4 * e (baseIndex n) (ψ n c x)
        let plateauCoord := Metric.closedBall (0 : E4) 1
        let core := Metric.closedBall (0 : E4) (1 / 8)
        let chart := fun c (x : E4) => c + radius c • x
        let small := fun c => core ∩ chart c ⁻¹' plateauCoord
        ∃ (centers : Finset E4) (N : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
          (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas),
          let tail := fun n : ℕ => n + N
          (centers : Set E4) ⊆ Cpt ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          StrictMono tail ∧ (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ c (hc : c ∈ centers),
          ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
            (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
            (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
            (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
            (Ain a : ℕ → Fin 4 → XAtlas) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
            let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
            let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
            let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
            (∀ n, sAtlas ⟨c, hc⟩ n =
              { a := a n
                a₄ := a₄ n
                aGauge := aGauge n
                rawCurvature := fun i j x => F n i j x
                ξ := fun x p => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
                q := q n
                G := G n
                gm := gm n
                d := d n
                normal := normal n
                scale := l (tail n) c
                Γ := Γ n
                e := eChart (tail n) c }) ∧
            (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
            (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
              x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
            (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
            (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
            (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
              q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
            (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
            (∀ n, Measurable (gm n)) ∧
            (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
            (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
            (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
              Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ‖gm n x - 1‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ εAtlas') ∧
            (∀ εAtlas' : ℝ, 0 < εAtlas' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
              ∀ i j k, ‖Γ n x j i k‖ ≤ εAtlas') ∧
            (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
              l (tail n) c • A (baseIndex (tail n)) i (ψ (tail n) c x)) ∧
            (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • J (baseIndex (tail n)) j i (ψ (tail n) c x)) ∧
            (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
              (l (tail n) c)^2 • F₀ (baseIndex (tail n)) (ψ (tail n) c x) i j) ∧
            (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
              ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
            (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
              fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
              (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
                matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
            (∀ n, ‖a₄ n‖ ≤ δAtlas ∧ traceNormal trAtlas (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
              metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
              SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M) ∧
            (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
            (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
            (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ∧
              eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p)
                ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
            (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
              let ξ := (l (tail n) c)^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) c x) p
              ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
                positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
            (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
            (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
              (∫ x in Ball, eChart (tail n) c x) < εAtlas^2) ∧
            (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
              (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
            (∀ n (B : Set E4), MeasurableSet B →
              (∫ x in B, eChart (tail n) c x) =
                (∫ x in ψ (tail n) c '' B, e (baseIndex (tail n)) x)) ∧
            (∀ n x, fAtlas n c x = f n x)) ∧
        (plateauCoord ⊆ Cpt →
          ∃ (c : E4) (t : ℕ → ℕ) (β : ℝ) (hc : c ∈ centers),
            StrictMono t ∧
            0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
            MeasurableSet (small c) ∧ small c ⊆ Ball ∧
            (∀ n, ψ (tail (t n)) c '' small c =
              Metric.closedBall (y (tail (t n))) (ρ (tail (t n))) ∩
                Metric.closedBall (base (tail (t n)) c) (ρ (tail (t n)) * radius c / 8)) ∧
            (∀ n, (∫ x in small c, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' small c, e (baseIndex (tail (t n))) x)) ∧
            (∀ n, α / (centers.card : ℝ) ≤ (∫ x in small c, fAtlas (t n) c x)) ∧
            (∀ n, (∫ x in core, fAtlas (t n) c x) =
              (∫ x in ψ (tail (t n)) c '' core, e (baseIndex (tail (t n))) x)) ∧
            Tendsto (fun n => ∫ x in core, fAtlas (t n) c x) atTop (𝓝 β) ∧
            ∃ (r : ℕ → ℕ)
              (L : (↑centers : Set E4) → NativeCoulombLimit (Metric.closedBall (0 : E4) (3 / 16)) m),
              StrictMono r ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) core basisColor
                (sAtlas i ∘ t ∘ r) (L i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∫ x in core, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x)) =
                β ∧
              ¬ (∀ᵐ x ∂((volume : Measure E4).restrict core), ∀ i j,
                actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x i j = 0))) ∧
       (∀ (r : ℝ), 0 < r → r ≤ 1 / 8 →
          let I := ℕ × DeckGroup ν
          let K := Metric.closedBall (0 : E4) (3 / 16)
          let P := Metric.closedBall (0 : E4) (1 / 8)
          ∃ (Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (z : I → E4)
            (N localOrder : I → ℕ) (_ : ∀ i, NeZero (localOrder i))
            (s : I → ℕ → NativeCoulombStage XAtlas) (v : I → ℕ → GaugeSecondJet)
            (Ain : I → ℕ → Fin 4 → XAtlas) (f : I → ℕ → E4 → ℝ),
            (∀ (k : ℤ) x, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
            (∀ x : E4, Odeck 1 x = x) ∧
            (∀ γ δ x, Odeck (γ * δ) x = Odeck γ (Odeck δ x)) ∧
            (∀ n γ δ, z (n, γ * δ) = Odeck γ (z (n, δ))) ∧
            (∀ x : E4, ∃ i : I, x ∈ Metric.ball (z i) (r / 8)) ∧
            (∀ c : I,
              let l := fun n => ρ n * r
              let ψ := fun n (x : E4) => baseMap n (z c) + l n • x
              let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
              let fixed := ∀ n (k : ℤ), integerDeck ν k (baseMap n (z c) - x₀) = baseMap n (z c) - x₀
              let tail := fun n : ℕ => n + N c
              NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (s c) ∧
              (fixed → localOrder c = ν) ∧ (¬ fixed → localOrder c = 1) ∧
              (∀ n, (s c n).scale = l (tail n) ∧ (s c n).e = eChart (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (s c n).q x = g₀ (ψ (tail n) x)) ∧
              (∀ n k x, ψ (tail n) (integerDeck (localOrder c) k x) =
                x₀ + integerDeck (localOrder c) k (ψ (tail n) x - x₀)) ∧
              (∀ n i, (fun x => (Ain c n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain c n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ (tail n) x)) ∧
              (∀ n i j, (s c n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v c n) ∧
                ((fun x : E4 => (v c n).1 x) =ᵐ[μ] fun x => ((s c n).aGauge x : Matrix2))) ∧
              (∀ n k, (fun x : E4 => (s c n).aGauge (integerDeck (localOrder c) k x)) =ᵐ[μ]
                fun x => integerLift (localOrder c) ell k * (s c n).aGauge x * (integerLift (localOrder c) ell k)⁻¹) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v c n).2.1 i x =
                ((s c n).aGauge x : Matrix2) * matrixRead ((Ain c n i).val.1 x) -
                  matrixRead (((s c n).a i).val.1 x) * ((s c n).aGauge x : Matrix2)) ∧
              (∀ n x, stageEnergy (s c n) x = f c n x) ∧
              (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
                (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
              (∀ n, (∫ x in P, f c n x) = (∫ x in P, eChart (tail n) x)) ∧
              (∀ n (B : Set E4), MeasurableSet B →
                (∫ x in B, eChart (tail n) x) = (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x))) ∧
            ∃ (centers : Finset E4) (offset : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
              (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage XAtlas)
              (c₀ : E4) (hc₀ : c₀ ∈ centers) (t₀ r₀ : ℕ → ℕ) (β : ℝ)
              (L₀ : (↑centers : Set E4) → NativeCoulombLimit K m)
              (v₀ : ℕ → GaugeSecondJet) (Ain₀ : ℕ → Fin 4 → XAtlas)
              (localOrder₀ : ℕ) (_ : NeZero localOrder₀),
              let i₀ : (↑centers : Set E4) := ⟨c₀, hc₀⟩
              let tail := fun n : ℕ => n + offset
              let l := fun n => ρ n * r
              let ψ₀ := fun n (x : E4) => baseMap n c₀ + l n • x
              let eChart₀ := fun n x => (l n)^4 * e (baseIndex n) (ψ₀ n x)
              let fixed₀ := ∀ n (k : ℤ), integerDeck ν k (baseMap n c₀ - x₀) = baseMap n c₀ - x₀
              let startAll := fun i : Option I => i.elim offset N
              let stageAll := fun i : Option I => i.elim (sAtlas i₀) s
              let centerAll := fun i : Option I => i.elim c₀ z
              let t := fun n => t₀ (r₀ n) + offset
              (centers : Set E4) ⊆ Metric.closedBall (0 : E4) 1 ∧
              StrictMono t₀ ∧ StrictMono r₀ ∧
              0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
              (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P
                basisColor (sAtlas i ∘ t₀ ∘ r₀) (L₀ i)) ∧
              (∀ i n x, stageEnergy (sAtlas i n) x = fAtlas n i.val x) ∧
              (∀ i, NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
                C_secAtlas δAtlas M (sAtlas i)) ∧
              (∀ n, (sAtlas i₀ n).scale = l (tail n) ∧ (sAtlas i₀ n).e = eChart₀ (tail n) ∧
                0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ₀ (tail n) '' ClosedBall ⊆ U) ∧
              (∀ n x, x ∈ ClosedBall → (sAtlas i₀ n).q x = g₀ (ψ₀ (tail n) x)) ∧
              (fixed₀ → localOrder₀ = ν) ∧ (¬ fixed₀ → localOrder₀ = 1) ∧
              (∀ n k x, ψ₀ (tail n) (integerDeck localOrder₀ k x) =
                x₀ + integerDeck localOrder₀ k (ψ₀ (tail n) x - x₀)) ∧
              (∀ n k, (fun x : E4 => (sAtlas i₀ n).aGauge (integerDeck localOrder₀ k x)) =ᵐ[μ]
                fun x => integerLift localOrder₀ ell k * (sAtlas i₀ n).aGauge x * (integerLift localOrder₀ ell k)⁻¹) ∧
              (∀ n i, (fun x => (Ain₀ n i).val.1 x) =ᵐ[μ] fun x =>
                l (tail n) • A (baseIndex (tail n)) i (ψ₀ (tail n) x)) ∧
              (∀ n j i, (fun x => (Ain₀ n i).val.2 j x) =ᵐ[μ] fun x =>
                (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ₀ (tail n) x)) ∧
              (∀ n i j, (sAtlas i₀ n).rawCurvature i j =ᵐ[μ] fun x =>
                (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ₀ (tail n) x) i j) ∧
              (∀ n, weakMatrixSecond (v₀ n) ∧
                ((fun x : E4 => (v₀ n).1 x) =ᵐ[μ] fun x => ((sAtlas i₀ n).aGauge x : Matrix2))) ∧
              (∀ n, ∀ᵐ x ∂μ, ∀ i, (v₀ n).2.1 i x =
                ((sAtlas i₀ n).aGauge x : Matrix2) * matrixRead ((Ain₀ n i).val.1 x) -
                  matrixRead (((sAtlas i₀ n).a i).val.1 x) * ((sAtlas i₀ n).aGauge x : Matrix2)) ∧
              (∀ n B, MeasurableSet B →
                (∫ x in B, eChart₀ (tail n) x) = ∫ x in ψ₀ (tail n) '' B, e (baseIndex (tail n)) x) ∧
              (∀ x : E4, ∃ i : Option I, x ∈ Metric.ball (centerAll i) (r / 8)) ∧
              ∃ (r₁ : ℕ → ℕ) (start : Option I → ℕ) (L : Option I → NativeCoulombLimit K m),
                StrictMono r₁ ∧ start none = 0 ∧
                L none = ⟨(L₀ i₀).reps ∘ r₁, (L₀ i₀).value, (L₀ i₀).jet⟩ ∧
                (∀ i n, startAll i ≤ t (r₁ (start i + n))) ∧
                (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (fun n => stageAll i (t (r₁ (start i + n)) - startAll i)) (L i)) ∧
                NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                  (sAtlas i₀ ∘ t₀ ∘ r₀ ∘ r₁) (L none) ∧
                (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (L none) x)) = β ∧
                ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                  actualCommonLimitCurvature basisColor (L none) x i j = 0) ∧
                let g := t ∘ r₁
                let T := fun i j (x : E4) => r⁻¹ • (centerAll i - centerAll j) + x
                let Uloc := Metric.ball (0 : E4) (1 / 8)
                let W := fun ij : Option I × Option I => Uloc ∩ T ij.1 ij.2 ⁻¹' Uloc
                let stored := fun i n => stageAll i (g n - startAll i)
                let u := fun i n => (stored i n).aGauge
                let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
                let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
                let h := fun (ij : Option I × Option I) n =>
                  overlapGaugeValue (u ij.1 n) (u ij.2 n ∘ T ij.1 ij.2)
                let b := fun i j n k x => a j n k (T i j x)
                let jb := fun i j n l k x => J j n l k (T i j x)
                let H₁ := fun (ij : Option I × Option I) n =>
                  overlapRelativeRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n)
                let H₂ := fun (ij : Option I × Option I) n =>
                  overlapRelativeSecondRow (h ij n) (a ij.1 n) (b ij.1 ij.2 n) (J ij.1 n) (jb ij.1 ij.2 n)
                let ψ := fun n i (x : E4) => baseMap n (centerAll i) + (ρ n * r) • x
                (∀ i j, IsOpen (W (i,j)) ∧ T i j '' W (i,j) = W (j,i)) ∧
                (∀ n i j x, ψ n j (T i j x) = ψ n i x) ∧
                (∀ i j k x, T j k (T i j x) = T i k x) ∧
                (∀ ij n x, h ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ i n x, h (i,i) n x = 1) ∧
                (∀ i j k n x, h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) ∧
                ∃ (Kex : (Option I × Option I) → ℕ → Set E4)
                  (C : (Option I × Option I) → ℝ),
                  (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij) ∧ 0 ≤ C ij) ∧
                  (∀ ij, ∀ᶠ n in atTop,
                    let ν := (volume : Measure E4).restrict (W ij)
                    MatrixOverlapJet (W ij) (h ij n) (H₁ ij n) (H₂ ij n) ∧
                    (eLpNorm (h ij n) 6 ν).toReal ≤ C ij ∧
                    (∀ k, (eLpNorm (H₁ ij n k) 6 ν).toReal ≤ C ij) ∧
                    ∀ l k, (eLpNorm (H₂ ij n l k) 6 ν).toReal ≤ C ij) ∧
                  ∃ (r₂ : ℕ → ℕ) (startH : (Option I × Option I) → ℕ)
                    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
                    (H : (Option I × Option I) → E4 → Matrix2)
                    (DH : (Option I × Option I) → Fin 4 → E4 → Matrix2),
                    let Lr (i : Option I) : NativeCoulombLimit K m :=
                      ⟨(L i).reps ∘ (fun n => r₂ (start i + n) - start i), (L i).value, (L i).jet⟩
                    let aLim := fun i => nativeLimitValue basisColor (L i)
                    let bLim := fun i j k x => aLim j k (T i j x)
                    StrictMono r₂ ∧
                    (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) P basisColor
                      (fun n => stored i (r₂ (start i + n))) (Lr i)) ∧
                    ExhaustedOverlapRowsOf W Kex
                      (fun ij n => h ij (r₂ (startH ij + n)))
                      (fun ij n => H₁ ij (r₂ (startH ij + n))) Lh H DH ∧
                    (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                    (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
                    (∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
                      H (i,j) x * H (j,k) (T i j x) = H (i,k) x) ∧
                    (∀ i k, ContDiffOn ℝ ∞ (aLim i k) (Metric.ball (0 : E4) (3 / 16))) ∧
                    (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
                      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
                      ∀ k x, x ∈ W (i,j) →
                        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
                        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (aLim i) (bLim i j) k x) ∧
                    (∫ x in P, coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr none) x)) = β ∧
                    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict P), ∀ i j,
                      actualCommonLimitCurvature basisColor (Lr none) x i j = 0) ∧
                    (let ι := Option I
                      let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                      let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                      let I := 𝓘(ℝ, E)
                      let s := fun (_ : ι) => r
                      let f := fun (i : ι) (x : E4) => centerAll i + s i • x
                      let p := fun (i : ι) (y : E4) => (s i)⁻¹ • (y - centerAll i)
                      let Uphys := fun i => f i '' Uloc
                      let h := fun (i j : ι) x => H (i, j) (p i x)
                      let C := aLim
                      let B := fun i k y => (s i)⁻¹ • C i k (p i y)
                      let coeff := fun i (a b : Fin 2) (y v : E4) =>
                        ∑ k : Fin 4, v k • (matrixRead (B i k y)) a b
                      (∀ i y, y ∈ Uphys i → ∀ k l : Fin 4,
                        KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) j) k l y =
                        (s i)⁻¹ ^ 2 • KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
                          (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x))
                          (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) j) k l (p i y)) ∧
                      (let μP := (volume : Measure E4).restrict P
                       let μW := (volume : Measure E4).restrict Uloc
                       let O := Metric.ball (0 : E4) (3 / 16)
                       let Jcl := fun i d k => derivativeRow (C i k) d
                       let Jweak := fun i => nativeLimitOrderedJet basisColor (Lr i)
                       let Fweak := fun i => actualCommonLimitCurvature basisColor (Lr i)
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Bq := fun i k x => matrixRead (C i k x)
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fq := fun i => nativeMatrixCurvature (Bq i)
                         (fun d k => derivativeRow (Bq i k) d)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       μW = μP ∧
                       (∀ i,
                         (∀ᵐ x ∂μP, ∀ d k, Jcl i d k x = Jweak i d k x) ∧
                         (∀ᵐ x ∂μP, ∀ k l, Fcl i x k l = Fweak i x k l) ∧
                         (∀ x ∈ O, ∀ k l, Fq i k l x = matrixRead (Fcl i x k l)) ∧
                         (∀ k l, ContDiffOn ℝ ∞ (Fq i k l) O ∧
                           MemLp (fun x => Fcl i x k l) 2 μP) ∧
                         (∀ x ∈ Uloc, ∀ q,
                           Fq i (pairFirst q) (pairSecond q) x +
                             Fq i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) x = 0) ∧
                         (∀ k l, Tendsto (fun n =>
                           eLpNorm (fun x => stageCurvature (stored i (r₂ (start i + n))) x k l -
                             Fcl i x k l) 2 μP) atTop (𝓝 0)) ∧
                         (∫ x in Uloc, coordinateTwoSquare (Fcl i x)) =
                           (∫ x in P, coordinateTwoSquare (Fweak i x))) ∧
                       (∀ i y, y ∈ Uphys i → ∀ q,
                           Fp i (pairFirst q) (pairSecond q) y +
                             Fp i (pairFirst (complementaryPair q))
                               (pairSecond (complementaryPair q)) y = 0) ∧
                       (∫ x in Uloc, coordinateTwoSquare (Fcl none x)) = β ∧
                       (∃ y ∈ Uphys none, ∃ k l, Fp none k l y ≠ 0)) ∧
                      ∃ indexAt : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ι, (∀ x, x ∈ Uphys (indexAt x)) ∧
                      (let Jcl := fun i d k => derivativeRow (C i k) d
                       let Fcl := fun i x => curvatureRow (fun k => C i k x) (fun d k => Jcl i d k x)
                       let Fv := fun i y k l => (s i)⁻¹ ^ 2 • Fcl i (p i y) k l
                       let Bp := fun i k y => matrixRead (B i k y)
                       let Fp := fun i => nativeMatrixCurvature (Bp i)
                         (fun d k => derivativeRow (Bp i k) d)
                       let fEnergy := fun y => coordinateTwoSquare (Fv (indexAt y) y)
                       (∀ i, IsOpen (Uphys i)) ∧
                       (∀ i y, y ∈ Uphys i →
                         (∀ k l, matrixRead (Fv i y k l) = Fp i k l y ∧ Fv i y k l = -Fv i y l k) ∧
                         ∀ q, Fv i y (pairFirst q) (pairSecond q) +
                           Fv i y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                       (∀ i j y, y ∈ Uphys i → y ∈ Uphys j → ∀ k l,
                         matrixRead (Fv i y k l) = h i j y * matrixRead (Fv j y k l) * (h i j y)ᴴ) ∧
                       (∀ i y, y ∈ Uphys i → fEnergy y = coordinateTwoSquare (Fv i y)) ∧
                       Continuous fEnergy ∧ (∀ y, 0 ≤ fEnergy y) ∧
                       (∀ i, (fun x => coordinateTwoSquare (actualCommonLimitCurvature basisColor (Lr i) x))
                         =ᵐ[(volume : Measure E4).restrict P] fun x => (s i)^4 * fEnergy (f i x)) ∧
                       (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ P →
                         (∫ y in f i '' Q, fEnergy y) = (∫ x in Q, coordinateTwoSquare (Fcl i x))) ∧
                       (∫ y in Uphys none, fEnergy y) = β ∧
                       (let q := fun n => baseEnergy (g (r₂ n))
                        (∀ n, Integrable (q n) (volume : Measure E4) ∧
                          (∀ x, 0 ≤ q n x) ∧ (∫ x, q n x ∂(volume : Measure E4)) ≤ E₀) ∧
                        (∀ i n, startAll i ≤ g (r₂ (start i + n)) ∧
                          ∀ x, (stored i (r₂ (start i + n))).e x =
                            (s i)^4 * q (start i + n) (f i x)) ∧
                        (∀ i (Q : Set E4), MeasurableSet Q → Q ⊆ f i '' P →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        (∀ (Q : Set E4), IsCompact Q →
                          Tendsto (fun n => ∫ y in Q, ‖q n y - fEnergy y‖ ∂(volume : Measure E4))
                            atTop (𝓝 0)) ∧
                        Integrable fEnergy (volume : Measure E4) ∧
                        0 < β ∧ β ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        (∫ y, fEnergy y ∂(volume : Measure E4)) ≤ E₀ ∧
                        (∀ n, (∫ x in Metric.closedBall (0 : E4) 1, q n x) = α) ∧
                        (∫ x in Metric.closedBall (0 : E4) 1, fEnergy x) = α ∧
                        (∀ (S : Set E4), IsCompact S →
                          (∀ᶠ n in atTop, ∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, q n x) ≤ α) ∧
                          (∀ z ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
                            (∫ x in Metric.closedBall z a, fEnergy x) ≤ α)) ∧
                        0 < α ∧ α ≤ (∫ y, fEnergy y ∂(volume : Measure E4)) ∧
                        ∃ (Gu : ι → E4 → SU2) (Av : Fin 4 → E4 → V),
                         let Am := fun k x => matrixRead (Av k x)
                         let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
                         let Fglobal := fun y k l => actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
                         Gu (indexAt 0) 0 = 1 ∧
                         (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (Uphys i)) ∧
                         (∀ i j x, x ∈ Uphys i → x ∈ Uphys j →
                           (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
                         (∀ k, ContDiff ℝ ∞ (Av k)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k,
                           Am k y = (((Gu i y)⁻¹ : SU2) : Matrix2) *
                             (Bp i k y * (Gu i y : Matrix2) +
                               derivativeRow (fun z => (Gu i z : Matrix2)) k y)) ∧
                         (∀ i y, y ∈ Uphys i → ∀ k l,
                           Fglobal y k l = actualAd ((Gu i y)⁻¹) (Fv i y k l)) ∧
                         (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧
                           Fglobal y k l = -Fglobal y l k) ∧
                           ∀ p : Fin 6, Fglobal y (pairFirst p) (pairSecond p) +
                           Fglobal y (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
                         (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) ∧
                         Integrable (fun y => coordinateTwoSquare (Fglobal y)) (volume : Measure E4) ∧
                        (let seq := fun n => g (r₂ n)
                         let yseq := y ∘ seq
                         let rseq := ρ ∘ seq
                         let ψdeck := fun n (x : E4) => yseq n + rseq n • x
                         let zAxis := fun n => x₀ + ASDGeometry.tangentialProjection (yseq n - x₀)
                         let off := fun n => (rseq n)⁻¹ • (yseq n - zAxis n)
                         let normRatio := fun n => ‖ASDGeometry.normalProjection (yseq n - x₀)‖ / rseq n
                         let τdeck := actualFiniteDeckLift ν ell
                         ∃ Odeck : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
                           let Ddeck := fun h (x : E4) => x₀ + Odeck h (x - x₀)
                           let Tdeck := fun n h (x : E4) => Odeck h (x + off n) - off n
                           let orbit := fun (R : ℝ) n (h : DeckGroup ν) =>
                             Tdeck n h '' Metric.closedBall (0 : E4) R
                           (∀ k : ℤ, ∀ x : E4, Odeck (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
                           (∀ k : ℤ, τdeck (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
                           τdeck 1 = 1 ∧ (∀ h j, τdeck (h * j) = τdeck h * τdeck j) ∧
                           (∀ n h x, ψdeck n (Tdeck n h x) = Ddeck h (ψdeck n x)) ∧
                           (∀ n x, Tdeck n 1 x = x) ∧
                           (∀ n h j x, Tdeck n (h * j) x = Tdeck n h (Tdeck n j x)) ∧
                           (∀ n h, Isometry (Tdeck n h) ∧ Function.Surjective (Tdeck n h) ∧
                             MeasurePreserving (Tdeck n h) (volume : Measure E4) (volume : Measure E4)) ∧
                           (∀ h (K : Set E4), IsCompact K → ∀ᶠ n in atTop,
                             (fun x => q n (Tdeck n h x)) =ᵐ[(volume : Measure E4).restrict K] q n) ∧
                           ((∃ (sub : ℕ → ℕ) (b : E4),
                             let Tlim := fun (h : DeckGroup ν) (x : E4) => Odeck h (x + b) - b
                             StrictMono sub ∧ Tendsto (off ∘ sub) atTop (𝓝 b) ∧
                             (∀ x, Tlim 1 x = x) ∧
                             (∀ h j x, Tlim (h * j) x = Tlim h (Tlim j x)) ∧
                             (∀ h, TendstoUniformly (fun n => Tdeck (sub n) h) (Tlim h) atTop) ∧
                             (∀ h, MeasurePreserving (Tlim h) (volume : Measure E4) (volume : Measure E4)) ∧
                             (∀ h x, fEnergy (Tlim h x) = fEnergy x) ∧
                             (∀ h (S : Set E4), MeasurableSet S →
                               (∫ x in Tlim h '' S, fEnergy x) = (∫ x in S, fEnergy x)) ∧
                             (let axisMap := fun n (x : E4) => zAxis (sub n) + rseq (sub n) • x
                              let qAxis := fun n (x : E4) => q (sub n) (x - off (sub n))
                              let fAxis := fun (x : E4) => fEnergy (x - b)
                              (∀ n, ASDGeometry.normalProjection (zAxis n - x₀) = 0) ∧
                              (∀ n, ASDGeometry.tangentialProjection (off n) = 0) ∧
                              ASDGeometry.tangentialProjection b = 0 ∧
                              (∀ n x, axisMap n x = ψdeck (sub n) (x - off (sub n))) ∧
                              (∀ n h x, axisMap n (Odeck h x) = Ddeck h (axisMap n x)) ∧
                              (∀ n x, qAxis n x = (rseq (sub n)) ^ 4 *
                                e (baseIndex (seq (sub n))) (axisMap n x)) ∧
                              (∀ n, Integrable (qAxis n) (volume : Measure E4) ∧
                                (∫ x, qAxis n x ∂(volume : Measure E4)) =
                                  (∫ x, q (sub n) x ∂(volume : Measure E4))) ∧
                              (∀ (S : Set E4), IsCompact S →
                                Tendsto (fun n => ∫ x in S, ‖qAxis n x - fAxis x‖ ∂(volume : Measure E4))
                                  atTop (𝓝 0)) ∧
                              (∀ h (S : Set E4), IsCompact S → ∀ᶠ n in atTop,
                                (fun x => qAxis n (Odeck h x)) =ᵐ[(volume : Measure E4).restrict S] qAxis n) ∧
                              Continuous fAxis ∧ (∀ x, 0 ≤ fAxis x) ∧
                              Integrable fAxis (volume : Measure E4) ∧
                              (∀ h x, fAxis (Odeck h x) = fAxis x) ∧
                              (∀ h (S : Set E4), MeasurableSet S →
                                (∫ x in Odeck h '' S, fAxis x) = (∫ x in S, fAxis x)) ∧
                              (∀ n, (∫ x in Metric.closedBall (off (sub n)) 1, qAxis n x) = α) ∧
                              (∫ x in Metric.closedBall b 1, fAxis x) = α ∧
                              (∫ x, fAxis x ∂(volume : Measure E4)) =
                                (∫ x, fEnergy x ∂(volume : Measure E4))) ∧
                             (let idx := fun n => r₂ (sub n)
                              let move := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                p j (Tdeck (sub n) d (f i x))
                              let moveLim := fun (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                p j (Tlim d (f i x))
                              let Wlim := fun (d : DeckGroup ν) (i j : ι) =>
                                Uloc ∩ (moveLim d i j) ⁻¹' Uloc
                              let liftStage := fun n (d : DeckGroup ν) (i j : ι) (x : E4) =>
                                u j (idx n) (move n d i j x) * τdeck d * (u i (idx n) x)⁻¹
                              (∀ n d i j x, f j (move n d i j x) = Tdeck (sub n) d (f i x)) ∧
                              (∀ n d i j x, ψ (seq (sub n)) j (move n d i j x) =
                                Ddeck d (ψ (seq (sub n)) i x)) ∧
                              (∀ n i j x, move n 1 i j x = T i j x) ∧
                              (∀ n d d' i j k x, move n d' j k (move n d i j x) =
                                move n (d' * d) i k x) ∧
                              (∀ d i j, TendstoUniformly (fun n => move n d i j) (moveLim d i j) atTop) ∧
                              (∀ d i j, IsOpen (Wlim d i j)) ∧
                              (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
                                ∀ᶠ n in atTop, MapsTo (move n d i j) S Uloc) ∧
                              (∀ i j : ι, ∀ᶠ n in atTop,
                                startAll i ≤ seq (sub n) ∧ startAll j ≤ seq (sub n)) ∧
                              (∀ n i j x, (liftStage n 1 i j x : Matrix2) =
                                (overlapGaugeValue (u i (idx n)) (u j (idx n) ∘ T i j) x)ᴴ) ∧
                              (∀ n d d' i j k x,
                                liftStage n d' j k (move n d i j x) * liftStage n d i j x =
                                  liftStage n (d' * d) i k x) ∧
                              (let vAll := fun (i : ι) => i.elim v₀ v
                               let w := fun n (i : ι) => vAll i (seq (sub n) - startAll i)
                               let rows := fun (d : DeckGroup ν) (l k : Fin 4) =>
                                 (Odeck d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
                               let input := fun n (i : ι) (k : Fin 4) (x : E4) =>
                                 (rseq (sub n) * r) •
                                   A (baseIndex (seq (sub n))) k (ψ (seq (sub n)) i x)
                               let pulledGauge := fun n d i j x =>
                                 u j (idx n) (move n d i j x) * τdeck d
                               let pulledA := fun n d i j k (x : E4) =>
                                 ∑ l : Fin 4, rows d l k • a j (idx n) l (move n d i j x)
                               let pulledD := fun n d i j k (x : E4) =>
                                 (∑ l : Fin 4, rows d l k • (w n j).2.1 l (move n d i j x)) *
                                   (τdeck d : Matrix2)
                               (∀ n i, weakMatrixSecond (w n i)) ∧
                               (∀ d i j (S : Set E4), IsCompact S → S ⊆ Wlim d i j →
                                 ∀ᶠ n in atTop, ∀ᵐ x ∂((volume : Measure E4).restrict S),
                                   (w n i).1 x = (u i (idx n) x : Matrix2) ∧
                                   (w n j).1 (move n d i j x) = (u j (idx n) (move n d i j x) : Matrix2) ∧
                                   (∀ k, input n i k x =
                                     ∑ l : Fin 4, rows d l k •
                                       actualAd (τdeck d)⁻¹ (input n j l (move n d i j x))) ∧
                                   (∀ k, (w n i).2.1 k x =
                                     (u i (idx n) x : Matrix2) * matrixRead (input n i k x) -
                                     matrixRead (a i (idx n) k x) * (u i (idx n) x : Matrix2)) ∧
                                   (∀ k, pulledD n d i j k x =
                                     (pulledGauge n d i j x : Matrix2) * matrixRead (input n i k x) -
                                     matrixRead (pulledA n d i j k x) * (pulledGauge n d i j x : Matrix2))) ∧
                               (let fibreStage := fun n d i j x => (liftStage n d i j x : Matrix2)
                                let pulledJ := fun n d i j l k (x : E4) =>
                                  ∑ t : Fin 4, ∑ s : Fin 4, (rows d t l * rows d s k) •
                                    J j (idx n) t s (move n d i j x)
                                let D := fun n d i j =>
                                  overlapRelativeRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
                                let Q := fun n d i j =>
                                  overlapRelativeSecondRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
                                    (pulledJ n d i j) (J i (idx n))
                                (∀ d i j, ∃ C : ℝ, 0 ≤ C ∧
                                  ∀ W₀ : Set E4, IsOpen W₀ → IsCompact (closure W₀) →
                                    closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
                                    let μ₀ := (volume : Measure E4).restrict W₀
                                    MatrixOverlapJet W₀ (fibreStage n d i j) (D n d i j) (Q n d i j) ∧
                                    (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
                                    (∀ k, (eLpNorm (D n d i j k) 6 μ₀).toReal ≤ C) ∧
                                    (∀ l k, (eLpNorm (Q n d i j l k) 6 μ₀).toReal ≤ C)) ∧
                                ∃ (rDeck : ℕ → ℕ)
                                  (KDeck : DeckGroup ν → ι → ι → ℕ → Set E4)
                                  (startDeck : DeckGroup ν → ι → ι → ℕ → ℕ)
                                  (LDeck : ∀ d i j k, OverlapWindowLimit (KDeck d i j k))
                                  (liftLim : DeckGroup ν → ι → ι → E4 → Matrix2)
                                  (liftRows : DeckGroup ν → ι → ι → Fin 4 → E4 → Matrix2),
                                  StrictMono rDeck ∧
                                  (∀ d i j, IsActualOverlapCompactExhaustion (Wlim d i j) (KDeck d i j)) ∧
                                  (∀ d i j k,
                                    OverlapWindowLimitOf
                                      (fun n => fibreStage (rDeck (startDeck d i j k + n)) d i j)
                                      (fun n => D (rDeck (startDeck d i j k + n)) d i j) (LDeck d i j k)) ∧
                                  (∀ d i j, ContinuousOn (liftLim d i j) (Wlim d i j) ∧
                                    ∀ l, ContinuousOn (liftRows d i j l) (Wlim d i j)) ∧
                                  (∀ d i j k,
                                    EqOn (onAmbient (LDeck d i j k).value) (liftLim d i j)
                                      (interior (KDeck d i j k)) ∧
                                    ∀ l, EqOn (onAmbient ((LDeck d i j k).firstValue l)) (liftRows d i j l)
                                      (interior (KDeck d i j k))) ∧
                                  (∀ d i j x, x ∈ Wlim d i j →
                                    liftLim d i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                                  (∀ i j x, moveLim 1 i j x = T i j x) ∧
                                  (∀ d d' i j k x,
                                    moveLim d' j k (moveLim d i j x) = moveLim (d' * d) i k x) ∧
                                  (∀ i j x, x ∈ Wlim 1 i j → liftLim 1 i j x = (H (i,j) x)ᴴ) ∧
                                  (∀ i x, x ∈ Uloc → liftLim 1 i i x = 1) ∧
                                  (∀ d d' i j k x,
                                    x ∈ Wlim d i j → moveLim d i j x ∈ Wlim d' j k →
                                    liftLim d' j k (moveLim d i j x) * liftLim d i j x =
                                      liftLim (d' * d) i k x) ∧
                                  (let pulledLimit := fun d i j k x =>
                                     ∑ l : Fin 4, rows d l k • aLim j l (moveLim d i j x)
                                   ∀ d i j,
                                     ContDiffOn ℝ ∞ (liftLim d i j) (Wlim d i j) ∧
                                     (∀ k, ContDiffOn ℝ ∞ (liftRows d i j k) (Wlim d i j)) ∧
                                     ∀ k x, x ∈ Wlim d i j →
                                       derivativeRow (liftLim d i j) k x = liftRows d i j k x ∧
                                       liftRows d i j k x =
                                         overlapRelativeRow (liftLim d i j) (pulledLimit d i j) (aLim i) k x) ∧
                                  ∃ Λ : DeckGroup ν → E4 → SU2,
                                    let globalMatrix := fun d x => (Λ d x : Matrix2)
                                    let transformedA := fun d (k : Fin 4) y =>
                                      ∑ l : Fin 4, rows d l k • Av l (Tlim d y)
                                    (∀ d (y : E4) i j, y ∈ Uphys i → Tlim d y ∈ Uphys j →
                                      globalMatrix d y =
                                        ((Gu j (Tlim d y))⁻¹ : SU2).val *
                                          liftLim d i j (p i y) * (Gu i y : Matrix2)) ∧
                                    (∀ d, ContDiff ℝ ∞ (globalMatrix d)) ∧
                                    (∀ y, Λ 1 y = 1) ∧
                                    (∀ d d' y, Λ d' (Tlim d y) * Λ d y = Λ (d' * d) y) ∧
                                    (∀ d k y,
                                      derivativeRow (globalMatrix d) k y =
                                        overlapRelativeRow (globalMatrix d) (transformedA d) Av k y) ∧
                                    (let axisA := fun k x => Av k (x - b)
                                     let axisF := fun x k l => Fglobal (x - b) k l
                                     let axisLift := fun d x => Λ d (x - b)
                                     let axisMatrix := fun d x => (axisLift d x : Matrix2)
                                     let axisAread := fun k x => matrixRead (axisA k x)
                                     let axisPullA := fun d (k : Fin 4) x =>
                                       ∑ l : Fin 4, rows d l k • axisA l (Odeck d x)
                                     let axisPullF := fun d x (k l : Fin 4) =>
                                       ∑ i : Fin 4, ∑ j : Fin 4,
                                         (rows d i k * rows d j l) • axisF (Odeck d x) i j
                                     (∀ k, ContDiff ℝ ∞ (axisA k)) ∧
                                     (∀ d, ContDiff ℝ ∞ (axisMatrix d)) ∧
                                     (∀ x, axisLift 1 x = 1) ∧
                                     (∀ d d' x, axisLift d' (Odeck d x) * axisLift d x = axisLift (d' * d) x) ∧
                                     (∀ d k x, derivativeRow (axisMatrix d) k x =
                                       overlapRelativeRow (axisMatrix d) (axisPullA d) axisA k x) ∧
                                     (∀ x k l, matrixRead (axisF x k l) =
                                       nativeMatrixCurvature axisAread (fun j k => derivativeRow (axisAread k) j) k l x) ∧
                                     (∀ x (q : Fin 6), axisF x (pairFirst q) (pairSecond q) +
                                       axisF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                     (∀ d x k l, axisPullF d x k l = actualAd (axisLift d x) (axisF x k l)) ∧
                                     (∀ x, coordinateTwoSquare (axisF x) = fEnergy (x - b)) ∧
                                     (∀ d x, ASDGeometry.normalProjection x = 0 →
                                       Matrix.trace (axisMatrix d x) =
                                         Matrix.trace (τdeck d : Matrix2)) ∧
                                     ∃ (Q : SU2) (P : E4 → ℝ → Matrix2) (Ru : E4 → SU2)
                                       (Arad : Fin 4 → E4 → V),
                                       let radRead := fun k x => matrixRead (Arad k x)
                                       let Frad := fun x k l => actualAd (Ru x)⁻¹ (axisF x k l)
                                       (∀ d, axisLift d 0 * Q = Q * τdeck d) ∧
                                       (∀ x, P x 0 = (Q : Matrix2) ∧
                                         ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                                           HasDerivWithinAt (P x)
                                             (-((∑ k : Fin 4, x k • matrixRead (axisA k (t • x))) * P x t))
                                             (Icc (0 : ℝ) 1) t) ∧
                                       (∀ x, (Ru x : Matrix2) = P x 1) ∧
                                       Ru 0 = Q ∧
                                       ContDiff ℝ ∞ (fun x => (Ru x : Matrix2)) ∧
                                       (∀ d x, axisLift d x * Ru x = Ru (Odeck d x) * τdeck d) ∧
                                       (∀ k, ContDiff ℝ ∞ (Arad k)) ∧
                                       (∀ k x, radRead k x = (((Ru x)⁻¹ : SU2) : Matrix2) *
                                         (matrixRead (axisA k x) * (Ru x : Matrix2) +
                                           derivativeRow (fun z => (Ru z : Matrix2)) k x)) ∧
                                       (∀ d k x, (∑ l : Fin 4, rows d l k • Arad l (Odeck d x)) =
                                         actualAd (τdeck d) (Arad k x)) ∧
                                       (∀ x, (∀ k l, matrixRead (Frad x k l) =
                                           nativeMatrixCurvature radRead (fun j k => derivativeRow (radRead k) j) k l x ∧
                                         Frad x k l = -Frad x l k) ∧
                                         (∀ q : Fin 6, Frad x (pairFirst q) (pairSecond q) +
                                           Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                         coordinateTwoSquare (Frad x) = fEnergy (x - b)) ∧
                                       (let Pstar := {x : E4 | x ≠ 0}
                                        let Ainv := fun (k : Fin 4) x =>
                                          ∑ l : Fin 4, jacobian x l k • Arad l (transition x)
                                        let Finv := fun x (k l : Fin 4) =>
                                          ∑ i : Fin 4, ∑ j : Fin 4,
                                            (jacobian x i k * jacobian x j l) • Frad (transition x) i j
                                        let AinvRead := fun k x => matrixRead (Ainv k x)
                                        let fInv := fun x => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x - b)
                                        Function.Involutive transition ∧
                                        (∀ d x, transition (Odeck d x) = Odeck d (transition x)) ∧
                                        (∀ k, ContDiffOn ℝ ∞ (Ainv k) Pstar) ∧
                                        (∀ x ∈ Pstar,
                                          (∀ k l, matrixRead (Finv x k l) =
                                            nativeMatrixCurvature AinvRead (fun j k => derivativeRow (AinvRead k) j) k l x ∧
                                            Finv x k l = -Finv x l k) ∧
                                          (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
                                            Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                          coordinateTwoSquare (Finv x) = fInv x) ∧
                                        (∀ d k x, x ∈ Pstar →
                                          (∑ l : Fin 4, rows d l k • Ainv l (Odeck d x)) =
                                            actualAd (τdeck d) (Ainv k x)) ∧
                                        (∀ d x k l, x ∈ Pstar →
                                          (∑ i : Fin 4, ∑ j : Fin 4, (rows d i k * rows d j l) • Finv (Odeck d x) i j) =
                                            actualAd (τdeck d) (Finv x k l)) ∧
                                        (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar →
                                          IntegrableOn fInv Q (volume : Measure E4) ∧
                                          (∫ x in Q, fInv x ∂(volume : Measure E4)) =
                                            (∫ y in transition '' Q, fEnergy (y - b) ∂(volume : Measure E4))) ∧
                                        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                                          ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar ∩ Metric.ball (0 : E4) δ →
                                          0 ≤ (∫ x in Q, fInv x ∂(volume : Measure E4)) ∧
                                          (∫ x in Q, fInv x ∂(volume : Measure E4)) < ε) ∧
                                        (∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
                                          KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
                                          0 < δg ∧ 0 < ε ∧ 0 < C ∧
                                          ∀ (ρ : ℝ), 0 < ρ →
                                            let a : ℝ := 1/4
                                            let a' : ℝ := 1/2
                                            let b' : ℝ := 1
                                            let b : ℝ := 2
                                            let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
                                            let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
                                            let B := Ainv
                                            let Gv := fun i j x => Finv x i j
                                            let Br := fun (r : ℝ) i x => r • B i (r • x)
                                            let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
                                            let g : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField := fun _ => 1
                                            let d : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ := fun _ => 1
                                            ∃ (s δ : ℝ) (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
                                              (centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
                                              (∀ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x) '' KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.ClosedBall ⊆ outer) ∧
                                              ∃ R : ℝ, 0 < R ∧ R < δ ∧
                                              (⋃ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n}) =
                                                Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) R \ {0} ∧
                                              (∀ n : ℕ, {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | (R / (2 : ℝ)^n) / 2 ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ)^n} ⊆
                                                ⋃ c ∈ centers, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (R / (2 : ℝ)^n) • (c + s • x)) ''
                                                  Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1/8)) ∧
                                              (let rad := fun n : ℕ => R / (2 : ℝ)^n
                                               let ann := fun n : ℕ => {x : E4 | rad n / 4 < ‖x‖ ∧ ‖x‖ < 2 * rad n}
                                               let patch := fun n (c x : E4) => rad n • (c + s • x)
                                               let invEnergy := fun (x : E4) => coordinateTwoSquare (fun i j => Gv i j x)
                                               let patchEnergy := fun n (c x : E4) =>
                                                 coordinateTwoSquare (fun i j => (rad n * s)^2 • Gv i j (patch n c x))
                                               (∀ x : E4, x ≠ 0 →
                                                 invEnergy x = fInv x) ∧
                                               Measurable invEnergy ∧
                                               IntegrableOn invEnergy (Metric.ball (0 : E4) (2 * R))
                                                 (volume : Measure E4) ∧
                                               (∀ n, 0 < rad n ∧ rad n ≤ R ∧ rad (n+1) = rad n / 2) ∧
                                               (∀ n, IsOpen (ann n)) ∧
                                               (∀ n m, n + 3 ≤ m → Disjoint (ann n) (ann m)) ∧
                                               (∀ n c, c ∈ centers → patch n c '' ClosedBall ⊆ ann n) ∧
                                               (∀ n m c b, c ∈ centers → b ∈ centers →
                                                 let M := fun x : E4 => s⁻¹ • (((rad n / rad m) • (c + s • x)) - b)
                                                 (∀ x, patch m b (M x) = patch n c x) ∧
                                                 (∀ x, s⁻¹ • (((rad m / rad n) • (b + s • M x)) - c) = x)) ∧
                                               (∀ n c, c ∈ centers → ∀ Q : Set E4, MeasurableSet Q → Q ⊆ ClosedBall →
                                                 IntegrableOn (patchEnergy n c) Q (volume : Measure E4) ∧
                                                 (∫ x in Q, patchEnergy n c x ∂(volume : Measure E4)) =
                                                   ∫ y in patch n c '' Q, invEnergy y ∂(volume : Measure E4)) ∧
                                               (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                                                   ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) ≤
                                                 (3 : ℝ≥0∞) * (centers.card : ℝ≥0∞) *
                                                   (∫⁻ x in Metric.ball (0 : E4) (2 * R),
                                                     ENNReal.ofReal (invEnergy x) ∂(volume : Measure E4)) ∧
                                               (∑' n : ℕ, ∑ c ∈ centers, ∫⁻ x in ClosedBall,
                                                   ENNReal.ofReal (patchEnergy n c x) ∂(volume : Measure E4)) < ⊤ ∧
                                               Summable (fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                                                 patchEnergy n c x ∂(volume : Measure E4))) ∧
                                              ∃ (N₀ : ℕ) (Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec Csup : ℝ),
                                                0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧ 0 < Csup ∧
                                              ∃ (Asmall : ℕ → ↥(centers : Set E4) → Fin 4 → E4 → V)
                                                (Usmall : ℕ → ↥(centers : Set E4) → E4 → SU2),
                                                let Wpatch := Metric.ball (0 : E4) (1 / 8)
                                                let patchMap := fun (c : (centers : Set E4)) (x : E4) => c.1 + s • x
                                                let movePatch := fun (d : DeckGroup ν) (c c' : (centers : Set E4)) (x : E4) =>
                                                  s⁻¹ • (Odeck d (patchMap c x) - c'.1)
                                                let patchOverlap := fun d c c' => Wpatch ∩ (movePatch d c c') ⁻¹' Wpatch
                                                let patchLift := fun n (d : DeckGroup ν) c c' x =>
                                                  Usmall n c' (movePatch d c c' x) * τdeck d * (Usmall n c x)⁻¹
                                                let patchLiftMatrix := fun n d c c' x => (patchLift n d c c' x : Matrix2)
                                                let patchPull := fun n d c c' k x =>
                                                  ∑ l : Fin 4, rows d l k • Asmall n c' l (movePatch d c c' x)
                                                let patchJet := fun n c j k => derivativeRow (Asmall n c k) j
                                                let patchPullJet := fun n d c c' j k x =>
                                                  ∑ p : Fin 4, ∑ l : Fin 4, (rows d p j * rows d l k) • patchJet n c' p l (movePatch d c c' x)
                                                let liftJet := fun n d c c' k => derivativeRow (patchLiftMatrix n d c c') k
                                                let liftJet₂ := fun n d c c' j k => derivativeRow (liftJet n d c c' k) j
                                                (∀ (n : ℕ), let r := R / (2 : ℝ)^n
                                                ∀ c (hc : c ∈ centers),
                                                let ψ := fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => c + s • x
                                                let J := fun l k x =>
                                                  fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
                                                let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
                                                let energy := fun x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (fun i j => H i j x)
                                                ∃ (Ain a : Fin 4 → X) (Fchart : KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots.Curvature 2)
                                                  (v : KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet) (U : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (a₄ : Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ),
                                                  (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s • Br r i (ψ x)) ∧
                                                  (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => s ^ 2 • J j i (ψ x)) ∧
                                                  (∀ i j, (fun x => Fchart i j x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] H i j) ∧
                                                  Integrable energy KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ ∧
                                                  KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy.actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                                                  (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) < ε ^ 2 ∧
                                                  KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond v ∧ Measurable U ∧
                                                  ((fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => v.1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                                                  (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i, v.2.1 i x =
                                                    (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((Ain i).val.1 x) -
                                                      KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead ((a i).val.1 x) * (U x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) ∧
                                                  KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.traceNormal tr (KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows.normalFromGram g) a =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Sphere → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                                                  KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.metricDelta d g (fun i => (a i).val) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) ∧
                                                  (∀ i, (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => a₄ i x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (a i).val.1 x) ∧
                                                  ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ) ∧
                                                  (∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
                                                    KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                                                      KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (U x) (H i j x)) ∧
                                                    (N₀ ≤ n → SamePhysicalLocalW16 basisColor a a₄
                                                      (fun _ => 1) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec 0 ∧
                                                      let Asmooth := Asmall n ⟨c, hc⟩
                                                        let Osmall := Metric.ball (0 : E4) (3 / 16)
                                                        let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                                        let μsmall := (volume : Measure E4).restrict Wsmall
                                                        let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                                        let Fsmooth := fun x =>
                                                          curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                                        (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
                                                        (∀ k x, x ∈ Wsmall → ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                                        (∀ j k, MemLp (Jsmooth j k) 6 μsmall ∧
                                                          (eLpNorm (Jsmooth j k) 6 μsmall).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                                        (∀ᵐ x ∂μsmall, (∀ k, Asmooth k x = (a k).val.1 x) ∧
                                                          (∀ j k, Jsmooth j k x = (a k).val.2 j x) ∧
                                                          ∀ i j, Fsmooth x i j = actualAd (U x) (H i j x)) ∧
                                                        (∀ x ∈ Wsmall, (∑ i : Fin 4, Jsmooth i i x) = 0 ∧
                                                          ∀ p : Fin 6, Fsmooth x (pairFirst p) (pairSecond p) +
                                                            Fsmooth x (pairFirst (complementaryPair p))
                                                              (pairSecond (complementaryPair p)) = 0) ∧
                                                        let Usharp := Usmall n ⟨c, hc⟩
                                                          let mat := fun x => (Usharp x : Matrix2)
                                                          let source := fun k x => s • Br r k (ψ x)
                                                          ContDiffOn ℝ ∞ mat Wsmall ∧
                                                          mat =ᵐ[μsmall] (fun x => (U x : Matrix2)) ∧
                                                          (∀ x ∈ Wsmall, ∀ k,
                                                            derivativeRow mat k x =
                                                              mat x * matrixRead (source k x) -
                                                              matrixRead (Asmooth k x) * mat x) ∧
                                                          (∀ᵐ x ∂μsmall, ∀ k,
                                                            derivativeRow mat k x = v.2.1 k x) ∧
                                                          (∀ x ∈ Wsmall, ∀ i j,
                                                            Fsmooth x i j = actualAd (Usharp x) (H i j x)))) ∧                                              
                                                (∀ d c c' x, patchMap c' (movePatch d c c' x) = Odeck d (patchMap c x)) ∧
                                                (∀ d d' c c' c'' x, movePatch d' c' c'' (movePatch d c c' x) = movePatch (d' * d) c c'' x) ∧
                                                (∀ n c x, patchLift n 1 c c x = 1) ∧
                                                (∀ n d d' c c' c'' x,
                                                  patchLift n d' c' c'' (movePatch d c c' x) * patchLift n d c c' x =
                                                    patchLift n (d' * d) c c'' x) ∧
                                                (∀ n, N₀ ≤ n → ∀ d c c',
                                                  IsOpen (patchOverlap d c c') ∧ Convex ℝ (patchOverlap d c c') ∧
                                                  ContDiffOn ℝ ∞ (patchLiftMatrix n d c c') (patchOverlap d c c') ∧
                                                  (∀ k x, x ∈ patchOverlap d c c' →
                                                    liftJet n d c c' k x =
                                                      overlapRelativeRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c) k x) ∧
                                                  ∀ j k x, x ∈ patchOverlap d c c' →
                                                    liftJet₂ n d c c' j k x =
                                                      overlapRelativeSecondRow (patchLiftMatrix n d c c') (patchPull n d c c') (Asmall n c)
                                                        (patchPullJet n d c c') (patchJet n c) j k x) ∧
                                                (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n → ∀ d c c',
                                                  let vol := (volume : Measure E4).restrict (patchOverlap d c c')
                                                  (∀ x y, x ∈ patchOverlap d c c' → y ∈ patchOverlap d c c' →
                                                    ‖patchLiftMatrix n d c c' x - patchLiftMatrix n d c c' y‖ ≤ ε * dist x y) ∧
                                                  (∀ k, MemLp (liftJet n d c c' k) 6 vol ∧
                                                    (eLpNorm (liftJet n d c c' k) 6 vol).toReal ≤ ε) ∧
                                                  (∀ j k, MemLp (liftJet₂ n d c c' j k) 6 vol ∧
                                                  (eLpNorm (liftJet₂ n d c c' j k) 6 vol).toReal ≤ ε)) ∧
                                                ∃ (tShell : ℕ → ℕ)
                                                  (rowLim : DeckGroup ν → ↥(centers : Set E4) → ↥(centers : Set E4) → SU2),
                                                  StrictMono tShell ∧ (∀ n, N₀ ≤ tShell n) ∧
                                                  (∀ d c c', (patchOverlap d c c').Nonempty →
                                                    TendstoUniformlyOn (fun n => patchLiftMatrix (tShell n) d c c')
                                                      (fun _ => (rowLim d c c' : Matrix2)) atTop (patchOverlap d c c')) ∧
                                                  (∀ c, rowLim 1 c c = 1) ∧
                                                  (∀ d d' c c' c'' x, x ∈ patchOverlap d c c' →
                                                    movePatch d c c' x ∈ patchOverlap d' c' c'' →
                                                    rowLim d' c' c'' * rowLim d c c' = rowLim (d' * d) c c'') ∧
                                                  (∀ c x, x ∈ Wpatch → ASDGeometry.normalProjection (patchMap c x) = 0 →
                                                    ∃ J : SU2, ∀ d, rowLim d c c * J = J * τdeck d) ∧
                                                  ∃ (inner outer : ℝ) (frame : ↥(centers : Set E4) → E4 → SU2),
                                                    let annulus := {y : E4 | inner < ‖y‖ ∧ ‖y‖ < outer}
                                                    let chartDomain := fun c => annulus ∩ patchMap c '' Wpatch
                                                    0 < inner ∧ inner < 1 / 2 ∧ 1 < outer ∧ outer < 2 ∧
                                                    IsOpen annulus ∧ IsSimplyConnected annulus ∧
                                                    (∀ d, MapsTo (Odeck d) annulus annulus) ∧
                                                    (∀ y ∈ annulus, ∃ c, y ∈ chartDomain c) ∧
                                                    (∀ c y, y ∈ chartDomain c → ∀ᶠ z in 𝓝 y, frame c z = frame c y) ∧
                                                    (∀ c c' y, y ∈ chartDomain c → y ∈ chartDomain c' →
                                                      frame c' y = rowLim 1 c c' * frame c y) ∧
                                                    (∀ d c c' y, y ∈ chartDomain c → Odeck d y ∈ chartDomain c' →
                                                      rowLim d c c' * frame c y = frame c' (Odeck d y) * τdeck d) ∧
                                                    ∃ (Ntail : ℕ) (uAnn : ℕ → E4 → SU2) (aAnn : ℕ → Fin 4 → E4 → V),
                                                      let scale := fun n => R / (2 : ℝ) ^ (tShell n)
                                                      let rawAnn := fun n k x => scale n • Ainv k (scale n • x)
                                                      let rawAnnF := fun n x k l => (scale n)^2 • Finv (scale n • x) k l
                                                      let annRead := fun n k x => matrixRead (aAnn n k x)
                                                      let annCurv := fun n x k l => actualAd (uAnn n x) (rawAnnF n x k l)
                                                      let closedBand := {x : E4 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
                                                      let bandVolume := (volume : Measure E4).restrict closedBand
                                                      (∀ n, Ntail ≤ n →
                                                        ContDiffOn ℝ ∞ (fun x => (uAnn n x : Matrix2)) annulus ∧
                                                        (∀ k, ContDiffOn ℝ ∞ (aAnn n k) annulus) ∧
                                                        (∀ d x, x ∈ annulus → uAnn n (Odeck d x) = τdeck d * uAnn n x * (τdeck d)⁻¹) ∧
                                                        (∀ d k x, x ∈ annulus →
                                                          (∑ l : Fin 4, rows d l k • aAnn n l (Odeck d x)) = actualAd (τdeck d) (aAnn n k x)) ∧
                                                        (∀ k x, x ∈ annulus →
                                                          derivativeRow (fun z => (uAnn n z : Matrix2)) k x =
                                                            overlapRelativeRow (fun z => (uAnn n z : Matrix2)) (aAnn n) (rawAnn n) k x) ∧
                                                        (∀ x ∈ annulus,
                                                          (∀ k l, matrixRead (annCurv n x k l) =
                                                            nativeMatrixCurvature (annRead n) (fun j k => derivativeRow (annRead n k) j) k l x ∧
                                                            annCurv n x k l = -annCurv n x l k) ∧
                                                          (∀ q : Fin 6, annCurv n x (pairFirst q) (pairSecond q) +
                                                            annCurv n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                          coordinateTwoSquare (annCurv n x) = (scale n)^4 * fInv (scale n • x))) ∧
                                                      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                                        (∀ k x, x ∈ closedBand → ‖aAnn n k x‖ ≤ ε) ∧
                                                        (∀ j k, MemLp (derivativeRow (aAnn n k) j) 6 bandVolume ∧
                                                          (eLpNorm (derivativeRow (aAnn n k) j) 6 bandVolume).toReal ≤ ε)) ∧
                                                        ∃ cutRadius : ℕ → Set.Ioi (0 : ℝ),
                                                          let S := Metric.sphere (0 : E4) 1
                                                          let surf : Measure S := (volume : Measure E4).toSphere
                                                          let cAnn := fun n k (x : E4) => (3 / 4 : ℝ) • aAnn n k ((3 / 4 : ℝ) • x)
                                                          let cJet := fun n j k => derivativeRow (cAnn n k) j
                                                          let rcut := fun n => (cutRadius n : ℝ)
                                                          let cutPoint := fun n (θ : S) => rcut n • θ.1
                                                          let coeffTrace := fun n i (θ : S) => cAnn n i (cutPoint n θ)
                                                          let dTrace := fun n j i (θ : S) => rcut n •
                                                            (cJet n j i (cutPoint n θ) - θ.1 j • ∑ k : Fin 4, θ.1 k • cJet n k i (cutPoint n θ))
                                                          let normalTrace := fun n (θ : S) => ∑ i : Fin 4, θ.1 i • coeffTrace n i θ
                                                          let tangentialTrace := fun n i (θ : S) => coeffTrace n i θ - θ.1 i • normalTrace n θ
                                                          let projection := fun (j i : Fin 4) (θ : S) => (if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i
                                                          let dNormal := fun n j (θ : S) => ∑ i : Fin 4,
                                                            (projection j i θ • coeffTrace n i θ + θ.1 i • dTrace n j i θ)
                                                          let dTangential := fun n j i (θ : S) =>
                                                            dTrace n j i θ - projection j i θ • normalTrace n θ - θ.1 i • dNormal n j θ
                                                          let clutchRead := fun n (θ : S) => uAnn n ((3 / 4 : ℝ) • cutPoint n θ)
                                                          let size₆ := fun (f : S → V) (ε : ℝ) => MemLp f 6 surf ∧ (eLpNorm f 6 surf).toReal ≤ ε
                                                          (∀ n, Ntail ≤ n → (3 / 4 : ℝ) < rcut n ∧ rcut n < (5 / 4 : ℝ) ∧
                                                            Continuous (fun θ => (clutchRead n θ : Matrix2)) ∧
                                                            (∀ i θ, coeffTrace n i θ = tangentialTrace n i θ + θ.1 i • normalTrace n θ) ∧
                                                            ∀ d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                              clutchRead n θ' = τdeck d * clutchRead n θ * (τdeck d)⁻¹ ∧
                                                              normalTrace n θ' = actualAd (τdeck d) (normalTrace n θ) ∧
                                                              ∀ k, (∑ l : Fin 4, rows d l k • tangentialTrace n l θ') =
                                                                actualAd (τdeck d) (tangentialTrace n k θ)) ∧
                                                          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                                            size₆ (normalTrace n) ε ∧ (∀ i, size₆ (tangentialTrace n i) ε) ∧
                                                            (∀ j, size₆ (dNormal n j) ε) ∧ (∀ j i, size₆ (dTangential n j i) ε)) ∧
                                                          ∃ (cutoff : ℝ → ℝ) (unitRead : E4 → S),
                                                            let fill := fun n i (x : E4) =>
                                                              cutoff (‖x‖ / rcut n) •
                                                                ((rcut n / ‖x‖) • tangentialTrace n i (unitRead x) +
                                                                  (unitRead x).1 i • normalTrace n (unitRead x))
                                                            let fillJet := fun n j i => derivativeRow (fill n i) j
                                                            let fillCurvature := fun n x i j =>
                                                              curvatureRow (fun k => fill n k x) (fun l k => fillJet n l k x) i j
                                                            let innerVolume := fun n => (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (rcut n))
                                                            let sizeAt := fun n (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                                              MemLp f p (innerVolume n) ∧ (eLpNorm f p (innerVolume n)).toReal ≤ ε
                                                            ContDiff ℝ ∞ cutoff ∧
                                                            (∀ t, 0 ≤ cutoff t ∧ cutoff t ≤ 1) ∧
                                                            (∀ t ≤ (1 / 2 : ℝ), cutoff t = 0) ∧ (∀ t ≥ (3 / 4 : ℝ), cutoff t = 1) ∧
                                                            (∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x) ∧
                                                            (∀ n, Ntail ≤ n →
                                                              (∀ i, ContDiff ℝ ∞ (fill n i) ∧ ∀ x, ‖x‖ ≤ rcut n / 2 → fill n i x = 0) ∧
                                                              (∀ i θ, fill n i (cutPoint n θ) = coeffTrace n i θ) ∧
                                                              (∀ d k x, (∑ l : Fin 4, rows d l k • fill n l (Odeck d x)) =
                                                                actualAd (τdeck d) (fill n k x))) ∧
                                                            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                                              (∀ k, sizeAt n (fill n k) 2 ε ∧ sizeAt n (fill n k) 4 ε) ∧
                                                              (∀ j k, sizeAt n (fillJet n j k) 2 ε) ∧
                                                              (∀ i j, sizeAt n (fun x => fillCurvature n x i j) 2 ε)) ∧
                                                            ∃ (gap : ℕ → ℝ) (radiusExt : ℕ → ℝ → ℝ) (outerField : ℕ → Fin 4 → E4 → V),
                                                              let Pout := {x : E4 | x ≠ 0}
                                                              let physicalScale := fun n => (3 / 4 : ℝ) * (R / (2 : ℝ) ^ tShell n)
                                                              let puncturedRaw := fun n i (x : E4) => physicalScale n • Ainv i (physicalScale n • x)
                                                              let puncturedRawF := fun n x i j =>
                                                                (physicalScale n) ^ 2 • Finv (physicalScale n • x) i j
                                                              let outsideGauge := fun n (x : E4) =>
                                                                uAnn n (((3 / 4 : ℝ) * radiusExt n ‖x‖) • (unitRead x).1)
                                                              let outsideMatrix := fun n x => (outsideGauge n x : Matrix2)
                                                              let outsideJet := fun n j k => derivativeRow (outerField n k) j
                                                              let outsideF := fun n x i j =>
                                                                curvatureRow (fun k => outerField n k x) (fun l k => outsideJet n l k x) i j
                                                              (∀ n, Ntail ≤ n →
                                                                0 < gap n ∧ (3 / 4 : ℝ) < rcut n - 2 * gap n ∧ rcut n + 2 * gap n < (5 / 4 : ℝ) ∧
                                                                ContDiff ℝ ∞ (radiusExt n) ∧ (∀ t, (3 / 4 : ℝ) < radiusExt n t ∧ radiusExt n t < (5 / 4 : ℝ)) ∧
                                                                (∀ t, |t - rcut n| < gap n → radiusExt n t = t) ∧
                                                                (∀ t, rcut n + 2 * gap n ≤ t → radiusExt n t = rcut n) ∧
                                                                ContDiffOn ℝ ∞ (outsideMatrix n) Pout ∧
                                                                (∀ d x, x ∈ Pout → outsideGauge n (Odeck d x) =
                                                                  τdeck d * outsideGauge n x * (τdeck d)⁻¹) ∧
                                                                (∀ x, x ∈ Pout → |‖x‖ - rcut n| < gap n →
                                                                  outsideGauge n x = uAnn n ((3 / 4 : ℝ) • x)) ∧
                                                                (∀ (θ : S) t, rcut n + 2 * gap n ≤ t →
                                                                  outsideGauge n (t • θ.1) = clutchRead n θ) ∧
                                                                (∀ k, ContDiffOn ℝ ∞ (outerField n k) Pout) ∧
                                                                (∀ k x, x ∈ Pout → |‖x‖ - rcut n| < gap n → outerField n k x = cAnn n k x) ∧
                                                                (∀ d k x, x ∈ Pout → (∑ l : Fin 4, rows d l k • outerField n l (Odeck d x)) =
                                                                  actualAd (τdeck d) (outerField n k x)) ∧
                                                                (∀ k x, x ∈ Pout → derivativeRow (outsideMatrix n) k x =
                                                                  overlapRelativeRow (outsideMatrix n) (outerField n) (puncturedRaw n) k x) ∧
                                                                (∀ x ∈ Pout,
                                                                  (∀ i j, outsideF n x i j = actualAd (outsideGauge n x) (puncturedRawF n x i j)) ∧
                                                                  (∀ q : Fin 6, outsideF n x (pairFirst q) (pairSecond q) +
                                                                    outsideF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                                  coordinateTwoSquare (outsideF n x) = (physicalScale n) ^ 4 * fInv (physicalScale n • x))) ∧
                                                                (let physicalCut := fun n => physicalScale n * rcut n
                                                                 let coordinate := fun n (x : E4) => (physicalScale n)⁻¹ • x
                                                                 let joined := fun n k (x : E4) => (physicalScale n)⁻¹ •
                                                                   (if ‖x‖ ≤ physicalCut n then fill n k (coordinate n x) else outerField n k (coordinate n x))
                                                                 let joinedJet := fun n j k (x : E4) => ((physicalScale n)⁻¹) ^ 2 •
                                                                   (if ‖x‖ ≤ physicalCut n then fillJet n j k (coordinate n x) else outsideJet n j k (coordinate n x))
                                                                 let joinedF := fun n x i j =>
                                                                   curvatureRow (fun k => joined n k x) (fun l k => joinedJet n l k x) i j
                                                                 let joinedPlus := fun n (q : Fin 6) x =>
                                                                   joinedF n x (pairFirst q) (pairSecond q) +
                                                                     joinedF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                                                 Tendsto physicalCut atTop (𝓝 0) ∧
                                                                 (∀ n, Ntail ≤ n → 0 < physicalCut n) ∧
                                                                 (∀ n, Ntail ≤ n → ∀ k x, ‖x‖ = physicalCut n →
                                                                   fill n k (coordinate n x) = outerField n k (coordinate n x)) ∧
                                                                 (∀ n, Ntail ≤ n → ∀ Rb : ℝ, 0 < Rb →
                                                                   let Kb := Metric.closedBall (0 : E4) Rb
                                                                   let Ob := Metric.ball (0 : E4) Rb
                                                                   let μb := (volume : Measure E4).restrict Kb
                                                                   OriginalNativeAffineWeakRows Kb Ob (joined n) (joinedJet n) ∧
                                                                   (∀ i, MemLp (joined n i) 4 μb) ∧ (∀ i j, MemLp (fun x => joinedF n x i j) 2 μb) ∧
                                                                   Integrable (fun x => coordinateTwoSquare (joinedF n x)) μb) ∧
                                                                 (∀ n, Ntail ≤ n → ∀ d k x,
                                                                   (∑ l : Fin 4, rows d l k • joined n l (Odeck d x)) = actualAd (τdeck d) (joined n k x)) ∧
                                                                 (∀ n, Ntail ≤ n → ∀ x, physicalCut n < ‖x‖ →
                                                                   (∀ i j, joinedF n x i j = actualAd (outsideGauge n (coordinate n x)) (Finv x i j)) ∧
                                                                   (∀ q, joinedPlus n q x = 0) ∧ coordinateTwoSquare (joinedF n x) = fInv x) ∧
                                                                 (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
                                                                   (∫ x in Metric.closedBall (0 : E4) (physicalCut n),
                                                                     coordinateTwoSquare (joinedF n x) ∂(volume : Measure E4)) ≤ ε ∧
                                                                   ∀ q, MemLp (joinedPlus n q) 2 (volume : Measure E4) ∧
                                                                     (eLpNorm (joinedPlus n q) 2 (volume : Measure E4)).toReal ≤ ε) ∧
                                                                   ∃ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : BoundaryTrace 2 X₂)
                                                                     (X₃ : Submodule ℝ (Jet 3)) (tr₃ : BoundaryTrace 3 X₃) (P₃₂ : X₃ →L[ℝ] X₂)
                                                                     (εG δG CG δW EW ZW QW C₃W C₆W CsecW : ℝ),
                                                                     let flat : MetricField := fun _ => 1
                                                                     let density : E4 → ℝ := fun _ => 1
                                                                     let normal := normalFromGram flat
                                                                     actualTraceGraph X₂ tr₂ ∧ actualTraceGraph X₃ tr₃ ∧
                                                                     IsClosed (X₂ : Set (Jet 2)) ∧ IsClosed (X₃ : Set (Jet 3)) ∧
                                                                     CompleteSpace X₂ ∧ CompleteSpace X₃ ∧ sameTraceRead tr₂ tr₃ P₃₂ ∧
                                                                     0 < εG ∧ 0 < δG ∧ 0 < CG ∧
                                                                     0 < δW ∧ 0 < EW ∧ 0 ≤ ZW ∧ 0 ≤ QW ∧
                                                                     0 < C₃W ∧ 0 < C₆W ∧ 0 < CsecW ∧
                                                                     (∃ Rb : ℝ, Rb ∈ Ioo 0 1 ∧
                                                                       let Kb := Metric.closedBall (0 : E4) Rb
                                                                       IntegrableOn fInv Kb (volume : Measure E4) ∧
                                                                       0 ≤ (∫ x in Kb, fInv x ∂(volume : Measure E4)) ∧
                                                                       (∫ x in Kb, fInv x ∂(volume : Measure E4)) < εG ^ 2 / 2 ∧
                                                                       CG * Real.sqrt (∫ x in Kb, fInv x ∂(volume : Measure E4)) < δW / 2) ∧
                                                                     ∀ Rb : ℝ, 0 < Rb →
                                                                       let Kb := Metric.closedBall (0 : E4) Rb
                                                                       let μb := (volume : Measure E4).restrict Kb
                                                                       ∃ (Nsoft : ℕ) (soft : ℕ → Fin 4 → E4 → V),
                                                                         let softJet := fun n j k => derivativeRow (soft n k) j
                                                                         let softF := fun n x i j =>
                                                                           curvatureRow (fun k => soft n k x) (fun l k => softJet n l k x) i j
                                                                         let softPlus := fun n (q : Fin 6) x => softF n x (pairFirst q) (pairSecond q) +
                                                                           softF n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                                                         let small := fun (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                                                           MemLp f p μb ∧ (eLpNorm f p μb).toReal ≤ ε
                                                                         let err := fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n
                                                                         Ntail ≤ Nsoft ∧
                                                                         (∀ n, Nsoft ≤ n → 4 * physicalCut n < Rb ∧
                                                                           (∀ i, ContDiff ℝ ∞ (soft n i)) ∧
                                                                           (∀ i x, 3 * physicalCut n ≤ ‖x‖ → soft n i x = joined n i x) ∧
                                                                           (∀ i j x, 3 * physicalCut n < ‖x‖ → softF n x i j = joinedF n x i j) ∧
                                                                           (∀ d k x, (∑ l : Fin 4, rows d l k • soft n l (Odeck d x)) =
                                                                             actualAd (τdeck d) (soft n k x)) ∧
                                                                           (∀ i, small (fun x => soft n i x - joined n i x) 2 (err n) ∧
                                                                             small (fun x => soft n i x - joined n i x) 4 (err n)) ∧
                                                                           (∀ j i, small (fun x => softJet n j i x - joinedJet n j i x) 2 (err n)) ∧
                                                                           (∀ i j, small (fun x => softF n x i j - joinedF n x i j) 2 (err n))) ∧
                                                                         (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Nsoft ≤ N ∧ ∀ n, N ≤ n → ∀ q,
                                                                           small (softPlus n q) 2 ε) ∧
                                                                         Tendsto (fun n => ∫ x, coordinateTwoSquare (softF n x) ∂μb) atTop
                                                                           (𝓝 (∫ x, fInv x ∂μb))
                                                                         ∧ (Rb ≤ 1 → (∫ x, fInv x ∂μb) < εG ^ 2 / 2 →
                                                                           let normalized := fun n => dilatedConnection Rb (soft n)
                                                                           let normalizedF := fun n x i j => originalCurvature (normalized n) i j x
                                                                           ∃ (Ncg : ℕ) (v : ℕ → GaugeJet) (U : ℕ → E4 → SU2)
                                                                             (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
                                                                             (a₁₂ : ℕ → Fin 4 → Lp V 12 μ),
                                                                             Nsoft ≤ Ncg ∧
                                                                             (∀ n, Ncg ≤ n →
                                                                               originalBallCurvatureEnergy flat density (normalized n) 1 =
                                                                                 ENNReal.ofReal (∫ x, coordinateTwoSquare (softF n x) ∂μb) ∧
                                                                               originalBallCurvatureEnergy flat density (normalized n) 1 < ENNReal.ofReal (εG ^ 2) ∧
                                                                               (∀ x i j, normalizedF n x i j = Rb ^ 2 • softF n (Rb • x) i j) ∧
                                                                               weakJet (v n) ∧ Measurable (U n) ∧ ContinuousOn (U n) ClosedBall ∧
                                                                               ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) ∧
                                                                               (∀ d x, x ∈ ClosedBall → U n (Odeck d x) = τdeck d * U n x * (τdeck d)⁻¹) ∧
                                                                               (∀ᵐ x ∂μ, actualGaugeRows (U n x) (fun i => normalized n i x)
                                                                                 (fun k i => direction (normalized n i) k x) (fun i => (v n).2.1 i x)
                                                                                 (fun k i => (v n).2.2 i k x) (fun i => (a n i).val.1 x)
                                                                                 (fun k i => (a n i).val.2 k x)) ∧
                                                                               traceNormal tr₃ normal (a n) =ᵐ[σ] (0 : Sphere → V) ∧
                                                                               traceNormal tr₂ normal (fun i => P₃₂ (a n i)) =ᵐ[σ] (0 : Sphere → V) ∧
                                                                               metricDelta density flat (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                                               (∀ i, ((fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
                                                                                 ((fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).val.1 x)) ∧
                                                                               ‖a₄ n‖ < δG ∧
                                                                               ‖(fun i => (P₃₂ (a n i)).val)‖ + ‖a₄ n‖ ≤
                                                                                 CG * Real.sqrt (originalBallCurvatureEnergy flat density (normalized n) 1).toReal ∧
                                                                               (∀ᵐ x ∂μ, ∀ i j,
                                                                                 curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x) i j =
                                                                                   actualAd (U n x) (normalizedF n x i j))) ∧
                                                                             (∀ q : Fin 6,
                                                                               Tendsto (fun n => eLpNorm (fun x =>
                                                                                 curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                                                   (pairFirst q) (pairSecond q) +
                                                                                 curvatureRow (fun k => (a n k).val.1 x) (fun l k => (a n k).val.2 l x)
                                                                                   (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) 2 μ)
                                                                                 atTop (𝓝 0)) ∧
                                                                             ∃ (sC : ℕ → ℕ) (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ),
                                                                               let wValue := fun i x => (w i).val.1 x
                                                                               let wJet := fun j i x => (w i).val.2 j x
                                                                               let wF := fun x i j => curvatureRow (fun k => wValue k x) (fun l k => wJet l k x) i j
                                                                               StrictMono sC ∧ (∀ n, Ncg ≤ sC n) ∧
                                                                               (∀ i, Tendsto (fun n => (P₃₂ (a (sC n) i)).val.1) atTop (𝓝 ((w i).val.1))) ∧
                                                                               (∀ i, Tendsto (fun n => eLpNorm (fun x => (a (sC n) i).val.1 x - wValue i x) 3 μ) atTop (𝓝 0)) ∧
                                                                               (∀ j i (L : Lp V 2 μ →L[ℝ] ℝ),
                                                                                 Tendsto (fun n => L ((P₃₂ (a (sC n) i)).val.2 j)) atTop (𝓝 (L ((w i).val.2 j)))) ∧
                                                                               (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] wValue i) ∧ ‖w₄‖ ≤ δG ∧
                                                                               traceNormal tr₂ normal w =ᵐ[σ] (0 : Sphere → V) ∧
                                                                               metricDelta density flat (fun i => (w i).val) =ᵐ[μ] (0 : E4 → V) ∧
                                                                               (∀ q : Fin 6, (fun x => wF x (pairFirst q) (pairSecond q) +
                                                                                 wF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) =ᵐ[μ] (0 : E4 → V)) ∧
                                                                               (∀ d i, (fun x => ∑ j : Fin 4, rows d j i • wValue j (Odeck d x)) =ᵐ[μ]
                                                                                 fun x => actualAd (τdeck d) (wValue i x)) ∧
                                                                               (∀ Rinner : ℝ, 0 < Rinner →
                                                                                 ∀ᶠ n in atTop, 3 * physicalCut (sC n) < Rb * Rinner) ∧
                                                                               (CG * Real.sqrt (∫ x, fInv x ∂μb) < δW / 2 →
                                                                                 ‖w₄‖ ≤ δW ∧ SamePhysicalLocalW16 basisColor w w₄ density EW ZW QW C₃W C₆W CsecW 0 ∧
                                                                                 ∃ Breg : Fin 4 → E4 → V,
                                                                                   let Oreg := Metric.ball (0 : E4) (3 / 16)
                                                                                   let Wreg := Metric.ball (0 : E4) (1 / 8)
                                                                                   let μreg := (volume : Measure E4).restrict Wreg
                                                                                   let Jreg := fun j i => derivativeRow (Breg i) j
                                                                                   let Freg := fun x i j => curvatureRow (fun k => Breg k x) (fun k l => Jreg k l x) i j
                                                                                   (∀ i, ContDiffOn ℝ ∞ (Breg i) Oreg) ∧
                                                                                   (∀ᵐ x ∂μreg, (∀ i, Breg i x = wValue i x) ∧
                                                                                     (∀ j i, Jreg j i x = wJet j i x) ∧ (∀ i j, Freg x i j = wF x i j)) ∧
                                                                                   (∀ x ∈ Wreg, (∑ i : Fin 4, Jreg i i x) = 0 ∧
                                                                                     ∀ q : Fin 6, Freg x (pairFirst q) (pairSecond q) +
                                                                                       Freg x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                                                   (∀ d i x, x ∈ Wreg →
                                                                                     (∑ j : Fin 4, rows d j i • Breg j (Odeck d x)) = actualAd (τdeck d) (Breg i x)) ∧
                                                                                   ∃ (Ncmp : ℕ) (Ccmp : ℝ) (Bseq : ℕ → Fin 4 → E4 → V),
                                                                                     let Ocmp : Set E4 := {x : E4 | (1 / 48 : ℝ) < ‖x‖ ∧ ‖x‖ < 7 / 64}
                                                                                     let μcmp := (volume : Measure E4).restrict Ocmp
                                                                                     let rcmp : ℝ := 1 / 16
                                                                                     let Jseq := fun n j i => derivativeRow (Bseq n i) j
                                                                                     let Fseq := fun n x i j => curvatureRow (fun k => Bseq n k x) (fun l k => Jseq n l k x) i j
                                                                                     let baseRead := fun i x => Rb • Ainv i (Rb • x)
                                                                                     let baseCurv := fun x i j => Rb ^ 2 • Finv (Rb • x) i j
                                                                                     let compare := fun n (x : E4) =>
                                                                                       U (sC n) x * outsideGauge (sC n) (coordinate (sC n) (Rb • x))
                                                                                     let compareMat := fun n x => (compare n x : Matrix2)
                                                                                     0 < Ccmp ∧
                                                                                     (∀ n, Ncmp ≤ n →
                                                                                       (∀ i, ContDiffOn ℝ ∞ (Bseq n i) Ocmp) ∧
                                                                                       (∀ x ∈ Ocmp, ∀ i, ‖Bseq n i x‖ ≤ Ccmp) ∧
                                                                                       (∀ j i, MemLp (Jseq n j i) 6 μcmp ∧ (eLpNorm (Jseq n j i) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                                       (∀ᵐ x ∂μcmp, (∀ i, Bseq n i x = (a (sC n) i).val.1 x) ∧
                                                                                         ∀ j i, Jseq n j i x = (a (sC n) i).val.2 j x) ∧
                                                                                       ContDiffOn ℝ ∞ (compareMat n) Ocmp ∧
                                                                                       (∀ d x, x ∈ Ocmp → compare n (Odeck d x) =
                                                                                         τdeck d * compare n x * (τdeck d)⁻¹) ∧
                                                                                       (∀ k x, x ∈ Ocmp → derivativeRow (compareMat n) k x =
                                                                                         compareMat n x * matrixRead (baseRead k x) - matrixRead (Bseq n k x) * compareMat n x) ∧
                                                                                       (∀ j i, MemLp (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp ∧
                                                                                         (eLpNorm (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp).toReal ≤ Ccmp) ∧
                                                                                       (∀ x ∈ Ocmp, (∀ k, ‖derivativeRow (compareMat n) k x‖ ≤ Ccmp) ∧
                                                                                         (∑ k : Fin 4, Jseq n k k x) = 0 ∧
                                                                                         (∀ i j, Fseq n x i j = actualAd (compare n x) (baseCurv x i j))) ∧
                                                                                       ∀ θ : S, compare n (rcmp • θ.1) =
                                                                                         U (sC n) (rcmp • θ.1) * clutchRead (sC n) θ) ∧
                                                                                     ∀ i, Tendsto (fun n => eLpNorm (fun x => Bseq n i x - Breg i x) 3 μcmp) atTop (𝓝 0))))))))))) ∨
                            (Tendsto normRatio atTop atTop ∧
                             (∀ R : ℝ, 0 ≤ R →
                               (∀ᶠ n in atTop,
                                 Pairwise (fun h j => Disjoint (orbit R n h) (orbit R n j)) ∧
                                 (∀ h, (∫ x in orbit R n h, q n x) = (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
                                 (∫ x in ⋃ h, orbit R n h, q n x) =
                                   (ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, q n x)) ∧
                               Tendsto (fun n => ∫ x in ⋃ h, orbit R n h, q n x) atTop
                                 (𝓝 ((ν : ℝ) * (∫ x in Metric.closedBall (0 : E4) R, fEnergy x)))) ∧
                             Tendsto (fun n => ∫ x in ⋃ h, orbit 1 n h, q n x) atTop (𝓝 ((ν : ℝ) * α)) ∧
                             (ν : ℝ) * (∫ x, fEnergy x ∂(volume : Measure E4)) ≤ E₀))))) ∧
                      ∃ aForm : ι → Fin 2 → Fin 2 → (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → TangentSpace I y →L[ℝ] ℂ,
                      let form := fun (i : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x) =>
                        Matrix.of (fun a b : Fin 2 => aForm i a b x v)
                      (∀ i a b (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I y), aForm i a b y v = coeff i a b y v) ∧ (∀ i a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
                        (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, aForm i a b y⟩ :
                          Bundle.TotalSpace (E →L[ℝ] ℂ) (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => TangentSpace I y →L[ℝ] ℂ))) (Uphys i)) ∧ (∀ (i j : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i → x ∈ Uphys j → ∀ v : TangentSpace I x,
                        Matrix.of (fun a b : Fin 2 =>
                          (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => h i j y a b) x v)) =
                            h i j x * form j x v - form i x v * h i j x) ∧
                      ∃ (Zℝ : VectorBundleCore ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι) (Zℂ : VectorBundleCore ℂ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι),
                      Zℝ.baseSet = Uphys ∧ Zℂ.baseSet = Uphys ∧
                      Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
                      (∀ i j x (v : F), Zℂ.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) ∧
                      (∀ i j x (v : F), Zℝ.coordChange i j x v = Zℂ.coordChange i j x v) ∧
                      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
                      ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞, ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
                        (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                        Δ ≠ 0 ∧
                        (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
                          ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
                        (∀ i j x, x ∈ Uphys i → x ∈ Uphys j → ∀ v w : F,
                          inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
                          Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                        ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4,
                          N.Fiber = Zℝ.Fiber ∧
                          HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                          HEq N.fiberBundle Zℝ.fiberBundle ∧
                          HEq N.realVectorBundle Zℝ.vectorBundle ∧
                          HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
                          (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.determinant x) Δ) ∧
                          ∃ A : CovariantDerivative I F N.Fiber,
                            CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
                            (∀ (f : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℂ) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → N.Fiber x),
                              ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
                              ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
                                (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
                              ∀ (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x),
                                A (fun y => f y • σ y) x v =
                                  f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
                            (letI : Zℝ.IsContMDiff I ∞ := sm;
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedAddCommGroup (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedAddCommGroup F);
                             letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedSpace ℝ (Zℝ.Fiber x) :=
                               fun _ => inferInstanceAs (NormedSpace ℝ F);
                             ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
                               HEq A AZ ∧
                               CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                               ∀ (i : ι) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → Zℝ.Fiber x) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ Uphys i →
                                 MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                                   (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                 ∀ v : TangentSpace I x,
                                   ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                     (show F from fderiv ℝ
                                       (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                     Matrix.toEuclideanLin (form i x v)
                                       (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)))) ∧
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec βLower βLimit : ℝ)
      (localOrder : ℕ) (τ t : ℕ → ℕ) (Y : ℕ → E4) (r : ℕ → ℝ)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let sourceIndex := fun n => baseIndex (τ n)
      let ψ := fun n (x : E4) => Y n + r n • x
      let eStage := fun n x => (r n)^4 * e (sourceIndex n) (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ (sourceIndex n) (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let orbit := fun n (γ : ZMod ν) => centered (Int.ofNat γ.val) (Y n)
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ (cover.card : ℝ) * α < ε^2 ∧
      0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      0 < localOrder ∧ 0 < βLower ∧ βLower ≤ βLimit ∧ βLimit ≤ α ∧
      StrictMono τ ∧ StrictMono sourceIndex ∧ StrictMono t ∧
      Tendsto Y atTop (𝓝 x₀) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ r n ≤ 8 * ρ (τ n) ∧ ψ n '' ClosedBall ⊆ U) ∧
      (∀ n (B : Set E4), MeasurableSet B →
        (∫ x in B, eStage n x) = (∫ x in ψ n '' B, e (sourceIndex n) x)) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ n x) ∧
        q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
      (∀ n, Measurable (gm n)) ∧
      (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
      (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ i j,
        ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε') ∧
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r n • A (sourceIndex n) i (ψ n x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r n)^2 • J (sourceIndex n) j i (ψ n x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r n)^2 • F₀ (sourceIndex n) (ψ n x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
        fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
        (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
          matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
      (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r n)^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (r n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ n x p) ∧
      (∀ n, Integrable (eStage n) (volume : Measure E4) ∧ βLower ≤ (∫ x in P, eStage n x)) ∧
      (∀ n, f n =ᵐ[μ] eStage n) ∧
      OriginalNativeAffineWeakRows K OLoc aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict OLoc), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => Fg (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, βLower ≤ (∫ x in P, f (t n) x)) ∧
      (∫ x in P, coordinateTwoSquare (FLim x)) = βLimit ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0) ∧
      Tendsto (fun n => ∫ x in P, eStage (t n) x) atTop (𝓝 βLimit) ∧
      ((∃ (l k j : ℕ → ℕ) (C : ℝ) (centres : Finset E4)
          (radius : E4 → ℝ) (c uLim : E4),
          let z := fun p => x₀ + ASDGeometry.tangentialProjection (y (l p) - x₀)
          let L : ℝ := 8 * (C + 1)
          let scale := fun p => L * ρ (l p)
          let u := fun p => (scale p)⁻¹ • (y (l p) - z p)
          let axisMap := fun p (x : E4) => z p + scale p • x
          let axisEnergy := fun p x => (scale p)^4 * e (baseIndex (l p)) (axisMap p x)
          let axisP := fun p => Metric.closedBall (u p) L⁻¹
          let core := Metric.closedBall c (radius c / 8)
          StrictMono l ∧ StrictMono k ∧ StrictMono j ∧ 0 ≤ C ∧
          (∀ p, ‖y (l p) - z p‖ ≤ C * ρ (l p)) ∧
          Tendsto (u ∘ k) atTop (𝓝 uLim) ∧
          c ∈ centres ∧ 0 < radius c ∧ radius c ≤ L⁻¹ ∧
          βLower = α / (centres.card : ℝ) ∧
          (∀ n, τ n = l (k (j n)) ∧
            Y n = z (k (j n)) + scale (k (j n)) • c ∧ r n = scale (k (j n)) * radius c) ∧
          (∀ n, axisMap (k (j n)) '' axisP (k (j n)) = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, βLower ≤ ∫ x in axisP (k (j n)) ∩ core, axisEnergy (k (j n)) x) ∧
          ((ASDGeometry.normalProjection c = 0 ∧ localOrder = ν ∧
            ∀ n (h : ℤ) x, ψ n (integerDeck ν h x) = centered h (ψ n x)) ∨
           (ASDGeometry.normalProjection c ≠ 0 ∧ localOrder = 1 ∧
            ∀ n,
              (∀ γ γ' : ZMod ν, γ ≠ γ' →
                Disjoint (Metric.closedBall (orbit n γ) (r n))
                  (Metric.closedBall (orbit n γ') (r n))) ∧
              ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (r n) →
                ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∨
        (Tendsto (fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n) atTop atTop ∧
          localOrder = 1 ∧ βLower = α ∧ βLimit = α ∧
          (∀ n, Y n = y (τ n) ∧ r n = 8 * ρ (τ n) ∧
            ψ n '' P = Metric.closedBall (y (τ n)) (ρ (τ n))) ∧
          (∀ n, (∫ x in P, eStage n x) = α) ∧
          (∀ H : ℝ, 0 ≤ H → ∀ᶠ n in atTop,
            (∀ γ γ' : ZMod ν, γ ≠ γ' →
              Disjoint (Metric.closedBall (orbit n γ) (H * ρ (τ n)))
                (Metric.closedBall (orbit n γ') (H * ρ (τ n)))) ∧
            ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit n γ) (H * ρ (τ n)) →
              ASDGeometry.normalProjection (x - x₀) ≠ 0))) ∧
      (∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
        (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
        ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
          (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) ∧
          Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
          (∀ᶠ n in atTop, ∀ c ∈ centers,
            ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) =
              (∫ x in Metric.closedBall (ψ n c) (r n * radius c), e (sourceIndex n) x) ∧
            (∫ x in Metric.closedBall c (radius c), eStage n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in Cpt, eStage n x) ≤ (centers.card : ℝ) * α))


open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalGaugeCarriesItsActualSelfDualForcing (the_actual_gauge_adjoint_action_is_jointly_continuous)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (the_actual_special_unitary_chart_matrices_have_their_uniform_bounds)
open KnotHolonomy.Dots.Development.GaugeGeometry (matrix_fderiv_mul_apply)
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

open private actualAd_mul from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (transformedValue)
open KnotHolonomy.Dots.Development.GaugeGeometry (matrix_fderiv_mul_apply)

private abbrev comparisonAnnulus : Set E4 := {x | (1 / 48 : ℝ) < ‖x‖ ∧ ‖x‖ < 7 / 64}

private theorem comparisonAnnulus_open : IsOpen comparisonAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem comparisonAnnulus_subset_regular :
    comparisonAnnulus ⊆ Metric.ball (0 : E4) (1 / 8) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2.trans (by norm_num)

private theorem comparisonAnnulus_subset_ball : comparisonAnnulus ⊆ Ball :=
  comparisonAnnulus_subset_regular.trans (Metric.ball_subset_ball (by norm_num))

private theorem comparisonAnnulus_sphere (θ : Metric.sphere (0 : E4) 1) :
    (1 / 16 : ℝ) • θ.1 ∈ comparisonAnnulus := by
  have hn : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  change (1 / 48 : ℝ) < ‖(1 / 16 : ℝ) • θ.1‖ ∧ ‖(1 / 16 : ℝ) • θ.1‖ < 7 / 64
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 16 : ℝ)), hn, mul_one]
  norm_num

/-- The late exterior inequality is simultaneous on the actual fixed comparison annulus. -/
private theorem comparisonAnnulus_after_cut (cut : ℕ → ℝ)
    (Rb : ℝ) (hRb : 0 < Rb)
    (hCut : ∀ᶠ n in atTop, 3 * cut n < Rb * (1 / 48 : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ comparisonAnnulus, 3 * cut n < ‖Rb • x‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hCut
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hRb.le]
  exact (hN n hn).trans (mul_lt_mul_of_pos_left hx.1 hRb)

/-- The exact exterior gauge at the comparison sphere is the old radially
constant collar value. Both radii here are the original ones. -/
private theorem comparisonAnnulus_same_sphere_product
    (Rb scale rcut gap : ℝ) (hRb : 0 < Rb) (hScale : 0 < scale)
    (hCut : 3 * (scale * rcut) < Rb * (1 / 48 : ℝ))
    (hRadius : (3 / 4 : ℝ) < rcut) (hFar : rcut + 2 * gap < (5 / 4 : ℝ))
    (U outsideGauge : E4 → SU2)
    (clutchRead : (Metric.sphere (0 : E4) 1) → SU2)
    (hOutside : ∀ (θ : Metric.sphere (0 : E4) 1) t,
      rcut + 2 * gap ≤ t → outsideGauge (t • θ.1) = clutchRead θ) :
    ∀ θ : Metric.sphere (0 : E4) 1,
      U ((1 / 16 : ℝ) • θ.1) * outsideGauge (scale⁻¹ • (Rb • ((1 / 16 : ℝ) • θ.1))) =
        U ((1 / 16 : ℝ) • θ.1) * clutchRead θ := by
  intro θ
  have hBound : 3 * rcut < Rb * (1 / 16 : ℝ) / scale := by
    apply (lt_div_iff₀ hScale).2
    calc
      _ = 3 * (scale * rcut) := by ring
      _ < Rb * (1 / 48 : ℝ) := hCut
      _ < Rb * (1 / 16 : ℝ) := mul_lt_mul_of_pos_left (by norm_num) hRb
  have ht : rcut + 2 * gap ≤ scale⁻¹ * (Rb * (1 / 16 : ℝ)) := by
    rw [mul_comm scale⁻¹, ← div_eq_mul_inv]
    linarith
  rw [smul_smul, smul_smul, mul_assoc, hOutside θ _ ht]

/-- On the original fixed annulus the strong L³ convergence is unchanged by
using the same late representatives of the stages and the weak limit. -/
private theorem comparisonAnnulus_same_strong_l3
    (A B : ℕ → Fin 4 → E4 → V) (w Breg : Fin 4 → E4 → V)
    (hA : ∀ i, Tendsto (fun n => eLpNorm (fun x => A n i x - w i x) 3 μ) atTop (𝓝 0))
    (hB : ∀ᶠ n in atTop, ∀ i, B n i =ᵐ[(volume : Measure E4).restrict comparisonAnnulus] A n i)
    (hBreg : ∀ i, Breg i =ᵐ[(volume : Measure E4).restrict (Metric.ball (0 : E4) (1 / 8))] w i) :
    ∀ i, Tendsto (fun n => eLpNorm (fun x => B n i x - Breg i x) 3
      ((volume : Measure E4).restrict comparisonAnnulus)) atTop (𝓝 0) := by
  intro i
  let μcmp := (volume : Measure E4).restrict comparisonAnnulus
  have hcmp : μcmp ≤ μ := Measure.restrict_mono comparisonAnnulus_subset_ball le_rfl
  have hcmpReg : μcmp ≤ (volume : Measure E4).restrict (Metric.ball (0 : E4) (1 / 8)) :=
    Measure.restrict_mono comparisonAnnulus_subset_regular le_rfl
  have hReg := (hBreg i).filter_mono (ae_mono hcmpReg)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hA i)
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [hB] with n hn
    have hEq : (fun x => B n i x - Breg i x) =ᵐ[μcmp] fun x => A n i x - w i x := by
      filter_upwards [hn i, hReg] with x hx hw
      rw [hx, hw]
    rw [eLpNorm_congr_ae hEq]
    exact eLpNorm_mono_measure _ hcmp

/-- The same two actual gauge factors transport the same curvature.
This statement applies to the original weak rows by restricting their
almost-everywhere equalities to the comparison annulus. -/
private theorem comparisonAnnulus_actual_curvature
    (U ext : E4 → SU2) (Fweak Fnorm Fbase : E4 → Fin 4 → Fin 4 → V)
    (hU : ∀ᵐ x ∂((volume : Measure E4).restrict comparisonAnnulus), ∀ i j,
      Fweak x i j = actualAd (U x) (Fnorm x i j))
    (hExt : ∀ x ∈ comparisonAnnulus, ∀ i j,
      Fnorm x i j = actualAd (ext x) (Fbase x i j)) :
    ∀ᵐ x ∂((volume : Measure E4).restrict comparisonAnnulus), ∀ i j,
      Fweak x i j = actualAd (U x * ext x) (Fbase x i j) := by
  filter_upwards [hU, ae_restrict_mem (μ := (volume : Measure E4)) comparisonAnnulus_open.measurableSet]
    with x hx hm i j
  rw [hx i j, hExt x hm i j, actualAd_mul]

/-- Native affine ordered rows compose in the order of the actual comparison. -/
private theorem comparisonAnnulus_ordered_product_row
    (U ext : E4 → Matrix2) (a middle base : Fin 4 → E4 → Matrix2)
    (x : E4) (i : Fin 4)
    (hU : DifferentiableAt ℝ U x) (hExt : DifferentiableAt ℝ ext x)
    (hRowU : derivativeRow U i x = U x * middle i x - a i x * U x)
    (hRowExt : derivativeRow ext i x = ext x * base i x - middle i x * ext x) :
    derivativeRow (fun y => U y * ext y) i x =
      (U x * ext x) * base i x - a i x * (U x * ext x) := by
  have hProduct : derivativeRow (fun y => U y * ext y) i x =
      derivativeRow U i x * ext x + U x * derivativeRow ext i x :=
    matrix_fderiv_mul_apply hU hExt
  rw [hProduct, hRowU, hRowExt, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- The original late energy bound provides a prescribed, smaller positive
threshold for the very same sequence of Coulomb rows. -/
private theorem comparison_same_late_l4
    (normA E : ℕ → ℝ) (Etarget CG δ : ℝ) (hδ : 0 < δ)
    (hE : Tendsto E atTop (𝓝 Etarget))
    (hSmall : CG * Real.sqrt Etarget < δ / 2)
    (hBound : ∀ᶠ n in atTop, normA n ≤ CG * Real.sqrt (E n)) :
    ∀ᶠ n in atTop, normA n < δ := by
  have hsqrt : Tendsto (fun n => CG * Real.sqrt (E n)) atTop (𝓝 (CG * Real.sqrt Etarget)) :=
    tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hE)
  have hδ' : CG * Real.sqrt Etarget < δ := by linarith
  have hEventually := (tendsto_order.1 hsqrt).2 δ hδ'
  filter_upwards [hBound, hEventually] with n hn hn'
  exact hn.trans_lt hn'

/-- Tightening the analytical threshold preserves availability of a positive
small radius for the same original punctured energy density. -/
private theorem comparison_same_small_radius
    (fInv : E4 → ℝ) (εG CG δ : ℝ)
    (hεG : 0 < εG) (hCG : 0 < CG) (hδ : 0 < δ)
    (hInt : ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} →
      IntegrableOn fInv Q (volume : Measure E4))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} ∩ Metric.ball (0 : E4) ρ →
        0 ≤ (∫ x in Q, fInv x ∂(volume : Measure E4)) ∧
        (∫ x in Q, fInv x ∂(volume : Measure E4)) < ε) :
    ∃ Rb : ℝ, Rb ∈ Ioo 0 1 ∧
      let Kb := Metric.closedBall (0 : E4) Rb
      IntegrableOn fInv Kb (volume : Measure E4) ∧
      0 ≤ (∫ x in Kb, fInv x ∂(volume : Measure E4)) ∧
      (∫ x in Kb, fInv x ∂(volume : Measure E4)) < εG ^ 2 / 2 ∧
      CG * Real.sqrt (∫ x in Kb, fInv x ∂(volume : Measure E4)) < δ / 2 := by
  let t : ℝ := δ / (2 * CG)
  have ht : 0 < t := by dsimp [t]; positivity
  let ε : ℝ := min (εG ^ 2 / 2) (t ^ 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ, hSmall⟩ := hTail ε hε
  let Rb : ℝ := min (ρ / 2) (1 / 2)
  have hRb : 0 < Rb := lt_min (by positivity) (by norm_num)
  have hRbρ : Rb < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hRb₁ : Rb < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let K := Metric.closedBall (0 : E4) Rb
  let P := K \ ({0} : Set E4)
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hP : MeasurableSet P := hK.diff (measurableSet_singleton _)
  have hP' : P ⊆ {x : E4 | x ≠ 0} ∩ Metric.ball (0 : E4) ρ := by
    intro y hy
    exact ⟨fun h => hy.2 (mem_singleton_iff.mpr h),
      Metric.closedBall_subset_ball hRbρ hy.1⟩
  have hSame : P =ᵐ[(volume : Measure E4)] K := by
    have hne : ∀ᵐ x : E4 ∂(volume : Measure E4), x ≠ 0 := by
      apply ae_iff.2
      change (volume : Measure E4) {x : E4 | ¬ x ≠ 0} = 0
      simp
    filter_upwards [hne] with x hx
    simp only [P, Set.mem_sdiff, Set.mem_singleton_iff, hx, not_false_eq_true, and_true]
  have hMeasure : (volume : Measure E4).restrict P = (volume : Measure E4).restrict K :=
    Measure.restrict_congr_set hSame
  have hIntK : IntegrableOn fInv K (volume : Measure E4) := by
    change Integrable fInv ((volume : Measure E4).restrict K)
    rw [← hMeasure]
    exact hInt P hP (fun y hy => (hP' hy).1)
  obtain ⟨hNonneg, hE⟩ := hSmall P hP hP'
  rw [hMeasure] at hNonneg hE
  refine ⟨Rb, ⟨hRb, hRb₁⟩, hIntK, hNonneg, hE.trans_le (min_le_left _ _), ?_⟩
  have hSqrt : Real.sqrt (∫ x in K, fInv x ∂(volume : Measure E4)) < t :=
    (Real.sqrt_lt' ht).2 (hE.trans_le (min_le_right _ _))
  calc
    _ < CG * t := mul_lt_mul_of_pos_left hSqrt hCG
    _ = δ / 2 := by dsimp [t]; field_simp

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)

private def comparisonColorRead : V →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixRead
      map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
      map_smul' := fun r v => by
        ext i j
        let b := EuclideanSpace.basisFun (Fin 2) ℂ
        change ((r • ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model v) (b j)) i =
          r • ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model v) (b j)) i
        rw [_root_.smul_apply, PiLp.smul_apply] }

private def comparisonDilation (s : ℝ) : E4 →L[ℝ] E4 :=
  s • ContinuousLinearMap.id ℝ E4

private theorem comparison_composed_row (s : ℝ) {F : E4 → Matrix2} {x : E4}
    (hF : DifferentiableAt ℝ F (s • x)) (i : Fin 4) :
    derivativeRow (fun y : E4 => F (s • y)) i x = s • derivativeRow F i (s • x) := by
  have h := (hF.hasFDerivAt.comp x (comparisonDilation s).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : E4 => F (s • y)) x =
    (fderiv ℝ F (s • x)).comp (comparisonDilation s) at h
  change fderiv ℝ (fun y : E4 => F (s • y)) x (S4StereographicMetric.basis i) =
    s • fderiv ℝ F (s • x) (S4StereographicMetric.basis i)
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, comparisonDilation,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]

/-- Physical dilation of the actual exterior gauge on the same comparison
annulus, with the normalized smoothed exterior field as the middle row. -/
private theorem comparisonAnnulus_exterior_matrix_rows
    (Rb scale : ℝ) (hRb : 0 < Rb) (hScale : 0 < scale)
    (F : E4 → Matrix2) (Ainv outer normalized : Fin 4 → E4 → V)
    (hF : ContDiffOn ℝ ∞ F {x : E4 | x ≠ 0})
    (hRow : ∀ i x, x ≠ 0 → derivativeRow F i x =
      F x * matrixRead (scale • Ainv i (scale • x)) - matrixRead (outer i x) * F x)
    (hNormalized : ∀ i x, x ∈ comparisonAnnulus →
      normalized i x = Rb • (scale⁻¹ • outer i (scale⁻¹ • (Rb • x)))) :
    let ext := fun x : E4 => F (scale⁻¹ • (Rb • x))
    ContDiffOn ℝ ∞ ext comparisonAnnulus ∧
    ∀ i x, x ∈ comparisonAnnulus → derivativeRow ext i x =
      ext x * matrixRead (Rb • Ainv i (Rb • x)) - matrixRead (normalized i x) * ext x := by
  intro ext
  let s := scale⁻¹ * Rb
  have hs : 0 < s := mul_pos (inv_pos.mpr hScale) hRb
  have hext : ext = fun x => F (s • x) := funext fun x => by simp only [ext, s, smul_smul]
  have hNotZero (x : E4) (hx : x ∈ comparisonAnnulus) : s • x ≠ 0 := by
    have hx0 : x ≠ 0 := by
      intro h
      have hl := hx.1
      rw [h, norm_zero] at hl
      norm_num at hl
    exact smul_ne_zero hs.ne' hx0
  have hMap : MapsTo (fun x : E4 => s • x) comparisonAnnulus {x : E4 | x ≠ 0} := hNotZero
  have hOpen : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
  refine ⟨?_, ?_⟩
  · rw [hext]
    exact hF.comp (contDiff_id.const_smul s).contDiffOn hMap
  · intro i x hx
    have hx' := hNotZero x hx
    have hf := ((hF.contDiffAt (hOpen.mem_nhds hx')).differentiableAt (by simp))
    have hd := comparison_composed_row s hf i
    have hScaleCancel : scale * s = Rb := by
      change scale * (scale⁻¹ * Rb) = Rb
      rw [← mul_assoc, mul_inv_cancel₀ hScale.ne', one_mul]
    have hRead (r : ℝ) (v : V) : matrixRead (r • v) = r • matrixRead v :=
      comparisonColorRead.map_smul r v
    have hn : normalized i x = s • outer i (s • x) := by
      rw [hNormalized i x hx, smul_smul, smul_smul, mul_comm Rb]
    rw [hext, hd, hRow i _ hx', hn, smul_smul, hScaleCancel, hRead, hRead, hRead,
      smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm s scale, hScaleCancel]
    rw [Matrix.mul_smul]

/-- On the fixed annulus the actual comparison product is continuous and deck
equivariant before any stronger estimates for the original stage gauge. -/
private theorem comparisonAnnulus_actual_product
    {D : Type} (Odeck : D → E4 ≃ₗᵢ[ℝ] E4) (τdeck : D → SU2)
    (U outside : E4 → SU2) (Rb scale : ℝ) (hRb : 0 < Rb) (hScale : 0 < scale)
    (hU : ContinuousOn U ClosedBall)
    (hUD : ∀ d x, x ∈ ClosedBall → U (Odeck d x) = τdeck d * U x * (τdeck d)⁻¹)
    (hO : ContinuousOn (fun x => (outside x : Matrix2)) {x : E4 | x ≠ 0})
    (hOD : ∀ d x, x ≠ 0 → outside (Odeck d x) = τdeck d * outside x * (τdeck d)⁻¹) :
    let cmp := fun x : E4 => U x * outside (scale⁻¹ • (Rb • x))
    ContinuousOn (fun x => (cmp x : Matrix2)) comparisonAnnulus ∧
      ∀ d x, x ∈ comparisonAnnulus → cmp (Odeck d x) = τdeck d * cmp x * (τdeck d)⁻¹ := by
  intro cmp
  have hsub : comparisonAnnulus ⊆ ClosedBall :=
    comparisonAnnulus_subset_ball.trans Metric.ball_subset_closedBall
  have hne (x : E4) (hx : x ∈ comparisonAnnulus) : scale⁻¹ • (Rb • x) ≠ 0 := by
    apply smul_ne_zero (inv_ne_zero hScale.ne')
    apply smul_ne_zero hRb.ne'
    intro h0
    have hh := hx.1
    rw [h0, norm_zero] at hh
    norm_num at hh
  have hp : ContinuousOn (fun x : E4 => scale⁻¹ • (Rb • x)) comparisonAnnulus :=
    ((continuous_id.const_smul Rb).const_smul scale⁻¹).continuousOn
  have ho := hO.comp hp hne
  have hu := (continuous_subtype_val.comp_continuousOn (hU.mono hsub))
  refine ⟨?_, ?_⟩
  · exact hu.mul ho
  · intro d x hx
    change U (Odeck d x) * outside (scale⁻¹ • (Rb • Odeck d x)) =
      τdeck d * (U x * outside (scale⁻¹ • (Rb • x))) * (τdeck d)⁻¹
    have hcomm : scale⁻¹ • (Rb • Odeck d x) = Odeck d (scale⁻¹ • (Rb • x)) := by
      rw [map_smul, map_smul]
    rw [hUD d x (hsub hx), hcomm, hOD d _ (hne x hx)]
    group

/-- The fixed exterior gives two exact scaled rows and zero projected forcing. -/
private theorem comparisonAnnulus_normalized_exterior
    (Rb scale cut : ℝ) (hCut : 0 < cut)
    (soft joined outer : Fin 4 → E4 → V)
    (softF joinedF Finv : E4 → Fin 4 → Fin 4 → V) (outside : E4 → SU2)
    (hSoft : ∀ i x, 3 * cut ≤ ‖x‖ → soft i x = joined i x)
    (hJoined : ∀ i x, cut < ‖x‖ → joined i x = scale⁻¹ • outer i (scale⁻¹ • x))
    (hSoftF : ∀ i j x, 3 * cut < ‖x‖ → softF x i j = joinedF x i j)
    (hJoinedF : ∀ x, cut < ‖x‖ →
      (∀ i j, joinedF x i j = actualAd (outside (scale⁻¹ • x)) (Finv x i j)) ∧
      (∀ q : Fin 6, joinedF x (pairFirst q) (pairSecond q) +
        joinedF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0))
    (hNormalizedF : ∀ x i j, originalCurvature (dilatedConnection Rb soft) i j x =
      Rb ^ 2 • softF (Rb • x) i j)
    (hAfter : ∀ x ∈ comparisonAnnulus, 3 * cut < ‖Rb • x‖) :
    let F := fun x i j => originalCurvature (dilatedConnection Rb soft) i j x
    (∀ i x, x ∈ comparisonAnnulus →
      dilatedConnection Rb soft i x = Rb • (scale⁻¹ • outer i (scale⁻¹ • (Rb • x)))) ∧
    (∀ x ∈ comparisonAnnulus, ∀ i j, F x i j =
      actualAd (outside (scale⁻¹ • (Rb • x))) (Rb ^ 2 • Finv (Rb • x) i j)) ∧
    ∀ x ∈ comparisonAnnulus, ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
      F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 := by
  intro F
  have hLt (x : E4) (hx : x ∈ comparisonAnnulus) : cut < ‖Rb • x‖ := by
    have := hAfter x hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    unfold dilatedConnection
    rw [hSoft i _ (hAfter x hx).le, hJoined i _ (hLt x hx)]
  · intro x hx i j
    change originalCurvature (dilatedConnection Rb soft) i j x = _
    rw [hNormalizedF, hSoftF i j _ (hAfter x hx), (hJoinedF _ (hLt x hx)).1 i j, map_smul]
  · intro x hx q
    change originalCurvature (dilatedConnection Rb soft) _ _ x +
      originalCurvature (dilatedConnection Rb soft) _ _ x = 0
    rw [hNormalizedF, hNormalizedF, hSoftF _ _ _ (hAfter x hx),
      hSoftF _ _ _ (hAfter x hx), ← smul_add, (hJoinedF _ (hLt x hx)).2 q, smul_zero]


/-- A smaller late critical bound carries to the same weak limit through its
existing strong L³ convergence, preserving its original L⁴ representative. -/
private theorem comparison_same_weak_limit_l4
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (stage : ℕ → Fin 4 → E4 → V) (limit : Fin 4 → E4 → V)
    (stage₄ : ℕ → Fin 4 → Lp V 4 μ) (limit₄ : Fin 4 → Lp V 4 μ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hStage : ∀ n i, (stage₄ n i : E4 → V) =ᵐ[μ] stage n i)
    (hLimit : ∀ i, (limit₄ i : E4 → V) =ᵐ[μ] limit i)
    (hStrong : ∀ i, Tendsto (fun n => eLpNorm (fun x => stage n i x - limit i x) 3 μ)
      atTop (𝓝 0))
    (hBound : ∀ᶠ n in atTop, ‖stage₄ n‖ ≤ δ) : ‖limit₄‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).2
  intro i
  have hConverge : TendstoInMeasure μ (fun n => stage n i) atTop (limit i) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞) ≠ 0) (hStrong i)
  have hLpBound : ∀ᶠ n in atTop, eLpNorm (stage n i) 4 μ ≤ ENNReal.ofReal δ := by
    filter_upwards [hBound] with n hn
    rw [← eLpNorm_congr_ae (hStage n i)]
    apply (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (stage₄ n i)) hδ).2
    rw [← Lp.norm_def]
    exact (norm_le_pi_norm (stage₄ n) i).trans hn
  have hLp := eLpNorm_le_of_tendstoInMeasure hLpBound hConverge
    (fun n => (Lp.aestronglyMeasurable (stage₄ n i)).congr (hStage n i))
  rw [Lp.norm_def, eLpNorm_congr_ae (hLimit i)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp).trans_eq (ENNReal.toReal_ofReal hδ)


/-- A fixed finite family of actual affine unit balls buffers the closure of
the comparison annulus inside an annulus that remains beyond the late cut. -/
private theorem comparisonAnnulus_finite_buffered_balls :
    ∃ centers : Finset E4,
      comparisonAnnulus ⊆ ⋃ c ∈ centers, Metric.ball c ((1 / 256 : ℝ) / 8) ∧
      ∀ c ∈ centers,
        (fun y : E4 => c + (1 / 256 : ℝ) • y) '' ClosedBall ⊆
          {x : E4 | (1 / 96 : ℝ) < ‖x‖ ∧ ‖x‖ < 15 / 128} := by
  classical
  let K : Set E4 := {x : E4 | (1 / 48 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 64}
  have hClosed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hCompact : IsCompact K := (isCompact_closedBall (0 : E4) (7 / 64)).of_isClosed_subset
    hClosed (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  obtain ⟨centers, hCenters, hFinite, hCover⟩ :=
    hCompact.finite_cover_balls (by norm_num : 0 < (1 / 256 : ℝ) / 8)
  refine ⟨hFinite.toFinset, ?_, ?_⟩
  · intro x hx
    simpa only [Set.Finite.mem_toFinset] using hCover (show x ∈ K from ⟨hx.1.le, hx.2.le⟩)
  · intro c hc x hx
    have hc' : c ∈ K := hCenters (hFinite.mem_toFinset.mp hc)
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : ‖y‖ ≤ 1 := by
      simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using hy
    have hdist : ‖(c + (1 / 256 : ℝ) • y) - c‖ ≤ (1 / 256 : ℝ) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy' (by norm_num : 0 ≤ (1 / 256 : ℝ))
    have habs := (abs_norm_sub_norm_le (c + (1 / 256 : ℝ) • y) c).trans hdist
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩

open private affine_ball_pushforward from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

/-- Exact critical L⁴ norm of a local weak value in the inherited affine chart. -/
private theorem comparison_same_affine_l4 (c : E4) (r : ℝ) (hr : 0 < r)
    (f : E4 → V) (hSub : (fun x : E4 => c + r • x) '' Ball ⊆ Ball) (hf : MemLp f 4 μ) :
    let ψ := fun x : E4 => c + r • x
    let νr := (volume : Measure E4).restrict (ψ '' Ball)
    MemLp (fun y => r • f (ψ y)) 4 μ ∧
      eLpNorm (fun y => r • f (ψ y)) 4 μ = eLpNorm f 4 νr := by
  intro ψ νr
  let C : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hC : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hMp : MeasurePreserving ψ μ (C • νr) := affine_ball_pushforward c r hr
  have hRestr : MemLp f 4 νr := hf.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hScaled : MemLp f 4 (C • νr) := hRestr.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(hScaled.comp_measurePreserving hMp).const_smul r, ?_⟩
  have hs := eLpNorm_const_smul r (f ∘ ψ) 4 μ
  change eLpNorm (fun y => r • f (ψ y)) 4 μ = ‖r‖ₑ * eLpNorm (f ∘ ψ) 4 μ at hs
  rw [hs, eLpNorm_comp_measurePreserving hScaled.aestronglyMeasurable hMp,
    eLpNorm_smul_measure_of_ne_zero hC]
  have hRoot : C ^ (1 / (4 : ℝ≥0∞)).toReal = (ENNReal.ofReal r)⁻¹ := by
    have hExp : (1 / (4 : ℝ≥0∞)).toReal = (4 : ℝ)⁻¹ := by norm_num
    have hPow : C = ((ENNReal.ofReal r)⁻¹) ^ (4 : ℕ) := by
      dsimp [C]
      rw [← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr]
    rw [hExp, hPow]
    exact ENNReal.pow_rpow_inv_natCast (n := 4) (by norm_num) _
  have hEnorm : ‖r‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm, Real.norm_of_nonneg hr.le]
  rw [hRoot, hEnorm, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, one_mul]



open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  (the_same_actual_affine_connection_enters_its_trace_graph_and_curvature)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta)

private theorem comparison_closedBall_measure :
    (volume : Measure E4).restrict ClosedBall = μ := by
  apply Measure.restrict_congr_set
  have hSphere : ∀ᵐ x : E4 ∂(volume : Measure E4), x ∉ Metric.sphere (0 : E4) 1 := by
    apply ae_iff.2
    have hs := Measure.addHaar_sphere (volume : Measure E4) (0 : E4) 1
    simpa only [not_not, Set.ofPred_mem_eq] using hs
  filter_upwards [hSphere] with x hx
  apply propext
  refine ⟨fun h => ?_, fun h => Metric.ball_subset_closedBall h⟩
  by_contra hb
  apply hx
  rw [← Metric.closedBall_sdiff_ball]
  exact ⟨h, hb⟩

/-- Pull back the same whole-ball weak Coulomb rows, divergence, curvature
and critical L⁴ bound to an allowed affine unit ball. -/
private theorem comparison_same_affine_stage_local
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X) (hTrace : actualTraceGraph X tr)
    (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (U : E4 → SU2)
    (F : E4 → Fin 4 → Fin 4 → V)
    (c : E4) (r : ℝ) (hr : 0 < r)
    (hA₄ : ∀ i, (a₄ i : E4 → V) =ᵐ[μ] fun x => (a i).val.1 x)
    (hDelta : metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V))
    (hCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (a k).val.1 x) (fun j k => (a k).val.2 j x) i j =
        actualAd (U x) (F x i j)) :
    let ψ := fun x : E4 => c + r • x
    ψ '' Ball ⊆ Ball →
    ∃ (al : Fin 4 → X) (al₄ : Fin 4 → Lp V 4 μ),
      (∀ i, ((al i).val.1 : E4 → V) =ᵐ[μ] fun x => r • (a i).val.1 (ψ x)) ∧
      (∀ j i, ((al i).val.2 j : E4 → V) =ᵐ[μ] fun x => r ^ 2 • (a i).val.2 j (ψ x)) ∧
      (∀ i, (al₄ i : E4 → V) =ᵐ[μ] fun x => (al i).val.1 x) ∧
      ‖al₄‖ ≤ ‖a₄‖ ∧
      metricDelta (fun _ => 1) (fun _ => 1) (fun i => (al i).val) =ᵐ[μ] (0 : E4 → V) ∧
      ∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun k => (al k).val.1 x) (fun j k => (al k).val.2 j x) i j =
        actualAd (U (ψ x)) (r ^ 2 • F (ψ x) i j) := by
  classical
  intro ψ hψ
  let A := fun i x => (a i).val.1 x
  let J := fun j i x => (a i).val.2 j x
  let νr := (volume : Measure E4).restrict (ψ '' Ball)
  have hImage : νr ≤ μ := Measure.restrict_mono hψ le_rfl
  have hPull (P : E4 → Prop) (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, P (ψ x) :=
    (affine_ball_pushforward c r hr).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_mono hImage hP) (ENNReal.ofReal ((r ^ 4)⁻¹)))
  have hRows : OriginalNativeAffineWeakRows ClosedBall Ball A J := by
    unfold OriginalNativeAffineWeakRows
    rw [comparison_closedBall_measure]
    refine ⟨fun i => Lp.memLp (a i).val.1, fun j i => Lp.memLp ((a i).val.2 j), ?_⟩
    intro χ hχ hχcompact hχsupp j i
    have hMember : (a i).val ∈ (X : Set (Jet 2)) := (a i).property
    rw [hTrace.1] at hMember
    exact hMember χ hχ hχcompact hχsupp j
  obtain ⟨al, hA, hJ, hF⟩ := the_same_actual_affine_connection_enters_its_trace_graph_and_curvature
    ClosedBall Ball A J c r X tr (isCompact_closedBall _ _) Metric.isOpen_ball
      Metric.ball_subset_closedBall hr hψ hRows hTrace
  have hLp (i : Fin 4) := comparison_same_affine_l4 c r hr (A i) hψ ((Lp.memLp (a₄ i)).ae_eq (hA₄ i))
  let al₄ : Fin 4 → Lp V 4 μ := fun i => (hLp i).1.toLp (fun x => r • A i (ψ x))
  have hAlRead (i : Fin 4) : (al₄ i : E4 → V) =ᵐ[μ] fun x => (al i).val.1 x :=
    (hLp i).1.coeFn_toLp.trans (hA i).symm
  have hNorm : ‖al₄‖ ≤ ‖a₄‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a₄)).2
    intro i
    have hEq : (al₄ i : E4 → V) =ᵐ[μ] fun x => r • A i (ψ x) := (hLp i).1.coeFn_toLp
    have hBound : eLpNorm (al₄ i : E4 → V) 4 μ ≤ eLpNorm (a₄ i : E4 → V) 4 μ := by
      rw [eLpNorm_congr_ae hEq, (hLp i).2, eLpNorm_congr_ae (hA₄ i)]
      exact eLpNorm_mono_measure (A i) hImage
    exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top (a₄ i)) hBound).trans (norm_le_pi_norm a₄ i)
  refine ⟨al, al₄, hA, hJ, hAlRead, hNorm, ?_, ?_⟩
  · filter_upwards [hPull _ hDelta, eventually_all.2 (fun i => hJ i i)] with x hx hj
    change metricDelta (fun _ => 1) (fun _ => 1) (fun i => (al i).val) x = 0
    change metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) (ψ x) = 0 at hx
    have hFlat (v : Fin 4 → X) (y : E4) :
        metricDelta (fun _ => 1) (fun _ => 1) (fun i => (v i).val) y =
          -(∑ i : Fin 4, (v i).val.2 i y) := by
      simp [metricDelta, physicalDelta, Matrix.one_apply]
    rw [hFlat] at hx ⊢
    rw [Finset.sum_congr rfl (fun i _ => hj i), ← Finset.smul_sum]
    change -(r ^ 2 • ∑ i : Fin 4, (a i).val.2 i (ψ x)) = 0
    rw [neg_eq_zero.mp hx, smul_zero, neg_zero]
  · filter_upwards [hF, hPull _ hCurv] with x hScale hGauge i j
    rw [hScale i j, hGauge i j, map_smul]



open private same_flat_patch_has_zero_forcing_w16 from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInfinityInteriorW16
open private same_flat_patch_has_smooth_rows from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows

/-- Apply the qualified flat W¹,⁶ and smooth-row producers to the same
affine restrictions of a whole-ball stage, at one threshold common to all
centers and all stages. -/
private theorem comparison_same_smooth_local_stage
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X) (hTrace : actualTraceGraph X tr) :
    ∃ (δ E Z Q C₃ C₆ Csec : ℝ),
      0 < δ ∧ 0 < E ∧ 0 ≤ Z ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (U : E4 → SU2)
        (F : E4 → Fin 4 → Fin 4 → V) (c : E4) (r : ℝ),
        let ψ := fun x : E4 => c + r • x
        let H := fun i j x => r ^ 2 • F (ψ x) i j
        0 < r → ψ '' Ball ⊆ Ball → ‖a₄‖ ≤ δ → Measurable U →
        (∀ i, (a₄ i : E4 → V) =ᵐ[μ] fun x => (a i).val.1 x) →
        metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
        (∀ x ∈ ψ '' ClosedBall, ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
          F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
        (∀ i j, MemLp (H i j) 2 μ) →
        (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun k => (a k).val.1 x)
          (fun j k => (a k).val.2 j x) i j = actualAd (U x) (F x i j)) →
        ∃ (al : Fin 4 → X) (al₄ : Fin 4 → Lp V 4 μ) (Asmooth : Fin 4 → E4 → V),
          let O := Metric.ball (0 : E4) (3 / 16)
          let W := Metric.ball (0 : E4) (1 / 8)
          let μW := (volume : Measure E4).restrict W
          let J := fun j i => derivativeRow (Asmooth i) j
          let Fsmooth := fun x i j => curvatureRow (fun k => Asmooth k x)
            (fun l k => J l k x) i j
          ‖al₄‖ ≤ ‖a₄‖ ∧ SamePhysicalLocalW16 basis al al₄ (fun _ => 1) E Z Q C₃ C₆ Csec 0 ∧
          (∀ i, ContDiffOn ℝ ∞ (Asmooth i) O) ∧
          (∀ᵐ x ∂μW, (∀ i, Asmooth i x = r • (a i).val.1 (ψ x)) ∧
            (∀ j i, J j i x = r ^ 2 • (a i).val.2 j (ψ x)) ∧
            ∀ i j, Fsmooth x i j = actualAd (U (ψ x)) (H i j x)) ∧
          ∀ x ∈ W, (∑ i : Fin 4, J i i x) = 0 ∧
            ∀ q : Fin 6, Fsmooth x (pairFirst q) (pairSecond q) +
              Fsmooth x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 := by
  obtain ⟨δ, E, Z, Q, C₃, C₆, Csec, hδ, hE, hZ, hQ, hC₃, hC₆, hCsec, hApply⟩ :=
    same_flat_patch_has_zero_forcing_w16 basis X tr hTrace
  refine ⟨δ, E, Z, Q, C₃, C₆, Csec, hδ, hE, hZ, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro a a₄ U F c r ψ H hr hψ ha₄ hMeas hRead hDelta hAsd hF₂ hCurv
  obtain ⟨al, al₄, hAl, hJl, hAl₄, hNorm, hLocalDelta, hLocalCurv⟩ :=
    comparison_same_affine_stage_local tr hTrace a a₄ U F c r hr hRead hDelta hCurv hψ
  have hU : Measurable (U ∘ ψ) :=
    hMeas.comp (continuous_const.add (continuous_id.const_smul r)).measurable
  have hAsdLocal (x : E4) (hx : x ∈ ClosedBall) (q : Fin 6) :
      H (pairFirst q) (pairSecond q) x +
      H (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) x = 0 := by
    change r ^ 2 • F (ψ x) _ _ + r ^ 2 • F (ψ x) _ _ = 0
    rw [← smul_add, hAsd (ψ x) ⟨x, hx, rfl⟩ q, smul_zero]
  have hW16 := hApply al al₄ H (U ∘ ψ) hU (hNorm.trans ha₄) hAl₄ hLocalDelta hAsdLocal hLocalCurv
  let Fchart : Curvature 2 := fun i j => (hF₂ i j).toLp (H i j)
  have hChart (i j : Fin 4) : (Fchart i j : E4 → V) =ᵐ[μ] H i j := (hF₂ i j).coeFn_toLp
  have hAsdAE : ∀ᵐ x ∂μ, ∀ q : Fin 6, H (pairFirst q) (pairSecond q) x +
      H (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) x = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet]
      with x hx
    exact hAsdLocal x (Metric.ball_subset_closedBall hx)
  obtain ⟨Asmooth, hSmooth, hSmoothAe, hPointwise⟩ := same_flat_patch_has_smooth_rows
    basis tr al al₄ (U ∘ ψ) H Fchart r E Z Q C₃ C₆ Csec hTrace hLocalDelta hChart
      hLocalCurv hAsdAE hW16
  refine ⟨al, al₄, Asmooth, hNorm, hW16, hSmooth, ?_, hPointwise⟩
  let μW := (volume : Measure E4).restrict (Metric.ball (0 : E4) (1 / 8))
  have hμW : μW ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl
  filter_upwards [hSmoothAe, ae_mono hμW (eventually_all.2 hAl),
    ae_mono hμW (eventually_all.2 fun j => eventually_all.2 (hJl j))] with x hs ha hj
  exact ⟨fun i => (hs.1 i).trans (ha i), fun j i => (hs.2.1 j i).trans (hj j i), hs.2.2⟩


open private same_smooth_rows_have_uniform_size from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBoundsItsSameSmoothAxisGaugeRows


open private same_flat_patch_has_zero_forcing_w16 from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInfinityInteriorW16
open private same_flat_patch_has_smooth_rows from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows

/-- Apply the qualified flat W¹,⁶ and smooth-row producers to the same
affine restrictions of a whole-ball stage, at one threshold common to all
centers and all stages. -/
private theorem comparison_same_uniform_smooth_local_stage
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X) (hTrace : actualTraceGraph X tr) :
    ∃ (δ E Z Q C₃ C₆ Csec Cstage : ℝ),
      0 < δ ∧ 0 < E ∧ 0 ≤ Z ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧ 0 < Cstage ∧
      ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (U : E4 → SU2)
        (F : E4 → Fin 4 → Fin 4 → V) (c : E4) (r : ℝ),
        let ψ := fun x : E4 => c + r • x
        let H := fun i j x => r ^ 2 • F (ψ x) i j
        0 < r → ψ '' Ball ⊆ Ball → ‖a₄‖ ≤ δ → Measurable U →
        (∀ i, (a₄ i : E4 → V) =ᵐ[μ] fun x => (a i).val.1 x) →
        metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
        (∀ x ∈ ψ '' ClosedBall, ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
          F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
        (∀ i j, MemLp (H i j) 2 μ) →
        (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun k => (a k).val.1 x)
          (fun j k => (a k).val.2 j x) i j = actualAd (U x) (F x i j)) →
        ∃ (al : Fin 4 → X) (al₄ : Fin 4 → Lp V 4 μ) (Asmooth : Fin 4 → E4 → V),
          let O := Metric.ball (0 : E4) (3 / 16)
          let W := Metric.ball (0 : E4) (1 / 8)
          let μW := (volume : Measure E4).restrict W
          let J := fun j i => derivativeRow (Asmooth i) j
          let Fsmooth := fun x i j => curvatureRow (fun k => Asmooth k x)
            (fun l k => J l k x) i j
          ‖al₄‖ ≤ ‖a₄‖ ∧ SamePhysicalLocalW16 basis al al₄ (fun _ => 1) E Z Q C₃ C₆ Csec 0 ∧
          (∀ i, ContDiffOn ℝ ∞ (Asmooth i) O) ∧
          (∀ i x, x ∈ W → ‖Asmooth i x‖ ≤ Cstage) ∧
          (∀ j i, MemLp (J j i) 6 μW ∧ (eLpNorm (J j i) 6 μW).toReal ≤ Cstage) ∧
          (∀ᵐ x ∂μW, (∀ i, Asmooth i x = r • (a i).val.1 (ψ x)) ∧
            (∀ j i, J j i x = r ^ 2 • (a i).val.2 j (ψ x)) ∧
            ∀ i j, Fsmooth x i j = actualAd (U (ψ x)) (H i j x)) ∧
          ∀ x ∈ W, (∑ i : Fin 4, J i i x) = 0 ∧
            ∀ q : Fin 6, Fsmooth x (pairFirst q) (pairSecond q) +
              Fsmooth x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 := by
  obtain ⟨δ, E, Z, Q, C₃, C₆, Csec, hδ, hE, hZ, hQ, hC₃, hC₆, hCsec, hApply⟩ :=
    same_flat_patch_has_zero_forcing_w16 basis X tr hTrace
  obtain ⟨Csup, hCsup, hBounds⟩ :=
    same_smooth_rows_have_uniform_size (X := X) basis E Z Q C₃ C₆ Csec hE hZ hQ hC₃ hC₆ hCsec
  let Cstage := Csup * (δ + δ ^ 2)
  have hCstage : 0 < Cstage := by dsimp [Cstage]; positivity
  refine ⟨δ, E, Z, Q, C₃, C₆, Csec, Cstage, hδ, hE, hZ, hQ, hC₃, hC₆, hCsec, hCstage, ?_⟩
  intro a a₄ U F c r ψ H hr hψ ha₄ hMeas hRead hDelta hAsd hF₂ hCurv
  obtain ⟨al, al₄, hAl, hJl, hAl₄, hNorm, hLocalDelta, hLocalCurv⟩ :=
    comparison_same_affine_stage_local tr hTrace a a₄ U F c r hr hRead hDelta hCurv hψ
  have hU : Measurable (U ∘ ψ) :=
    hMeas.comp (continuous_const.add (continuous_id.const_smul r)).measurable
  have hAsdLocal (x : E4) (hx : x ∈ ClosedBall) (q : Fin 6) :
      H (pairFirst q) (pairSecond q) x +
      H (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) x = 0 := by
    change r ^ 2 • F (ψ x) _ _ + r ^ 2 • F (ψ x) _ _ = 0
    rw [← smul_add, hAsd (ψ x) ⟨x, hx, rfl⟩ q, smul_zero]
  have hW16 := hApply al al₄ H (U ∘ ψ) hU (hNorm.trans ha₄) hAl₄ hLocalDelta hAsdLocal hLocalCurv
  let Fchart : Curvature 2 := fun i j => (hF₂ i j).toLp (H i j)
  have hChart (i j : Fin 4) : (Fchart i j : E4 → V) =ᵐ[μ] H i j := (hF₂ i j).coeFn_toLp
  have hAsdAE : ∀ᵐ x ∂μ, ∀ q : Fin 6, H (pairFirst q) (pairSecond q) x +
      H (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) x = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet]
      with x hx
    exact hAsdLocal x (Metric.ball_subset_closedBall hx)
  obtain ⟨Asmooth, hSmooth, hSmoothAe, hPointwise⟩ := same_flat_patch_has_smooth_rows
    basis tr al al₄ (U ∘ ψ) H Fchart r E Z Q C₃ C₆ Csec hTrace hLocalDelta hChart
      hLocalCurv hAsdAE hW16
  have hLocalBound := hBounds al al₄ Asmooth hW16 hSmooth
    (hSmoothAe.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hUpper : Csup * (‖al₄‖ + ‖al₄‖ ^ 2) ≤ Cstage := by
    have hh := hNorm.trans ha₄
    dsimp [Cstage]
    gcongr
  refine ⟨al, al₄, Asmooth, hNorm, hW16, hSmooth,
    fun i x hx => (hLocalBound.1 i x hx).trans hUpper,
    fun j i => ⟨(hLocalBound.2 j i).1, (hLocalBound.2 j i).2.trans hUpper⟩, ?_, hPointwise⟩
  let μW := (volume : Measure E4).restrict (Metric.ball (0 : E4) (1 / 8))
  have hμW : μW ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl
  filter_upwards [hSmoothAe, ae_mono hμW (eventually_all.2 hAl),
    ae_mono hμW (eventually_all.2 fun j => eventually_all.2 (hJl j))] with x hs ha hj
  exact ⟨fun i => (hs.1 i).trans (ha i), fun j i => (hs.2.1 j i).trans (hj j i), hs.2.2⟩



open private affine_ball_pushforward from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

/-- The inverse physical affine chart returns the exact same stage value and
first derivative almost everywhere on the original ambient window. -/
private theorem comparison_same_affine_stage_back_to_physical
    (c : E4) (r : ℝ) (hr : 0 < r) (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (loc : Fin 4 → E4 → V)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (loc i) W) :
    let ψ := fun y : E4 => c + r • y
    (∀ᵐ y ∂(volume : Measure E4).restrict W,
      (∀ i, loc i y = r • A i (ψ y)) ∧
      ∀ j i, derivativeRow (loc i) j y = r ^ 2 • J j i (ψ y)) →
    let O := ψ '' W
    let P := fun i (x : E4) => r⁻¹ • loc i (r⁻¹ • (x - c))
    IsOpen O ∧
    (∀ i, ContDiffOn ℝ ∞ (P i) O) ∧
    ∀ᵐ x ∂(volume : Measure E4).restrict O,
      (∀ i, P i x = A i x) ∧ ∀ j i, derivativeRow (P i) j x = J j i x := by
  intro ψ hRead O P
  let invψ := fun x : E4 => r⁻¹ • (x - c)
  have hInv (y : E4) : invψ (ψ y) = y := by
    change r⁻¹ • (c + r • y - c) = y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let e : E4 ≃ₜ E4 := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)
  have hEmb : MeasurableEmbedding ψ := e.measurableEmbedding
  have hO : IsOpen O := e.isOpenMap W hW
  have hMapTo : MapsTo invψ O W := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hInv]
    exact hy
  have hInvSmooth : ContDiff ℝ ∞ invψ := (contDiff_id.sub contDiff_const).const_smul r⁻¹
  refine ⟨hO, fun i => (((hSmooth i).comp hInvSmooth.contDiffOn hMapTo).const_smul r⁻¹), ?_⟩
  let C : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hPushBall : Measure.map ψ μ = C • (volume : Measure E4).restrict (ψ '' Ball) :=
    (affine_ball_pushforward c r hr).map_eq
  have hPushW : Measure.map ψ ((volume : Measure E4).restrict W) =
      C • (volume : Measure E4).restrict O := by
    calc
      _ = Measure.map ψ (μ.restrict W) := by rw [show μ.restrict W = volume.restrict W from
        Measure.restrict_restrict_of_subset hWB]
      _ = (Measure.map ψ μ).restrict O := by
        rw [hEmb.restrict_map, show ψ ⁻¹' O = W from Set.preimage_image_eq _ hEmb.injective]
      _ = _ := by
        rw [hPushBall, Measure.restrict_smul, Measure.restrict_restrict_of_subset (Set.image_mono hWB)]
  have hLocalDeriv (y : E4) (hy : y ∈ W) (i j : Fin 4) :
      derivativeRow (P i) j (ψ y) = (r⁻¹ * r⁻¹) • derivativeRow (loc i) j y := by
    have hLocD := (hSmooth i).contDiffAt (hW.mem_nhds hy) |>.differentiableAt (by simp)
    have hInvD : HasFDerivAt invψ (comparisonDilation r⁻¹) (ψ y) :=
      (hasFDerivAt_id (ψ y)).sub_const c |>.const_smul r⁻¹
    have hd := hLocD.hasFDerivAt
    rw [← hInv y] at hd
    have hdP := ((hd.comp (ψ y) hInvD).const_smul r⁻¹).fderiv
    change fderiv ℝ (P i) (ψ y) =
      r⁻¹ • ((fderiv ℝ (loc i) (invψ (ψ y))).comp (comparisonDilation r⁻¹)) at hdP
    change fderiv ℝ (P i) (ψ y) (S4StereographicMetric.basis j) =
      (r⁻¹ * r⁻¹) • fderiv ℝ (loc i) y (S4StereographicMetric.basis j)
    rw [hdP, hInv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, comparisonDilation,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
  suffices hp : ∀ᵐ x ∂(Measure.map ψ ((volume : Measure E4).restrict W)),
      (∀ i, P i x = A i x) ∧ ∀ j i, derivativeRow (P i) j x = J j i x by
    rw [hPushW] at hp
    have hC : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    exact hp.filter_mono (Measure.AbsolutelyContinuous.smul_right .rfl hC).ae_le
  apply hEmb.ae_map_iff.2
  filter_upwards [hRead, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet]
    with y hY hy
  refine ⟨?_, ?_⟩
  · intro i
    change r⁻¹ • loc i (invψ (ψ y)) = A i (ψ y)
    rw [hInv, hY.1 i, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · intro j i
    rw [hLocalDeriv y hy i j, hY.2 j i, smul_smul]
    rw [show r⁻¹ * r⁻¹ * r ^ 2 = 1 by field_simp, one_smul]



/-- The same local L⁶ row controls its physical image with the exact
inverse-volume factor of the fixed affine chart. -/
private theorem comparison_same_physical_l6_from_affine
    (f : E4 → V) (ψ : E4 → E4) (hψ : MeasurableEmbedding ψ)
    (μlocal μphysical : Measure E4) (k : ℝ≥0∞) (hk : k ≠ 0) (hkTop : k ≠ ⊤)
    (hMap : Measure.map ψ μlocal = k • μphysical)
    (hLocal : MemLp (f ∘ ψ) 6 μlocal) :
    MemLp f 6 μphysical ∧
      eLpNorm f 6 μphysical = k⁻¹ ^ (1 / (6 : ℝ≥0∞)).toReal * eLpNorm (f ∘ ψ) 6 μlocal := by
  have hUndo : k⁻¹ • (k • μphysical) = μphysical := by
    rw [smul_smul, ENNReal.inv_mul_cancel hk hkTop, one_smul]
  have hMapLp : MemLp f 6 (Measure.map ψ μlocal) := hψ.memLp_map_measure_iff.2 hLocal
  have hMem := hMapLp.smul_measure (ENNReal.inv_ne_top.mpr hk)
  rw [hMap, hUndo] at hMem
  refine ⟨hMem, ?_⟩
  calc
    eLpNorm f 6 μphysical = eLpNorm f 6 (k⁻¹ • (k • μphysical)) := by rw [hUndo]
    _ = _ := by
      have hComp : eLpNorm f 6 (Measure.map ψ μlocal) = eLpNorm (f ∘ ψ) 6 μlocal :=
        hψ.eLpNorm_map_measure
      rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hkTop), ← hMap,
        hComp, smul_eq_mul]

/-- Exact physical L∞ and L⁶ estimates after inverse affine transport of
the originally chosen smooth row. -/
private theorem comparison_same_physical_norms_of_affine
    (c : E4) (r : ℝ) (hr : 0 < r) (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball)
    (loc : Fin 4 → E4 → V) (L₀ L₆ : ℝ)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (loc i) W)
    (hSup : ∀ i y, y ∈ W → ‖loc i y‖ ≤ L₀)
    (hL6 : ∀ j i, MemLp (derivativeRow (loc i) j) 6 ((volume : Measure E4).restrict W) ∧
      (eLpNorm (derivativeRow (loc i) j) 6 ((volume : Measure E4).restrict W)).toReal ≤ L₆) :
    let ψ := fun y : E4 => c + r • y
    let O := ψ '' W
    let P := fun i (x : E4) => r⁻¹ • loc i (r⁻¹ • (x - c))
    let k : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)
    let c₆ := (k⁻¹ ^ (1 / (6 : ℝ≥0∞)).toReal).toReal * (r⁻¹ * r⁻¹ * L₆)
    (∀ i x, x ∈ O → ‖P i x‖ ≤ r⁻¹ * L₀) ∧
    ∀ j i, MemLp (derivativeRow (P i) j) 6 ((volume : Measure E4).restrict O) ∧
      (eLpNorm (derivativeRow (P i) j) 6 ((volume : Measure E4).restrict O)).toReal ≤ c₆ := by
  intro ψ O P k c₆
  let invψ := fun x : E4 => r⁻¹ • (x - c)
  have hInv (y : E4) : invψ (ψ y) = y := by
    change r⁻¹ • (c + r • y - c) = y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hEmb : MeasurableEmbedding ψ :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)).measurableEmbedding
  have hPushBall : Measure.map ψ μ = k • (volume : Measure E4).restrict (ψ '' Ball) :=
    (affine_ball_pushforward c r hr).map_eq
  have hPushW : Measure.map ψ ((volume : Measure E4).restrict W) =
      k • (volume : Measure E4).restrict O := by
    calc
      _ = Measure.map ψ (μ.restrict W) := by rw [show μ.restrict W = volume.restrict W from
        Measure.restrict_restrict_of_subset hWB]
      _ = (Measure.map ψ μ).restrict O := by
        rw [hEmb.restrict_map, show ψ ⁻¹' O = W from Set.preimage_image_eq _ hEmb.injective]
      _ = _ := by
        rw [hPushBall, Measure.restrict_smul, Measure.restrict_restrict_of_subset (Set.image_mono hWB)]
  have hLocalDeriv (y : E4) (hy : y ∈ W) (i j : Fin 4) :
      derivativeRow (P i) j (ψ y) = (r⁻¹ * r⁻¹) • derivativeRow (loc i) j y := by
    have hLocD := (hSmooth i).contDiffAt (hW.mem_nhds hy) |>.differentiableAt (by simp)
    have hInvD : HasFDerivAt invψ (comparisonDilation r⁻¹) (ψ y) :=
      (hasFDerivAt_id (ψ y)).sub_const c |>.const_smul r⁻¹
    have hd := hLocD.hasFDerivAt
    rw [← hInv y] at hd
    have hdP := ((hd.comp (ψ y) hInvD).const_smul r⁻¹).fderiv
    change fderiv ℝ (P i) (ψ y) =
      r⁻¹ • ((fderiv ℝ (loc i) (invψ (ψ y))).comp (comparisonDilation r⁻¹)) at hdP
    change fderiv ℝ (P i) (ψ y) (S4StereographicMetric.basis j) =
      (r⁻¹ * r⁻¹) • fderiv ℝ (loc i) y (S4StereographicMetric.basis j)
    rw [hdP, hInv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, comparisonDilation,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
  refine ⟨?_, ?_⟩
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change ‖r⁻¹ • loc i (invψ (ψ y))‖ ≤ r⁻¹ * L₀
    rw [hInv, norm_smul, Real.norm_of_nonneg hrinv.le]
    exact mul_le_mul_of_nonneg_left (hSup i y hy) hrinv.le
  · intro j i
    let f := derivativeRow (P i) j
    let f₀ := derivativeRow (loc i) j
    let μloc := (volume : Measure E4).restrict W
    let μphys := (volume : Measure E4).restrict O
    have hSame : f ∘ ψ =ᵐ[μloc] (r⁻¹ * r⁻¹) • f₀ :=
      (ae_restrict_mem hW.measurableSet).mono fun y hy => hLocalDeriv y hy i j
    have hLocal : MemLp (f ∘ ψ) 6 μloc := ((hL6 j i).1.const_smul _).ae_eq hSame.symm
    have hk : k ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    obtain ⟨hMem, hEq⟩ :=
      comparison_same_physical_l6_from_affine f ψ hEmb μloc μphys k hk ENNReal.ofReal_ne_top hPushW hLocal
    refine ⟨hMem, ?_⟩
    change (eLpNorm f 6 μphys).toReal ≤ c₆
    have hScale := eLpNorm_const_smul (r⁻¹ * r⁻¹) f₀ 6 μloc
    rw [hEq, eLpNorm_congr_ae hSame, hScale, ENNReal.toReal_mul,
      ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (mul_nonneg hrinv.le hrinv.le)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hL6 j i).2 (mul_nonneg hrinv.le hrinv.le)) ENNReal.toReal_nonneg



/-- The same weak stage jets determine a unique smooth representative on the
overlaps and hence a smooth representative on the whole covered annulus. -/
private theorem comparison_same_local_rows_glue
    {ι : Type} [Countable ι] (W : ι → Set E4) (hOpen : ∀ c, IsOpen (W c))
    (hCover : comparisonAnnulus ⊆ ⋃ c, W c)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (localA : ι → Fin 4 → E4 → V)
    (hSmooth : ∀ c i, ContDiffOn ℝ ∞ (localA c i) (W c))
    (hRead : ∀ c, ∀ᵐ x ∂(volume : Measure E4).restrict (W c),
      (∀ i, localA c i x = A i x) ∧ (∀ j i, derivativeRow (localA c i) j x = J j i x)) :
    ∃ B : Fin 4 → E4 → V,
      (∀ i, ContDiffOn ℝ ∞ (B i) comparisonAnnulus) ∧
      (∀ c i, EqOn (B i) (localA c i) (W c)) ∧
      (∀ c j i, EqOn (derivativeRow (B i) j) (derivativeRow (localA c i) j) (W c)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
        (∀ i, B i x = A i x) ∧ (∀ j i, derivativeRow (B i) j x = J j i x) := by
  classical
  have hOn (c d : ι) (i : Fin 4) : EqOn (localA c i) (localA d i) (W c ∩ W d) := by
    have hLeft : (volume : Measure E4).restrict (W c ∩ W d) ≤ volume.restrict (W c) :=
      Measure.restrict_mono inter_subset_left le_rfl
    have hRight : (volume : Measure E4).restrict (W c ∩ W d) ≤ volume.restrict (W d) :=
      Measure.restrict_mono inter_subset_right le_rfl
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) ?_ ((hOpen c).inter (hOpen d))
      ((hSmooth c i).continuousOn.mono inter_subset_left) ((hSmooth d i).continuousOn.mono inter_subset_right)
    filter_upwards [ae_mono hLeft (hRead c), ae_mono hRight (hRead d)] with x hc hd
    exact (hc.1 i).trans (hd.1 i).symm
  let B (i : Fin 4) (x : E4) : V :=
    if h : ∃ c, x ∈ W c then localA h.choose i x else A i x
  have hB (c : ι) (i : Fin 4) : EqOn (B i) (localA c i) (W c) := by
    intro x hx
    have hEx : ∃ d, x ∈ W d := ⟨c, hx⟩
    rw [show B i x = localA hEx.choose i x by simp only [B, dite_eq_left hEx]]
    exact hOn hEx.choose c i ⟨hEx.choose_spec, hx⟩
  have hJ (c : ι) (j i : Fin 4) :
      EqOn (derivativeRow (B i) j) (derivativeRow (localA c i) j) (W c) := by
    intro x hx
    have hMem : ∀ᶠ y in 𝓝 x, y ∈ W c := (hOpen c).mem_nhds hx
    have hE : B i =ᶠ[𝓝 x] localA c i := hMem.mono fun _ hy => hB c i hy
    change fderiv ℝ (B i) x (S4StereographicMetric.basis j) =
      fderiv ℝ (localA c i) x (S4StereographicMetric.basis j)
    rw [hE.fderiv_eq]
  refine ⟨B, ?_, hB, hJ, ?_⟩
  · intro i
    exact ((contDiffOn_iUnion_iff_of_isOpen hOpen).2
      (fun c => (hSmooth c i).congr (hB c i))).mono hCover
  · have hReadUnion : ∀ᵐ x ∂(volume : Measure E4).restrict (⋃ c, W c),
        (∀ i, B i x = A i x) ∧ (∀ j i, derivativeRow (B i) j x = J j i x) := by
      apply (ae_restrict_iUnion_iff _ _).2
      intro c
      filter_upwards [hRead c, ae_restrict_mem (μ := (volume : Measure E4)) (hOpen c).measurableSet]
        with x hx hw
      exact ⟨fun i => (hB c i hw).trans (hx.1 i), fun j i => (hJ c j i hw).trans (hx.2 j i)⟩
    exact ae_mono (Measure.restrict_mono hCover le_rfl) hReadUnion

private theorem comparison_continuous_derivative_row
    {W : Set E4} (hW : IsOpen W) (f : E4 → V) (hf : ContDiffOn ℝ ∞ f W) (j : Fin 4) :
    ContinuousOn (derivativeRow f j) W := by
  have hD : ContinuousOn (fderiv ℝ f) W :=
    (hf.fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn
  change ContinuousOn (fun x => fderiv ℝ f x (S4StereographicMetric.basis j)) W
  exact hD.clm_apply continuousOn_const

private theorem comparison_continuous_curvature_row
    {W : Set E4} (hW : IsOpen W) (B : Fin 4 → E4 → V)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) W) (i j : Fin 4) :
    ContinuousOn (fun x => curvatureRow (fun k => B k x)
      (fun l k => derivativeRow (B k) l x) i j) W := by
  have hJ (l k : Fin 4) : ContinuousOn (derivativeRow (B k) l) W :=
    comparison_continuous_derivative_row hW (B k) (hB k) l
  have hb : ContinuousOn (fun x => bracket (B i x) (B j x)) W :=
    (bracket.continuous.comp_continuousOn (hB i).continuousOn).clm_apply (hB j).continuousOn
  exact ((hJ i j).sub (hJ j i)).add hb

private theorem comparison_adjoint_continuous
    {W : Set E4} (u : E4 → SU2) (f : E4 → V)
    (hu : ContinuousOn u W) (hf : ContinuousOn f W) :
    ContinuousOn (fun y => actualAd (u y) (f y)) W := by
  let action : SU2 × V → V := fun p => actualAd p.1 p.2
  let arg : E4 → SU2 × V := fun y => (u y, f y)
  have ha : Continuous action := the_actual_gauge_adjoint_action_is_jointly_continuous
  have hg : ContinuousOn arg W := hu.prodMk hf
  change ContinuousOn (action ∘ arg) W
  exact ha.comp_continuousOn hg

private theorem comparison_curvature_respects_same_rows
    (A B : Fin 4 → V) (J K : Fin 4 → Fin 4 → V)
    (hA : ∀ i, B i = A i) (hJ : ∀ j i, K j i = J j i) (i j : Fin 4) :
    curvatureRow B K i j = curvatureRow A J i j :=
  congrArg₂ (fun a t => curvatureRow a t i j) (funext hA) (funext fun l => funext (hJ l))

private theorem comparison_same_pointwise_curvature
    {W : Set E4} (hW : IsOpen W) (B A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (Fbase : E4 → Fin 4 → Fin 4 → V) (cmp : E4 → SU2)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) W)
    (hCmp : ContinuousOn cmp W)
    (hBase : ∀ i j, ContinuousOn (fun x => Fbase x i j) W)
    (hRead : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      (∀ i, B i x = A i x) ∧ ∀ j i, derivativeRow (B i) j x = J j i x)
    (hWeak : ∀ᵐ x ∂(volume : Measure E4).restrict W, ∀ i j,
      curvatureRow (fun k => A k x) (fun l k => J l k x) i j = actualAd (cmp x) (Fbase x i j)) :
    ∀ x ∈ W, ∀ i j,
      curvatureRow (fun k => B k x) (fun l k => derivativeRow (B k) l x) i j =
        actualAd (cmp x) (Fbase x i j) := by
  intro x hx i j
  let F₁ : E4 → V := fun y =>
    curvatureRow (fun k => B k y) (fun l k => derivativeRow (B k) l y) i j
  let F₂ : E4 → V := fun y => actualAd (cmp y) (Fbase y i j)
  have hLeft : ContinuousOn F₁ W := comparison_continuous_curvature_row hW B hB i j
  have hRight : ContinuousOn F₂ W := comparison_adjoint_continuous cmp (fun y => Fbase y i j) hCmp (hBase i j)
  have hSame : F₁ =ᵐ[(volume : Measure E4).restrict W] F₂ := by
    filter_upwards [hRead, hWeak] with y hr hw
    have hEq := comparison_curvature_respects_same_rows (fun k => A k y) (fun k => B k y)
      (fun l k => J l k y) (fun l k => derivativeRow (B k) l y) hr.1 hr.2 i j
    exact hEq.trans (hw i j)
  have heq : Set.EqOn F₁ F₂ W :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hSame hW hLeft hRight
  exact heq hx

private theorem comparison_same_pointwise_divergence
    {W : Set E4} (hW : IsOpen W) (B : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) W)
    (hRead : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      ∀ j i, derivativeRow (B i) j x = J j i x)
    (hDiv : ∀ᵐ x ∂(volume : Measure E4).restrict W, (∑ k : Fin 4, J k k x) = 0) :
    ∀ x ∈ W, (∑ k : Fin 4, derivativeRow (B k) k x) = 0 := by
  let D : E4 → V := fun x => ∑ k : Fin 4, derivativeRow (B k) k x
  have hD : ContinuousOn D W :=
    continuousOn_finsetSum _ (fun k _ => comparison_continuous_derivative_row hW (B k) (hB k) k)
  have hAe : D =ᵐ[(volume : Measure E4).restrict W] (fun _ => 0) := by
    filter_upwards [hRead, hDiv] with y hj hd
    change (∑ k : Fin 4, derivativeRow (B k) k y) = 0
    exact (Finset.sum_congr rfl fun k _ => hj k k).trans hd
  exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hAe hW hD continuousOn_const



/-- Finite gluing preserves the actual L⁶ row with an explicit bound by the
sum of the same local row norms. -/
private theorem comparison_same_finite_cover_l6
    {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y]
    (W : ι → Set E4) (hW : ∀ c, MeasurableSet (W c))
    (hCover : comparisonAnnulus ⊆ ⋃ c, W c)
    (f : E4 → Y)
    (hMeas : AEStronglyMeasurable f ((volume : Measure E4).restrict comparisonAnnulus))
    (hLoc : ∀ i, MemLp f 6 ((volume : Measure E4).restrict (W i))) :
    let μcmp := (volume : Measure E4).restrict comparisonAnnulus
    MemLp f 6 μcmp ∧ eLpNorm f 6 μcmp ≤
      ∑ i, eLpNorm f 6 ((volume : Measure E4).restrict (W i)) := by
  classical
  intro μcmp
  let g : ι → E4 → ℝ := fun i => (W i).indicator (fun x => ‖f x‖)
  have hg (i : ι) : MemLp (g i) 6 (volume : Measure E4) :=
    (memLp_indicator_iff_restrict (hW i)).2 (hLoc i).norm
  have hgSum : MemLp (∑ i, g i) 6 (volume : Measure E4) :=
    memLp_finsetSum' Finset.univ (fun i _ => hg i)
  have hDom : ∀ᵐ x ∂μcmp, ‖f x‖ ≤ (∑ i, g i) x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) comparisonAnnulus_open.measurableSet]
      with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCover hx)
    rw [Finset.sum_apply, ← Set.indicator_of_mem hi (fun x => ‖f x‖)]
    exact Finset.single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) (Finset.mem_univ i)
  have hμ : μcmp ≤ (volume : Measure E4) := Measure.restrict_le_self
  refine ⟨(hgSum.mono_measure hμ).mono' hMeas hDom, ?_⟩
  have hGNorm (i : ι) : eLpNorm (g i) 6 (volume : Measure E4) =
      eLpNorm f 6 ((volume : Measure E4).restrict (W i)) := by
    change eLpNorm ((W i).indicator (fun x => ‖f x‖)) 6 volume = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hW i), eLpNorm_norm f (hLoc i).aestronglyMeasurable]
  calc
    eLpNorm f 6 μcmp ≤ eLpNorm (∑ i, g i) 6 μcmp := eLpNorm_mono_ae_real hMeas hDom
    _ ≤ eLpNorm (∑ i, g i) 6 (volume : Measure E4) := eLpNorm_mono_measure _ hμ
    _ ≤ ∑ i, eLpNorm (g i) 6 (volume : Measure E4) := eLpNorm_sum_le (by norm_num)
    _ = _ := Finset.sum_congr rfl (fun i _ => hGNorm i)


/-- Retain exactly the weak value and derivative in the smooth representative
over the same finite windows, while summing their physical L⁶ bounds. -/
private theorem comparison_same_finite_physical_stage
    {ι : Type} [Fintype ι]
    (W : ι → Set E4) (hOpen : ∀ c, IsOpen (W c))
    (hCover : comparisonAnnulus ⊆ ⋃ c, W c)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (localA : ι → Fin 4 → E4 → V) (C₀ : ℝ) (C₆ : ι → ℝ)
    (hSmooth : ∀ c i, ContDiffOn ℝ ∞ (localA c i) (W c))
    (hRead : ∀ c, ∀ᵐ x ∂(volume : Measure E4).restrict (W c),
      (∀ i, localA c i x = A i x) ∧ (∀ j i, derivativeRow (localA c i) j x = J j i x))
    (hC₀ : ∀ c i x, x ∈ W c → ‖localA c i x‖ ≤ C₀)
    (hC₆ : ∀ c j i, MemLp (derivativeRow (localA c i) j) 6 ((volume : Measure E4).restrict (W c)) ∧
      (eLpNorm (derivativeRow (localA c i) j) 6 ((volume : Measure E4).restrict (W c))).toReal ≤ C₆ c) :
    ∃ B : Fin 4 → E4 → V,
      (∀ i, ContDiffOn ℝ ∞ (B i) comparisonAnnulus) ∧
      (∀ i x, x ∈ comparisonAnnulus → ‖B i x‖ ≤ C₀) ∧
      (∀ j i, MemLp (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus) ∧
        (eLpNorm (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus)).toReal ≤
          ∑ c, C₆ c) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
        (∀ i, B i x = A i x) ∧ ∀ j i, derivativeRow (B i) j x = J j i x := by
  classical
  obtain ⟨B, hB, hValue, hJets, hAe⟩ :=
    comparison_same_local_rows_glue W hOpen hCover A J localA hSmooth hRead
  refine ⟨B, hB, ?_, ?_, hAe⟩
  · intro i x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hCover hx)
    rw [hValue c i hc]
    exact hC₀ c i x hc
  · intro j i
    let f := derivativeRow (B i) j
    let μw := fun c => (volume : Measure E4).restrict (W c)
    let μo := (volume : Measure E4).restrict comparisonAnnulus
    have hEq (c : ι) : f =ᵐ[μw c] derivativeRow (localA c i) j :=
      (ae_restrict_mem ((hOpen c).measurableSet)).mono fun _ hx => hJets c j i hx
    have hMem (c : ι) : MemLp f 6 (μw c) := (hC₆ c j i).1.ae_eq (hEq c).symm
    have hMemOn : AEStronglyMeasurable f μo :=
      (comparison_continuous_derivative_row comparisonAnnulus_open (B i) (hB i) j).aestronglyMeasurable
        comparisonAnnulus_open.measurableSet
    obtain ⟨hLp, hSum⟩ := comparison_same_finite_cover_l6 W
      (fun c => (hOpen c).measurableSet) hCover f hMemOn hMem
    have hFinite : (∑ c, eLpNorm f 6 (μw c)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 (fun c _ => (hMem c).eLpNorm_ne_top)
    refine ⟨hLp, (ENNReal.toReal_mono hFinite hSum).trans ?_⟩
    rw [ENNReal.toReal_sum (fun c _ => (hMem c).eLpNorm_ne_top)]
    apply Finset.sum_le_sum
    intro c _
    rw [eLpNorm_congr_ae (hEq c)]
    exact (hC₆ c j i).2

private theorem comparison_memLp_on_affine_unit_ball (f : E4 → V)
    (hf : ContinuousOn f ClosedBall) : MemLp f 2 μ := by
  have hCompact : IsCompact (f '' ClosedBall) :=
    (isCompact_closedBall (0 : E4) 1).image_of_continuousOn hf
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hCompact.isBounded
  have hMeas : AEStronglyMeasurable f μ :=
    (hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  refine MemLp.of_bound hMeas C ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet]
    with x hx
  have h : f x ∈ Metric.closedBall (0 : V) C := hC ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

private def comparisonBufferedAnnulus : Set E4 := {x | (1 / 96 : ℝ) < ‖x‖ ∧ ‖x‖ < 15 / 128}

/-- Use one actual fixed cover and the same stage's flat zero-forcing
producer, then glue the identical weak rows in the physical coordinates. -/
private theorem comparison_same_stage_on_fixed_annulus
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (tr : BoundaryTrace 2 X) (hTrace : actualTraceGraph X tr) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (U : E4 → SU2)
        (F : E4 → Fin 4 → Fin 4 → V),
        ‖a₄‖ ≤ δ → Measurable U →
        (∀ i, (a₄ i : E4 → V) =ᵐ[μ] fun x => (a i).val.1 x) →
        metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) →
        (∀ i j, ContinuousOn (fun x => F x i j) comparisonBufferedAnnulus) →
        (∀ x ∈ comparisonBufferedAnnulus, ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
          F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
        (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun k => (a k).val.1 x)
          (fun j k => (a k).val.2 j x) i j = actualAd (U x) (F x i j)) →
        ∃ B : Fin 4 → E4 → V,
          (∀ i, ContDiffOn ℝ ∞ (B i) comparisonAnnulus) ∧
          (∀ i x, x ∈ comparisonAnnulus → ‖B i x‖ ≤ C) ∧
          (∀ j i, MemLp (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus) ∧
            (eLpNorm (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus)).toReal ≤ C) ∧
          ∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
            (∀ i, B i x = (a i).val.1 x) ∧
            ∀ j i, derivativeRow (B i) j x = (a i).val.2 j x := by
  classical
  obtain ⟨δ, _, _, _, _, _, _, Cstage, hδ, _, _, _, _, _, _, _, hApply⟩ :=
    comparison_same_uniform_smooth_local_stage basis tr hTrace
  obtain ⟨centers, hCover, hBuffered⟩ := comparisonAnnulus_finite_buffered_balls
  let ι := {c : E4 // c ∈ centers}
  let r : ℝ := 1 / 256
  have hr : 0 < r := by norm_num [r]
  let W := Metric.ball (0 : E4) (1 / 8)
  have hW : IsOpen W := Metric.isOpen_ball
  have hWB : W ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  let ψ (c : ι) (x : E4) := (c : E4) + r • x
  let window (c : ι) := ψ c '' W
  have hBuffered' (c : ι) : ψ c '' ClosedBall ⊆ comparisonBufferedAnnulus :=
    hBuffered c c.property
  have hInside (c : ι) : ψ c '' Ball ⊆ Ball := by
    intro x hx
    have h := hBuffered' c (image_mono Metric.ball_subset_closedBall hx)
    simpa only [Ball, Metric.mem_ball, dist_zero_right] using h.2.trans (by norm_num : (15 / 128 : ℝ) < 1)
  have hCov : comparisonAnnulus ⊆ ⋃ c : ι, window c := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hCover hx)
    obtain ⟨hc₀, hx₀⟩ := Set.mem_iUnion.1 hc
    let y : E4 := r⁻¹ • (x - c)
    refine Set.mem_iUnion.2 ⟨⟨c, hc₀⟩, y, ?_, ?_⟩
    · rw [show W = Metric.ball (0 : E4) (1 / 8) from rfl, Metric.mem_ball, dist_zero_right]
      have hxNear : ‖x - c‖ < r / 8 := by simpa only [Metric.mem_ball, dist_eq_norm, r] using hx₀
      calc
        ‖y‖ = r⁻¹ * ‖x - c‖ := by simp [y, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
        _ < r⁻¹ * (r / 8) := mul_lt_mul_of_pos_left hxNear (inv_pos.mpr hr)
        _ = 1 / 8 := by field_simp
    · change c + r • (r⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
  let k : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)
  let C₀ := r⁻¹ * Cstage
  let C₆ := (k⁻¹ ^ (1 / (6 : ℝ≥0∞)).toReal).toReal * (r⁻¹ * r⁻¹ * Cstage)
  let C := max 1 (max C₀ (∑ _ : ι, C₆))
  refine ⟨δ, C, hδ, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _), ?_⟩
  intro a a₄ U F ha₄ hU hTrace₄ hCoulomb hContF hASD hF
  let A : Fin 4 → E4 → V := fun i x => (a i).val.1 x
  let J : Fin 4 → Fin 4 → E4 → V := fun j i x => (a i).val.2 j x
  have hLocal (c : ι) : ∃ loc : Fin 4 → E4 → V,
      (∀ i, ContDiffOn ℝ ∞ (loc i) W) ∧
      (∀ i y, y ∈ W → ‖loc i y‖ ≤ Cstage) ∧
      (∀ j i, MemLp (derivativeRow (loc i) j) 6 ((volume : Measure E4).restrict W) ∧
        (eLpNorm (derivativeRow (loc i) j) 6 ((volume : Measure E4).restrict W)).toReal ≤ Cstage) ∧
      ∀ᵐ y ∂(volume : Measure E4).restrict W,
        (∀ i, loc i y = r • A i (ψ c y)) ∧ ∀ j i, derivativeRow (loc i) j y = r ^ 2 • J j i (ψ c y) := by
    have hψ : Continuous (ψ c) := continuous_const.add (continuous_id.const_smul r)
    have hF₂ (i j : Fin 4) : MemLp (fun y => r ^ 2 • F (ψ c y) i j) 2 μ :=
      comparison_memLp_on_affine_unit_ball _
        (((hContF i j).comp hψ.continuousOn (fun y hy => hBuffered' c ⟨y, hy, rfl⟩)).const_smul (r ^ 2))
    obtain ⟨_, _, loc, _, _, hSmooth, hSup, hL6, hRead, _⟩ :=
      hApply a a₄ U F c r hr (hInside c) ha₄ hU hTrace₄ hCoulomb
        (fun x hx => hASD x (hBuffered' c hx)) hF₂ hF
    exact ⟨loc, fun i => (hSmooth i).mono (Metric.ball_subset_ball (by norm_num)), hSup, hL6,
      hRead.mono fun _ h => ⟨h.1, h.2.1⟩⟩
  choose loc hLocSmooth hLocSup hLocL6 hLocRead using hLocal
  let phys (c : ι) (i : Fin 4) (x : E4) := r⁻¹ • loc c i (r⁻¹ • (x - (c : E4)))
  have hPhys (c : ι) := comparison_same_affine_stage_back_to_physical c r hr W hW hWB
    A J (loc c) (hLocSmooth c) (hLocRead c)
  have hPhysNorm (c : ι) := comparison_same_physical_norms_of_affine c r hr W hW hWB
    (loc c) Cstage Cstage (hLocSmooth c) (hLocSup c) (hLocL6 c)
  obtain ⟨B, hSmooth, hB₀, hB₆, hRead⟩ := comparison_same_finite_physical_stage
    window (fun c => (hPhys c).1) hCov A J phys C₀ (fun _ => C₆)
    (fun c => (hPhys c).2.1) (fun c => (hPhys c).2.2)
    (fun c => (hPhysNorm c).1) (fun c => (hPhysNorm c).2)
  exact ⟨B, hSmooth, fun i x hx => (hB₀ i x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j i => ⟨(hB₆ j i).1, (hB₆ j i).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩,
    hRead⟩

private theorem comparison_matrix_read_derivative_row
    {A : E4 → V} {x : E4} (hA : DifferentiableAt ℝ A x) (j : Fin 4) :
    derivativeRow (fun y => matrixRead (A y)) j x = matrixRead (derivativeRow A j x) := by
  let L : V →L[ℝ] Matrix2 := comparisonColorRead
  have hd : HasFDerivAt (fun y => L (A y)) (L.comp (fderiv ℝ A x)) x :=
    L.hasFDerivAt.comp x hA.hasFDerivAt
  change fderiv ℝ (fun y => L (A y)) x (S4StereographicMetric.basis j) =
    L (fderiv ℝ A x (S4StereographicMetric.basis j))
  exact congrArg (fun B : E4 →L[ℝ] Matrix2 => B (S4StereographicMetric.basis j)) hd.fderiv

/-- The parent supplies exactly the matrix read of this inversion curvature.
Injectivity identifies it with the actual smooth Lie-algebra row. -/
private theorem comparison_same_inverse_curvature_rows
    {W : Set E4} (hW : IsOpen W) (A : Fin 4 → E4 → V)
    (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) W)
    (hF : ∀ x ∈ W, ∀ k l, matrixRead (F x k l) =
      nativeMatrixCurvature (fun i y => matrixRead (A i y))
        (fun j i => derivativeRow (fun y => matrixRead (A i y)) j) k l x) :
    ∀ x ∈ W, ∀ k l, F x k l =
      curvatureRow (fun j => A j x) (fun j i => derivativeRow (A i) j x) k l := by
  intro x hx k l
  obtain ⟨hInj, hSub, hAdd, hBracket, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  have hD (i : Fin 4) : DifferentiableAt ℝ (A i) x :=
    ((hA i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  apply hInj
  rw [hF x hx k l]
  simp only [nativeMatrixCurvature, curvatureRow, hAdd, hSub, hBracket,
    comparison_matrix_read_derivative_row (hD k), comparison_matrix_read_derivative_row (hD l)]

private theorem comparison_same_dilated_base_smoothness
    (Rb : ℝ) (hRb : 0 < Rb) (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) ({x : E4 | x ≠ 0} : Set E4))
    (hF : ∀ x : E4, x ≠ 0 → ∀ k l, matrixRead (F x k l) =
      nativeMatrixCurvature (fun i y => matrixRead (A i y))
        (fun j i => derivativeRow (fun y => matrixRead (A i y)) j) k l x) :
    (∀ k, ContDiffOn ℝ ∞ (fun x : E4 => Rb • A k (Rb • x)) comparisonAnnulus) ∧
    ∀ k l, ContinuousOn (fun x : E4 => Rb ^ 2 • F (Rb • x) k l) comparisonAnnulus := by
  let punctured : Set E4 := {x | x ≠ 0}
  have hOpen : IsOpen punctured := isClosed_singleton.isOpen_compl
  have hScaled : MapsTo (fun x : E4 => Rb • x) comparisonAnnulus punctured := by
    intro x hx
    have hX : x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 48).trans hx.1)
    exact smul_ne_zero hRb.ne' hX
  have hLin : ContDiff ℝ ∞ (fun x : E4 => Rb • x) := contDiff_id.const_smul Rb
  refine ⟨fun k => ((hA k).comp hLin.contDiffOn hScaled).const_smul Rb, ?_⟩
  intro k l
  have hCurv := comparison_same_inverse_curvature_rows hOpen A F hA hF
  have hCont : ContinuousOn (fun x => F x k l) punctured :=
    (comparison_continuous_curvature_row hOpen A hA k l).congr (fun x hx => hCurv x hx k l)
  exact (hCont.comp hLin.continuous.continuousOn hScaled).const_smul (Rb ^ 2)

private theorem comparison_compact_continuous_norm_bound
    {Y : Type} [NormedAddCommGroup Y] {K : Set E4} (hK : IsCompact K)
    (f : E4 → Y) (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp
    (hK.image_of_continuousOn hf).isBounded
  exact ⟨C, fun x hx => by
    have h := hC (show f x ∈ f '' K from ⟨x, hx, rfl⟩)
    simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩

private theorem comparison_same_base_read_bounded
    (A : Fin 4 → E4 → V)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) ({x : E4 | x ≠ 0} : Set E4)) :
    let read := fun i x => matrixRead (A i x)
    (∀ i, ContDiffOn ℝ ∞ (read i) comparisonAnnulus) ∧
    ∃ Kbase : ℝ, ∀ i j x, x ∈ comparisonAnnulus →
      ‖read i x‖ ≤ Kbase ∧ ‖derivativeRow (read i) j x‖ ≤ Kbase := by
  classical
  intro read
  let P : Set E4 := {x | x ≠ 0}
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  let K : Set E4 := {x | (1 / 48 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 64}
  have hClosed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : E4) (7 / 64)).of_isClosed_subset
    hClosed (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hKP : K ⊆ P := by
    intro x hx
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 48).trans_le hx.1)
  have hRead (i : Fin 4) : ContDiffOn ℝ ∞ (read i) P :=
    comparisonColorRead.contDiff.comp_contDiffOn (hA i)
  have hCmpK : comparisonAnnulus ⊆ K := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have h₀ (i : Fin 4) : ∃ C : ℝ, ∀ x ∈ K, ‖read i x‖ ≤ C :=
    comparison_compact_continuous_norm_bound hK (read i) ((hRead i).continuousOn.mono hKP)
  have h₁ (i j : Fin 4) : ∃ C : ℝ, ∀ x ∈ K, ‖derivativeRow (read i) j x‖ ≤ C := by
    have hd : ContDiffOn ℝ 0 (derivativeRow (read i) j) P :=
      ((hRead i).fderiv_of_isOpen hP (m := 0) (by simp)).clm_apply contDiffOn_const
    exact comparison_compact_continuous_norm_bound hK _ (hd.continuousOn.mono hKP)
  choose C₀ hC₀ using h₀
  choose C₁ hC₁ using h₁
  obtain ⟨C, hC⟩ := Finite.exists_le (fun ij : Fin 4 × Fin 4 => max (C₀ ij.1) (C₁ ij.1 ij.2))
  refine ⟨fun i => (hRead i).mono (hCmpK.trans hKP), C, ?_⟩
  intro i j x hx
  exact ⟨(hC₀ i x (hCmpK hx)).trans ((le_max_left _ _).trans (hC (i, j))),
    (hC₁ i j x (hCmpK hx)).trans ((le_max_right _ _).trans (hC (i, j)))⟩

private theorem comparison_normalized_exterior_on
    (W : Set E4) (Rb scale cut : ℝ) (hCut : 0 < cut)
    (soft joined outer : Fin 4 → E4 → V)
    (softF joinedF Finv : E4 → Fin 4 → Fin 4 → V) (outside : E4 → SU2)
    (hSoft : ∀ i x, 3 * cut ≤ ‖x‖ → soft i x = joined i x)
    (hJoined : ∀ i x, cut < ‖x‖ → joined i x = scale⁻¹ • outer i (scale⁻¹ • x))
    (hSoftF : ∀ i j x, 3 * cut < ‖x‖ → softF x i j = joinedF x i j)
    (hJoinedF : ∀ x, cut < ‖x‖ →
      (∀ i j, joinedF x i j = actualAd (outside (scale⁻¹ • x)) (Finv x i j)) ∧
      (∀ q : Fin 6, joinedF x (pairFirst q) (pairSecond q) +
        joinedF x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0))
    (hNormalizedF : ∀ x i j, originalCurvature (dilatedConnection Rb soft) i j x =
      Rb ^ 2 • softF (Rb • x) i j)
    (hAfter : ∀ x ∈ W, 3 * cut < ‖Rb • x‖) :
    let F := fun x i j => originalCurvature (dilatedConnection Rb soft) i j x
    (∀ i x, x ∈ W →
      dilatedConnection Rb soft i x = Rb • (scale⁻¹ • outer i (scale⁻¹ • (Rb • x)))) ∧
    (∀ x ∈ W, ∀ i j, F x i j =
      actualAd (outside (scale⁻¹ • (Rb • x))) (Rb ^ 2 • Finv (Rb • x) i j)) ∧
    ∀ x ∈ W, ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
      F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 := by
  intro F
  have hLt (x : E4) (hx : x ∈ W) : cut < ‖Rb • x‖ := by
    have := hAfter x hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    unfold dilatedConnection
    rw [hSoft i _ (hAfter x hx).le, hJoined i _ (hLt x hx)]
  · intro x hx i j
    change originalCurvature (dilatedConnection Rb soft) i j x = _
    rw [hNormalizedF, hSoftF i j _ (hAfter x hx), (hJoinedF _ (hLt x hx)).1 i j, map_smul]
  · intro x hx q
    change originalCurvature (dilatedConnection Rb soft) _ _ x +
      originalCurvature (dilatedConnection Rb soft) _ _ x = 0
    rw [hNormalizedF, hNormalizedF, hSoftF _ _ _ (hAfter x hx),
      hSoftF _ _ _ (hAfter x hx), ← smul_add, (hJoinedF _ (hLt x hx)).2 q, smul_zero]




/-- The same physical first row differentiates to its ordered second row at
each point of the open comparison window. -/
private theorem comparison_same_ordered_second_row
    (W : Set E4) (hW : IsOpen W) (G : E4 → Matrix2) (a b : Fin 4 → E4 → Matrix2)
    (hG : ContDiffOn ℝ ∞ G W)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) W) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) W)
    (hEq : ∀ i x, x ∈ W → derivativeRow G i x = G x * b i x - a i x * G x)
    (i j : Fin 4) (x : E4) (hx : x ∈ W) :
    derivativeRow (derivativeRow G i) j x =
      (derivativeRow G j x * b i x + G x * derivativeRow (b i) j x) -
        (derivativeRow (a i) j x * G x + a i x * derivativeRow G j x) := by
  have hMem : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
  have hSame : derivativeRow G i =ᶠ[𝓝 x] fun y => G y * b i y - a i y * G y :=
    hMem.mono (fun y hy => hEq i y hy)
  have hDiffG : DifferentiableAt ℝ G x := (hG.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hDiffA : DifferentiableAt ℝ (a i) x :=
    ((ha i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hDiffB : DifferentiableAt ℝ (b i) x :=
    ((hb i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hGB := KnotHolonomy.Dots.Development.GaugeGeometry.matrix_differentiableAt_mul hDiffG hDiffB
  have hAG := KnotHolonomy.Dots.Development.GaugeGeometry.matrix_differentiableAt_mul hDiffA hDiffG
  have hDSub : derivativeRow (fun y => G y * b i y - a i y * G y) j x =
      derivativeRow (fun y => G y * b i y) j x - derivativeRow (fun y => a i y * G y) j x := by
    change fderiv ℝ (fun y => G y * b i y - a i y * G y) x (S4StereographicMetric.basis j) = _
    exact congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j))
      (hGB.hasFDerivAt.sub hAG.hasFDerivAt).fderiv
  calc
    derivativeRow (derivativeRow G i) j x =
      derivativeRow (fun y => G y * b i y - a i y * G y) j x :=
        congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j)) hSame.fderiv_eq
    _ = _ := by
      have hPG : derivativeRow (fun y => G y * b i y) j x =
          derivativeRow G j x * b i x + G x * derivativeRow (b i) j x :=
        matrix_fderiv_mul_apply hDiffG hDiffB
      have hPA : derivativeRow (fun y => a i y * G y) j x =
          derivativeRow (a i) j x * G x + a i x * derivativeRow G j x :=
        matrix_fderiv_mul_apply hDiffA hDiffG
      rw [hDSub, hPG, hPA]



open private weak_gauge_same_six_rows from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    the_actual_relative_gauge_rows_make_the_same_transition_smooth)

/-- Once the same weak stage is represented by a smooth field on a buffered
window, its already continuous pointwise gauge has the classical equation.
The actual ordered product with the exterior has the resulting comparison row. -/
private theorem comparison_same_continuous_gauge_product_is_smooth
    {W O K : Set E4} (hW : IsOpen W) (hO : IsOpen O) (hWK : W ⊆ K)
    (hK : IsCompact K) (hKO : K ⊆ O) (hWB : W ⊆ Ball)
    (U exterior : E4 → SU2) (v : GaugeSecondJet) (a middle base : Fin 4 → E4 → V)
    (hv : weakMatrixSecond v)
    (hRead : (fun x => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hU : ContinuousOn U ClosedBall)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (a i) O ∧ ContDiffOn ℝ ∞ (middle i) O)
    (hRow : ∀ᵐ x ∂(volume : Measure E4).restrict W, ∀ i,
      v.2.1 i x = overlapRelativeRow (fun y => (U y : Matrix2)) a middle i x)
    (hExt : ContDiffOn ℝ ∞ (fun x => (exterior x : Matrix2)) W)
    (hExtRow : ∀ i x, x ∈ W → derivativeRow (fun y => (exterior y : Matrix2)) i x =
      (exterior x : Matrix2) * matrixRead (base i x) -
      matrixRead (middle i x) * (exterior x : Matrix2)) :
    let cmp := fun x : E4 => (U x * exterior x : SU2)
    ContDiffOn ℝ ∞ (fun x => (cmp x : Matrix2)) W ∧
    ∀ i x, x ∈ W → derivativeRow (fun y => (cmp y : Matrix2)) i x =
      (cmp x : Matrix2) * matrixRead (base i x) - matrixRead (a i x) * (cmp x : Matrix2) := by
  intro cmp
  let u := fun x => (U x : Matrix2)
  let ext := fun x => (exterior x : Matrix2)
  let AA := fun i x => matrixRead (a i x)
  let M := fun i x => matrixRead (middle i x)
  let J := fun j i => derivativeRow (a i) j
  let KJ := fun j i => derivativeRow (middle i) j
  have hUmat : ContinuousOn u W :=
    continuous_subtype_val.comp_continuousOn (hU.mono (hWB.trans Metric.ball_subset_closedBall))
  have hAW : ∀ i, ContDiffOn ℝ ∞ (AA i) W ∧ ContDiffOn ℝ ∞ (M i) W := by
    intro i
    have h₁ := comparisonColorRead.contDiff.comp_contDiffOn ((hSmooth i).1.mono (hWK.trans hKO))
    have h₂ := comparisonColorRead.contDiff.comp_contDiffOn ((hSmooth i).2.mono (hWK.trans hKO))
    exact ⟨h₁, h₂⟩
  obtain ⟨mulR, _, _, hMul, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hMulCont {f g : E4 → Matrix2} (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
      ContinuousOn (fun x => f x * g x) W := by
    have heq : (fun x => f x * g x) = fun x => mulR (f x) (g x) :=
      funext fun x => (hMul (f x) (g x)).symm
    rw [heq]
    exact (mulR.continuous.comp_continuousOn hf).clm_apply hg
  have hRowCont (i : Fin 4) : ContinuousOn (overlapRelativeRow u a middle i) W :=
    (hMulCont hUmat (hAW i).2.continuousOn).sub (hMulCont (hAW i).1.continuousOn hUmat)
  have hMatrixJet : MatrixOverlapJet W u (overlapRelativeRow u a middle)
      (overlapRelativeSecondRow u a middle J KJ) :=
    weak_gauge_same_six_rows hW hO hWK hK hKO hWB U v a middle hv hRead hSmooth hRow
  have hFirst := (the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    W u (overlapRelativeRow u a middle) (overlapRelativeSecondRow u a middle J KJ)
    hW hWB hUmat hRowCont hMatrixJet).1
  obtain ⟨hUSmooth, _, hURow⟩ :=
    the_actual_relative_gauge_rows_make_the_same_transition_smooth W U AA M hW hAW hFirst
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun x => u x * ext x) W
    have heq : (fun x => u x * ext x) = fun x => mulR (u x) (ext x) :=
      funext fun x => (hMul (u x) (ext x)).symm
    rw [heq]
    exact (mulR.contDiff.comp_contDiffOn hUSmooth).clm_apply hExt
  · intro i x hx
    have hDu : DifferentiableAt ℝ u x :=
      (hUSmooth.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hDext : DifferentiableAt ℝ ext x :=
      (hExt.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    exact comparisonAnnulus_ordered_product_row u ext AA M (fun i x => matrixRead (base i x))
      x i hDu hDext (hURow x hx i) (hExtRow i x hx)

open OriginalH1GaugeHasItsActualWeakSecondJet (MatrixThirdJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (the_same_gauge_rows_recover_their_actual_derivatives)
open private descendMatrixJet same_weak_matrix_tests from
  KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
open private finiteP3P2_read from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

/-- Read the same continuous CG gauge in its descended weak jet and use
pointwise local compact buffers to get the actual classical product rows. -/
private theorem comparison_same_cg_gauge_on_open_window
    [Fact (1 ≤ (3 : ℝ≥0∞))]
    (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball)
    (U exterior : E4 → SU2) (v : MatrixThirdJet)
    (A J₀ : Fin 4 → E4 → V) (dA dJ : Fin 4 → Fin 4 → E4 → V)
    (a base : Fin 4 → E4 → V)
    (hv : weakJet v) (hU : ContinuousOn U ClosedBall)
    (hRead : (fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hRows : ∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => J₀ i x) (fun j i => dJ j i x)
      (fun i => v.2.1 i x) (fun j i => v.2.2 i j x) (fun i => A i x) (fun j i => dA j i x))
    (hSame : ∀ᵐ x ∂(volume : Measure E4).restrict W, ∀ i, a i x = A i x)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (a i) W ∧ ContDiffOn ℝ ∞ (J₀ i) W)
    (hExterior : ContDiffOn ℝ ∞ (fun x => (exterior x : Matrix2)) W)
    (hExteriorRow : ∀ i x, x ∈ W → derivativeRow (fun y => (exterior y : Matrix2)) i x =
      (exterior x : Matrix2) * matrixRead (base i x) -
        matrixRead (J₀ i x) * (exterior x : Matrix2)) :
    let cmp := fun x => ((U x * exterior x : SU2) : Matrix2)
    ContDiffOn ℝ ∞ cmp W ∧ ∀ i x, x ∈ W → derivativeRow cmp i x =
      cmp x * matrixRead (base i x) - matrixRead (a i x) * cmp x := by
  intro cmp
  let v₂ := descendMatrixJet v
  have hv₂ : weakMatrixSecond v₂ := same_weak_matrix_tests v hv
  have hU₂ : (fun x : E4 => v₂.1 x) =ᵐ[μ] fun x => (U x : Matrix2) :=
    (finiteP3P2_read μ v.1).trans hRead
  have hFirst : ∀ᵐ x ∂μ, ∀ i : Fin 4, v₂.2.1 i x = v.2.1 i x :=
    ae_all_iff.2 fun i => finiteP3P2_read μ (v.2.1 i)
  have hRow : ∀ᵐ x ∂(volume : Measure E4).restrict W, ∀ i,
      v₂.2.1 i x = overlapRelativeRow (fun y => (U y : Matrix2)) a J₀ i x := by
    have hμ : (volume : Measure E4).restrict W ≤ μ := Measure.restrict_mono hWB le_rfl
    filter_upwards [ae_mono hμ hRows, ae_mono hμ hFirst, hSame] with x hx hFirstX hSameX
    intro i
    have hReverse := the_same_gauge_rows_recover_their_actual_derivatives _ _ _ _ _ _ _ hx
    change v₂.2.1 i x = (U x : Matrix2) * matrixRead (J₀ i x) - matrixRead (a i x) * (U x : Matrix2)
    rw [hFirstX i, hSameX i]
    exact hReverse.1 i
  have hLocal (x : E4) (hx : x ∈ W) :
      ContDiffAt ℝ ∞ cmp x ∧
      ∀ i, derivativeRow cmp i x = cmp x * matrixRead (base i x) - matrixRead (a i x) * cmp x := by
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hW x hx
    let W' := Metric.ball x (ε / 2)
    let K := Metric.closedBall x (ε / 2)
    have hW' : IsOpen W' := Metric.isOpen_ball
    have hW'K : W' ⊆ K := Metric.ball_subset_closedBall
    have hKW : K ⊆ W := (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hBall
    have hW'W := hW'K.trans hKW
    have hx' : x ∈ W' := Metric.mem_ball_self (by linarith)
    obtain ⟨hSmooth', hRow'⟩ := comparison_same_continuous_gauge_product_is_smooth
      hW' hW hW'K (isCompact_closedBall x (ε / 2)) hKW (hW'W.trans hWB)
      U exterior v₂ a J₀ base hv₂ hU₂ hU hSmooth
      (ae_mono (Measure.restrict_mono hW'W le_rfl) hRow)
      (hExterior.mono hW'W) (fun i y hy => hExteriorRow i y (hW'W hy))
    exact ⟨hSmooth'.contDiffAt (hW'.mem_nhds hx'), fun i => hRow' i x hx'⟩
  exact ⟨fun x hx => (hLocal x hx).1.contDiffWithinAt, fun i x hx => (hLocal x hx).2 i⟩

open private su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem comparison_l6_from_affine_majorant
    {Y : Type} [NormedAddCommGroup Y] {ν : Measure E4} [IsFiniteMeasure ν]
    (f g : E4 → Y) (d e : ℝ) (he : 0 ≤ e)
    (hf : AEStronglyMeasurable f ν) (hg : MemLp g 6 ν)
    (hfg : ∀ᵐ x ∂ν, ‖f x‖ ≤ d + e * ‖g x‖) :
    MemLp f 6 ν ∧
      (eLpNorm f 6 ν).toReal ≤ (eLpNorm (fun _ : E4 => d) 6 ν).toReal +
        e * (eLpNorm g 6 ν).toReal := by
  let a : E4 → ℝ := fun _ => d
  let b : E4 → ℝ := e • (fun x => ‖g x‖)
  have ha : MemLp a 6 ν := memLp_const d
  have hb : MemLp b 6 ν := hg.norm.const_smul e
  have hm : MemLp (a + b) 6 ν := ha.add hb
  have hdom : ∀ᵐ x ∂ν, ‖f x‖ ≤ (a + b) x := hfg
  have hNorm : eLpNorm f 6 ν ≤ eLpNorm a 6 ν + eLpNorm b 6 ν :=
    (eLpNorm_mono_ae_real hf hdom).trans (eLpNorm_add_le (by norm_num))
  have hFin : eLpNorm a 6 ν + eLpNorm b 6 ν ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ha.eLpNorm_ne_top, hb.eLpNorm_ne_top⟩
  refine ⟨hm.mono' hf hdom, (ENNReal.toReal_mono hFin hNorm).trans_eq ?_⟩
  rw [ENNReal.toReal_add ha.eLpNorm_ne_top hb.eLpNorm_ne_top]
  change (eLpNorm a 6 ν).toReal + (eLpNorm (e • (fun x => ‖g x‖)) 6 ν).toReal =
    (eLpNorm a 6 ν).toReal + e * (eLpNorm g 6 ν).toReal
  rw [eLpNorm_const_smul, eLpNorm_norm g hg.aestronglyMeasurable, ENNReal.toReal_mul]
  rw [toReal_enorm, Real.norm_of_nonneg he]

/-- The same actual comparison function has both uniform first rows and
uniform ordered second L⁶ rows, from the fixed base and the same stage size. -/
private theorem comparison_same_uniform_ordered_matrix_rows
    {W : Set E4} (hW : IsOpen W) [IsFiniteMeasure ((volume : Measure E4).restrict W)]
    (N : ℕ) (G : ℕ → E4 → SU2) (A : ℕ → Fin 4 → E4 → Matrix2)
    (B : Fin 4 → E4 → Matrix2) (M : ℝ) (hM : 1 ≤ M)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) W)
    (hBD : ∀ i j x, x ∈ W → ‖B i x‖ ≤ M ∧ ‖derivativeRow (B i) j x‖ ≤ M)
    (hStage : ∀ n, N ≤ n →
      let g := fun x => (G n x : Matrix2)
      ContDiffOn ℝ ∞ g W ∧ (∀ i, ContDiffOn ℝ ∞ (A n i) W) ∧
      (∀ i x, x ∈ W → ‖A n i x‖ ≤ M) ∧
      (∀ i j, MemLp (derivativeRow (A n i) j) 6 ((volume : Measure E4).restrict W) ∧
        (eLpNorm (derivativeRow (A n i) j) 6 ((volume : Measure E4).restrict W)).toReal ≤ M) ∧
      ∀ i x, x ∈ W → derivativeRow g i x = g x * B i x - A n i x * g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, N ≤ n →
      let g := fun x => (G n x : Matrix2)
      (∀ i x, x ∈ W → ‖derivativeRow g i x‖ ≤ C) ∧
      ∀ i j, MemLp (derivativeRow (derivativeRow g i) j) 6 ((volume : Measure E4).restrict W) ∧
        (eLpNorm (derivativeRow (derivativeRow g i) j) 6 ((volume : Measure E4).restrict W)).toReal ≤ C := by
  let L : ℝ := 2
  let b₁ : ℝ := L * M * M + L * M * M
  let d : ℝ := L * b₁ * M + L * M * M + L * M * b₁
  let e : ℝ := L * M
  let ν := (volume : Measure E4).restrict W
  let b₂ : ℝ := (eLpNorm (fun _ : E4 => d) 6 ν).toReal + e * M
  let C : ℝ := max 1 (max b₁ b₂)
  have hM₀ : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans hM
  have hL : 0 ≤ L := by norm_num [L]
  have hb₁ : 0 ≤ b₁ := add_nonneg (mul_nonneg (mul_nonneg hL hM₀) hM₀)
    (mul_nonneg (mul_nonneg hL hM₀) hM₀)
  have hProd (a b : Matrix2) : ‖a * b‖ ≤ L * ‖a‖ * ‖b‖ := by
    apply (Matrix.norm_le_iff (mul_nonneg (mul_nonneg hL (norm_nonneg a)) (norm_nonneg b))).2
    intro i j
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k : Fin 2, ‖a i k * b k j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm a)
          (Matrix.norm_entry_le_entrywise_sup_norm b) (norm_nonneg _) (norm_nonneg _)
      _ = L * ‖a‖ * ‖b‖ := by simp [L]; ring
  have hProd' (a b : Matrix2) (P Q : ℝ) (ha : ‖a‖ ≤ P) (hb : ‖b‖ ≤ Q) :
      ‖a * b‖ ≤ L * P * Q := by
    exact (hProd a b).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ha hL) hb (norm_nonneg _) (mul_nonneg hL ((norm_nonneg a).trans ha)))
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _), ?_⟩
  intro n hn g
  obtain ⟨hG, hA, hA₀, hA₁, hRow⟩ := hStage n hn
  have hG₀ (x : E4) : ‖g x‖ ≤ M := (su2_norm_le_one (G n x)).trans hM
  have hG₁ (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖derivativeRow g i x‖ ≤ b₁ := by
    rw [hRow i x hx]
    exact (norm_sub_le ..).trans (add_le_add
      (hProd' _ _ M M (hG₀ x) (hBD i i x hx).1)
      (hProd' _ _ M M (hA₀ i x hx) (hG₀ x)))
  refine ⟨fun i x hx => (hG₁ i x hx).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro i j
  let f := derivativeRow (derivativeRow g i) j
  let v := derivativeRow (A n i) j
  have hC₁ : ContDiffOn ℝ ∞ (derivativeRow g i) W :=
    ((hG.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hC₂ : ContDiffOn ℝ 0 f W :=
    (hC₁.fderiv_of_isOpen hW (m := 0) (by simp)).clm_apply contDiffOn_const
  have hDom : ∀ᵐ x ∂ν, ‖f x‖ ≤ d + e * ‖v x‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
    change ‖derivativeRow (derivativeRow g i) j x‖ ≤ _
    rw [comparison_same_ordered_second_row W hW g (A n) B hG hA hB hRow i j x hx]
    have h₁ := hProd' (derivativeRow g j x) (B i x) b₁ M (hG₁ j x hx) (hBD i j x hx).1
    have h₂ := hProd' (g x) (derivativeRow (B i) j x) M M (hG₀ x) (hBD i j x hx).2
    have h₃ := hProd' (v x) (g x) ‖v x‖ M le_rfl (hG₀ x)
    have h₄ := hProd' (A n i x) (derivativeRow g j x) M b₁ (hA₀ i x hx) (hG₁ j x hx)
    calc
      _ ≤ (L * b₁ * M + L * M * M) + (L * ‖v x‖ * M + L * M * b₁) :=
        (norm_sub_le ..).trans (add_le_add
          ((norm_add_le ..).trans (add_le_add h₁ h₂))
          ((norm_add_le ..).trans (add_le_add h₃ h₄)))
      _ = d + e * ‖v x‖ := by dsimp [d, e]; ring
  have hf : AEStronglyMeasurable f ν := hC₂.continuousOn.aestronglyMeasurable hW.measurableSet
  obtain ⟨hLp, hLpBound⟩ := comparison_l6_from_affine_majorant f v d e (mul_nonneg hL hM₀)
    hf (hA₁ i j).1 hDom
  have hBnd : (eLpNorm f 6 ν).toReal ≤ b₂ :=
    hLpBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hA₁ i j).2 (mul_nonneg hL hM₀)))
  exact ⟨hLp, hBnd.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The tighter bootstrap guard controls the same stages and the same L⁴ limit.
The old B2144 guard follows from the first inequality of the new threshold. -/
private theorem comparison_same_stage_and_limit_threshold
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (δold δlocal CG Etarget : ℝ) (hOld : 0 < δold) (hLocal : 0 < δlocal)
    (E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 Etarget))
    (stage : ℕ → Fin 4 → E4 → V) (limit : Fin 4 → E4 → V)
    (stage₄ : ℕ → Fin 4 → Lp V 4 μ) (limit₄ : Fin 4 → Lp V 4 μ)
    (hStage : ∀ n i, (stage₄ n i : E4 → V) =ᵐ[μ] stage n i)
    (hLimit : ∀ i, (limit₄ i : E4 → V) =ᵐ[μ] limit i)
    (hStrong : ∀ i, Tendsto (fun n => eLpNorm (fun x => stage n i x - limit i x) 3 μ)
      atTop (𝓝 0))
    (hEstimate : ∀ᶠ n in atTop, ‖stage₄ n‖ ≤ CG * Real.sqrt (E n)) :
    let δ := min δold δlocal
    0 < δ ∧
    (CG * Real.sqrt Etarget < δ / 2 →
      CG * Real.sqrt Etarget < δold / 2 ∧
      ‖limit₄‖ ≤ δ ∧
      ∃ N : ℕ, ∀ n, N ≤ n → ‖stage₄ n‖ ≤ δlocal) := by
  intro δ
  have hδ : 0 < δ := lt_min hOld hLocal
  refine ⟨hδ, fun hSmall => ?_⟩
  have hδOld : δ ≤ δold := min_le_left _ _
  have hδLocal : δ ≤ δlocal := min_le_right _ _
  have hSmallOld : CG * Real.sqrt Etarget < δold / 2 :=
    hSmall.trans_le (div_le_div_of_nonneg_right hδOld (by norm_num))
  have hLate := comparison_same_late_l4 (fun n => ‖stage₄ n‖) E Etarget CG δ hδ
    hE hSmall hEstimate
  have hLateLe : ∀ᶠ n in atTop, ‖stage₄ n‖ ≤ δ := hLate.mono fun _ h => h.le
  have hLimitBound := comparison_same_weak_limit_l4 stage limit stage₄ limit₄ δ hδ.le
    hStage hLimit hStrong hLateLe
  refine ⟨hSmallOld, hLimitBound, eventually_atTop.1 (hLateLe.mono fun _ h => h.trans hδLocal)⟩

/-- Use the same fInv function in the original punctured tail estimate and in
the small-radius witness for the tightened guard. -/
private theorem comparison_same_bootstrap_radius
    (fInv : E4 → ℝ) (εG CG δold δlocal : ℝ)
    (hεG : 0 < εG) (hCG : 0 < CG) (hOld : 0 < δold) (hLocal : 0 < δlocal)
    (hInt : ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} →
      IntegrableOn fInv Q (volume : Measure E4))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} ∩ Metric.ball (0 : E4) ρ →
        0 ≤ (∫ x in Q, fInv x ∂(volume : Measure E4)) ∧
        (∫ x in Q, fInv x ∂(volume : Measure E4)) < ε) :
    ∃ Rb : ℝ, Rb ∈ Ioo 0 1 ∧
      let Kb := Metric.closedBall (0 : E4) Rb
      IntegrableOn fInv Kb (volume : Measure E4) ∧
      0 ≤ (∫ x in Kb, fInv x ∂(volume : Measure E4)) ∧
      (∫ x in Kb, fInv x ∂(volume : Measure E4)) < εG ^ 2 / 2 ∧
      CG * Real.sqrt (∫ x in Kb, fInv x ∂(volume : Measure E4)) < min δold δlocal / 2 :=
  comparison_same_small_radius fInv εG CG (min δold δlocal) hεG hCG
    (lt_min hOld hLocal) hInt hTail

private theorem comparison_same_matrix_read_l6
    {W : Set E4} (hW : IsOpen W) (A : E4 → V) (j : Fin 4)
    (hA : ContDiffOn ℝ ∞ A W)
    (hLp : MemLp (derivativeRow A j) 6 ((volume : Measure E4).restrict W))
    (K : ℝ) (hK : 0 ≤ K) (hReadNorm : ∀ v : V, ‖matrixRead v‖ ≤ K * ‖v‖) :
    let m := derivativeRow (fun x => matrixRead (A x)) j
    MemLp m 6 ((volume : Measure E4).restrict W) ∧
      (eLpNorm m 6 ((volume : Measure E4).restrict W)).toReal ≤
        K * (eLpNorm (derivativeRow A j) 6 ((volume : Measure E4).restrict W)).toReal := by
  intro m
  let ν := (volume : Measure E4).restrict W
  let f := derivativeRow A j
  let q : E4 → ℝ := K • (fun x => ‖f x‖)
  have hC : ContDiffOn ℝ ∞ (fun x => matrixRead (A x)) W :=
    comparisonColorRead.contDiff.comp_contDiffOn hA
  have hD : ContDiffOn ℝ 0 m W :=
    (hC.fderiv_of_isOpen hW (m := 0) (by simp)).clm_apply contDiffOn_const
  have hm : AEStronglyMeasurable m ν := hD.continuousOn.aestronglyMeasurable hW.measurableSet
  have hq : MemLp q 6 ν := hLp.norm.const_smul K
  have hDom : ∀ᵐ x ∂ν, ‖m x‖ ≤ q x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
    have hAt : DifferentiableAt ℝ A x :=
      (hA.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    change ‖derivativeRow (fun y => matrixRead (A y)) j x‖ ≤ K * ‖f x‖
    rw [comparison_matrix_read_derivative_row hAt]
    exact hReadNorm (f x)
  refine ⟨hq.mono' hm hDom, (ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hDom)).trans_eq ?_⟩
  change (eLpNorm (K • (fun x => ‖f x‖)) 6 ν).toReal = K * (eLpNorm f 6 ν).toReal
  rw [eLpNorm_const_smul K (fun x => ‖f x‖) 6 ν, eLpNorm_norm f hLp.aestronglyMeasurable,
    ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hK]

/-- Close all comparison-row conclusions for the actual eventual stages.
The previously chosen exterior factor and the input gauges are returned
literally, and the stage representative keeps both original weak rows. -/
private theorem comparison_close_same_fixed_annulus_family
    {D : Type} (N : ℕ) (deck : D → E4 → E4) (τ : D → SU2)
    (U exterior : ℕ → E4 → SU2) (clutch : ℕ → Sphere → SU2)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (base : Fin 4 → E4 → V) (Fbase : E4 → Fin 4 → Fin 4 → V)
    (w Breg : Fin 4 → E4 → V) (Cstage Kbase Kr : ℝ)
    (hKr : 0 ≤ Kr)
    (hReadNorm : ∀ v : V, ‖matrixRead v‖ ≤ Kr * ‖v‖)
    (hBaseSmooth : ∀ i, ContDiffOn ℝ ∞ (fun x => matrixRead (base i x)) comparisonAnnulus)
    (hBaseNorm : ∀ i j x, x ∈ comparisonAnnulus → ‖matrixRead (base i x)‖ ≤ Kbase ∧
      ‖derivativeRow (fun y => matrixRead (base i y)) j x‖ ≤ Kbase)
    (hBaseCurv : ∀ i j, ContinuousOn (fun x => Fbase x i j) comparisonAnnulus)
    (hWeakStrong : ∀ i, Tendsto (fun n => eLpNorm (fun x => A n i x - w i x) 3 μ) atTop (𝓝 0))
    (hBreg : ∀ i, Breg i =ᵐ[(volume : Measure E4).restrict (Metric.ball (0 : E4) (1 / 8))] w i)
    (hData : ∀ n, N ≤ n →
      let cmp := fun x => U n x * exterior n x
      ContinuousOn cmp comparisonAnnulus ∧
      (∀ d x, x ∈ comparisonAnnulus → cmp (deck d x) = τ d * cmp x * (τ d)⁻¹) ∧
      (∀ θ : Sphere, cmp ((1 / 16 : ℝ) • θ.1) = U n ((1 / 16 : ℝ) • θ.1) * clutch n θ) ∧
      (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus, (∑ k : Fin 4, J n k k x) = 0) ∧
      (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus, ∀ i j,
        curvatureRow (fun k => A n k x) (fun j k => J n j k x) i j = actualAd (cmp x) (Fbase x i j)) ∧
      ∃ B : Fin 4 → E4 → V,
        (∀ i, ContDiffOn ℝ ∞ (B i) comparisonAnnulus) ∧
        (∀ i x, x ∈ comparisonAnnulus → ‖B i x‖ ≤ Cstage) ∧
        (∀ j i, MemLp (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus) ∧
          (eLpNorm (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus)).toReal ≤ Cstage) ∧
        (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
          (∀ i, B i x = A n i x) ∧ ∀ j i, derivativeRow (B i) j x = J n j i x) ∧
        ContDiffOn ℝ ∞ (fun x => (cmp x : Matrix2)) comparisonAnnulus ∧
        ∀ i x, x ∈ comparisonAnnulus →
          derivativeRow (fun y => (cmp y : Matrix2)) i x =
            (cmp x : Matrix2) * matrixRead (base i x) - matrixRead (B i x) * (cmp x : Matrix2)) :
    ∃ (Ccmp : ℝ) (Bseq : ℕ → Fin 4 → E4 → V),
      let Ocmp := comparisonAnnulus
      let μcmp := (volume : Measure E4).restrict Ocmp
      let rcmp : ℝ := 1 / 16
      let Jseq := fun n j i => derivativeRow (Bseq n i) j
      let Fseq := fun n x i j => curvatureRow (fun k => Bseq n k x) (fun l k => Jseq n l k x) i j
      let compare := fun n (x : E4) => U n x * exterior n x
      let compareMat := fun n x => (compare n x : Matrix2)
      0 < Ccmp ∧
      (∀ n, N ≤ n →
        (∀ i, ContDiffOn ℝ ∞ (Bseq n i) Ocmp) ∧
        (∀ x ∈ Ocmp, ∀ i, ‖Bseq n i x‖ ≤ Ccmp) ∧
        (∀ j i, MemLp (Jseq n j i) 6 μcmp ∧ (eLpNorm (Jseq n j i) 6 μcmp).toReal ≤ Ccmp) ∧
        (∀ᵐ x ∂μcmp, (∀ i, Bseq n i x = A n i x) ∧ ∀ j i, Jseq n j i x = J n j i x) ∧
        ContDiffOn ℝ ∞ (compareMat n) Ocmp ∧
        (∀ d x, x ∈ Ocmp → compare n (deck d x) = τ d * compare n x * (τ d)⁻¹) ∧
        (∀ k x, x ∈ Ocmp → derivativeRow (compareMat n) k x =
          compareMat n x * matrixRead (base k x) - matrixRead (Bseq n k x) * compareMat n x) ∧
        (∀ j i, MemLp (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp ∧
          (eLpNorm (derivativeRow (derivativeRow (compareMat n) i) j) 6 μcmp).toReal ≤ Ccmp) ∧
        (∀ x ∈ Ocmp, (∀ k, ‖derivativeRow (compareMat n) k x‖ ≤ Ccmp) ∧
          (∑ k : Fin 4, Jseq n k k x) = 0 ∧
          (∀ i j, Fseq n x i j = actualAd (compare n x) (Fbase x i j))) ∧
        ∀ θ : Sphere, compare n (rcmp • θ.1) = U n (rcmp • θ.1) * clutch n θ) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => Bseq n i x - Breg i x) 3 μcmp) atTop (𝓝 0) := by
  classical
  let cmp (n : ℕ) (x : E4) := U n x * exterior n x
  let νc := (volume : Measure E4).restrict comparisonAnnulus
  have hμ : νc ≤ μ := Measure.restrict_mono comparisonAnnulus_subset_ball le_rfl
  let _ : IsFiniteMeasure νc := ⟨(hμ Set.univ).trans_lt (measure_lt_top μ Set.univ)⟩
  have hExist (n : ℕ) (hn : N ≤ n) := (hData n hn).2.2.2.2.2
  choose select hSelect using hExist
  let Bs (n : ℕ) := if hn : N ≤ n then select n hn else A n
  have hBs (n : ℕ) (hn : N ≤ n) : Bs n = select n hn := dite_eq_left hn
  let M := max 1 (max Kbase (Kr * Cstage))
  have hMBase : Kbase ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMStage : Kr * Cstage ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMat (n : ℕ) (hn : N ≤ n) :
      let g := fun x => (cmp n x : Matrix2)
      let amat := fun i x => matrixRead (Bs n i x)
      ContDiffOn ℝ ∞ g comparisonAnnulus ∧
      (∀ i, ContDiffOn ℝ ∞ (amat i) comparisonAnnulus) ∧
      (∀ i x, x ∈ comparisonAnnulus → ‖amat i x‖ ≤ M) ∧
      (∀ i j, MemLp (derivativeRow (amat i) j) 6 νc ∧
        (eLpNorm (derivativeRow (amat i) j) 6 νc).toReal ≤ M) ∧
      ∀ i x, x ∈ comparisonAnnulus → derivativeRow g i x =
        g x * matrixRead (base i x) - amat i x * g x := by
    intro g amat
    obtain ⟨hB, hSup, hL6, _, hCmp, hRow⟩ := hSelect n hn
    rw [← hBs n hn] at hB hSup hL6 hRow
    refine ⟨hCmp, fun i => comparisonColorRead.contDiff.comp_contDiffOn (hB i), ?_, ?_, hRow⟩
    · intro i x hx
      exact ((hReadNorm (Bs n i x)).trans (mul_le_mul_of_nonneg_left (hSup i x hx) hKr)).trans hMStage
    · intro i j
      obtain ⟨hMem, hLe⟩ := comparison_same_matrix_read_l6 comparisonAnnulus_open (Bs n i) j
        (hB i) (hL6 j i).1 Kr hKr hReadNorm
      exact ⟨hMem, (hLe.trans (mul_le_mul_of_nonneg_left (hL6 j i).2 hKr)).trans hMStage⟩
  obtain ⟨Cmat, hCmat, hMatBound⟩ := comparison_same_uniform_ordered_matrix_rows comparisonAnnulus_open
    N cmp (fun n i x => matrixRead (Bs n i x)) (fun i x => matrixRead (base i x)) M (le_max_left _ _)
    hBaseSmooth (fun i j x hx => ⟨((hBaseNorm i j x hx).1).trans hMBase,
      ((hBaseNorm i j x hx).2).trans hMBase⟩) hMat
  let C := max Cstage Cmat
  refine ⟨C, Bs, ?_⟩
  dsimp only
  refine ⟨hCmat.trans_le (le_max_right _ _), ?_, ?_⟩
  · intro n hn
    obtain ⟨hCompCont, hDeck, hSphere, hDiv, hWeak, _⟩ := hData n hn
    obtain ⟨hB, hSup, hL6, hRead, hCmp, hRow⟩ := hSelect n hn
    rw [← hBs n hn] at hB hSup hL6 hRead hRow
    obtain ⟨hFirst, hSecond⟩ := hMatBound n hn
    refine ⟨hB, fun x hx i => (hSup i x hx).trans (le_max_left _ _),
      fun j i => ⟨(hL6 j i).1, (hL6 j i).2.trans (le_max_left _ _)⟩, hRead,
      hCmp, hDeck, hRow, fun j i => ⟨(hSecond i j).1, (hSecond i j).2.trans (le_max_right _ _)⟩, ?_, hSphere⟩
    have hD := comparison_same_pointwise_divergence comparisonAnnulus_open (Bs n) (J n)
      hB (hRead.mono fun _ h => h.2) hDiv
    have hF := comparison_same_pointwise_curvature comparisonAnnulus_open (Bs n) (A n) (J n)
      Fbase (cmp n) hB hCompCont hBaseCurv hRead hWeak
    exact fun x hx => ⟨fun k => (hFirst k x hx).trans (le_max_right _ _), hD x hx, hF x hx⟩
  · have hEv : ∀ᶠ n in atTop, ∀ i, Bs n i =ᵐ[νc] A n i := by
      filter_upwards [eventually_ge_atTop N] with n hn i
      rw [hBs n hn]
      exact (hSelect n hn).2.2.2.1.mono fun _ h => h.1 i
    exact comparisonAnnulus_same_strong_l3 A Bs w Breg hWeakStrong hEv hBreg


private theorem comparison_flat_delta_exact
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : Fin 4 → Jet p) :
    metricDelta (fun _ => 1) (fun _ => 1) a =
      fun x => -(∑ i : Fin 4, (a i).2 i x) := by
  classical
  funext x
  simp [metricDelta, physicalDelta, Matrix.one_apply, ite_smul]


private theorem attach_same_fixed_annulus_comparisons
    (parent : OriginalObservedCountableAtlasSmoothsItsSameWholeBallWeakASDLimit.ExpectedActualObservedCountableAtlasSmoothsItsSameWholeBallWeakASDLimit) :
    ExpectedActualObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges := by
  classical
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    parent m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, ?_⟩
  intro x₀ a₀ budget z₀ radius₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  obtain ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, hCountable, hCore⟩ :=
    hObservation x₀ a₀ budget z₀ radius₀ hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  refine ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, ?_, hCore⟩
  intro r hr hrUpper I K P
  obtain ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, hAnchor⟩ :=
    hCountable r hr hrUpper
  refine ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, ?_⟩
  obtain ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, hPairs⟩ := hAnchor
  refine ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, ?_⟩
  intro g T Uloc W stored u a Jdel h b jb H₁ H₂ ψ
  obtain ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, hConnectionData⟩ := hPairs
  refine ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, ?_⟩
  obtain ⟨hScale, hClassical, indexAt, hAt, hDensity, hConnection⟩ := hConnectionData
  refine ⟨hScale, hClassical, indexAt, hAt, ?_, hConnection⟩
  obtain ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal,
    hFrows, hFenergy, hFintegrable, hDeckEnergy⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal,
    hFrows, hFenergy, hFintegrable, ?_⟩
  obtain ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul,
    hTransport, hStageInv, hCases⟩ := hDeckEnergy
  refine ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul, hTransport, hStageInv, ?_⟩
  rcases hCases with hBounded | hFar
  · obtain ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, hMoving⟩ := hBounded
    refine Or.inl ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, ?_⟩
    obtain ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, hGaugeRows⟩ := hMoving
    refine ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, ?_⟩
    obtain ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, Λ, hΛLocal, hΛSmooth, hΛOne, hΛMul,
      hΛRows, hAxisModel⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, Λ, hΛLocal, hΛSmooth, hΛOne, hΛMul,
      hΛRows, ?_⟩
    obtain ⟨hAxisSmooth, hAxisLiftSmooth, hAxisLiftOne, hAxisLiftMul, hAxisLiftRows,
      hAxisCurvature, hAxisASD, hAxisPullF, hAxisDensity, hAxisTrace,
      Q, P, Ru, Arad, hQ, hP, hPValue, hRuZero, hRuSmooth, hRuDeck, hAradSmooth, hAradValue,
      hAradDeck, hRadCurvature, hInvert⟩ := hAxisModel
    refine ⟨hAxisSmooth, hAxisLiftSmooth, hAxisLiftOne, hAxisLiftMul, hAxisLiftRows,
      hAxisCurvature, hAxisASD, hAxisPullF, hAxisDensity, hAxisTrace,
      Q, P, Ru, Arad, hQ, hP, hPValue, hRuZero, hRuSmooth, hRuDeck, hAradSmooth, hAradValue,
      hAradDeck, hRadCurvature, ?_⟩
    intro Pstar Ainv Finv AinvRead fInv
    obtain ⟨hInvInv, hInvDeck, hInvSmooth, hInvCurv, hInvPullA, hInvPullF, hInvInt,
      hInvSmall, X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hShell⟩ := hInvert
    refine ⟨hInvInv, hInvDeck, hInvSmooth, hInvCurv, hInvPullA, hInvPullF, hInvInt,
      hInvSmall, X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
    intro ρ hρ
    obtain ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
      R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData,
      N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup,
      hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hCharts, hPatchMap, hPatchMove, hPatchOne, hPatchMul, hPatchRows,
      hPatchSmall, hAfterPatch⟩ := hShell ρ hρ
    refine ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
      R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData,
      N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup,
      hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hCharts, hPatchMap, hPatchMove, hPatchOne, hPatchMul, hPatchRows,
      hPatchSmall, ?_⟩
    obtain ⟨tShell, rowLim, hShellMono, hShellStart, hShellLimit, hLimOne, hLimCocycle,
      hLimAxis, hFrameData⟩ := hAfterPatch
    refine ⟨tShell, rowLim, hShellMono, hShellStart, hShellLimit, hLimOne, hLimCocycle, hLimAxis, ?_⟩
    obtain ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConnected,
      hAnnDeck, hAnnCover, hFrameLocal, hFrameSame, hFrameDeck, hAnnStages⟩ := hFrameData
    refine ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConnected,
      hAnnDeck, hAnnCover, hFrameLocal, hFrameSame, hFrameDeck, ?_⟩
    obtain ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, hCutData⟩ := hAnnStages
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, ?_⟩
    obtain ⟨cutRadius, hCutRows, hCutSmall, hFillData⟩ := hCutData
    refine ⟨cutRadius, ?_⟩
    intro S surf cAnn cJet rcut cutPoint coeffTrace dTrace normalTrace tangentialTrace
      projection dNormal dTangential clutchRead size₆
    refine ⟨hCutRows, hCutSmall, ?_⟩
    obtain ⟨cutoff, unitRead, hCutSmooth, hCutRange, hCutOff, hCutOn, hUnitRead,
      hFillRows, hFillSmall, hOutsideData⟩ := hFillData
    refine ⟨cutoff, unitRead, ?_⟩
    intro fill fillJet fillCurvature sizeAt
    refine ⟨hCutSmooth, hCutRange, hCutOff, hCutOn, hUnitRead, hFillRows, hFillSmall, ?_⟩
    obtain ⟨gap, radiusExt, outerField, hOutsideRows, hJoinedData⟩ := hOutsideData
    refine ⟨gap, radiusExt, outerField, ?_⟩
    intro Pout physicalScale puncturedRaw puncturedRawF outsideGauge outsideMatrix outsideJet outsideF
    refine ⟨hOutsideRows, ?_⟩
    intro physicalCut coordinate joined joinedJet joinedF joinedPlus
    obtain ⟨hCutDecay, hCutPos, hTraceMatch, hJoinedWeak, hJoinedDeck, hJoinedOuter,
      hJoinedCore, hWholeData⟩ := hJoinedData
    refine ⟨hCutDecay, hCutPos, hTraceMatch, hJoinedWeak, hJoinedDeck, hJoinedOuter, hJoinedCore, ?_⟩
    obtain ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hTraceRead,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW, _, hEachBall⟩ := hWholeData
    obtain ⟨δL, Cstage, hδL, hCstage, hApplyStage⟩ :=
      comparison_same_stage_on_fixed_annulus basisColor tr₂ hTrace₂
    let δ := min δW δL
    refine ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δ, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hTraceRead,
      hεG, hδG, hCG, lt_min hδW hδL, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW, ?_, ?_⟩
    · exact comparison_same_bootstrap_radius fInv εG CG δW δL hεG hCG hδW hδL
        (fun Q hQ hSub => (hInvInt Q hQ hSub).1) hInvSmall
    · intro Rb hRb Kb μb
      obtain ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftSmall, hSoftEnergy, hCoulomb⟩ :=
        hEachBall Rb hRb
      refine ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftSmall, hSoftEnergy, ?_⟩
      intro hRbOne hMass
      obtain ⟨Ncg, v, Ucg, acg, a₄, a₁₂, hNcg, hStages, hPlus,
        sC, w, w₄, hMono, hSubStart, hL2, hL3, hWeak, hRead, hδLimit,
        hNormal, hDelta, hASD, hDeck, hCutLate, hRegular⟩ := hCoulomb hRbOne hMass
      refine ⟨Ncg, v, Ucg, acg, a₄, a₁₂, hNcg, hStages, hPlus,
        sC, w, w₄, hMono, hSubStart, hL2, hL3, hWeak, hRead, hδLimit,
        hNormal, hDelta, hASD, hDeck, hCutLate, ?_⟩
      intro hSmall
      let softF := fun n x i j => curvatureRow (fun k => soft n k x)
        (fun l k => derivativeRow (soft n k) l x) i j
      let energy := fun n => ∫ x, coordinateTwoSquare (softF n x) ∂μb
      let energyLim := ∫ x, fInv x ∂μb
      let A := fun n i x => (acg (sC n) i).val.1 x
      let J := fun n j i x => (acg (sC n) i).val.2 j x
      let A₄ := fun n => a₄ (sC n)
      let weakLimit := fun i x => (w i).val.1 x
      have hEnerNonneg (n : ℕ) : 0 ≤ energy n :=
        integral_nonneg fun x => by
          unfold coordinateTwoSquare
          positivity
      have hStageRead (n : ℕ) :
          (∀ i, (fun x : E4 => A₄ n i x) =ᵐ[μ] A n i) ∧
          ‖A₄ n‖ ≤ CG * Real.sqrt (energy (sC n)) := by
        obtain ⟨hEner, _, _, _, _, _, _, _, _, _, _, _, hRead₄, _, hNorm, _⟩ :=
          hStages (sC n) (hSubStart n)
        refine ⟨fun i => (hRead₄ i).1, ?_⟩
        rw [hEner, ENNReal.toReal_ofReal (hEnerNonneg (sC n))] at hNorm
        exact (le_add_of_nonneg_left (norm_nonneg (fun i => (P₃₂ (acg (sC n) i)).val))).trans hNorm
      have hThreshold := comparison_same_stage_and_limit_threshold δW δL CG energyLim hδW hδL
        (fun n => energy (sC n)) (hSoftEnergy.comp hMono.tendsto_atTop)
        A weakLimit A₄ w₄ (fun n => (hStageRead n).1) hRead hL3
        (Filter.Eventually.of_forall fun n => (hStageRead n).2)
      obtain ⟨hSmallOld, hLimit₄, Nδ, hLate₄⟩ := hThreshold.2 hSmall
      obtain ⟨_, hW16, Breg, hRegSmooth, hRegAe, hRegRows, hRegDeck⟩ := hRegular hSmallOld
      refine ⟨hLimit₄, hW16, Breg, hRegSmooth, hRegAe, hRegRows, hRegDeck, ?_⟩
      obtain ⟨Ncut, hLateCut⟩ := eventually_atTop.1 (hCutLate (1 / 96) (by norm_num))
      let N := max Nδ Ncut
      let normalized := fun l => dilatedConnection Rb (soft l)
      let Fnorm := fun l x i j => originalCurvature (normalized l) i j x
      let extFactor := fun n (x : E4) => outsideGauge (sC n) (coordinate (sC n) (Rb • x))
      let inputGauge := fun n => Ucg (sC n)
      let baseRead := fun i (x : E4) => Rb • Ainv i (Rb • x)
      let baseCurv := fun (x : E4) i j => Rb ^ 2 • Finv (Rb • x) i j
      have hBaseNative (i : Fin 4) : ContDiffOn ℝ ∞ (baseRead i) Pstar := by
        have hMap : MapsTo (fun x : E4 => Rb • x) Pstar Pstar := fun x hx => smul_ne_zero hRb.ne' hx
        exact ((hInvSmooth i).comp (contDiff_id.const_smul Rb).contDiffOn hMap).const_smul Rb
      obtain ⟨hBaseSmooth, Kbase, hBaseNorm⟩ := comparison_same_base_read_bounded baseRead hBaseNative
      have hBaseFinv (x : E4) (hx : x ≠ 0) (i j : Fin 4) :
          matrixRead (Finv x i j) =
            nativeMatrixCurvature (fun k y => matrixRead (Ainv k y))
              (fun l k => derivativeRow (fun y => matrixRead (Ainv k y)) l) i j x :=
        ((hInvCurv x hx).1 i j).1
      have hBaseCurv := (comparison_same_dilated_base_smoothness Rb hRb Ainv Finv hInvSmooth hBaseFinv).2
      obtain ⟨_, Kr, hKr, hReadNorm, _⟩ :=
        the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
      have hSubWin : comparisonAnnulus ⊆ comparisonBufferedAnnulus := by
        intro x hx
        exact ⟨(by norm_num : (1 / 96 : ℝ) < 1 / 48).trans hx.1,
          hx.2.trans (by norm_num : (7 / 64 : ℝ) < 15 / 128)⟩
      have hRowsOutside (n : ℕ) (hn : N ≤ n) :
        let cmp := fun x => inputGauge n x * extFactor n x
        ContinuousOn cmp comparisonAnnulus ∧
        (∀ d x, x ∈ comparisonAnnulus → cmp (Oaxis d x) = actualFiniteDeckLift ν ell d * cmp x * (actualFiniteDeckLift ν ell d)⁻¹) ∧
        (∀ θ : Sphere, cmp ((1 / 16 : ℝ) • θ.1) = inputGauge n ((1 / 16 : ℝ) • θ.1) * clutchRead (sC n) θ) ∧
        (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus, (∑ k : Fin 4, J n k k x) = 0) ∧
        (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus, ∀ i j,
          curvatureRow (fun k => A n k x) (fun j k => J n j k x) i j = actualAd (cmp x) (baseCurv x i j)) ∧
        ∃ B : Fin 4 → E4 → V,
          (∀ i, ContDiffOn ℝ ∞ (B i) comparisonAnnulus) ∧
          (∀ i x, x ∈ comparisonAnnulus → ‖B i x‖ ≤ Cstage) ∧
          (∀ j i, MemLp (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus) ∧
            (eLpNorm (derivativeRow (B i) j) 6 ((volume : Measure E4).restrict comparisonAnnulus)).toReal ≤ Cstage) ∧
          (∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
            (∀ i, B i x = A n i x) ∧ ∀ j i, derivativeRow (B i) j x = J n j i x) ∧
          ContDiffOn ℝ ∞ (fun x => (cmp x : Matrix2)) comparisonAnnulus ∧
          ∀ i x, x ∈ comparisonAnnulus →
            derivativeRow (fun y => (cmp y : Matrix2)) i x =
              (cmp x : Matrix2) * matrixRead (baseRead i x) - matrixRead (B i x) * (cmp x : Matrix2) := by
            let l := sC n
            have hCg : Ncg ≤ l := hSubStart n
            have hSoft : Nsoft ≤ l := hNcg.trans hCg
            have hTail : Ntail ≤ l := hSoftStart.trans hSoft
            have hScale : 0 < physicalScale l := by
              dsimp [physicalScale]
              positivity
            have hCut : 0 < physicalCut l := hCutPos l hTail
            obtain ⟨_, hRcut, hFarCut, _, _, _, _, hExt, hExtDeck, _, hClutch,
              _, _, _, hExtRow, _⟩ := hOutsideRows l hTail
            obtain ⟨_, hSoftSmooth, hSoftEq, hSoftF, _, _, _, _⟩ := hSoftRows l hSoft
            obtain ⟨_, _, hNormF, hWeakV, hMeas, hUCont, hURead, hUDeck, hGaugeRows,
              _, _, hDiv, _, _, _, hCurv⟩ := hStages l hCg
            have hCutLate' := hLateCut n ((le_max_right _ _).trans hn)
            have hAfter (x : E4) (hx : x ∈ comparisonBufferedAnnulus) :
                3 * physicalCut l < ‖Rb • x‖ := by
              rw [norm_smul, Real.norm_of_nonneg hRb.le]
              exact hCutLate'.trans (mul_lt_mul_of_pos_left hx.1 hRb)
            have hJoinedValue (i : Fin 4) (x : E4) (hx : physicalCut l < ‖x‖) :
                joined l i x = (physicalScale l)⁻¹ • outerField l i ((physicalScale l)⁻¹ • x) := by
              simp only [joined, ite_eq_right (not_le_of_gt hx), coordinate]
            have hJoinedCurv (x : E4) (hx : physicalCut l < ‖x‖) :
                (∀ i j, joinedF l x i j = actualAd (outsideGauge l ((physicalScale l)⁻¹ • x)) (Finv x i j)) ∧
                (∀ q : Fin 6, joinedF l x (pairFirst q) (pairSecond q) +
                  joinedF l x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) :=
              ⟨(hJoinedOuter l hTail x hx).1, (hJoinedOuter l hTail x hx).2.1⟩
            obtain ⟨hNorm, hNormFtransport, hNoForce⟩ := comparison_normalized_exterior_on
              comparisonBufferedAnnulus Rb (physicalScale l) (physicalCut l) hCut
              (soft l) (joined l) (outerField l) (softF l) (joinedF l) Finv
              (outsideGauge l) hSoftEq hJoinedValue hSoftF hJoinedCurv hNormF hAfter
            have hNormSmooth (i : Fin 4) : ContDiff ℝ ∞ (normalized l i) := by
              change ContDiff ℝ ∞ (fun x : E4 => Rb • soft l i (Rb • x))
              exact ((hSoftSmooth i).comp (contDiff_id.const_smul Rb)).const_smul Rb
            have hFContinuous (i j : Fin 4) : ContinuousOn (fun x => Fnorm l x i j) comparisonBufferedAnnulus :=
              comparison_continuous_curvature_row isOpen_univ (normalized l)
                (fun k => (hNormSmooth k).contDiffOn) i j |>.mono (subset_univ _)
            obtain ⟨hExtSmooth, hExtClassical⟩ := comparisonAnnulus_exterior_matrix_rows Rb
              (physicalScale l) hRb hScale (fun x => (outsideGauge l x : Matrix2)) Ainv
              (outerField l) (normalized l) hExt hExtRow (fun i x hx => hNorm i x (hSubWin hx))
            obtain ⟨hCompM, hCompDeck⟩ := comparisonAnnulus_actual_product Oaxis (actualFiniteDeckLift ν ell)
              (Ucg l) (outsideGauge l) Rb (physicalScale l) hRb hScale
              hUCont hUDeck hExt.continuousOn hExtDeck
            have hComp : ContinuousOn (fun x => inputGauge n x * extFactor n x) comparisonAnnulus :=
              Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hCompM
            have hSphere := comparisonAnnulus_same_sphere_product Rb (physicalScale l) (cutRadius l : ℝ)
              (gap l) hRb hScale
              ((hLateCut n ((le_max_right _ _).trans hn)).trans
                (mul_lt_mul_of_pos_left (by norm_num : (1 / 96 : ℝ) < 1 / 48) hRb))
              (by linarith : (3 / 4 : ℝ) < (cutRadius l : ℝ))
              hFarCut (Ucg l) (outsideGauge l) _ hClutch
            have hμcmp : (volume : Measure E4).restrict comparisonAnnulus ≤ μ :=
              Measure.restrict_mono comparisonAnnulus_subset_ball le_rfl
            have hWeakCurv := comparisonAnnulus_actual_curvature (inputGauge n) (extFactor n)
              (fun x i j => curvatureRow (fun k => A n k x) (fun j k => J n j k x) i j)
              (Fnorm l) baseCurv (ae_mono hμcmp hCurv) (fun x hx => hNormFtransport x (hSubWin hx))
            have hDrop₀ : ∀ᵐ x ∂μ, ∀ i, (P₃₂ (acg l i)).val.1 x = A n i x :=
              eventually_all.2 fun i => hTraceRead.1 (acg l i)
            have hDrop₁ : ∀ᵐ x ∂μ, ∀ j i, (P₃₂ (acg l i)).val.2 j x = J n j i x :=
              eventually_all.2 fun j => eventually_all.2 fun i => hTraceRead.2.1 (acg l i) j
            have hStageDiv : ∀ᵐ x ∂μ, (∑ k : Fin 4, J n k k x) = 0 := by
              filter_upwards [hDiv] with x hx
              have hFlat := congrArg (fun f : E4 → V => f x)
                (comparison_flat_delta_exact (fun i => (acg l i).val))
              have hNeg : -(∑ k : Fin 4, J n k k x) = 0 := hFlat.symm.trans hx
              exact neg_eq_zero.1 hNeg
            have hLocalDiv : metricDelta (fun _ => 1) (fun _ => 1)
                (fun i => (P₃₂ (acg l i)).val) =ᵐ[μ] (0 : E4 → V) := by
              filter_upwards [hStageDiv, hDrop₁] with x hx hJx
              simp only [comparison_flat_delta_exact, Pi.zero_apply, neg_eq_zero]
              rw [Finset.sum_congr rfl (fun i _ => hJx i i)]
              exact hx
            have hLocCurv : ∀ᵐ x ∂μ, ∀ i j,
                curvatureRow (fun k => (P₃₂ (acg l k)).val.1 x)
                  (fun j k => (P₃₂ (acg l k)).val.2 j x) i j = actualAd (inputGauge n x) (Fnorm l x i j) := by
              filter_upwards [hCurv, hDrop₀, hDrop₁] with x hc hAx hJx
              intro i j
              exact (comparison_curvature_respects_same_rows _ _ _ _ hAx hJx i j).trans (hc i j)
            have hLocalRead (i : Fin 4) : (fun x : E4 => A₄ n i x) =ᵐ[μ] fun x =>
                (P₃₂ (acg l i)).val.1 x :=
              ((hStageRead n).1 i).trans (hTraceRead.1 (acg l i)).symm
            obtain ⟨B, hBsmooth, hBnorm, hB6, hBread⟩ := hApplyStage
              (fun k => P₃₂ (acg l k)) (A₄ n) (inputGauge n) (Fnorm l)
              (hLate₄ n ((le_max_left _ _).trans hn)) hMeas hLocalRead hLocalDiv hFContinuous hNoForce hLocCurv
            have hReadBraw : ∀ᵐ x ∂(volume : Measure E4).restrict comparisonAnnulus,
                (∀ i, B i x = A n i x) ∧ ∀ j i, derivativeRow (B i) j x = J n j i x := by
              filter_upwards [hBread, ae_mono hμcmp hDrop₀, ae_mono hμcmp hDrop₁] with x hx hv hj
              exact ⟨fun i => (hx.1 i).trans (hv i), fun j i => (hx.2 j i).trans (hj j i)⟩
            have hCompSmooth := comparison_same_cg_gauge_on_open_window comparisonAnnulus
              comparisonAnnulus_open comparisonAnnulus_subset_ball (inputGauge n) (extFactor n) (v l)
              (A n) (normalized l) (J n) (fun j i => direction (normalized l i) j)
              B baseRead hWeakV hUCont hURead hGaugeRows (hReadBraw.mono fun _ h => h.1)
              (fun i => ⟨hBsmooth i, (hNormSmooth i).contDiffOn⟩) hExtSmooth hExtClassical
            exact ⟨hComp, hCompDeck, hSphere, ae_mono hμcmp hStageDiv, hWeakCurv,
              B, hBsmooth, hBnorm, hB6, hReadBraw, hCompSmooth.1, hCompSmooth.2⟩
      obtain ⟨Ccmp, Bseq, hComparison⟩ := comparison_close_same_fixed_annulus_family N
        (fun d x => Oaxis d x) (actualFiniteDeckLift ν ell) inputGauge extFactor
        (fun n => clutchRead (sC n)) A J baseRead baseCurv weakLimit Breg Cstage Kbase Kr hKr.le
        hReadNorm hBaseSmooth hBaseNorm hBaseCurv hL3
        (fun i => hRegAe.mono fun _ h => h.1 i) hRowsOutside
      exact ⟨N, Ccmp, Bseq, hComparison⟩
  · exact Or.inr hFar



theorem the_actual_observed_countable_atlas_builds_its_same_fixed_annulus_comparison_gauges :
    ExpectedActualObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges :=
  attach_same_fixed_annulus_comparisons
    OriginalObservedCountableAtlasSmoothsItsSameWholeBallWeakASDLimit.the_actual_observed_countable_atlas_smooths_its_same_whole_ball_weak_asd_limit

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges

-- Apply the same proof limits to the generated whole-contract checker.
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000
