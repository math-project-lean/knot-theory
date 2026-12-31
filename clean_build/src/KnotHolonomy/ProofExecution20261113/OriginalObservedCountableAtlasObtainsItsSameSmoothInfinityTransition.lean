import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSamePhysicalEnergyDensity
import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy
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

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasObtainsItsSameSmoothInfinityTransition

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

def ExpectedActualObservedCountableAtlasObtainsItsSameSmoothInfinityTransition : Prop :=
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
                                                                                     (∀ i, Tendsto (fun n => eLpNorm (fun x => Bseq n i x - Breg i x) 3 μcmp) atTop (𝓝 0)) ∧
                                                                                     ∃ (sT : ℕ → ℕ) (Glim : E4 → SU2),
                                                                                       let Kcmp : Set E4 := {x : E4 | (1 / 32 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 32}
                                                                                       let Ocore : Set E4 := {x : E4 | (1 / 32 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 32}
                                                                                       let μcore := (volume : Measure E4).restrict Ocore
                                                                                       let GlimMat := fun x => (Glim x : Matrix2)
                                                                                       StrictMono sT ∧ (∀ k, Ncmp ≤ sT k) ∧
                                                                                       ContinuousOn GlimMat Kcmp ∧
                                                                                       TendstoUniformlyOn (fun k => compareMat (sT k)) GlimMat atTop Kcmp ∧
                                                                                       ContDiffOn ℝ ∞ GlimMat Ocore ∧
                                                                                       (∀ d x, x ∈ Kcmp → Glim (Odeck d x) = τdeck d * Glim x * (τdeck d)⁻¹) ∧
                                                                                       (∀ i, Tendsto (fun k => eLpNorm
                                                                                         (fun x => derivativeRow (compareMat (sT k)) i x - derivativeRow GlimMat i x) 3 μcore) atTop (𝓝 0)) ∧
                                                                                       (∀ k x, x ∈ Ocore →
                                                                                         derivativeRow GlimMat k x = GlimMat x * matrixRead (baseRead k x) -
                                                                                           matrixRead (Breg k x) * GlimMat x) ∧
                                                                                       (∀ x ∈ Ocore, ∀ i j, Freg x i j = actualAd (Glim x) (baseCurv x i j)) ∧
                                                                                       TendstoUniformly
                                                                                         (fun k (θ : S) =>
                                                                                           ((U (sC (sT k)) (rcmp • θ.1) * clutchRead (sC (sT k)) θ : SU2) : Matrix2))
                                                                                         (fun θ : S => GlimMat (rcmp • θ.1)) atTop)))))))))) ∨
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

set_option maxHeartbeats 900000


set_option backward.isDefEq.respectTransparency false

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow overlapRelativeSecondRow
    the_actual_relative_first_row_differentiates_to_its_ordered_second_row)

open private isClosed_actual_specialUnitary from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
open private su2_norm_le_one norm_matrix_mul_le mulBoundConst mulBoundConst_pos
  integrable_smul_of_memLp_one direction_continuous direction_hasCompactSupport from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private def comparisonBuffer : Set E4 := {x | (1 / 48 : ℝ) < ‖x‖ ∧ ‖x‖ < 7 / 64}
private def comparisonCompact : Set E4 := {x | (1 / 32 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 32}
private def comparisonCore : Set E4 := {x | (1 / 32 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 32}

private theorem comparisonCore_open : IsOpen comparisonCore :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem comparisonCore_subset : comparisonCore ⊆ comparisonCompact :=
  fun _ h => ⟨h.1.le, h.2.le⟩

private theorem comparisonBuffer_open : IsOpen comparisonBuffer :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem comparisonCompact_subset : comparisonCompact ⊆ comparisonBuffer :=
  fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem comparisonCompact_compact : IsCompact comparisonCompact := by
  have h : comparisonCompact = {x : E4 | (1 / 32 : ℝ) ≤ ‖x‖} ∩ Metric.closedBall 0 (3 / 32) := by
    ext x
    simp only [comparisonCompact, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

private theorem comparisonCompact_ball {x : E4} (hx : x ∈ comparisonCompact) :
    Metric.ball x (1 / 200) ⊆ comparisonBuffer := by
  intro y hy
  have hd : ‖y - x‖ < (1 / 200 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hu := norm_sub_norm_le y x
  have hl := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at hl
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem comparisonCore_ball : comparisonCore ⊆ Ball := by
  intro x hx
  change x ∈ Metric.ball 0 1
  rw [Metric.mem_ball, dist_zero_right]
  linarith [hx.2]

private theorem basis_operator_bound (D : E4 →L[ℝ] Matrix2) :
    ‖D‖ ≤ ∑ i : Fin 4, ‖D (S4StereographicMetric.basis i)‖ := by
  let b := S4StereographicMetric.basis
  apply ContinuousLinearMap.opNorm_le_bound D (Finset.sum_nonneg fun i _ => norm_nonneg (D (b i)))
  intro z
  have hz : z = ∑ i : Fin 4, z i • b i := by
    ext j
    simp [b, S4StereographicMetric.basis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    _ ≤ ∑ i : Fin 4, ‖D (z i • b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖z i‖ * ‖D (b i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin 4, ‖z‖ * ‖D (b i)‖ := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]


private theorem comparison_compact_subsequence (N : ℕ) (C : ℝ) (hC : 0 < C)
    (G : ℕ → E4 → SU2)
    (hG : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (fun x => (G n x : Matrix2)) comparisonBuffer)
    (hD : ∀ n, N ≤ n → ∀ x ∈ comparisonBuffer, ∀ i,
      ‖derivativeRow (fun y => (G n y : Matrix2)) i x‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (g : E4 → SU2), StrictMono s ∧ (∀ n, N ≤ s n) ∧
      ContinuousOn (fun x => (g x : Matrix2)) comparisonCompact ∧
      TendstoUniformlyOn (fun n x => (G (s n) x : Matrix2))
        (fun x => (g x : Matrix2)) atTop comparisonCompact := by
  classical
  let K := comparisonCompact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comparisonCompact_compact
  let f (n : ℕ) : K →ᵇ Matrix2 :=
    ContinuousMap.isometryEquivBoundedOfCompact K Matrix2
      ⟨_, ((hG (N + n) (Nat.le_add_right _ _)).continuousOn.mono comparisonCompact_subset).domRestrict⟩
  have hf (n : ℕ) (x : K) : f n x = (G (N + n) x : Matrix2) := rfl
  have hOp (n : ℕ) (z : E4) (hz : z ∈ comparisonBuffer) :
      ‖fderiv ℝ (fun y => (G (N + n) y : Matrix2)) z‖ ≤ 4 * C := by
    refine (basis_operator_bound _).trans ?_
    simpa [derivativeRow] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun i _ => hD (N + n) (Nat.le_add_right _ _) z hz i)
  have hLip (n : ℕ) (x y : K) : dist (f n x) (f n y) ≤ (4 * C + 400) * dist x y := by
    have hxy : dist x y = dist (x : E4) (y : E4) := rfl
    by_cases hd : dist x y < (1 / 200 : ℝ)
    · have hx : (x : E4) ∈ Metric.ball (x : E4) (1 / 200) := Metric.mem_ball_self (by norm_num)
      have hy : (y : E4) ∈ Metric.ball (x : E4) (1 / 200) := by
        rw [Metric.mem_ball, dist_comm, ← hxy]
        exact hd
      have hs := comparisonCompact_ball x.property
      have hn (z : E4) (hz : z ∈ comparisonBuffer) :=
        ((hG (N + n) (Nat.le_add_right _ _)).contDiffAt (comparisonBuffer_open.mem_nhds hz)).differentiableAt (by simp)
      have hl := (convex_ball (x : E4) (1 / 200)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => hn z (hs hz)) (fun z hz => hOp n z (hs hz)) hy hx
      rw [hf, hf, hxy, dist_eq_norm, dist_eq_norm]
      exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · calc
        dist (f n x) (f n y) ≤ ‖f n x‖ + ‖f n y‖ := by
          rw [dist_eq_norm]
          exact norm_sub_le _ _
        _ ≤ 2 := by
          rw [hf, hf]
          linarith [su2_norm_le_one (G (N + n) x), su2_norm_le_one (G (N + n) y)]
        _ ≤ (4 * C + 400) * dist x y := by
          nlinarith [le_of_not_gt hd, dist_nonneg (x := x) (y := y), mul_nonneg hC.le
            (show 0 ≤ dist x y from dist_nonneg)]
  have hEqui : Equicontinuous ((↑) : range f → K → Matrix2) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (4 * C + 400) * r)
      (by simpa using (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul (4 * C + 400))
    rintro x y ⟨_, n, rfl⟩
    exact hLip n x y
  have hCompact : IsCompact (closure (range f)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Matrix2) 1)
      (isCompact_closedBall _ _) (range f) (by
        rintro u x ⟨n, rfl⟩
        simpa [hf] using su2_norm_le_one (G (N + n) x)) hEqui
  obtain ⟨u, _, t, ht, hu⟩ :=
    hCompact.tendsto_subseq (x := f) (fun n => subset_closure ⟨n, rfl⟩)
  have huG : ∀ x : K, u x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro x
    apply isClosed_actual_specialUnitary.mem_of_tendsto
      ((((BoundedContinuousFunction.lipschitz_eval_const x).continuous).tendsto u).comp hu)
    exact Eventually.of_forall fun n => (G (N + t n) x).property
  let g (x : E4) : SU2 := if hx : x ∈ K then ⟨u ⟨x, hx⟩, huG ⟨x, hx⟩⟩ else 1
  have hg (x : E4) (hx : x ∈ K) : (g x : Matrix2) = u ⟨x, hx⟩ := by simp [g, hx]
  refine ⟨fun n => N + t n, g, fun x y hxy => Nat.add_lt_add_left (ht hxy) _, fun n => Nat.le_add_right N (t n),
    continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · exact u.continuous.congr (fun x => (hg x x.property).symm)
  · have hU := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hU ε hε] with n hn x hx
    simpa [hf, hg x hx, Function.comp_def] using hn (⟨x, hx⟩ : K)


open private isFiniteMeasure_restrict_of_subset_ball from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

open private matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy

private def comparisonRead : V →L[ℝ] Matrix2 := matrixReadLinear.toContinuousLinearMap

private theorem comparisonRead_apply (v : V) : comparisonRead v = matrixRead v := rfl

private theorem comparison_mul_cont {K : Set E4} {f g : E4 → Matrix2}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ContinuousOn (fun x => f x * g x) K := by
  obtain ⟨mul, _, _, hmul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  exact (mul.continuous₂.comp_continuousOn (hf.prodMk hg)).congr (fun x _ => (hmul (f x) (g x)).symm)

private abbrev comparisonMeasure := (volume : Measure E4).restrict comparisonCore

private theorem comparison_measurable {E : Type*} [NormedAddCommGroup E]
    {f : E4 → E} (hf : ContinuousOn f comparisonCore) :
    AEStronglyMeasurable f comparisonMeasure :=
  hf.aestronglyMeasurable comparisonCore_open.measurableSet

private theorem comparison_memLp {E : Type*} [NormedAddCommGroup E] {f : E4 → E}
    (h : ContinuousOn f comparisonCompact) (p : ℝ≥0∞) :
    MemLp f p comparisonMeasure := by
  let _ : IsFiniteMeasure comparisonMeasure := isFiniteMeasure_restrict_of_subset_ball comparisonCore_ball
  obtain ⟨M, hM⟩ := (comparisonCompact_compact.image_of_continuousOn h.norm).bddAbove
  exact MemLp.of_bound (comparison_measurable (h.mono comparisonCore_subset)) M
    ((ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet).mono
      (fun x hx => hM ⟨x, comparisonCore_subset hx, rfl⟩))

private theorem comparison_uniform_L3 (f : ℕ → E4 → Matrix2) (g : E4 → Matrix2)
    (hf : ∀ n, ContinuousOn (f n) comparisonCompact) (hg : ContinuousOn g comparisonCompact)
    (h : TendstoUniformlyOn f g atTop comparisonCompact) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) 3 comparisonMeasure) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure comparisonMeasure := isFiniteMeasure_restrict_of_subset_ball comparisonCore_ball
  let m : ℝ≥0∞ := comparisonMeasure univ ^ (1 / (3 : ℝ≥0∞).toReal)
  have hm : m ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hεlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * m) (𝓝 0) (𝓝 0) := by
    have hBase : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hBase (Or.inr hm)
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp hεlim).2 a ha)
  have hsmall : ENNReal.ofReal (δ / 2) * m < a :=
    hδa (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (δ / 2) (by positivity)] with n hn
  have hbound : eLpNorm (fun x => f n x - g x) 3 comparisonMeasure ≤
      eLpNorm (fun _ : E4 => δ / 2) 3 comparisonMeasure := by
    apply eLpNorm_mono_ae (comparison_measurable (((hf n).sub hg).mono comparisonCore_subset))
    filter_upwards [ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < δ / 2 by positivity)]
    change ‖f n x - g x‖ ≤ δ / 2
    simpa only [dist_eq_norm, norm_sub_rev] using (hn x (comparisonCore_subset hx)).le
  refine hbound.trans_lt ?_
  rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
  simpa [m, Real.enorm_eq_ofReal_abs, abs_of_pos (show 0 < δ / 2 by positivity)] using hsmall

private theorem lp_dominate_scale {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E4 → E} {v : E4 → F} {p : ℝ≥0∞} {ν : Measure E4} {c : ℝ}
    (hu : AEStronglyMeasurable u ν) (hc : 0 ≤ c) (h : ∀ᵐ x ∂ν, ‖u x‖ ≤ c * ‖v x‖) :
    eLpNorm u p ν ≤ ENNReal.ofReal c * eLpNorm v p ν := by
  have hmono : eLpNorm u p ν ≤ eLpNorm (c • v) p ν := by
    apply eLpNorm_mono_ae hu
    exact h.mono (fun x hx => by simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using hx)
  exact hmono.trans (by
    simpa [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc] using
      (eLpNorm_const_smul_le (c := c) (f := v) (p := p) (μ := ν)))

private theorem comparison_mul_L3 (f : ℕ → E4 → Matrix2) (g : ℕ → E4 → Matrix2)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ n, ContinuousOn (f n) comparisonCore)
    (hg : ∀ n, ContinuousOn (g n) comparisonCore)
    (hBound : ∀ n x, x ∈ comparisonCore → ‖g n x‖ ≤ M)
    (h : Tendsto (fun n => eLpNorm (f n) 3 comparisonMeasure) atTop (𝓝 0)) :
    (Tendsto (fun n => eLpNorm (fun x => f n x * g n x) 3 comparisonMeasure) atTop (𝓝 0)) ∧
    (Tendsto (fun n => eLpNorm (fun x => g n x * f n x) 3 comparisonMeasure) atTop (𝓝 0)) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal (mulBoundConst * M) * eLpNorm (f n) 3 comparisonMeasure)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have hp (n : ℕ) (x : E4) (hx : x ∈ comparisonCore) :
      ‖f n x * g n x‖ ≤ mulBoundConst * M * ‖f n x‖ ∧
      ‖g n x * f n x‖ ≤ mulBoundConst * M * ‖f n x‖ := by
    have hnonneg := mul_nonneg mulBoundConst_pos.le (norm_nonneg (f n x))
    constructor
    · exact (norm_matrix_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hBound n x hx)
        hnonneg).trans_eq (by ring))
    · exact (norm_matrix_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBound n x hx) mulBoundConst_pos.le) (norm_nonneg _))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
    exact lp_dominate_scale (comparison_measurable (comparison_mul_cont (hf n) (hg n)))
      (mul_nonneg mulBoundConst_pos.le hM)
      ((ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet).mono (fun x hx => (hp n x hx).1))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
    exact lp_dominate_scale (comparison_measurable (comparison_mul_cont (hg n) (hf n)))
      (mul_nonneg mulBoundConst_pos.le hM)
      ((ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet).mono (fun x hx => (hp n x hx).2))

private theorem comparison_sub_L3 (P Q : ℕ → E4 → Matrix2)
    (hP : Tendsto (fun n => eLpNorm (P n) 3 comparisonMeasure) atTop (𝓝 0))
    (hQ : Tendsto (fun n => eLpNorm (Q n) 3 comparisonMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (P n - Q n) 3 comparisonMeasure) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => eLpNorm (P n) 3 comparisonMeasure +
      eLpNorm (Q n) 3 comparisonMeasure) atTop (𝓝 0) := by simpa using hP.add hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => bot_le) fun n => ?_
  exact eLpNorm_sub_le (f := P n) (g := Q n) (p := 3) (μ := comparisonMeasure) (by norm_num)

private theorem comparison_rows_L3 (G : ℕ → E4 → SU2) (g : E4 → SU2)
    (a : ℕ → Fin 4 → E4 → V) (b c : Fin 4 → E4 → V)
    (hG : ∀ n, ContinuousOn (fun x => (G n x : Matrix2)) comparisonCompact)
    (hg : ContinuousOn (fun x => (g x : Matrix2)) comparisonCompact)
    (hU : TendstoUniformlyOn (fun n x => (G n x : Matrix2)) (fun x => (g x : Matrix2)) atTop comparisonCompact)
    (ha : ∀ n i, ContinuousOn (a n i) comparisonCompact)
    (hb : ∀ i, ContinuousOn (b i) comparisonCompact)
    (hc : ∀ i, ContinuousOn (c i) comparisonCompact)
    (hStrong : ∀ i, Tendsto (fun n => eLpNorm (fun x => a n i x - b i x) 3 comparisonMeasure) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun n => eLpNorm (fun x =>
      overlapRelativeRow (fun y => (G n y : Matrix2)) (a n) c i x -
      overlapRelativeRow (fun y => (g y : Matrix2)) b c i x) 3 comparisonMeasure) atTop (𝓝 0) := by
  intro i
  obtain ⟨M, hM, hRead, _⟩ :=
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.2
  let read : V →L[ℝ] Matrix2 := comparisonRead
  let H (n : ℕ) (x : E4) := (G n x : Matrix2)
  let L (x : E4) := (g x : Matrix2)
  let D (n : ℕ) (x : E4) := read (a n i x - b i x)
  let R (x : E4) := read (c i x)
  let B (x : E4) := read (b i x)
  have hH := comparison_uniform_L3 H L hG hg hU
  have hD : Tendsto (fun n => eLpNorm (D n) 3 comparisonMeasure) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ENNReal.ofReal M *
        eLpNorm (fun x => a n i x - b i x) 3 comparisonMeasure) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hStrong i) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
    exact lp_dominate_scale (comparison_measurable
      ((read.continuous.comp_continuousOn ((ha n i).sub (hb i))).mono comparisonCore_subset))
      hM.le (Eventually.of_forall fun x => hRead (a n i x - b i x))
  have hRc : ContinuousOn R comparisonCompact := read.continuous.comp_continuousOn (hc i)
  have hBc : ContinuousOn B comparisonCompact := read.continuous.comp_continuousOn (hb i)
  obtain ⟨Mr, hMr⟩ := (comparisonCompact_compact.image_of_continuousOn hRc.norm).bddAbove
  obtain ⟨Mb, hMb⟩ := (comparisonCompact_compact.image_of_continuousOn hBc.norm).bddAbove
  have hNormR (x : E4) (hx : x ∈ comparisonCore) : ‖R x‖ ≤ max 0 Mr :=
    (hMr ⟨x, comparisonCore_subset hx, rfl⟩).trans (le_max_right _ _)
  have hNormB (x : E4) (hx : x ∈ comparisonCore) : ‖B x‖ ≤ max 0 Mb :=
    (hMb ⟨x, comparisonCore_subset hx, rfl⟩).trans (le_max_right _ _)
  have hDelta (n : ℕ) : ContinuousOn (fun x => H n x - L x) comparisonCore :=
    ((hG n).sub hg).mono comparisonCore_subset
  have hDc (n : ℕ) : ContinuousOn (D n) comparisonCore :=
    (read.continuous.comp_continuousOn ((ha n i).sub (hb i))).mono comparisonCore_subset
  let P (n : ℕ) (x : E4) := (H n x - L x) * R x
  let Q (n : ℕ) (x : E4) := D n x * H n x
  let T (n : ℕ) (x : E4) := B x * (H n x - L x)
  have hP : Tendsto (fun n => eLpNorm (P n) 3 comparisonMeasure) atTop (𝓝 0) :=
    (comparison_mul_L3 _ _ _ (le_max_left _ _) hDelta
      (fun _ => hRc.mono comparisonCore_subset) (fun _ => hNormR) hH).1
  have hQ : Tendsto (fun n => eLpNorm (Q n) 3 comparisonMeasure) atTop (𝓝 0) :=
    (comparison_mul_L3 _ _ 1 zero_le_one hDc (fun n => (hG n).mono comparisonCore_subset)
      (fun n x _ => su2_norm_le_one (G n x)) hD).1
  have hT : Tendsto (fun n => eLpNorm (T n) 3 comparisonMeasure) atTop (𝓝 0) :=
    (comparison_mul_L3 _ _ _ (le_max_left _ _) hDelta
      (fun _ => hBc.mono comparisonCore_subset) (fun _ => hNormB) hH).2
  have hSum := comparison_sub_L3 (fun n => P n - Q n) T (comparison_sub_L3 P Q hP hQ) hT
  refine hSum.congr fun n => ?_
  have hEq : (fun x => overlapRelativeRow (H n) (a n) c i x - overlapRelativeRow L b c i x) =
      (P n - Q n) - T n := by
    funext x
    simp only [overlapRelativeRow, P, Q, T, D, R, B, read, Pi.sub_apply, map_sub]
    simp only [comparisonRead_apply]
    noncomm_ring
  exact congrArg (fun f : E4 → Matrix2 => eLpNorm f 3 comparisonMeasure) hEq.symm


open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    the_actual_relative_gauge_rows_make_the_same_transition_smooth)
private theorem comparison_classical_row_cont {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E4 → E} {O : Set E4}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (i : Fin 4) :
    ContinuousOn (derivativeRow f i) O :=
  (hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const

private theorem comparison_classical_test {f : E4 → Matrix2} {φ : E4 → ℝ}
    (hf : ContDiffOn ℝ ∞ f comparisonCore)
    (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ comparisonCore)
    (i : Fin 4) :
    (∫ x, φ x • derivativeRow f i x ∂comparisonMeasure) =
      -(∫ x, direction φ i x • f x ∂comparisonMeasure) := by
  have hZero {a : E4 → ℝ} (b : E4 → Matrix2) (hs : tsupport a ⊆ comparisonCore)
      {x : E4} (hx : x ∉ comparisonCore) : a x • b x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]
  have hInt {a : E4 → ℝ} {b : E4 → Matrix2} (ha : Continuous a) (haC : HasCompactSupport a)
      (haS : tsupport a ⊆ comparisonCore) (hb : ContinuousOn b comparisonCore) :
      Integrable (fun x => a x • b x) (volume : Measure E4) := by
    apply Continuous.integrable_of_hasCompactSupport _ (haC.of_isClosed_subset
      (isClosed_tsupport _) (tsupport_smul_subset_left a b))
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ comparisonCore
    · exact ha.continuousAt.smul (hb.continuousAt (comparisonCore_open.mem_nhds hx))
    · have hx' : x ∈ (tsupport a)ᶜ := fun hy => hx (haS hy)
      have hOff : (fun y => a y • b y) =ᶠ[𝓝 x] (fun _ => (0 : Matrix2)) := by
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx'] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact continuousAt_const.congr hOff.symm
  have hS' : tsupport (direction φ i) ⊆ comparisonCore :=
    (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans hS
  have hLeft := hInt hφ.continuous hC hS (comparison_classical_row_cont comparisonCore_open hf i)
  have hRight := hInt (direction_continuous hφ i) (direction_hasCompactSupport hC i) hS'
    hf.continuousOn
  have hBase := hInt hφ.continuous hC hS hf.continuousOn
  change (∫ x in comparisonCore, φ x • derivativeRow f i x) =
      -(∫ x in comparisonCore, direction φ i x • f x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hZero _ hS hx),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hZero _ hS' hx)]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hRight hLeft hBase
    (fun x _ => hφ.differentiable (by simp) x)
    (fun _ hx => (hf.contDiffAt (comparisonCore_open.mem_nhds (hS hx))).differentiableAt (by simp))

private theorem comparison_test_converges (f : ℕ → E4 → Matrix2) (g : E4 → Matrix2)
    (hf : ∀ n, ContinuousOn (f n) comparisonCompact)
    (hg : ContinuousOn g comparisonCompact)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 3 comparisonMeasure) atTop (𝓝 0))
    (a : E4 → ℝ) (ha : Continuous a) :
    Tendsto (fun n => ∫ x, a x • f n x ∂comparisonMeasure)
      atTop (𝓝 (∫ x, a x • g x ∂comparisonMeasure)) := by
  let _ : IsFiniteMeasure comparisonMeasure := isFiniteMeasure_restrict_of_subset_ball comparisonCore_ball
  obtain ⟨M, hM⟩ := comparisonCompact_compact.exists_bound_of_continuousOn ha.continuousOn
  have hL3 : Tendsto (fun n => eLpNorm (fun x => a x • (f n x - g x)) 3 comparisonMeasure)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ENNReal.ofReal (max 0 M) *
        eLpNorm (fun x => f n x - g x) 3 comparisonMeasure) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
    apply lp_dominate_scale
      (comparison_measurable ((ha.continuousOn.smul ((hf n).sub hg)).mono comparisonCore_subset))
      (le_max_left _ _)
    filter_upwards [ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet] with x hx
    change ‖a x • (f n x - g x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM x (comparisonCore_subset hx)).trans (le_max_right _ _)) (norm_nonneg _)
  apply tendsto_integral_of_L1' (fun x => a x • g x)
    (Eventually.of_forall fun n => (comparison_memLp (ha.continuousOn.smul (hf n)) 1).integrable (by norm_num))
  let m := comparisonMeasure univ ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal)
  have hm : m ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hlim : Tendsto (fun n => eLpNorm (fun x => a x • (f n x - g x)) 3 comparisonMeasure * m)
      atTop (𝓝 0) := by
    simpa [hm] using ENNReal.Tendsto.mul_const hL3 (Or.inr hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
  have hEq : (fun x => a x • f n x) - (fun x => a x • g x) =
      fun x => a x • (f n x - g x) := funext fun x => (smul_sub _ _ _).symm
  change eLpNorm ((fun x => a x • f n x) - fun x => a x • g x) 1 comparisonMeasure ≤ _
  rw [hEq]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
    (comparison_measurable ((ha.continuousOn.smul ((hf n).sub hg)).mono comparisonCore_subset))

private theorem comparison_limit_weak_rows (f : ℕ → E4 → Matrix2) (g : E4 → Matrix2)
    (P : ℕ → Fin 4 → E4 → Matrix2) (D : Fin 4 → E4 → Matrix2)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) comparisonBuffer)
    (hg : ContinuousOn g comparisonCompact)
    (hP : ∀ n i, ContinuousOn (P n i) comparisonCompact)
    (hD : ∀ i, ContinuousOn (D i) comparisonCompact)
    (hRows : ∀ n i x, x ∈ comparisonCore → derivativeRow (f n) i x = P n i x)
    (hU : TendstoUniformlyOn f g atTop comparisonCompact)
    (hDer : ∀ i, Tendsto (fun n => eLpNorm (fun x => P n i x - D i x) 3 comparisonMeasure) atTop (𝓝 0)) :
    ∀ i, overlapWeakDerivative comparisonCore g (D i) i := by
  let _ : IsFiniteMeasure comparisonMeasure := isFiniteMeasure_restrict_of_subset_ball comparisonCore_ball
  have hfc (n : ℕ) := (hf n).continuousOn.mono comparisonCompact_subset
  intro i φ hφ hC hS
  refine ⟨(memLp_one_iff_integrable.mp (comparison_memLp (hφ.continuous.continuousOn.smul (hD i)) 1)).norm,
    (memLp_one_iff_integrable.mp (comparison_memLp ((direction_continuous hφ i).continuousOn.smul hg) 1)).norm, ?_⟩
  have hL := comparison_test_converges (fun n => P n i) (D i) (fun n => hP n i) (hD i)
    (hDer i) φ hφ.continuous
  have hR := (comparison_test_converges f g hfc hg (comparison_uniform_L3 f g hfc hg hU)
    (direction φ i) (direction_continuous hφ i)).neg
  have hEq (n : ℕ) : (∫ x, φ x • P n i x ∂comparisonMeasure) =
      -(∫ x, direction φ i x • f n x ∂comparisonMeasure) := by
    have hEqAE : (fun x => φ x • P n i x) =ᵐ[comparisonMeasure]
        fun x => φ x • derivativeRow (f n) i x :=
      (ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet).mono
        (fun x hx => congrArg (fun z : Matrix2 => φ x • z) (hRows n i x hx).symm)
    rw [integral_congr_ae hEqAE]
    exact comparison_classical_test ((hf n).mono (comparisonCore_subset.trans comparisonCompact_subset))
      hφ hC hS i
  exact tendsto_nhds_unique hL (hR.congr (fun n => (hEq n).symm))

private theorem comparison_read_row {f : E4 → V} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    derivativeRow (fun y => matrixRead (f y)) i x = matrixRead (derivativeRow f i x) :=
  congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis i))
    (comparisonRead.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem comparison_relative_smooth (g : E4 → SU2) (a b : Fin 4 → E4 → V)
    (hg : ContinuousOn (fun x => (g x : Matrix2)) comparisonCompact)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) comparisonBuffer)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) comparisonBuffer)
    (hWeak : ∀ i, overlapWeakDerivative comparisonCore (fun x => (g x : Matrix2))
      (overlapRelativeRow (fun x => (g x : Matrix2)) a b i) i) :
    ContDiffOn ℝ ∞ (fun x => (g x : Matrix2)) comparisonCore ∧
    ∀ i x, x ∈ comparisonCore → derivativeRow (fun y => (g y : Matrix2)) i x =
      (g x : Matrix2) * matrixRead (b i x) - matrixRead (a i x) * (g x : Matrix2) := by
  let H (x : E4) : Matrix2 := g x
  let J (j i : Fin 4) := derivativeRow (a i) j
  let K (j i : Fin 4) := derivativeRow (b i) j
  let D := overlapRelativeRow H a b
  let Q := overlapRelativeSecondRow H a b J K
  have hAc (i : Fin 4) : ContinuousOn (a i) comparisonCompact :=
    (ha i).continuousOn.mono comparisonCompact_subset
  have hBc (i : Fin 4) : ContinuousOn (b i) comparisonCompact :=
    (hb i).continuousOn.mono comparisonCompact_subset
  have hD (i : Fin 4) : ContinuousOn (D i) comparisonCompact := by
    have hLeft := comparison_mul_cont hg (comparisonRead.continuous.comp_continuousOn (hBc i))
    have hRight := comparison_mul_cont (comparisonRead.continuous.comp_continuousOn (hAc i)) hg
    exact (hLeft.sub hRight).congr (fun _ _ => rfl)
  have hOf : comparisonCore ⊆ comparisonBuffer := comparisonCore_subset.trans comparisonCompact_subset
  have hWeakClass {f : E4 → V} (hf : ContDiffOn ℝ ∞ f comparisonBuffer) (i : Fin 4) :
      overlapWeakDerivative comparisonCore (fun x => matrixRead (f x))
        (fun x => matrixRead (derivativeRow f i x)) i := by
    intro φ hφ hC hS
    have hfc := (comparisonRead.continuous.comp_continuousOn hf.continuousOn).mono comparisonCompact_subset
    have hjc : ContinuousOn (fun x => matrixRead (derivativeRow f i x)) comparisonCompact :=
      (comparisonRead.continuous.comp_continuousOn
        (comparison_classical_row_cont comparisonBuffer_open hf i)).mono comparisonCompact_subset
    refine ⟨(memLp_one_iff_integrable.mp (comparison_memLp (hφ.continuous.continuousOn.smul hjc) 1)).norm,
      (memLp_one_iff_integrable.mp (comparison_memLp ((direction_continuous hφ i).continuousOn.smul hfc) 1)).norm, ?_⟩
    have hEqAE : (fun x => φ x • matrixRead (derivativeRow f i x)) =ᵐ[comparisonMeasure]
        fun x => φ x • derivativeRow (fun y => matrixRead (f y)) i x :=
      (ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet).mono (fun x hx =>
        congrArg (fun z : Matrix2 => φ x • z) (comparison_read_row ((hf.contDiffAt
          (comparisonBuffer_open.mem_nhds (hOf hx))).differentiableAt (by simp)) i).symm)
    rw [integral_congr_ae hEqAE]
    exact comparison_classical_test (comparisonRead.contDiff.comp_contDiffOn (hf.mono hOf)) hφ hC hS i
  have hRel := the_actual_relative_first_row_differentiates_to_its_ordered_second_row
    comparisonCore H a b J K comparisonCore_open comparisonCore_ball (comparison_memLp hg ⊤)
    (fun i => ⟨comparison_memLp (hAc i) ⊤, comparison_memLp (hBc i) ⊤⟩)
    (fun i => ⟨comparison_memLp (hD i) 6, hWeak i⟩)
    (fun j i => ⟨comparison_memLp ((comparison_classical_row_cont comparisonBuffer_open (ha i) j).mono
        comparisonCompact_subset) 6,
      comparison_memLp ((comparison_classical_row_cont comparisonBuffer_open (hb i) j).mono
        comparisonCompact_subset) 6, hWeakClass (ha i) j, hWeakClass (hb i) j⟩)
  have hJet : MatrixOverlapJet comparisonCore H D Q :=
    the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet comparisonCore H a b J K hRel
  have hClass := the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    comparisonCore H D Q comparisonCore_open comparisonCore_ball (hg.mono comparisonCore_subset)
    (fun i => (hD i).mono comparisonCore_subset) hJet
  have hSmooth := the_actual_relative_gauge_rows_make_the_same_transition_smooth comparisonCore g
    (fun i x => matrixRead (a i x)) (fun i x => matrixRead (b i x)) comparisonCore_open
    (fun i => ⟨comparisonRead.contDiff.comp_contDiffOn ((ha i).mono hOf),
      comparisonRead.contDiff.comp_contDiffOn ((hb i).mono hOf)⟩) hClass.1
  exact ⟨hSmooth.1, fun i x hx => hSmooth.2.2 x hx i⟩


open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (the_same_connection_dilation_has_its_actual_curvature_rows)
open private classical_overlap_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSamePhysicalEnergyDensity
open private su2_inv_eq_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem comparison_curvature_read {O : Set E4} (hO : IsOpen O)
    (a : Fin 4 → E4 → V) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) O)
    {x : E4} (hx : x ∈ O) (i j : Fin 4) :
    matrixRead (originalCurvature a i j x) =
      nativeMatrixCurvature (fun k y => matrixRead (a k y))
        (fun d k => derivativeRow (fun y => matrixRead (a k y)) d) i j x := by
  obtain ⟨_, hSub, hAdd, hBr, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have hd (k : Fin 4) := ((ha k).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  rw [nativeMatrixCurvature, comparison_read_row (hd j) i, comparison_read_row (hd i) j]
  simp only [originalCurvature, hAdd, hSub, hBr, derivativeRow]

private theorem comparison_inverted_smooth (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) {x : E4 | x ≠ 0}) :
    ∀ i, ContDiffOn ℝ ∞ (dilatedConnection r A i) comparisonBuffer := by
  intro i
  have hmap : MapsTo (fun x : E4 => r • x) comparisonBuffer {x : E4 | x ≠ 0} := by
    intro x hx
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (lt_trans (by norm_num) hx.1))
  have hD : ContDiff ℝ ∞ (fun x : E4 => r • x) :=
    (r • ContinuousLinearMap.id ℝ E4).contDiff
  exact ((hA i).comp hD.contDiffOn hmap).const_smul r

private theorem comparison_relative_curvature (r : ℝ) (hr : 0 < r)
    (g : E4 → SU2) (a A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hg : ContDiffOn ℝ ∞ (fun x => (g x : Matrix2)) comparisonCore)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) comparisonBuffer)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) {x : E4 | x ≠ 0})
    (hF : ∀ x : E4, x ≠ 0 → ∀ i j, matrixRead (F x i j) =
      nativeMatrixCurvature (fun k y => matrixRead (A k y))
        (fun d k => derivativeRow (fun y => matrixRead (A k y)) d) i j x)
    (hRows : ∀ i x, x ∈ comparisonCore → derivativeRow (fun y => (g y : Matrix2)) i x =
      (g x : Matrix2) * matrixRead (dilatedConnection r A i x) - matrixRead (a i x) * (g x : Matrix2)) :
    ∀ x ∈ comparisonCore, ∀ i j, curvatureRow (fun k => a k x)
      (fun l k => derivativeRow (a k) l x) i j =
      actualAd (g x) (r ^ 2 • F (r • x) i j) := by
  let b := dilatedConnection r A
  have hO := comparisonCore_subset.trans comparisonCompact_subset
  have hAc (i : Fin 4) := (ha i).mono hO
  have hBc (i : Fin 4) := (comparison_inverted_smooth r hr A hA i).mono hO
  have hP : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
  obtain ⟨hInjective, _, _, _, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  intro x hx i j
  have hx' : r • x ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (lt_trans (by norm_num) hx.1))
  have hBase : originalCurvature b i j x = r ^ 2 • F (r • x) i j := by
    change originalCurvature (dilatedConnection r A) i j x = _
    rw [the_same_connection_dilation_has_its_actual_curvature_rows _ A hP hA r x hx']
    congr 1
    apply hInjective
    exact (comparison_curvature_read hP A hA hx' i j).trans (hF _ hx' i j).symm
  have hCov := classical_overlap_curvature comparisonCore comparisonCore_open
    (fun y => (g y : Matrix2)) (fun k y => matrixRead (a k y))
    (fun k y => matrixRead (b k y)) hg
    (fun k => comparisonRead.contDiff.comp_contDiffOn (hAc k))
    (fun k => comparisonRead.contDiff.comp_contDiffOn (hBc k))
    (fun y _ => (g y).property) (fun y hy k => hRows k y hy) x hx i j
  apply hInjective
  change matrixRead (originalCurvature a i j x) = _
  rw [comparison_curvature_read comparisonCore_open a hAc hx, hAd, su2_inv_eq_star, ← hBase,
    comparison_curvature_read comparisonCore_open b hBc hx]
  exact hCov


open OriginalCompactGaugeLimitKeepsItsActualDeckAction (matrixConjugate)
open private matrixConjugate_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction

private theorem comparison_limit_deck {Γ : Type*} (Odeck : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (G : ℕ → E4 → SU2) (g : E4 → SU2)
    (hU : TendstoUniformlyOn (fun n x => (G n x : Matrix2)) (fun x => (g x : Matrix2))
      atTop comparisonCompact)
    (hDeck : ∀ n d x, x ∈ comparisonCompact → G n (Odeck d x) = τ d * G n x * (τ d)⁻¹) :
    ∀ d x, x ∈ comparisonCompact → g (Odeck d x) = τ d * g x * (τ d)⁻¹ := by
  intro d x hx
  have hx' : Odeck d x ∈ comparisonCompact := by
    change (1 / 32 : ℝ) ≤ ‖Odeck d x‖ ∧ ‖Odeck d x‖ ≤ 3 / 32
    rw [(Odeck d).norm_map]
    exact hx
  have hL := hU.tendsto_at hx'
  have hR := ((matrixConjugate_continuous (τ d)).tendsto (g x : Matrix2)).comp (hU.tendsto_at hx)
  apply Subtype.ext
  change (g (Odeck d x) : Matrix2) = matrixConjugate (τ d) (g x : Matrix2)
  exact tendsto_nhds_unique hL (hR.congr (fun n =>
    (congrArg (fun q : SU2 => (q : Matrix2)) (hDeck n d x hx)).symm))

private theorem comparison_same_transition {Γ : Type*} (Odeck : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (r : ℝ) (hr : 0 < r) (N : ℕ) (C : ℝ) (hC : 0 < C)
    (G : ℕ → E4 → SU2) (a : ℕ → Fin 4 → E4 → V)
    (b A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) {x : E4 | x ≠ 0})
    (hF : ∀ x : E4, x ≠ 0 → ∀ i j, matrixRead (F x i j) =
      nativeMatrixCurvature (fun k y => matrixRead (A k y))
        (fun d k => derivativeRow (fun y => matrixRead (A k y)) d) i j x)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (Metric.ball 0 (3 / 16)))
    (ha : ∀ n, N ≤ n → ∀ i, ContDiffOn ℝ ∞ (a n i) comparisonBuffer)
    (hG : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (fun x => (G n x : Matrix2)) comparisonBuffer)
    (hDeck : ∀ n, N ≤ n → ∀ d x, x ∈ comparisonBuffer → G n (Odeck d x) = τ d * G n x * (τ d)⁻¹)
    (hStage : ∀ n, N ≤ n → ∀ i x, x ∈ comparisonBuffer →
      derivativeRow (fun y => (G n y : Matrix2)) i x =
        overlapRelativeRow (fun y => (G n y : Matrix2)) (a n) (dilatedConnection r A) i x)
    (hBound : ∀ n, N ≤ n → ∀ x ∈ comparisonBuffer, ∀ i,
      ‖derivativeRow (fun y => (G n y : Matrix2)) i x‖ ≤ C)
    (hStrong : ∀ i, Tendsto (fun n => eLpNorm (fun x => a n i x - b i x) 3
      ((volume : Measure E4).restrict comparisonBuffer)) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (g : E4 → SU2), StrictMono s ∧ (∀ n, N ≤ s n) ∧
      ContinuousOn (fun x => (g x : Matrix2)) comparisonCompact ∧
      TendstoUniformlyOn (fun n x => (G (s n) x : Matrix2)) (fun x => (g x : Matrix2))
        atTop comparisonCompact ∧
      ContDiffOn ℝ ∞ (fun x => (g x : Matrix2)) comparisonCore ∧
      (∀ d x, x ∈ comparisonCompact → g (Odeck d x) = τ d * g x * (τ d)⁻¹) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x =>
        derivativeRow (fun y => (G (s n) y : Matrix2)) i x -
        derivativeRow (fun y => (g y : Matrix2)) i x) 3 comparisonMeasure) atTop (𝓝 0)) ∧
      (∀ i x, x ∈ comparisonCore → derivativeRow (fun y => (g y : Matrix2)) i x =
        (g x : Matrix2) * matrixRead (dilatedConnection r A i x) -
          matrixRead (b i x) * (g x : Matrix2)) ∧
      (∀ x ∈ comparisonCore, ∀ i j, curvatureRow (fun k => b k x)
        (fun l k => derivativeRow (b k) l x) i j =
        actualAd (g x) (r ^ 2 • F (r • x) i j)) := by
  obtain ⟨s, g, hs, hStart, hg, hU⟩ := comparison_compact_subsequence N C hC G hG hBound
  let c := dilatedConnection r A
  let H (n : ℕ) (x : E4) := (G (s n) x : Matrix2)
  let L (x : E4) := (g x : Matrix2)
  let P (n : ℕ) := overlapRelativeRow (H n) (a (s n)) c
  let D := overlapRelativeRow L b c
  have hGs (n : ℕ) := hG (s n) (hStart n)
  have has (n : ℕ) := ha (s n) (hStart n)
  have hc := comparison_inverted_smooth r hr A hA
  have hbb : comparisonBuffer ⊆ Metric.ball (0 : E4) (3 / 16) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hx.2]
  have hbc (i : Fin 4) := (hb i).mono hbb
  have hRestrict (i : Fin 4) : Tendsto (fun n =>
      eLpNorm (fun x => a (s n) i x - b i x) 3 comparisonMeasure) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hStrong i).comp hs.tendsto_atTop)
      (fun _ => bot_le) fun n => ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (comparisonCore_subset.trans comparisonCompact_subset) le_rfl)
  have hR : ∀ i, Tendsto (fun n => eLpNorm (fun x => P n i x - D i x) 3 comparisonMeasure)
      atTop (𝓝 0) :=
    comparison_rows_L3 (G ∘ s) g (a ∘ s) b c
      (fun n => (hGs n).continuousOn.mono comparisonCompact_subset) hg hU
      (fun n i => (has n i).continuousOn.mono comparisonCompact_subset)
      (fun i => (hbc i).continuousOn.mono comparisonCompact_subset)
      (fun i => (hc i).continuousOn.mono comparisonCompact_subset) hRestrict
  have hPC {f : E4 → Matrix2} {X Y : Fin 4 → E4 → V}
      (hf : ContinuousOn f comparisonCompact) (hX : ∀ i, ContinuousOn (X i) comparisonCompact)
      (hY : ∀ i, ContinuousOn (Y i) comparisonCompact) (i : Fin 4) :
      ContinuousOn (overlapRelativeRow f X Y i) comparisonCompact :=
    (comparison_mul_cont hf (comparisonRead.continuous.comp_continuousOn (hY i))).sub
      (comparison_mul_cont (comparisonRead.continuous.comp_continuousOn (hX i)) hf)
  have hCc (i : Fin 4) := (hc i).continuousOn.mono comparisonCompact_subset
  have hP' (n : ℕ) (i : Fin 4) : ContinuousOn (P n i) comparisonCompact :=
    hPC ((hGs n).continuousOn.mono comparisonCompact_subset)
      (fun j => (has n j).continuousOn.mono comparisonCompact_subset) hCc i
  have hD (i : Fin 4) : ContinuousOn (D i) comparisonCompact :=
    hPC hg (fun j => (hbc j).continuousOn.mono comparisonCompact_subset) hCc i
  have hStage' (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ comparisonCore) :
      derivativeRow (H n) i x = P n i x :=
    hStage (s n) (hStart n) i x (comparisonCompact_subset (comparisonCore_subset hx))
  have hWeak := comparison_limit_weak_rows H L P D hGs hg hP' hD hStage' hU hR
  obtain ⟨hSmooth, hRows⟩ := comparison_relative_smooth g b c hg hbc hc hWeak
  refine ⟨s, g, hs, hStart, hg, hU, hSmooth, comparison_limit_deck Odeck τ (G ∘ s) g hU
    (fun n d x hx => hDeck (s n) (hStart n) d x (comparisonCompact_subset hx)), ?_, hRows, ?_⟩
  · intro i
    refine (hR i).congr (fun n => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume) comparisonCore_open.measurableSet] with x hx
    rw [hStage' n i x hx, hRows i x hx]
    rfl
  · exact comparison_relative_curvature r hr g b A F hSmooth hbc hA hF hRows

set_option maxHeartbeats 16000000
set_option profiler false


private theorem extend_same_comparison_parent
    (parent : OriginalObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges.ExpectedActualObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges) :
    ExpectedActualObservedCountableAtlasObtainsItsSameSmoothInfinityTransition := by
  classical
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
    obtain ⟨hInvInv, hInvDeck, hInvSmooth, hInvCurv, hInvPullA, hInvPullF, hInvInt,
      hInvSmall, X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hShell⟩ := hInvert
    refine ⟨hInvInv, hInvDeck, hInvSmooth, hInvCurv, hInvPullA, hInvPullF, hInvInt,
      hInvSmall, X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
    intro shellScale hShellScale
    obtain ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, hOverlapLimits⟩ := hShell shellScale hShellScale
    refine ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, ?_⟩
    obtain ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis,
      inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConn,
      hAnnAction, hAnnCover, hFrameLoc, hFrameRow, hFrameDeck, hAnnConnection⟩ := hOverlapLimits
    refine ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis,
      inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConn,
      hAnnAction, hAnnCover, hFrameLoc, hFrameRow, hFrameDeck, ?_⟩
    obtain ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, cutRadius, hCutTrace,
      hCutSmall, hFill⟩ := hAnnConnection
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, cutRadius, hCutTrace,
      hCutSmall, ?_⟩
    obtain ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillData, hFillSmall, hOutside⟩ := hFill
    refine ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillData, hFillSmall, ?_⟩
    obtain ⟨gap, radiusExt, outerField, hOutsideData, hCutTendsto, hCutPos,
      hJoinBoundary, hJoinedWeak, hJoinedDeck, hJoinedAsd, hJoinedSmall, hNewSpaces⟩ := hOutside
    refine ⟨gap, radiusExt, outerField, hOutsideData, hCutTendsto, hCutPos,
      hJoinBoundary, hJoinedWeak, hJoinedDeck, hJoinedAsd, hJoinedSmall, ?_⟩
    obtain ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameRead,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW, hSmallRadius,
      hSoftened⟩ := hNewSpaces
    refine ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameRead,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW, hSmallRadius, ?_⟩
    intro Rb hRb
    obtain ⟨Nsoft, soft, hNsoft, hSoftRows, hSoftAsd, hSoftEnergy, hCoulomb⟩ := hSoftened Rb hRb
    refine ⟨Nsoft, soft, hNsoft, hSoftRows, hSoftAsd, hSoftEnergy, ?_⟩
    intro hRbSmall hBallEnergy
    obtain ⟨Ncg, vGauge, UGauge, aGauge, a₄, a₁₂, hNcg, hCgRows, hCgAsd, hWeakLimit⟩ :=
      hCoulomb hRbSmall hBallEnergy
    refine ⟨Ncg, vGauge, UGauge, aGauge, a₄, a₁₂, hNcg, hCgRows, hCgAsd, ?_⟩
    obtain ⟨sC, w, w₄, hsC, hsCStart, hWeakVal, hWeakValThree, hWeakJet,
      hWeakW4, hWeakSmall, hWeakTrace, hWeakDelta, hWeakAsd, hWeakDeck,
      hCutSmallOnSeq, hRegular⟩ := hWeakLimit
    refine ⟨sC, w, w₄, hsC, hsCStart, hWeakVal, hWeakValThree, hWeakJet,
      hWeakW4, hWeakSmall, hWeakTrace, hWeakDelta, hWeakAsd, hWeakDeck,
      hCutSmallOnSeq, ?_⟩
    intro hRegularSmall
    obtain ⟨hWsmall, hW16, Breg, hRegSmooth, hRegAe, hRegRows, hRegDeck, hComparisons⟩ :=
      hRegular hRegularSmall
    refine ⟨hWsmall, hW16, Breg, hRegSmooth, hRegAe, hRegRows, hRegDeck, ?_⟩
    obtain ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonRows, hComparisonLimit⟩ := hComparisons
    refine ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonRows, hComparisonLimit, ?_⟩
    obtain ⟨sT, Glim, hsT, hStart, hContinuous, hUniform, hSmooth, hDeck, hJets,
      hRows, hCurvature⟩ :=
      comparison_same_transition Oaxis (actualFiniteDeckLift ν ell) Rb hRb Ncmp Ccmp hCcmp
        _ Bseq Breg _ _ hInvSmooth (fun x hx i j => ((hInvCurv x hx).1 i j).1) hRegSmooth
        (fun n hn => (hComparisonRows n hn).1)
        (fun n hn => (hComparisonRows n hn).2.2.2.2.1)
        (fun n hn => (hComparisonRows n hn).2.2.2.2.2.1)
        (fun n hn => (hComparisonRows n hn).2.2.2.2.2.2.1)
        (fun n hn x hx => ((hComparisonRows n hn).2.2.2.2.2.2.2.2.1 x hx).1)
        hComparisonLimit
    refine ⟨sT, Glim, hsT, hStart, hContinuous, hUniform, hSmooth, hDeck, hJets,
      hRows, hCurvature, ?_⟩
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε] with k hk θ
    have hθ : ‖(θ : E4)‖ = 1 := by
      have h := θ.property
      rwa [Metric.mem_sphere, dist_zero_right] at h
    change dist (Glim ((1 / 16 : ℝ) • θ.1) : Matrix2) _ < ε
    have hK : (1 / 16 : ℝ) • θ.1 ∈ comparisonCompact := by
      change (1 / 32 : ℝ) ≤ ‖(1 / 16 : ℝ) • θ.1‖ ∧ ‖(1 / 16 : ℝ) • θ.1‖ ≤ 3 / 32
      rw [norm_smul, hθ, mul_one]
      norm_num
    have hSphere := (hComparisonRows (sT k) (hStart k)).2.2.2.2.2.2.2.2.2 θ
    rw [← hSphere]
    exact hk _ hK
  · exact Or.inr hFar


theorem the_actual_observed_countable_atlas_obtains_its_same_smooth_infinity_transition :
    ExpectedActualObservedCountableAtlasObtainsItsSameSmoothInfinityTransition :=
  extend_same_comparison_parent OriginalObservedCountableAtlasBuildsItsSameFixedAnnulusComparisonGauges.the_actual_observed_countable_atlas_builds_its_same_fixed_annulus_comparison_gauges

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasObtainsItsSameSmoothInfinityTransition

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
set_option debug.skipKernelTC false
