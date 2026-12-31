import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameOrderedSphereAxisEigenline
import Lean
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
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

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameSphereAxisLineConnection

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

def ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection : Prop :=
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
                                                                                         (fun θ : S => GlimMat (rcmp • θ.1)) atTop ∧
                                                                                       let Iseg := Set.Icc (0 : ℝ) 1
                                                                                       let tzero : Iseg := ⟨0, by norm_num [Iseg]⟩
                                                                                       let tone : Iseg := ⟨1, by norm_num [Iseg]⟩
                                                                                       let hAux := fun k (t : Iseg) (θ : S) =>
                                                                                         U (sC (sT k)) (((t : ℝ) * rcmp) • θ.1)
                                                                                       let cUp : S → SU2 := fun θ => (Glim (rcmp • θ.1))⁻¹
                                                                                       (∀ k, Continuous (fun p : Iseg × S => hAux k p.1 p.2) ∧
                                                                                         (∀ θ : S, hAux k tzero θ = U (sC (sT k)) 0 ∧
                                                                                           hAux k tone θ = U (sC (sT k)) (rcmp • θ.1)) ∧
                                                                                         ∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                                           hAux k t θ' = τdeck d * hAux k t θ * (τdeck d)⁻¹) ∧
                                                                                       (∀ θ : S, cUp θ * Glim (rcmp • θ.1) = 1) ∧
                                                                                       (∀ᶠ k in atTop, ∃ C : Iseg → S → SU2,
                                                                                         Continuous (fun p : Iseg × S => C p.1 p.2) ∧
                                                                                         (∀ θ : S, C tzero θ = (clutchRead (sC (sT k)) θ)⁻¹ ∧ C tone θ = cUp θ) ∧
                                                                                         (∀ t d (θ θ' : S), θ'.1 = Odeck d θ.1 →
                                                                                           C t θ' = τdeck d * C t θ * (τdeck d)⁻¹) ∧
                                                                                         (0 < 2 * ell → 2 * ell < ν →
                                                                                           ∀ t (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                                             let g := (C t θ : Matrix2)
                                                                                             g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1)) ∧
                                                                                       let Vinner := Metric.ball (0 : E4) (Rb * (3 / 32))
                                                                                       let Vouter := Metric.ball (0 : E4) (32 / Rb)
                                                                                       let Out : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartZero '' Vouter
                                                                                       let Inn : Set RoundS4CyclicGeometry.S4 := RoundS4CyclicGeometry.chartInfinity '' Vinner
                                                                                       let Vcut : Set E4 := {y : E4 | Rb / 32 < ‖y‖ ∧ ‖y‖ < Rb * (3 / 32)}
                                                                                       let Ainner := fun i (y : E4) => Rb⁻¹ • Breg i (Rb⁻¹ • y)
                                                                                       let Jinner := fun j i => derivativeRow (Ainner i) j
                                                                                       let Finner := fun y i j => curvatureRow (fun k => Ainner k y) (fun k l => Jinner k l y) i j
                                                                                       let innerGauge := fun (y : E4) => Glim (Rb⁻¹ • y)
                                                                                       let innerGaugeMat := fun y => (innerGauge y : Matrix2)
                                                                                       let chartClutch := fun (y : E4) => (innerGauge y)⁻¹
                                                                                       IsOpen Out ∧ IsOpen Inn ∧ Out ∪ Inn = (Set.univ : Set RoundS4CyclicGeometry.S4) ∧
                                                                                       Out ∩ Inn = RoundS4CyclicGeometry.chartInfinity '' Vcut ∧
                                                                                       (∀ y ∈ Vcut, RoundS4CyclicGeometry.chartZeroOPH (RoundS4CyclicGeometry.chartInfinity y) =
                                                                                         transition y) ∧
                                                                                       (∀ i, ContDiffOn ℝ ∞ (Ainner i) Vinner) ∧
                                                                                       (∀ y ∈ Vinner, (∑ i : Fin 4, Jinner i i y) = 0 ∧
                                                                                         ∀ q : Fin 6, Finner y (pairFirst q) (pairSecond q) +
                                                                                           Finner y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
                                                                                       ContDiffOn ℝ ∞ innerGaugeMat Vcut ∧
                                                                                       (∀ i y, y ∈ Vcut →
                                                                                         derivativeRow innerGaugeMat i y =
                                                                                           innerGaugeMat y * matrixRead (Ainv i y) - matrixRead (Ainner i y) * innerGaugeMat y) ∧
                                                                                       (∀ y ∈ Vcut, ∀ i j, Finner y i j = actualAd (innerGauge y) (Finv y i j)) ∧
                                                                                       (∀ d y, y ∈ Vcut → chartClutch (Odeck d y) = τdeck d * chartClutch y * (τdeck d)⁻¹) ∧
                                                                                       (∀ θ : S, chartClutch ((Rb * rcmp) • θ.1) = cUp θ) ∧
                                                                                       let chartSet := fun i : Bool => if i then Inn else Out
                                                                                       let indexAt : RoundS4CyclicGeometry.S4 → Bool := by
                                                                                         classical
                                                                                         exact fun p => if p ∈ Out then false else true
                                                                                       let changeGauge := fun (i j : Bool) (p : RoundS4CyclicGeometry.S4) =>
                                                                                         if i = j then (1 : SU2)
                                                                                         else if i then chartClutch (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                                         else innerGauge (RoundS4CyclicGeometry.chartInfinityOPH p)
                                                                                       let clutchMatrix := fun y : E4 => (chartClutch y : Matrix2)
                                                                                       ContDiffOn ℝ ∞ clutchMatrix Vcut ∧
                                                                                       (∀ k y, y ∈ Vcut →
                                                                                         derivativeRow clutchMatrix k y =
                                                                                           clutchMatrix y * matrixRead (Ainner k y) - matrixRead (Ainv k y) * clutchMatrix y) ∧
                                                                                       ∃ (Zℝ : VectorBundleCore ℝ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool)
                                                                                         (Zℂ : VectorBundleCore ℂ RoundS4CyclicGeometry.S4 ASDSectors.SU2Model Bool),
                                                                                         Zℂ.baseSet = chartSet ∧ Zℝ.baseSet = chartSet ∧
                                                                                         Zℂ.indexAt = indexAt ∧ Zℝ.indexAt = indexAt ∧
                                                                                         (∀ i j p v, Zℂ.coordChange i j p v = Matrix.toEuclideanLin (changeGauge i j p : Matrix2) v) ∧
                                                                                         (∀ i j p v, Zℝ.coordChange i j p v = Zℂ.coordChange i j p v) ∧
                                                                                         (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
                                                                                           (fun p => (changeGauge i j p : Matrix2) a b) (chartSet i ∩ chartSet j)) ∧
                                                                                         (∀ i j p, Matrix.det (changeGauge i j p : Matrix2) = 1) ∧
                                                                                         (∀ i j p v w, Inner.inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = Inner.inner ℂ v w) ∧
                                                                                         let Sphere4 := RoundS4CyclicGeometry.S4
                                                                                         let Echart := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
                                                                                         let Fphys := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
                                                                                         let I4 := 𝓘(ℝ, Echart)
                                                                                         let coord := fun (i : Bool) (p : Sphere4) =>
                                                                                           if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
                                                                                         let actualFields := fun (i : Bool) k => if i then Ainner k else Arad k
                                                                                         let coeff := fun (i : Bool) (a b : Fin 2) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                           ∑ k : Fin 4, (show E4 from mfderiv I4 𝓘(ℝ, Echart) (coord i) p v) k •
                                                                                             (matrixRead (actualFields i k (coord i p))) a b
                                                                                         ∃ aForm : Bool → Fin 2 → Fin 2 → (p : Sphere4) → TangentSpace I4 p →L[ℝ] ℂ,
                                                                                           let form := fun (i : Bool) (p : Sphere4) (v : TangentSpace I4 p) =>
                                                                                             Matrix.of (fun a b => aForm i a b p v)
                                                                                           (∀ i a b p v, p ∈ chartSet i → aForm i a b p v = coeff i a b p v) ∧
                                                                                           (∀ i a b, ContMDiffOn I4 (I4.prod 𝓘(ℝ, Echart →L[ℝ] ℂ)) ∞
                                                                                             (fun p : Sphere4 => (⟨p, aForm i a b p⟩ :
                                                                                               Bundle.TotalSpace (Echart →L[ℝ] ℂ) (fun p : Sphere4 => TangentSpace I4 p →L[ℝ] ℂ))) (chartSet i)) ∧
                                                                                           (∀ i j p v, p ∈ chartSet i → p ∈ chartSet j →
                                                                                             Matrix.of (fun l r : Fin 2 =>
                                                                                               (show ℂ from mfderiv I4 𝓘(ℝ, ℂ) (fun p' => (changeGauge j i p' : Matrix2) l r) p v)) =
                                                                                               (changeGauge j i p : Matrix2) * form j p v - form i p v * (changeGauge j i p : Matrix2)) ∧
                                                                                           Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
                                                                                           ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, Echart) ∞, ∃ Δ : Fphys [⋀^Fin 2]→L[ℂ] ℂ,
                                                                                                 (∀ v w : Fphys, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
                                                                                                 Δ ≠ 0 ∧
                                                                                                 (∀ v w : Fphys, ‖Δ ![v,w]‖ ^ 2 =
                                                                                                   ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖Inner.inner ℂ v w‖ ^ 2) ∧
                                                                                                 (∀ i j x, x ∈ chartSet i → x ∈ chartSet j → ∀ v w : Fphys,
                                                                                                   Inner.inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = Inner.inner ℂ v w ∧
                                                                                                   Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
                                                                                                 ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} Sphere4,
                                                                                                   N.Fiber = Zℝ.Fiber ∧
                                                                                                   HEq N.totalTopology Zℝ.toTopologicalSpace ∧
                                                                                                   HEq N.fiberBundle Zℝ.fiberBundle ∧
                                                                                                   HEq N.realVectorBundle Zℝ.vectorBundle ∧
                                                                                                   HEq N.complexVectorBundle Zℂ.vectorBundle ∧
                                                                                                   (∀ x : Sphere4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup Fphys)) ∧
                                                                                                   (∀ x : Sphere4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ Fphys)) ∧
                                                                                                   (∀ x : Sphere4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ Fphys)) ∧
                                                                                                   (∀ x : Sphere4, HEq (N.determinant x) Δ) ∧
                                                                                                   ∃ A : CovariantDerivative I4 Fphys N.Fiber,
                                                                                                     CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
                                                                                                     (∀ (f : Sphere4 → ℂ) (σ : (x : Sphere4) → N.Fiber x),
                                                                                                       ContMDiff I4 𝓘(ℝ, ℂ) ∞ f →
                                                                                                       ContMDiff I4 (I4.prod 𝓘(ℝ, Fphys)) ∞
                                                                                                         (fun x => Bundle.TotalSpace.mk' Fphys x (σ x)) →
                                                                                                       ∀ (x : Sphere4) (v : TangentSpace I4 x),
                                                                                                         A (fun y => f y • σ y) x v =
                                                                                                           f x • A σ x v + (mvfderiv I4 f x v) • σ x) ∧
                                                                                                     (letI : Zℝ.IsContMDiff I4 ∞ := sm;
                                                                                                      letI : ∀ x : Sphere4, NormedAddCommGroup (Zℝ.Fiber x) :=
                                                                                                        fun _ => inferInstanceAs (NormedAddCommGroup Fphys);
                                                                                                      letI : ∀ x : Sphere4, NormedSpace ℝ (Zℝ.Fiber x) :=
                                                                                                        fun _ => inferInstanceAs (NormedSpace ℝ Fphys);
                                                                                                      ∃ AZ : CovariantDerivative I4 Fphys Zℝ.Fiber,
                                                                                                        HEq A AZ ∧
                                                                                                        CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
                                                                                                        ∀ (i : Bool) (σ : (x : Sphere4) → Zℝ.Fiber x) (x : Sphere4), x ∈ chartSet i →
                                                                                                          MDifferentiableAt I4 (I4.prod 𝓘(ℝ, Fphys))
                                                                                                            (fun y : Sphere4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
                                                                                                          ∀ v : TangentSpace I4 x,
                                                                                                            ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                                                                                                              (show Fphys from mvfderiv I4
                                                                                                                (fun y : Sphere4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                                                                                                              Matrix.toEuclideanLin (form i x v)
                                                                                                                (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)) ∧
                                                                                                      let deckAngle := fun d : DeckGroup ν => 2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)
                                                                                                      let move := fun d (p : Sphere4) => RoundS4CyclicGeometry.sphereRotate (deckAngle d) p
                                                                                                      (∀ p, move 1 p = p) ∧ (∀ d d' p, move (d' * d) p = move d' (move d p)) ∧
                                                                                                      (∀ d, ContMDiff I4 I4 ∞ (move d)) ∧
                                                                                                      (∀ p ∈ RoundS4CyclicGeometry.axis, ∀ d, move d p = p) ∧
                                                                                                      (∀ d i p, p ∈ chartSet i ↔ move d p ∈ chartSet i) ∧
                                                                                                      (∀ d i p, p ∈ chartSet i → coord i (move d p) = Odeck d (coord i p)) ∧
                                                                                                      (∀ d p, indexAt (move d p) = indexAt p) ∧
                                                                                                      (∀ d i j p, p ∈ chartSet i → p ∈ chartSet j →
                                                                                                        changeGauge i j (move d p) = τdeck d * changeGauge i j p * (τdeck d)⁻¹) ∧
                                                                                                      ∃ (read : ∀ i p, p ∈ chartSet i → N.Fiber p ≃L[ℂ] Fphys)
                                                                                                        (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
                                                                                                        let totalLift := fun d (q : Bundle.TotalSpace Fphys N.Fiber) =>
                                                                                                          (⟨move d q.1, lift d q.1 q.2⟩ : Bundle.TotalSpace Fphys N.Fiber)
                                                                                                        (∀ i p (hp : p ∈ chartSet i),
                                                                                                          HEq (fun z : N.Fiber p => read i p hp z)
                                                                                                            (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) ∧
                                                                                                        (∀ d i p (hp : p ∈ chartSet i) (hm : move d p ∈ chartSet i) v,
                                                                                                          read i (move d p) hm (lift d p v) =
                                                                                                            Matrix.toEuclideanLin (τdeck d : Matrix2) (read i p hp v)) ∧
                                                                                                        (∀ q, totalLift 1 q = q) ∧ (∀ d d' q, totalLift (d' * d) q = totalLift d' (totalLift d q)) ∧
                                                                                                        (∀ d, ContMDiff (I4.prod 𝓘(ℝ,Fphys)) (I4.prod 𝓘(ℝ,Fphys)) ∞ (totalLift d)) ∧
                                                                                                        (∀ d p v w, N.determinant (move d p) ![lift d p v, lift d p w] = N.determinant p ![v,w]) ∧
                                                                                                        (0 < 2 * ell → 2 * ell < ν →
                                                                                                          let axis := RoundS4CyclicGeometry.axis
                                                                                                          let gen : DeckGroup ν := Multiplicative.ofAdd (1 : ZMod ν)
                                                                                                          let lambdaPlus := (τdeck gen : Matrix2) 0 0
                                                                                                          let lambdaMinus := (τdeck gen : Matrix2) 1 1
                                                                                                          let projCoord : Fphys →ₗ[ℂ] Fphys := Matrix.toEuclideanLin !![1, 0; 0, 0]
                                                                                                          lambdaPlus ≠ lambdaMinus ∧ lambdaPlus * lambdaMinus = 1 ∧ ‖lambdaPlus‖ = 1 ∧ ‖lambdaMinus‖ = 1 ∧
                                                                                                          (τdeck gen : Matrix2) 0 1 = 0 ∧ (τdeck gen : Matrix2) 1 0 = 0 ∧
                                                                                                          ∃ (projPlus : ∀ p : Sphere4, p ∈ axis → N.Fiber p →L[ℂ] N.Fiber p)
                                                                                                            (linePlus : ∀ p : Sphere4, p ∈ axis → Submodule ℂ (N.Fiber p)),
                                                                                                            (∀ p hp, linePlus p hp = LinearMap.range (projPlus p hp).toLinearMap ∧
                                                                                                              Module.finrank ℂ (linePlus p hp) = 1 ∧
                                                                                                              ∀ z, projPlus p hp (projPlus p hp z) = projPlus p hp z) ∧
                                                                                                            (∀ p (hp : p ∈ axis) (hfix : move gen p = p) (z : N.Fiber p),
                                                                                                              z ∈ linePlus p hp ↔ cast (congrArg N.Fiber hfix) (lift gen p z) = lambdaPlus • z) ∧
                                                                                                            (∀ i p (hp : p ∈ axis) (hi : p ∈ chartSet i) (z : N.Fiber p),
                                                                                                              read i p hi (projPlus p hp z) = projCoord (read i p hi z) ∧
                                                                                                              (z ∈ linePlus p hp ↔ (read i p hi z) 1 = 0)) ∧
                                                                                                            (∀ i j p, p ∈ axis → p ∈ chartSet i → p ∈ chartSet j →
                                                                                                              let g := (changeGauge i j p : Matrix2)
                                                                                                              g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1) ∧
                                                                                                            (∀ i p (v : TangentSpace I4 p), p ∈ axis → p ∈ chartSet i →
                                                                                                              ASDGeometry.normalProjection (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) p v) = 0 →
                                                                                                              form i p v 0 1 = 0 ∧ form i p v 1 0 = 0 ∧
                                                                                                              star (aForm i 0 0 p v) = -(aForm i 0 0 p v)) ∧
                                                                                                            let Eaxis := EuclideanSpace ℝ (Fin 3)
                                                                                                            let Saxis := Metric.sphere (0 : Eaxis) 1
                                                                                                            let Iaxis := 𝓡 2
                                                                                                            ∃ axisEquiv : Saxis ≃ₜ {p : Sphere4 // p ∈ axis},
                                                                                                              let emb := fun p : Saxis => (axisEquiv p).1
                                                                                                              let axisSet := fun i => emb ⁻¹' chartSet i
                                                                                                              let axisIndex := indexAt ∘ emb
                                                                                                              let t := fun i j p => (changeGauge i j (emb p) : Matrix2) 0 0
                                                                                                              let a := fun i (p : Saxis) =>
                                                                                                                (aForm i 0 0 (emb p)).comp (mfderiv Iaxis I4 emb p)
                                                                                                              (∀ (p : Saxis) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) ∧
                                                                                                              ContMDiff Iaxis I4 ∞ emb ∧
                                                                                                              (∀ i (p : Saxis) (v : TangentSpace Iaxis p), p ∈ axisSet i →
                                                                                                                ASDGeometry.normalProjection
                                                                                                                  (show E4 from mfderiv I4 𝓘(ℝ,Echart) (coord i) (emb p) (mfderiv Iaxis I4 emb p v)) = 0) ∧
                                                                                                              (∀ i j p, p ∈ axisSet i → p ∈ axisSet j → ‖t i j p‖ = 1) ∧
                                                                                                              (∀ i j, ContMDiffOn Iaxis 𝓘(ℝ, ℂ) ∞ (t i j) (axisSet i ∩ axisSet j)) ∧
                                                                                                              (∀ (θ : S), ASDGeometry.normalProjection θ.1 = 0 →
                                                                                                                ∃ p : Saxis, emb p = RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1) ∧
                                                                                                                  p ∈ axisSet true ∧ p ∈ axisSet false ∧ t true false p = (cUp θ : Matrix2) 0 0) ∧
                                                                                                              ∃ (Zlineℝ : VectorBundleCore ℝ Saxis ℂ Bool) (Zlineℂ : VectorBundleCore ℂ Saxis ℂ Bool),
                                                                                                                Zlineℝ.toFiberBundleCore = Zlineℂ.toFiberBundleCore ∧
                                                                                                                Zlineℝ.baseSet = axisSet ∧ Zlineℂ.baseSet = axisSet ∧
                                                                                                                Zlineℝ.indexAt = axisIndex ∧ Zlineℂ.indexAt = axisIndex ∧
                                                                                                                (∀ i j p (z : ℂ), Zlineℂ.coordChange i j p z = t i j p * z) ∧
                                                                                                                (∀ i j p (z : ℂ), Zlineℝ.coordChange i j p z = Zlineℂ.coordChange i j p z) ∧
                                                                                                                ∃ includeLine : ∀ p : Saxis,
                                                                                                                  Zlineℂ.Fiber p ≃L[ℂ] linePlus (emb p) (axisEquiv p).2,
                                                                                                                  (∀ i p (h : p ∈ axisSet i) (z : Zlineℂ.Fiber p),
                                                                                                                    (read i (emb p) h (includeLine p z).1) 0 =
                                                                                                                      ((Zlineℂ.localTriv i) (⟨p,z⟩ : Zlineℂ.TotalSpace)).2) ∧
                                                                                                                  ∃ smLine : Zlineℝ.IsContMDiff Iaxis ∞,
                                                                                                                    letI : Zlineℝ.IsContMDiff Iaxis ∞ := smLine
                                                                                                                    letI : ∀ p : Saxis, NormedAddCommGroup (Zlineℝ.Fiber p) :=
                                                                                                                      fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
                                                                                                                    letI : ∀ p : Saxis, NormedSpace ℝ (Zlineℝ.Fiber p) :=
                                                                                                                      fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
                                                                                                                    ∃ nablaAxis : CovariantDerivative Iaxis ℂ Zlineℝ.Fiber,
                                                                                                                      CovariantDerivative.ContMDiffCovariantDerivative nablaAxis ∞ ∧
                                                                                                                      (∀ i p (v : TangentSpace Iaxis p), p ∈ axisSet i → star (a i p v) = -(a i p v)) ∧
                                                                                                                      ∀ (i : Bool) (σ : (p : Saxis) → Zlineℝ.Fiber p) (p : Saxis), p ∈ axisSet i →
                                                                                                                        MDifferentiableAt Iaxis (Iaxis.prod 𝓘(ℝ,ℂ))
                                                                                                                          (fun q : Saxis => (⟨q,σ q⟩ : Zlineℝ.TotalSpace)) p →
                                                                                                                        ∀ v : TangentSpace Iaxis p,
                                                                                                                          ((Zlineℝ.localTriv i) (⟨p,nablaAxis σ p v⟩ : Zlineℝ.TotalSpace)).2 =
                                                                                                                            (mvfderiv Iaxis (fun q : Saxis => ((Zlineℝ.localTriv i) (⟨q,σ q⟩ : Zlineℝ.TotalSpace)).2) p v) +
                                                                                                                              a i p v * ((Zlineℝ.localTriv i) (⟨p,σ p⟩ : Zlineℝ.TotalSpace)).2))))))))))) ∨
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


set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

private abbrev SphereModel := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev SphereI := 𝓘(ℝ, SphereModel)
private abbrev SphereBase := RoundS4CyclicGeometry.S4
private abbrev AxisSpace := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev AxisModel := EuclideanSpace ℝ (Fin 2)
private abbrev AxisI := 𝓡 2
private abbrev AxisSubset := RoundS4CyclicGeometry.axis
private abbrev SphereFiberModel := ASDSectors.SU2Model
private abbrev SphereBundle := ASDSectors.NativeSU2Bundle.{0} SphereBase
private abbrev SphereReads (N : SphereBundle) (W : Bool → Set SphereBase) :=
  ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] SphereFiberModel
private abbrev SphereForm :=
  Bool → Fin 2 → Fin 2 → (p : SphereBase) → TangentSpace SphereI p →L[ℝ] ℂ
private abbrev SphereGauge := Bool → Bool → SphereBase → SU2
private abbrev ReferenceSphere := Metric.sphere (0 : E4) 1

private abbrev axisEmbed (e : AxisSpace ≃ₜ {p : SphereBase // p ∈ AxisSubset}) (p : AxisSpace) :
    SphereBase := (e p).1
private abbrev orderedScalar (e : AxisSpace ≃ₜ {p : SphereBase // p ∈ AxisSubset})
    (g : SphereGauge) (i j : Bool) (p : AxisSpace) : ℂ :=
  (g i j (axisEmbed e p) : Matrix2) 0 0
private abbrev pulledCoefficient (e : AxisSpace ≃ₜ {p : SphereBase // p ∈ AxisSubset})
    (aForm : SphereForm) (i : Bool) (p : AxisSpace) : TangentSpace AxisI p →L[ℝ] ℂ :=
  (aForm i 0 0 (axisEmbed e p)).comp (mfderiv AxisI SphereI (axisEmbed e) p)
private abbrev sphereMatrix (aForm : SphereForm) (i : Bool) (p : SphereBase)
    (v : TangentSpace SphereI p) : Matrix2 :=
  Matrix.of (fun j k => aForm i j k p v)
private abbrev sphereCoord (i : Bool) (p : SphereBase) : SphereModel :=
  if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
private abbrev sphereChartSource (i : Bool) : Set SphereBase :=
  if i then RoundS4CyclicGeometry.chartInfinityOPH.source
  else RoundS4CyclicGeometry.chartZeroOPH.source
private abbrev sameSphereMove (ν : ℕ) (d : DeckGroup ν) (p : SphereBase) :=
  RoundS4CyclicGeometry.sphereRotate (2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)) p

-- Identify the dual bundle chart by the source tangent trivialization.
private theorem axis_line_form_coords_smooth {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
    (A : (x : X) → TangentSpace I x →L[ℝ] ℂ) (x : X) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y : X => (⟨y,A y⟩ : Bundle.TotalSpace (E →L[ℝ] ℂ)
        (fun z : X => TangentSpace I z →L[ℝ] ℂ))) x ↔
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℂ) ∞
      (fun y => (A y).comp ((trivializationAt E (TangentSpace I) x).symmL ℝ y)) x := by
  have hCoord (y : X) :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) ℂ (fun _ : X => ℂ) x y x y (A y) =
        (A y).comp ((trivializationAt E (TangentSpace I) x).symmL ℝ y) := by
    unfold ContinuousLinearMap.inCoordinates
    change ((Bundle.Trivial.trivialization X ℂ).continuousLinearMapAt ℝ y).comp _ = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rw [contMDiffAt_hom_bundle]
  change (ContMDiffAt I I ∞ id x ∧ _) ↔ _
  simp only [contMDiffAt_id, true_and, hCoord]

private theorem smooth_axis_pullback_form {s : AxisSpace → SphereBase} {x : AxisSpace}
    {A : (p : SphereBase) → TangentSpace SphereI p →L[ℝ] ℂ}
    (hs : ContMDiffAt AxisI SphereI ∞ s x)
    (hA : ContMDiffAt SphereI (SphereI.prod 𝓘(ℝ, SphereModel →L[ℝ] ℂ)) ∞
      (fun y : SphereBase => (⟨y,A y⟩ : Bundle.TotalSpace (SphereModel →L[ℝ] ℂ)
        (fun z : SphereBase => TangentSpace SphereI z →L[ℝ] ℂ))) (s x)) :
    ContMDiffAt AxisI (AxisI.prod 𝓘(ℝ, AxisModel →L[ℝ] ℂ)) ∞
      (fun y : AxisSpace => (⟨y,(A (s y)).comp (mfderiv AxisI SphereI s y)⟩ :
        Bundle.TotalSpace (AxisModel →L[ℝ] ℂ) (fun z : AxisSpace => TangentSpace AxisI z →L[ℝ] ℂ))) x := by
  apply (axis_line_form_coords_smooth AxisI _ _).2
  have hCoords := ((axis_line_form_coords_smooth SphereI A (s x)).1 hA).comp x hs
  have hD := hs.mfderiv_const (m := ∞) (by simp)
  let T := trivializationAt SphereModel (TangentSpace SphereI) (s x)
  have hMem : T.baseSet ∈ 𝓝 (s x) :=
    T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt SphereModel (TangentSpace SphereI) (s x))
  apply (hCoords.clm_comp hD).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually hMem] with y hy
  change ((A (s y)).comp (mfderiv AxisI SphereI s y)).comp
      ((trivializationAt AxisModel (TangentSpace AxisI) x).symmL ℝ y) =
    ((A (s y)).comp (T.symmL ℝ (s y))).comp
      (inTangentCoordinates AxisI SphereI id s (mfderiv AxisI SphereI s) x y)
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  ext v
  simp only [ContinuousLinearMap.comp_apply, id_eq, T]
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt
    (trivializationAt SphereModel (TangentSpace SphereI) (s x)) hy]

private theorem actual_sphere_read_transition (N : SphereBundle)
    (Zℝ : VectorBundleCore ℝ SphereBase SphereFiberModel Bool)
    (Zℂ : VectorBundleCore ℂ SphereBase SphereFiberModel Bool) (W : Bool → Set SphereBase)
    (g : SphereGauge) (read : SphereReads N W)
    (hFiber : N.Fiber = Zℝ.Fiber) (hBase : Zℂ.baseSet = W)
    (hCoord : ∀ i j p v, Zℂ.coordChange i j p v = Matrix.toEuclideanLin (g i j p : Matrix2) v)
    (hRead : ∀ i p (hp : p ∈ W i),
      HEq (fun z : N.Fiber p => read i p hp z)
        (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) :
    ∀ i j p hi hj v, read j p hj v = Matrix.toEuclideanLin (g i j p : Matrix2) (read i p hi v) := by
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe, hDetNorm, hDetSmooth⟩
  dsimp only at hFiber hRead ⊢
  subst V
  intro i j p hi hj v
  have hReadAt (k : Bool) (hk : p ∈ W k) :
      read k p hk v = Zℂ.coordChange (Zℂ.indexAt p) k p v :=
    congrFun (eq_of_heq (hRead k p hk)) v
  have hi' : p ∈ Zℂ.baseSet i := by rw [hBase]; exact hi
  have hj' : p ∈ Zℂ.baseSet j := by rw [hBase]; exact hj
  have h := Zℂ.coordChange_comp (Zℂ.indexAt p) i j p ⟨⟨Zℂ.mem_baseSet_at p, hi'⟩, hj'⟩ v
  rw [hReadAt j hj, hReadAt i hi, ← hCoord]
  exact h.symm

private abbrev firstCoordinateVector (z : ℂ) : SphereFiberModel :=
  EuclideanSpace.single (0 : Fin 2) z

private abbrev firstCoordinateInsert : ℂ →L[ℂ] SphereFiberModel :=
  ContinuousLinearMap.toSpanSingleton ℂ (firstCoordinateVector 1)

private theorem firstCoordinateInsert_value (z : ℂ) :
    firstCoordinateInsert z = firstCoordinateVector z := by
  apply WithLp.ofLp_injective 2
  funext i
  change (z • firstCoordinateVector 1) i = firstCoordinateVector z i
  fin_cases i <;> simp [firstCoordinateVector, PiLp.smul_apply]

private def axisReadEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (r : X ≃L[ℂ] SphereFiberModel) (L : Submodule ℂ X)
    (hL : ∀ z, z ∈ L ↔ (r z) 1 = 0) : ℂ ≃L[ℂ] L := by
  let includeMap : ℂ →L[ℂ] L := (r.symm.toContinuousLinearMap.comp firstCoordinateInsert).codRestrict L (by
    intro z
    apply (hL _).2
    change (r (r.symm (firstCoordinateInsert z))) 1 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, firstCoordinateInsert_value]
    simp [firstCoordinateVector])
  let p0 : SphereFiberModel →L[ℂ] ℂ := PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 => ℂ) (0 : Fin 2)
  let readMap : L →L[ℂ] ℂ := p0.comp (r.toContinuousLinearMap.comp L.subtypeL)
  have hRead (z : ℂ) : r (includeMap z).1 = firstCoordinateVector z := by
    change r (r.symm (firstCoordinateInsert z)) = firstCoordinateVector z
    rw [ContinuousLinearEquiv.apply_symm_apply, firstCoordinateInsert_value]
  exact
    { toLinearEquiv :=
        { includeMap.toLinearMap with
          invFun := readMap
          left_inv := by
            intro z
            change (r (includeMap z).1) 0 = z
            rw [hRead]
            simp [firstCoordinateVector]
          right_inv := by
            intro z
            apply Subtype.ext
            apply r.injective
            change r (includeMap (readMap z)).1 = r z.1
            rw [hRead]
            apply WithLp.ofLp_injective 2
            funext i
            have hz : (r z.1) 1 = 0 := (hL z.1).1 z.2
            change firstCoordinateVector ((r z.1) 0) i = (r z.1) i
            fin_cases i
            · simp [firstCoordinateVector]
            · simpa [firstCoordinateVector] using hz.symm }
      continuous_toFun := includeMap.continuous
      continuous_invFun := readMap.continuous }
private theorem axisReadEquiv_reads {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (r : X ≃L[ℂ] SphereFiberModel) (L : Submodule ℂ X)
    (hL : ∀ z, z ∈ L ↔ (r z) 1 = 0) (z : ℂ) :
    r (axisReadEquiv r L hL z).1 = firstCoordinateVector z := by
  change r (r.symm (firstCoordinateInsert z)) = firstCoordinateVector z
  rw [ContinuousLinearEquiv.apply_symm_apply, firstCoordinateInsert_value]

private theorem first_coordinate_transition (G : Matrix2) (z : ℂ) :
    (Matrix.toEuclideanLin G (firstCoordinateVector z)) 0 = G 0 0 * z := by
  change (Matrix.toLpLin 2 2 G (firstCoordinateVector z)) 0 = _
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, firstCoordinateVector]

private theorem include_the_same_axis_line
    (e : AxisSpace ≃ₜ {p : SphereBase // p ∈ AxisSubset})
    (N : SphereBundle) (W : Bool → Set SphereBase) (indexAt : SphereBase → Bool) (g : SphereGauge)
    (read : SphereReads N W) (L : ∀ p : SphereBase, p ∈ AxisSubset → Submodule ℂ (N.Fiber p))
    (Zc : VectorBundleCore ℂ AxisSpace ℂ Bool)
    (hIndex : Zc.indexAt = indexAt ∘ axisEmbed e)
    (hCC : ∀ i j p z, Zc.coordChange i j p z = orderedScalar e g i j p * z)
    (hCover : ∀ p, p ∈ W (indexAt p))
    (hL : ∀ i p (hp : p ∈ AxisSubset) (hi : p ∈ W i) v, v ∈ L p hp ↔ (read i p hi v) 1 = 0)
    (hReadChange : ∀ i j p hi hj v, read j p hj v =
      Matrix.toEuclideanLin (g i j p : Matrix2) (read i p hi v)) :
    ∃ includeLine : ∀ p : AxisSpace, Zc.Fiber p ≃L[ℂ] L (axisEmbed e p) (e p).2,
      ∀ i p (h : p ∈ axisEmbed e ⁻¹' W i) (z : Zc.Fiber p),
        (read i (axisEmbed e p) h (includeLine p z).1) 0 =
          ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2 := by
  let k (p : AxisSpace) := indexAt (axisEmbed e p)
  let r (p : AxisSpace) := read (k p) (axisEmbed e p) (hCover (axisEmbed e p))
  let hLineAt (p : AxisSpace) :=
    hL (k p) (axisEmbed e p) (e p).2 (hCover (axisEmbed e p))
  let includeLine (p : AxisSpace) : Zc.Fiber p ≃L[ℂ] L (axisEmbed e p) (e p).2 :=
    axisReadEquiv (r p) (L (axisEmbed e p) (e p).2) (hLineAt p)
  refine ⟨includeLine, ?_⟩
  intro i p hp z
  have hPivot : Zc.indexAt p = k p := congrFun hIndex p
  have hReadAt : r p (includeLine p z).1 = firstCoordinateVector z :=
    axisReadEquiv_reads (r p) (L (axisEmbed e p) (e p).2) (hLineAt p) z
  calc
    _ = (Matrix.toEuclideanLin (g (k p) i (axisEmbed e p) : Matrix2)
        (firstCoordinateVector z)) 0 := by
      rw [hReadChange (k p) i (axisEmbed e p) (hCover (axisEmbed e p)) hp]
      exact congrArg (fun u : SphereFiberModel =>
        (Matrix.toEuclideanLin (g (k p) i (axisEmbed e p) : Matrix2) u) 0) hReadAt
    _ = orderedScalar e g (k p) i p * (show ℂ from z) := first_coordinate_transition _ _
    _ = orderedScalar e g (Zc.indexAt p) i p * (show ℂ from z) := by rw [hPivot]
    _ = Zc.coordChange (Zc.indexAt p) i p z := (hCC (Zc.indexAt p) i p (show ℂ from z)).symm
    _ = _ := rfl


private def SameAxisLineConnection
    (W : Bool → Set SphereBase) (indexAt : SphereBase → Bool) (g : SphereGauge)
    (N : SphereBundle) (read : SphereReads N W)
    (L : ∀ p : SphereBase, p ∈ AxisSubset → Submodule ℂ (N.Fiber p))
    (aForm : SphereForm) (radius : ℝ) (C : ReferenceSphere → SU2) : Prop :=
  ∃ e : AxisSpace ≃ₜ {p : SphereBase // p ∈ AxisSubset},
    let emb := axisEmbed e
    let axisSet := fun i => emb ⁻¹' W i
    let axisIndex := indexAt ∘ emb
    let t := orderedScalar e g
    let a := pulledCoefficient e aForm
    (∀ (p : AxisSpace) (j : Fin 3), (emb p).1 (Fin.castLE (by decide : 3 ≤ 5) j) = p.1 j) ∧
    ContMDiff AxisI SphereI ∞ emb ∧
    (∀ i (p : AxisSpace) (v : TangentSpace AxisI p), p ∈ axisSet i →
      ASDGeometry.normalProjection
        (show E4 from mfderiv SphereI 𝓘(ℝ, SphereModel) (sphereCoord i) (emb p)
          (mfderiv AxisI SphereI emb p v)) = 0) ∧
    (∀ i j p, p ∈ axisSet i → p ∈ axisSet j → ‖t i j p‖ = 1) ∧
    (∀ i j, ContMDiffOn AxisI 𝓘(ℝ, ℂ) ∞ (t i j) (axisSet i ∩ axisSet j)) ∧
    (∀ θ : ReferenceSphere, ASDGeometry.normalProjection θ.1 = 0 →
      ∃ p : AxisSpace, emb p = RoundS4CyclicGeometry.chartInfinity (radius • θ.1) ∧
        p ∈ axisSet true ∧ p ∈ axisSet false ∧ t true false p = (C θ : Matrix2) 0 0) ∧
    ∃ (Zr : VectorBundleCore ℝ AxisSpace ℂ Bool) (Zc : VectorBundleCore ℂ AxisSpace ℂ Bool),
      Zr.toFiberBundleCore = Zc.toFiberBundleCore ∧
      Zr.baseSet = axisSet ∧ Zc.baseSet = axisSet ∧
      Zr.indexAt = axisIndex ∧ Zc.indexAt = axisIndex ∧
      (∀ i j p (z : ℂ), Zc.coordChange i j p z = t i j p * z) ∧
      (∀ i j p (z : ℂ), Zr.coordChange i j p z = Zc.coordChange i j p z) ∧
      ∃ includeLine : ∀ p : AxisSpace, Zc.Fiber p ≃L[ℂ] L (emb p) (e p).2,
        (∀ i p (hp : p ∈ axisSet i) (z : Zc.Fiber p),
          (read i (emb p) hp (includeLine p z).1) 0 = ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2) ∧
        ∃ sm : Zr.IsContMDiff AxisI ∞,
          letI : Zr.IsContMDiff AxisI ∞ := sm;
          letI : ∀ p : AxisSpace, NormedAddCommGroup (Zr.Fiber p) :=
            fun _ => inferInstanceAs (NormedAddCommGroup ℂ);
          letI : ∀ p : AxisSpace, NormedSpace ℝ (Zr.Fiber p) :=
            fun _ => inferInstanceAs (NormedSpace ℝ ℂ);
          ∃ nabla : CovariantDerivative AxisI ℂ Zr.Fiber,
            CovariantDerivative.ContMDiffCovariantDerivative nabla ∞ ∧
            (∀ i p (v : TangentSpace AxisI p), p ∈ axisSet i → star (a i p v) = -(a i p v)) ∧
            ∀ (i : Bool) (s : (p : AxisSpace) → Zr.Fiber p) (p : AxisSpace), p ∈ axisSet i →
              MDifferentiableAt AxisI (AxisI.prod 𝓘(ℝ,ℂ))
                (fun q : AxisSpace => (⟨q,s q⟩ : Zr.TotalSpace)) p →
              ∀ v : TangentSpace AxisI p,
                ((Zr.localTriv i) (⟨p,nabla s p v⟩ : Zr.TotalSpace)).2 =
                  mvfderiv AxisI (fun q : AxisSpace => ((Zr.localTriv i) (⟨q,s q⟩ : Zr.TotalSpace)).2) p v +
                    a i p v * ((Zr.localTriv i) (⟨p,s p⟩ : Zr.TotalSpace)).2

private theorem reconstruct_same_axis_line_connection
    (ν ell : ℕ) [NeZero ν]
    (W : Bool → Set SphereBase) (indexAt : SphereBase → Bool) (g : SphereGauge)
    (N : SphereBundle) (read : SphereReads N W)
    (L : ∀ p : SphereBase, p ∈ AxisSubset → Submodule ℂ (N.Fiber p))
    (aForm : SphereForm) (radius : ℝ) (C : ReferenceSphere → SU2)
    (hOne : ∀ p, sameSphereMove ν 1 p = p)
    (hMul : ∀ d d' p, sameSphereMove ν (d' * d) p = sameSphereMove ν d' (sameSphereMove ν d p))
    (hMove : ∀ d, ContMDiff SphereI SphereI ∞ (sameSphereMove ν d))
    (hFixed : ∀ p ∈ AxisSubset, ∀ d, sameSphereMove ν d p = p)
    (hOpen : ∀ i, IsOpen (W i))
    (hCover : ∀ p, p ∈ W (indexAt p))
    (hSource : ∀ i, W i ⊆ sphereChartSource i)
    (hId : ∀ i p, p ∈ W i → g i i p = 1)
    (hCoc : ∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → g j k p * g i j p = g i k p)
    (hStable : ∀ d i p, p ∈ W i ↔ sameSphereMove ν d p ∈ W i)
    (hEq : ∀ d i j p, p ∈ W i → p ∈ W j →
      g i j (sameSphereMove ν d p) = actualFiniteDeckLift ν ell d * g i j p * (actualFiniteDeckLift ν ell d)⁻¹)
    (hPos : 0 < 2 * ell) (hLess : 2 * ell < ν)
    (hGaugeSmooth : ∀ i j (a b : Fin 2), ContMDiffOn SphereI 𝓘(ℝ, ℂ) ∞
      (fun p => (g i j p : Matrix2) a b) (W i ∩ W j))
    (hFormSmooth : ∀ i j k, ContMDiffOn SphereI (SphereI.prod 𝓘(ℝ, SphereModel →L[ℝ] ℂ)) ∞
      (fun p : SphereBase => (⟨p,aForm i j k p⟩ : Bundle.TotalSpace (SphereModel →L[ℝ] ℂ)
        (fun q : SphereBase => TangentSpace SphereI q →L[ℝ] ℂ))) (W i))
    (hGaugeDerivative : ∀ i j p (v : TangentSpace SphereI p), p ∈ W i → p ∈ W j →
      Matrix.of (fun l r : Fin 2 => (show ℂ from mfderiv SphereI 𝓘(ℝ, ℂ)
        (fun q => (g j i q : Matrix2) l r) p v)) =
      (g j i p : Matrix2) * sphereMatrix aForm j p v - sphereMatrix aForm i p v * (g j i p : Matrix2))
    (hLine : ∀ i p (hAxis : p ∈ AxisSubset) (hChart : p ∈ W i) v, v ∈ L p hAxis ↔
      (read i p hChart v) 1 = 0)
    (hReadChange : ∀ i j p hi hj v, read j p hj v =
      Matrix.toEuclideanLin (g i j p : Matrix2) (read i p hi v))
    (hClutchDiagonal : ∀ i j p, p ∈ AxisSubset → p ∈ W i → p ∈ W j →
      let G := (g i j p : Matrix2)
      G 0 1 = 0 ∧ G 1 0 = 0 ∧ ‖G 0 0‖ = 1)
    (hAxisForm : ∀ i p (v : TangentSpace SphereI p), p ∈ AxisSubset → p ∈ W i →
      ASDGeometry.normalProjection (show E4 from mfderiv SphereI 𝓘(ℝ,SphereModel) (sphereCoord i) p v) = 0 →
      sphereMatrix aForm i p v 0 1 = 0 ∧ sphereMatrix aForm i p v 1 0 = 0 ∧
        star (aForm i 0 0 p v) = -(aForm i 0 0 p v))
    (hRadius : 0 < radius)
    (hReference : ∀ θ : ReferenceSphere,
      g true false (RoundS4CyclicGeometry.chartInfinity (radius • θ.1)) = C θ)
    (hReferenceOverlap : ∀ θ : ReferenceSphere,
      RoundS4CyclicGeometry.chartInfinity (radius • θ.1) ∈ W true ∧
      RoundS4CyclicGeometry.chartInfinity (radius • θ.1) ∈ W false) :
    SameAxisLineConnection W indexAt g N read L aForm radius C := by
  obtain ⟨e, hCoordinates, hEmbedSmooth⟩ :=
    OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_original_fixed_axis_is_the_actual_standard_two_sphere
  let emb := axisEmbed e
  let axisSet := fun i => emb ⁻¹' W i
  let t := orderedScalar e g
  let a := pulledCoefficient e aForm
  have hNormal : ∀ i (p : AxisSpace) (v : TangentSpace AxisI p), p ∈ axisSet i →
      ASDGeometry.normalProjection
        (show E4 from mfderiv SphereI 𝓘(ℝ,SphereModel) (sphereCoord i) (emb p)
          (mfderiv AxisI SphereI emb p v)) = 0 := by
    intro i p v hp
    exact OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_actual_axis_tangent_has_zero_normal_row_in_the_same_two_charts
      e hCoordinates hEmbedSmooth i p v (hSource i hp)
  have hTNorm (i j : Bool) (p : AxisSpace) (hi : p ∈ axisSet i) (hj : p ∈ axisSet j) :
      ‖t i j p‖ = 1 := (hClutchDiagonal i j (emb p) (e p).2 hi hj).2.2
  have hT (i j : Bool) :
      ContMDiffOn AxisI 𝓘(ℝ,ℂ) ∞ (t i j) (axisSet i ∩ axisSet j) :=
    (hGaugeSmooth i j 0 0).comp hEmbedSmooth.contMDiffOn (fun _ hp => hp)
  have hRef := OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_actual_axis_line_clutch_reads_the_same_inverse_clutch_on_the_reference_sphere
    e hCoordinates hEmbedSmooth W indexAt g hOpen hCover radius C hRadius hReference
  have hAxisRef (θ : ReferenceSphere) (hθ : ASDGeometry.normalProjection θ.1 = 0) :
      ∃ p : AxisSpace, emb p = RoundS4CyclicGeometry.chartInfinity (radius • θ.1) ∧
        p ∈ axisSet true ∧ p ∈ axisSet false ∧ t true false p = (C θ : Matrix2) 0 0 := by
    obtain ⟨p, hp, hRead⟩ := hRef θ hθ
    change emb p = RoundS4CyclicGeometry.chartInfinity (radius • θ.1) at hp
    refine ⟨p, hp, ?_, ?_, hRead⟩
    · change emb p ∈ W true
      rw [hp]
      exact (hReferenceOverlap θ).1
    · change emb p ∈ W false
      rw [hp]
      exact (hReferenceOverlap θ).2
  obtain ⟨Zr, Zc, hCore, hBR, hBC, hIR, hIC, hCC, hRC, ⟨sm⟩⟩ :=
    OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_actual_ordered_axis_line_has_the_same_real_and_complex_bundle_cores
      ν ell hOne hMul hMove hFixed e hCoordinates hEmbedSmooth W indexAt g hOpen hCover
      hId hCoc hStable hEq hPos hLess hT
  obtain ⟨includeLine, hInclude⟩ :=
    include_the_same_axis_line e N W indexAt g read L Zc hIC hCC hCover hLine hReadChange
  have hAxisCoeff (i : Bool) (p : AxisSpace) (v : TangentSpace AxisI p) (hp : p ∈ axisSet i) :
      sphereMatrix aForm i (emb p) (mfderiv AxisI SphereI emb p v) 0 1 = 0 ∧
      sphereMatrix aForm i (emb p) (mfderiv AxisI SphereI emb p v) 1 0 = 0 ∧
      star (a i p v) = -(a i p v) :=
    hAxisForm i (emb p) (mfderiv AxisI SphereI emb p v) (e p).2 hp (hNormal i p v hp)
  have hAS (i : Bool) :
      ContMDiffOn AxisI (AxisI.prod 𝓘(ℝ,AxisModel →L[ℝ] ℂ)) ∞
        (fun p : AxisSpace => (⟨p,a i p⟩ : Bundle.TotalSpace (AxisModel →L[ℝ] ℂ)
          (fun q : AxisSpace => TangentSpace AxisI q →L[ℝ] ℂ))) (axisSet i) := by
    intro p hp
    have hp' : emb p ∈ W i := hp
    exact (smooth_axis_pullback_form (hEmbedSmooth.contMDiffAt (x := p))
      ((hFormSmooth i 0 0).contMDiffAt ((hOpen i).mem_nhds hp'))).contMDiffWithinAt
  have hGaugeAxis (i j : Bool) (p : AxisSpace) (v : TangentSpace AxisI p)
      (hi : p ∈ axisSet i) (hj : p ∈ axisSet j) :
      mvfderiv AxisI (t j i) p v = t j i p * a j p v - a i p v * t j i p := by
    let G := fun q : SphereBase => (g j i q : Matrix2) 0 0
    have hSmoothG : ContMDiffAt SphereI 𝓘(ℝ,ℂ) ∞ G (emb p) :=
      (hGaugeSmooth j i 0 0).contMDiffAt (((hOpen j).inter (hOpen i)).mem_nhds ⟨hj,hi⟩)
    have hChain : mvfderiv AxisI (t j i) p v =
        mvfderiv SphereI G (emb p) (mfderiv AxisI SphereI emb p v) :=
      mvfderiv_comp_apply p (hSmoothG.mdifferentiableAt (by simp))
        ((hEmbedSmooth.contMDiffAt (x := p)).mdifferentiableAt (by simp)) v
    have hTopLeft := congrArg (fun M : Matrix2 => M 0 0)
      (hGaugeDerivative i j (emb p) (mfderiv AxisI SphereI emb p v) hi hj)
    have hJ10 : aForm j 1 0 (emb p) (mfderiv AxisI SphereI emb p v) = 0 :=
      (hAxisCoeff j p v hj).2.1
    have hI01 : aForm i 0 1 (emb p) (mfderiv AxisI SphereI emb p v) = 0 :=
      (hAxisCoeff i p v hi).1
    rw [hChain]
    change (show ℂ from mfderiv SphereI 𝓘(ℝ,ℂ) G (emb p)
      (mfderiv AxisI SphereI emb p v)) =
      G (emb p) * aForm j 0 0 (emb p) (mfderiv AxisI SphereI emb p v) -
        aForm i 0 0 (emb p) (mfderiv AxisI SphereI emb p v) * G (emb p)
    simpa only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hJ10, hI01, mul_zero, zero_mul, add_zero] using hTopLeft
  let _ : Zr.IsContMDiff AxisI ∞ := sm
  let _ : ∀ p : AxisSpace, NormedAddCommGroup (Zr.Fiber p) :=
    fun _ => inferInstanceAs (NormedAddCommGroup ℂ)
  let _ : ∀ p : AxisSpace, NormedSpace ℝ (Zr.Fiber p) :=
    fun _ => inferInstanceAs (NormedSpace ℝ ℂ)
  obtain ⟨nabla, hNabla, hLocal⟩ :=
    OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection.the_same_ordered_axis_connection_uses_the_first_coefficient_of_the_actual_native_form
      e hCoordinates hEmbedSmooth W indexAt g hOpen hCover Zr sm hBR hIR
      (fun i j p z => (hRC i j p z).trans (hCC i j p z)) aForm hAS hGaugeAxis
  exact ⟨e, hCoordinates, hEmbedSmooth, hNormal, hTNorm, hT, hAxisRef, Zr, Zc,
    hCore, hBR, hBC, hIR, hIC, hCC, hRC, includeLine, hInclude, sm, nabla, hNabla,
    (fun i p v hp => (hAxisCoeff i p v hp).2.2), hLocal⟩


private abbrev selectedSphereChart (Rb : ℝ) (i : Bool) : Set SphereBase :=
  if i then RoundS4CyclicGeometry.chartInfinity '' Metric.ball (0 : E4) (Rb * (3 / 32))
  else RoundS4CyclicGeometry.chartZero '' Metric.ball (0 : E4) (32 / Rb)

private theorem selected_sphere_chart_in_source (Rb : ℝ) (i : Bool) :
    selectedSphereChart Rb i ⊆ sphereChartSource i := by
  cases i
  · change (RoundS4CyclicGeometry.chartZero '' Metric.ball (0 : E4) (32 / Rb)) ⊆
      RoundS4CyclicGeometry.chartZeroOPH.source
    rintro p ⟨x, _, rfl⟩
    rw [← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartZeroOPH.map_target
      (by rw [RoundS4CyclicGeometry.chartZero_target]; exact mem_univ x)
  · change (RoundS4CyclicGeometry.chartInfinity '' Metric.ball (0 : E4) (Rb * (3 / 32))) ⊆
      RoundS4CyclicGeometry.chartInfinityOPH.source
    rintro p ⟨x, _, rfl⟩
    rw [← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartInfinityOPH.map_target
      (by rw [RoundS4CyclicGeometry.chartInfinity_target]; exact mem_univ x)

private abbrev selectedSphereGauge (G : E4 → SU2) (i j : Bool) (p : SphereBase) : SU2 :=
  if i = j then 1
  else if i then (G (RoundS4CyclicGeometry.chartInfinityOPH p))⁻¹
  else G (RoundS4CyclicGeometry.chartInfinityOPH p)

private theorem selected_sphere_gauge_comp (G : E4 → SU2) (i j k : Bool) (p : SphereBase) :
    selectedSphereGauge G j k p * selectedSphereGauge G i j p = selectedSphereGauge G i k p := by
  cases i <;> cases j <;> cases k <;> simp [selectedSphereGauge]

private theorem selected_reference_sphere_in_both_charts
    (Rb : ℝ) (hRb : 0 < Rb)
    (hOverlap : selectedSphereChart Rb false ∩ selectedSphereChart Rb true =
      RoundS4CyclicGeometry.chartInfinity ''
        {y : E4 | Rb / 32 < ‖y‖ ∧ ‖y‖ < Rb * (3 / 32)}) (θ : ReferenceSphere) :
    RoundS4CyclicGeometry.chartInfinity ((Rb * (1 / 16 : ℝ)) • θ.1) ∈ selectedSphereChart Rb true ∧
    RoundS4CyclicGeometry.chartInfinity ((Rb * (1 / 16 : ℝ)) • θ.1) ∈ selectedSphereChart Rb false := by
  have hθ : ‖θ.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hn : ‖(Rb * (1 / 16 : ℝ)) • θ.1‖ = Rb / 16 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Rb * (1 / 16 : ℝ)), hθ, mul_one]
    ring
  have hs : (Rb * (1 / 16 : ℝ)) • θ.1 ∈
      {y : E4 | Rb / 32 < ‖y‖ ∧ ‖y‖ < Rb * (3 / 32)} := by
    change Rb / 32 < ‖(Rb * (1 / 16 : ℝ)) • θ.1‖ ∧
      ‖(Rb * (1 / 16 : ℝ)) • θ.1‖ < Rb * (3 / 32)
    rw [hn]
    constructor <;> linarith
  have hm : RoundS4CyclicGeometry.chartInfinity ((Rb * (1 / 16 : ℝ)) • θ.1) ∈
      selectedSphereChart Rb false ∩ selectedSphereChart Rb true := by
    rw [hOverlap]
    exact ⟨_, hs, rfl⟩
  exact ⟨hm.2, hm.1⟩


open Lean Meta Elab Tactic

private def isAxisLineBinder : Expr → Bool
  | .lam name _ _ _ => name.eraseMacroScopes == `axisEquiv
  | _ => false

private def hasAxisLine (type : Expr) : Bool :=
  (type.find? isAxisLineBinder).isSome

private def isAxisAttachment (type : Expr) : Bool :=
  match type.headBeta.consumeMData with
  | .letE name _ _ body _ => name.eraseMacroScopes == `Eaxis && hasAxisLine body
  | _ => false

/-- Reuse retained witnesses, projections and cases on the fixed contract's logical spine. -/
private def carryOriginalWitnesses (depth : Nat) :
    MVarId → Expr → Syntax → TacticM Unit :=
  Nat.rec
    (motive := fun _ => MVarId → Expr → Syntax → TacticM Unit)
    (fun _ _ _ => throwError "B2153 witness relay exhausted its fixed-contract depth")
    (fun remaining carry goal old attachment => goal.withContext do
      let oldType ← inferType old
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if !hasAxisLine target then
        unless ← isDefEq target oldType do
          throwError "B2153 altered a retained proof outside the additional ordered axis"
        goal.assign old
        return
      match target with
      | .letE name _ _ _ _ =>
          let (_, next) ← goal.intro name
          carry next old attachment
      | .forallE _ domain _ _ =>
          let .forallE _ oldDomain _ _ ← whnf oldType
            | throwError "B2153 changed a retained universal binder"
          unless ← isDefEq domain oldDomain do
            throwError "B2153 changed the type of a retained argument"
          let (x, next) ← goal.intro1P
          carry next (mkApp old (mkFVar x)) attachment
      | _ =>
        let targetHead := target.getAppFn
        let arguments := target.getAppArgs
        if targetHead.isConstOf ``_root_.And then
          let left := arguments[0]!
          let right := arguments[1]!
          if isAxisAttachment right then
            unless ← isDefEq left oldType do
              throwError "B2153 changed the original axis form"
            let (sameAxisForm, next) ← goal.note `sameAxisForm old (some left)
            next.withContext do
              let nextType := (← next.getType).headBeta.consumeMData
              let newArgs := nextType.getAppArgs
              let extra ← mkFreshExprSyntheticOpaqueMVar newArgs[1]!
              next.assign (mkAppN (mkConst ``_root_.And.intro)
                #[newArgs[0]!, newArgs[1]!, mkFVar sameAxisForm, extra])
              setGoals [extra.mvarId!]
              evalTactic attachment
              unless (← getUnsolvedGoals).isEmpty do
                throwError "B2153 ordered axis attachment left goals"
            return
          let oldShape ← whnf oldType
          unless oldShape.getAppFn.isConstOf ``_root_.And do
            throwError "B2153 did not retain an original conjunction"
          let oldLeft := mkProj ``_root_.And 0 old
          let oldRight := mkProj ``_root_.And 1 old
          let leftUnchanged := !hasAxisLine left
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptTarget := if leftUnchanged then left else right
          unless ← isDefEq keptTarget (← inferType kept) do
            throwError "B2153 changed both branches of an original conjunction"
          let (witness, next) ← goal.note (.num `retained remaining) kept (some keptTarget)
          next.withContext do
            let nextType := (← next.getType).headBeta.consumeMData
            let newArgs := nextType.getAppArgs
            let newLeft := newArgs[0]!
            let newRight := newArgs[1]!
            let newProof ← mkFreshExprSyntheticOpaqueMVar (if leftUnchanged then newRight else newLeft)
            let keptProof := mkFVar witness
            next.assign (mkAppN (mkConst ``_root_.And.intro) #[newLeft, newRight,
              if leftUnchanged then keptProof else newProof,
              if leftUnchanged then newProof else keptProof])
            carry newProof.mvarId! changed attachment
        else if targetHead.isConstOf ``_root_.Exists then
          let oldShape ← whnf oldType
          unless oldShape.getAppFn.isConstOf ``_root_.Exists do
            throwError "B2153 did not retain an original existence binder"
          let predicate := arguments[1]!
          let oldPredicate := oldShape.getAppArgs[1]!
          let .lam binder newDomain _ _ := predicate.consumeMData
            | throwError "B2153 missing the original witness name"
          let .lam _ oldDomain _ _ := oldPredicate.consumeMData
            | throwError "B2153 missing the retained witness predicate"
          unless ← isDefEq oldDomain newDomain do
            throwError "B2153 changed an original witness type"
          let (h, next) ← goal.note (.num `retainedExists remaining) old (some oldShape)
          let #[branch] ← next.cases h #[{varNames := [binder, .num `retainedBody remaining]}]
            | throwError "B2153 unexpected number of existence cases"
          branch.mvarId.withContext do
            let witness := branch.fields[0]!
            let previous := branch.fields[1]!
            let keep := (← branch.mvarId.getType).headBeta.consumeMData
            let args := keep.getAppArgs
            let body := (mkApp args[1]! witness).headBeta
            let newProof ← mkFreshExprSyntheticOpaqueMVar body
            branch.mvarId.assign (mkAppN (mkConst ``_root_.Exists.intro keep.getAppFn.constLevels!)
              #[args[0]!, args[1]!, witness, newProof])
            carry newProof.mvarId! previous attachment
        else if targetHead.isConstOf ``_root_.Or then
          let oldShape ← whnf oldType
          unless oldShape.getAppFn.isConstOf ``_root_.Or do
            throwError "B2153 did not retain an original alternative"
          let (h, next) ← goal.note (.num `retainedOr remaining) old (some oldShape)
          let branches ← next.cases h
          unless branches.size == 2 do throwError "B2153 changed the original alternatives"
          for branch in branches do
            branch.mvarId.withContext do
              let isLeft := branch.ctorName == some ``_root_.Or.inl
              let keep := (← branch.mvarId.getType).headBeta.consumeMData
              let args := keep.getAppArgs
              let newProof ← mkFreshExprSyntheticOpaqueMVar (if isLeft then args[0]! else args[1]!)
              branch.mvarId.assign (mkApp3 (mkConst (if isLeft then ``_root_.Or.inl else ``_root_.Or.inr))
                args[0]! args[1]! newProof)
              carry newProof.mvarId! branch.fields[0]! attachment
        else
          let reduced ← whnf target
          if reduced != target then
            carry (← goal.change reduced) old attachment
          else
            throwError "B2153 unexpected changed conclusion shape: {target.getAppFn}"
    ) depth

elab "carry_b2153 " supply:ident " with " attachment:tacticSeq : tactic => withMainContext do
  let old ← elabTerm supply none
  let goal ← getMainGoal
  let some type ← unfoldDefinition? (← goal.getType) true
    | throwError "B2153 fixed obligation is missing"
  carryOriginalWitnesses 2048 (← goal.change type) old attachment
  setGoals []

private theorem build_from_the_same_selected_sphere_axis_eigenline
    (retained : KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameOrderedSphereAxisEigenline.ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection) : ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection := by

  carry_b2153 retained with
    have hRb : 0 < Rb := by assumption
    have hOpen : ∀ i, IsOpen (chartSet i) := by
      intro i
      cases i
      · change IsOpen Out
        assumption
      · change IsOpen Inn
        assumption
    have hCover : ∀ p, p ∈ chartSet (indexAt p) := by
      classical
      have hUnion : Out ∪ Inn = Set.univ := by assumption
      intro p
      by_cases hp : p ∈ Out
      · simp [chartSet, indexAt, hp]
      · have hm : p ∈ Out ∪ Inn := by rw [hUnion]; exact mem_univ p
        have hi : p ∈ Inn := hm.resolve_left hp
        simpa [chartSet, indexAt, hp] using hi
    have hSource : ∀ i, chartSet i ⊆ sphereChartSource i := selected_sphere_chart_in_source Rb
    have hId : ∀ i p, p ∈ chartSet i → changeGauge i i p = 1 := by
      intro i p _
      simp [changeGauge]
    have hCoc : ∀ i j k p, p ∈ chartSet i → p ∈ chartSet j → p ∈ chartSet k →
        changeGauge j k p * changeGauge i j p = changeGauge i k p := by
      intro i j k p _ _ _
      exact selected_sphere_gauge_comp innerGauge i j k p
    have hNativeRead : ∀ i j p hi hj v, read j p hj v =
        Matrix.toEuclideanLin (changeGauge i j p : Matrix2) (read i p hi v) :=
      actual_sphere_read_transition N Zℝ Zℂ chartSet changeGauge read
        (by assumption) (by assumption) (by assumption) (by assumption)
    have hOldProjection : ∀ i p (hp : p ∈ axis) (hi : p ∈ chartSet i) (z : N.Fiber p),
        read i p hi (projPlus p hp z) = projCoord (read i p hi z) ∧
          (z ∈ linePlus p hp ↔ (read i p hi z) 1 = 0) := by assumption
    have hLine : ∀ i p (hp : p ∈ axis) (hi : p ∈ chartSet i) (z : N.Fiber p),
        z ∈ linePlus p hp ↔ (read i p hi z) 1 = 0 :=
      fun i p hp hi z => (hOldProjection i p hp hi z).2
    have hOverlap : Out ∩ Inn = RoundS4CyclicGeometry.chartInfinity '' Vcut := by assumption
    have hReference : ∀ θ : ReferenceSphere,
        changeGauge true false (RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1)) = cUp θ := by
      intro θ
      change chartClutch (RoundS4CyclicGeometry.chartInfinityOPH
        (RoundS4CyclicGeometry.chartInfinity ((Rb * rcmp) • θ.1))) = cUp θ
      rw [RoundS4CyclicGeometry.chartInfinity_inverse]
      have hClutchSphere : ∀ θ : ReferenceSphere, chartClutch ((Rb * rcmp) • θ.1) = cUp θ := by assumption
      exact hClutchSphere θ
    exact reconstruct_same_axis_line_connection ν ell chartSet indexAt changeGauge N read linePlus
      aForm (Rb * rcmp) cUp
      (by assumption) (by assumption) (by assumption) (by assumption)
      hOpen hCover hSource hId hCoc (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
      hLine hNativeRead (by assumption) sameAxisForm
      (by change 0 < Rb * (1 / 16 : ℝ); positivity) hReference
      (selected_reference_sphere_in_both_charts Rb hRb hOverlap)


/-- The same ordered fixed-axis line and connection from the actual observed atlas. -/
theorem the_actual_observed_countable_atlas_builds_its_same_sphere_axis_line_connection : ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection :=
  build_from_the_same_selected_sphere_axis_eigenline KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameOrderedSphereAxisEigenline.the_actual_observed_countable_atlas_selects_its_same_ordered_sphere_axis_eigenline

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameSphereAxisLineConnection
end
