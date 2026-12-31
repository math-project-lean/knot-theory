import KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGiveTheirActualFlatFrames
import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
import KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesKeepTheirSameSmallNormalizedInfinityPatches
import KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesRecoverTheirActualOverlaps
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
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
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open ASDGeometry (pairFirst pairSecond complementaryPair)
open S4StereographicTransitionPositive (transition jacobian)

def ExpectedActualSmallAnnularGaugeFromNormalizedInfinityTransitions : Prop :=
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
                        (let Pstar := {x : E4 | x ≠ 0}
                         let Uinf := fun (i : ι) => Pstar ∩ transition ⁻¹' Uphys i
                         let Ainf := fun (i : ι) (k : Fin 4) (x : E4) =>
                           ∑ a : Fin 4, jacobian x a k • Bp i a (transition x)
                         let Finf := fun (i : ι) (x : E4) (k l : Fin 4) =>
                           ∑ a : Fin 4, ∑ b : Fin 4,
                             (jacobian x a k * jacobian x b l) • Fv i (transition x) a b
                         let Ginf := fun (i : ι) =>
                           nativeMatrixCurvature (Ainf i) (fun j k => derivativeRow (Ainf i k) j)
                         let fInf := fun (x : E4) => ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x)
                         let exterior := fun (t : ℝ) => {y : E4 | t < ‖y‖}
                         let punctured := fun (t : ℝ) => {x : E4 | x ≠ 0 ∧ ‖x‖ < t}
                         Function.Involutive transition ∧
                         (∀ i, IsOpen (Uinf i)) ∧ (∀ x ∈ Pstar, x ∈ Uinf (indexAt (transition x))) ∧
                         (∀ i k, ContDiffOn ℝ ∞ (Ainf i k) (Uinf i)) ∧
                         (∀ i x, x ∈ Uinf i →
                           (∀ k l, matrixRead (Finf i x k l) = Ginf i k l x ∧
                             Finf i x k l = -Finf i x l k) ∧
                           (∀ p : Fin 6, Finf i x (pairFirst p) (pairSecond p) +
                             Finf i x (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) ∧
                           coordinateTwoSquare (Finf i x) = fInf x) ∧
                         (∀ i j x, x ∈ Uinf i → x ∈ Uinf j → ∀ k l,
                           matrixRead (Finf i x k l) =
                             h i j (transition x) * matrixRead (Finf j x k l) * (h i j (transition x))ᴴ) ∧
                         (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Pstar →
                           IntegrableOn fInf Q (volume : Measure E4) ∧
                           (∫ x in Q, fInf x ∂(volume : Measure E4)) =
                             ∫ y in transition '' Q, fEnergy y ∂(volume : Measure E4)) ∧
                         (∀ t : ℝ, 0 < t → transition '' punctured t⁻¹ = exterior t ∧
                           (∫ x in punctured t⁻¹, fInf x ∂(volume : Measure E4)) =
                             ∫ y in exterior t, fEnergy y ∂(volume : Measure E4)) ∧
                         (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                           ∀ Q : Set E4, MeasurableSet Q → Q ⊆ punctured δ →
                             0 ≤ (∫ x in Q, fInf x ∂(volume : Measure E4)) ∧
                             (∫ x in Q, fInf x ∂(volume : Measure E4)) < ε)) ∧
                        (∃ (Gu : ι → E4 → SU2) (Av : Fin 4 → E4 → V),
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
                         (let Fnormal := fun (k l : Fin 4) (x : E4) => Fglobal x k l
                            ∃ (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (tr : KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues.BoundaryTrace 2 X) (δg ε C : ℝ),
                              KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.actualTraceGraph X tr ∧ IsClosed (X : Set (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) ∧ CompleteSpace X ∧
                              0 < δg ∧ 0 < ε ∧ 0 < C ∧
                              ∀ (ρ : ℝ), 0 < ρ →
                                let a : ℝ := 1/4
                                let a' : ℝ := 1/2
                                let b' : ℝ := 1
                                let b : ℝ := 2
                                let band := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
                                let outer := {x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | a < ‖x‖ ∧ ‖x‖ < b}
                                let B := fun i x => ∑ j : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x j i • Av j (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
                                let Gv := fun i j x =>
                                  ∑ k : Fin 4, ∑ l : Fin 4, (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x k i * KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian x l j) • Fnormal k l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition x)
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
                                     invEnergy x = ((‖x‖ ^ 2)⁻¹) ^ 4 * fEnergy (transition x)) ∧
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
                                    let Late := {n : ℕ // N₀ ≤ n} × {c : E4 // c ∈ centers}
                                    ∃ (Ulate : Late → E4 → SU2) (Alate : Late → Fin 4 → E4 → V),
                                    0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧ 0 < Csup ∧
                                  (∀ (n : ℕ), let r := R / (2 : ℝ)^n
                                    ∀ (c : E4) (hc : c ∈ centers),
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
                                        (∀ (hn : N₀ ≤ n), SamePhysicalLocalW16 basisColor a a₄
                                          (fun _ => 1) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec 0 ∧
                                          ∃ Asmooth : Fin 4 → E4 → V,
                                            let Osmall := Metric.ball (0 : E4) (3 / 16)
                                            let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                            let μsmall := (volume : Measure E4).restrict Wsmall
                                            let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                            let Fsmooth := fun x =>
                                              curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                            (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
                                            (∀ k x, x ∈ Wsmall →
                                              ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                            (∀ j k, MemLp (Jsmooth j k) 6 μsmall ∧
                                              (eLpNorm (Jsmooth j k) 6 μsmall).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
                                            (∀ᵐ x ∂μsmall, (∀ k, Asmooth k x = (a k).val.1 x) ∧
                                              (∀ j k, Jsmooth j k x = (a k).val.2 j x) ∧
                                              ∀ i j, Fsmooth x i j = actualAd (U x) (H i j x)) ∧
                                            (∀ x ∈ Wsmall, (∑ i : Fin 4, Jsmooth i i x) = 0 ∧
                                              ∀ p : Fin 6, Fsmooth x (pairFirst p) (pairSecond p) +
                                                Fsmooth x (pairFirst (complementaryPair p))
                                                  (pairSecond (complementaryPair p)) = 0) ∧
                                            ∃ Usharp : E4 → SU2,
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
                                                Fsmooth x i j = actualAd (Usharp x) (H i j x)) ∧
                                              Usharp = Ulate (⟨n, hn⟩, ⟨c, hc⟩) ∧
                                              Asmooth = Alate (⟨n, hn⟩, ⟨c, hc⟩))) ∧
                                  (let rad := fun n : ℕ => R / (2 : ℝ)^n
                                   let patch := fun n (c x : E4) => rad n • (c + s • x)
                                   let punctured := fun (t : ℝ) => {x : E4 | x ≠ 0 ∧ ‖x‖ < t}
                                   let scale := fun i : Late => rad i.1.1 * s
                                   let center := fun i : Late => rad i.1.1 • i.2.1
                                   let W : Set E4 := Metric.ball (0 : E4) (1 / 8)
                                   let P := fun (i : Late) (x : E4) => center i + scale i • x
                                   let Q := fun (i : Late) (y : E4) => (scale i)⁻¹ • (y - center i)
                                   let Wphys := fun i => P i '' W
                                   let Flate := fun (i : Late) (x : E4) =>
                                     curvatureRow (fun k => Alate i k x)
                                       (fun j k => derivativeRow (Alate i k) j x)
                                   let physicalGauge := fun i y => Ulate i (Q i y)
                                   let physicalA := fun i k y => (scale i)⁻¹ • Alate i k (Q i y)
                                   let physicalF := fun i y k l => ((scale i)^2)⁻¹ • Flate i (Q i y) k l
                                   let hlate := fun i j y => physicalGauge i y * (physicalGauge j y)⁻¹
                                   let Jphys := fun i j k => derivativeRow (physicalA i k) j
                                   let actualFphys := fun i y =>
                                     curvatureRow (fun k => physicalA i k y) (fun j k => Jphys i j k y)
                                   let originalDensity := fun y => coordinateTwoSquare (fun k l => Gv k l y)
                                   let Eann := fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall,
                                     coordinateTwoSquare (fun k l => (rad n * s)^2 • Gv k l (patch n c x))
                                       ∂(volume : Measure E4)
                                   let αbound := fun n => C * Real.sqrt (Eann n)
                                   let qbound := fun n => Csup * (αbound n + (αbound n)^2)
                                   let μW := (volume : Measure E4).restrict W
                                   let Pann := fun (i : Late) (x : E4) => i.2.1 + s • x
                                   let Aann := fun (i : Late) k z => rad i.1.1 • physicalA i k (rad i.1.1 • z)
                                   let Jann := fun (i : Late) j k x => derivativeRow (Aann i k) j (Pann i x)
                                   (∀ n, 0 ≤ Eann n) ∧
                                   Tendsto Eann atTop (𝓝 0) ∧ Tendsto qbound atTop (𝓝 0) ∧
                                   (∀ i k x, x ∈ W →
                                     ‖Alate i k x‖ ≤ qbound i.1.1 ∧
                                     Aann i k (Pann i x) = s⁻¹ • Alate i k x ∧
                                     ‖Aann i k (Pann i x)‖ ≤ s⁻¹ * qbound i.1.1) ∧
                                   (∀ i j k, MemLp (derivativeRow (Alate i k) j) 6 μW ∧
                                     (eLpNorm (derivativeRow (Alate i k) j) 6 μW).toReal ≤ qbound i.1.1 ∧
                                     (∀ x ∈ W, Jann i j k x =
                                       (s^2)⁻¹ • derivativeRow (Alate i k) j x) ∧
                                     MemLp (Jann i j k) 6 μW ∧
                                     (eLpNorm (Jann i j k) 6 μW).toReal ≤ (s^2)⁻¹ * qbound i.1.1) ∧
                                   (∀ i x, P i x = patch i.1.1 i.2.1 x) ∧
                                   (∀ i x, Q i (P i x) = x) ∧
                                   (∀ i y, P i (Q i y) = y) ∧
                                   (∀ i, IsOpen (Wphys i)) ∧
                                   punctured (rad N₀) ⊆ ⋃ i, Wphys i ∧
                                   (∀ i, Wphys i ⊆ punctured ρ⁻¹) ∧
                                   (∀ i, ContDiffOn ℝ ∞ (fun y => (physicalGauge i y : Matrix2)) (Wphys i)) ∧
                                   (∀ i y, y ∈ Wphys i → ∀ k,
                                     derivativeRow (fun z => (physicalGauge i z : Matrix2)) k y =
                                       (physicalGauge i y : Matrix2) * matrixRead (B k y) -
                                         matrixRead (physicalA i k y) * (physicalGauge i y : Matrix2)) ∧
                                   (∀ i y, y ∈ Wphys i → ∀ k l,
                                     physicalF i y k l = actualAd (physicalGauge i y) (Gv k l y)) ∧
                                   (∀ i, Wphys i ⊆ Metric.ball (0 : E4) (2 * R)) ∧
                                   (∀ i k, ContDiffOn ℝ ∞ (physicalA i k) (Wphys i)) ∧
                                   (∀ i y, y ∈ Wphys i →
                                     (∀ j k, Jphys i j k y = ((scale i)^2)⁻¹ •
                                       derivativeRow (Alate i k) j (Q i y)) ∧
                                     (∀ k l, actualFphys i y k l = physicalF i y k l) ∧
                                     (∑ k : Fin 4, Jphys i k k y) = 0 ∧
                                     (∀ p : Fin 6, actualFphys i y (pairFirst p) (pairSecond p) +
                                       actualFphys i y (pairFirst (complementaryPair p))
                                         (pairSecond (complementaryPair p)) = 0) ∧
                                     coordinateTwoSquare (actualFphys i y) = originalDensity y) ∧
                                   (∀ i (D : Set E4), MeasurableSet D → D ⊆ Wphys i →
                                     IntegrableOn (fun y => coordinateTwoSquare (actualFphys i y)) D
                                       (volume : Measure E4) ∧
                                     (∫ y in D, coordinateTwoSquare (actualFphys i y) ∂(volume : Measure E4)) =
                                       ∫ y in D, originalDensity y ∂(volume : Measure E4)) ∧
                                   (∀ i j, ContDiffOn ℝ ∞
                                     (fun y => (hlate i j y : Matrix2)) (Wphys i ∩ Wphys j)) ∧
                                   (∀ i y, hlate i i y = 1) ∧
                                   (∀ i j k y, hlate i j y * hlate j k y = hlate i k y) ∧
                                   (∀ i j y, y ∈ Wphys i → y ∈ Wphys j → ∀ k,
                                     derivativeRow (fun z => (hlate i j z : Matrix2)) k y =
                                       (hlate i j y : Matrix2) * matrixRead (physicalA j k y) -
                                         matrixRead (physicalA i k y) * (hlate i j y : Matrix2)) ∧
                                   (∀ i j y, y ∈ Wphys i → y ∈ Wphys j → ∀ k l,
                                     physicalF i y k l = actualAd (hlate i j y) (physicalF j y k l)) ∧
                                   (let D := fun (i j : Late) =>
                                      (fun z : E4 => rad i.1.1 • z) ⁻¹' (Wphys i ∩ Wphys j)
                                    let hAnn := fun (i j : Late) (z : E4) => hlate i j (rad i.1.1 • z)
                                    let Aref := fun (i j : Late) (k : Fin 4) (z : E4) =>
                                      rad i.1.1 • physicalA j k (rad i.1.1 • z)
                                    ∃ Ktrans : ℝ, 0 < Ktrans ∧
                                      (∀ i j, IsOpen (D i j) ∧ Convex ℝ (D i j) ∧
                                        ContDiffOn ℝ ∞ (fun z => (hAnn i j z : Matrix2)) (D i j)) ∧
                                      (∀ i j z, z ∈ D i j →
                                        i.1.1 < j.1.1 + 3 ∧ j.1.1 < i.1.1 + 3 ∧
                                        rad i.1.1 / rad j.1.1 ≤ 4) ∧
                                      (∀ i j z, z ∈ D i j → ∀ k,
                                        derivativeRow (fun x => (hAnn i j x : Matrix2)) k z =
                                          (hAnn i j z : Matrix2) * matrixRead (Aref i j k z) -
                                            matrixRead (Aann i k z) * (hAnn i j z : Matrix2)) ∧
                                      (∀ i j z, z ∈ D i j → ∀ k,
                                        ‖derivativeRow (fun x => (hAnn i j x : Matrix2)) k z‖ ≤
                                          (Ktrans / s) * (qbound i.1.1 + qbound j.1.1)) ∧
                                      (∀ i j z w, z ∈ D i j → w ∈ D i j →
                                        ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤
                                          (Ktrans / s) * (qbound i.1.1 + qbound j.1.1) * ‖z-w‖) ∧
                                      (∀ ε' : ℝ, 0 < ε' → ∀ᶠ N in atTop,
                                        ∀ i j : Late, N ≤ i.1.1 → N ≤ j.1.1 →
                                        ∀ z w, z ∈ D i j → w ∈ D i j →
                                          ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤ ε' * ‖z-w‖) ∧
                                      (∀ i z, hAnn i i z = 1) ∧
                                      (∀ i j k z,
                                        hAnn i j z * hAnn j k ((rad i.1.1 / rad j.1.1) • z) = hAnn i k z) ∧
                                      (∀ i j z,
                                        hAnn j i ((rad i.1.1 / rad j.1.1) • z) = (hAnn i j z)⁻¹) ∧
                                      (let I := Fin 5 × {c : E4 // c ∈ centers}
                                       let Ω := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
                                       let baseRad := fun n : ℕ => rad (N₀ + n + 2)
                                       let LateAt : ℕ → I → Late := fun n i =>
                                         (⟨N₀ + n + i.1.val, by omega⟩, i.2)
                                       let Bfix := fun (i : I) =>
                                         (fun z : E4 => (((2 : ℝ) ^ i.1.val) / 4) • z) ⁻¹'
                                           ((fun x : E4 => i.2.1 + s • x) '' W)
                                       let g := fun (n : ℕ) (i j : I) (z : E4) =>
                                         hlate (LateAt n i) (LateAt n j) (baseRad n • z)
                                       (∀ n i, Bfix i = (fun z : E4 => baseRad n • z) ⁻¹' (Wphys (LateAt n i))) ∧
                                       (∀ i, IsOpen (Bfix i) ∧ Convex ℝ (Bfix i)) ∧
                                       Ω ⊆ ⋃ i, Bfix i ∧
                                       ∃ (k : ℕ → ℕ) (gLim : I → I → SU2), StrictMono k ∧
                                         (∀ i j, TendstoUniformlyOn (fun l z => g (k l) i j z)
                                           (fun _ : E4 => gLim i j) atTop (Ω ∩ (Bfix i ∩ Bfix j))) ∧
                                         (∀ i, gLim i i = 1) ∧
                                         (∀ i j, (Ω ∩ (Bfix i ∩ Bfix j)).Nonempty →
                                           gLim j i = (gLim i j)⁻¹) ∧
                                         (∀ i j l, (Ω ∩ (Bfix i ∩ (Bfix j ∩ Bfix l))).Nonempty →
                                           gLim i j * gLim j l = gLim i l) ∧
                                         ∃ (frame : I → E4 → SU2) (anchor : E4) (i₀ : I),
                                           IsSimplyConnected Ω ∧ anchor ∈ Ω ∩ Bfix i₀ ∧
                                           frame i₀ anchor = 1 ∧
                                           (∀ i z, z ∈ Ω ∩ Bfix i →
                                             ∀ᶠ y in 𝓝 z, frame i y = frame i z) ∧
                                           (∀ i j z, z ∈ Ω ∩ (Bfix i ∩ Bfix j) →
                                             frame i z = gLim i j * frame j z) ∧
                                           (∀ i j,
                                             TendstoUniformlyOn
                                               (fun l z => (frame i z)⁻¹ * g (k l) i j z * frame j z)
                                               (fun _ : E4 => (1 : SU2)) atTop
                                               (Ω ∩ (Bfix i ∩ Bfix j))) ∧
                                           ∃ (NGlue : ℕ) (weight : I → E4 → ℝ)
                                             (corr : ℕ → I → E4 → SU2) (gauge : ℕ → E4 → SU2),
                                             let Ωg := {z : E4 | (9 / 16 : ℝ) < ‖z‖ ∧ ‖z‖ < 15 / 16}
                                             let g0 := fun (l : ℕ) (i : I) (z : E4) =>
                                               (frame i z)⁻¹ *
                                                 physicalGauge (LateAt (k l) i) (baseRad (k l) • z)
                                             let h0 := fun (l : ℕ) (i j : I) (z : E4) =>
                                               (frame i z)⁻¹ * g (k l) i j z * frame j z
                                             let avg := fun (l : ℕ) (i : I) (z : E4) =>
                                               ∑ j : I, weight j z • (h0 l i j z : Matrix2)
                                             (∀ i, ContDiff ℝ ∞ (weight i) ∧
                                               (∀ z, 0 ≤ weight i z) ∧ tsupport (weight i) ⊆ Ω ∩ Bfix i) ∧
                                             (∀ z ∈ Ωg, ∑ i : I, weight i z = 1) ∧
                                             (∀ l i z, NGlue ≤ l → z ∈ Ωg ∩ Bfix i →
                                               0 < (avg l i z).det.re ∧
                                               (corr l i z : Matrix2) =
                                                 (Real.sqrt (avg l i z).det.re)⁻¹ • avg l i z ∧
                                               gauge l z = (corr l i z)⁻¹ * g0 l i z) ∧
                                             (∀ l, NGlue ≤ l →
                                               ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2)) Ωg) ∧
                                             (∀ i, TendstoUniformlyOn (fun l z => (corr l i z : Matrix2))
                                               (fun _ : E4 => (1 : Matrix2)) atTop (Ωg ∩ Bfix i)) ∧
                                             (∀ i a, TendstoUniformlyOn
                                               (fun l z => derivativeRow (fun y => (corr l i y : Matrix2)) a z)
                                               (fun _ : E4 => (0 : Matrix2)) atTop (Ωg ∩ Bfix i))))))))) ∧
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

open KnotHolonomy.Family.SU2NormalForm (matrix_shape)
open KnotHolonomy.Dots.Development.GaugeGeometry (matrix_contDiffAt_mul_coordinates)
open private matrixEntry from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
open private norm_matrix_mul_le mulBoundConst mulBoundConst_pos su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge


private def quaternionMatrix (a b : ℂ) : Matrix2 := !![a, b; -star b, star a]

private theorem quaternion_star_mul (a b : ℂ) :
    star (quaternionMatrix a b) * quaternionMatrix a b =
      ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • (1 : Matrix2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;>
    ring

private def quaternionicCoefficients : Submodule ℝ Matrix2 where
  carrier := {M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) at hA
    change B 1 1 = star (B 0 0) ∧ B 1 0 = -star (B 0 1) at hB
    change (A + B) 1 1 = star ((A + B) 0 0) ∧ (A + B) 1 0 = -star ((A + B) 0 1)
    simp only [Matrix.add_apply, star_add, neg_add_rev, hA.1, hA.2, hB.1, hB.2, add_comm, true_and]
  smul_mem' := by
    intro r M hM
    change M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) at hM
    change (r • M) 1 1 = star ((r • M) 0 0) ∧ (r • M) 1 0 = -star ((r • M) 0 1)
    simp only [Matrix.smul_apply, hM.1, hM.2, star_smul, star_trivial, smul_neg, true_and]

private theorem quaternionic_coefficients_su2 (g : SU2) :
    (g : Matrix2) ∈ quaternionicCoefficients := by
  change (g : Matrix2) 1 1 = star ((g : Matrix2) 0 0) ∧
    (g : Matrix2) 1 0 = -star ((g : Matrix2) 0 1)
  rw [matrix_shape g]
  simp

private theorem quaternionic_coefficients_shape (M : Matrix2) (hM : M ∈ quaternionicCoefficients) :
    M = quaternionMatrix (M 0 0) (M 0 1) := by
  change M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, hM.1, hM.2]

private theorem quaternionic_det_shape (a b : ℂ) :
    (quaternionMatrix a b).det = (↑(Complex.normSq a + Complex.normSq b) : ℂ) := by
  rw [Matrix.det_fin_two]
  change a * star a - b * (-star b) = (↑(Complex.normSq a + Complex.normSq b) : ℂ)
  rw [mul_neg, sub_neg_eq_add, Complex.ofReal_add]
  simp [Complex.mul_conj]

private def normalizeQuaternionic (M : Matrix2) : Matrix2 :=
  (Real.sqrt M.det.re)⁻¹ • M

private theorem normalizeQuaternionic_one : normalizeQuaternionic (1 : Matrix2) = 1 := by
  simp [normalizeQuaternionic]

private theorem normalizeQuaternionic_smul_matrix (r : ℝ) (a b : ℂ) :
    r • quaternionMatrix a b = quaternionMatrix (r • a) (r • b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.smul_apply]

private theorem normalizedQuaternionic_is_unit (M : Matrix2)
    (hQ : M ∈ quaternionicCoefficients) (hPos : 0 < M.det.re) :
    normalizeQuaternionic M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let a := M 0 0
  let b := M 0 1
  let r := (Real.sqrt M.det.re)⁻¹
  have hShape : M = quaternionMatrix a b := quaternionic_coefficients_shape M hQ
  have hDet : M.det.re = Complex.normSq a + Complex.normSq b := by
    rw [hShape, quaternionic_det_shape, Complex.ofReal_re]
  have hSq : r ^ 2 * M.det.re = 1 := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hPos.le, inv_mul_cancel₀ hPos.ne']
  have hNorm : Complex.normSq (r • a) + Complex.normSq (r • b) = 1 := by
    change Complex.normSq ((r : ℂ) * a) + Complex.normSq ((r : ℂ) * b) = 1
    rw [Complex.normSq_mul, Complex.normSq_mul, ← mul_add, Complex.normSq_ofReal, ← hDet]
    simpa only [pow_two] using hSq
  have hN : normalizeQuaternionic M = quaternionMatrix (r • a) (r • b) := by
    change r • M = _
    conv_lhs => rw [hShape]
    exact normalizeQuaternionic_smul_matrix r a b
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · rw [hN, quaternion_star_mul, hNorm]
    simp
  · rw [hN, quaternionic_det_shape, hNorm]
    simp

private theorem normalizeQuaternionic_twosided (L G : SU2) (M : Matrix2) :
    normalizeQuaternionic ((L : Matrix2) * M * (G : Matrix2)) =
      (L : Matrix2) * normalizeQuaternionic M * (G : Matrix2) := by
  unfold normalizeQuaternionic
  have hL : (L : Matrix2).det = 1 := L.property.2
  have hG : (G : Matrix2).det = 1 := G.property.2
  rw [Matrix.det_mul, Matrix.det_mul, hL, hG, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem real_det_smooth : ContDiff ℝ ∞ (fun M : Matrix2 => M.det.re) := by
  simp only [Matrix.det_fin_two]
  exact Complex.reCLM.contDiff.comp
    (((matrixEntry 0 0).contDiff.mul (matrixEntry 1 1).contDiff).sub
     ((matrixEntry 0 1).contDiff.mul (matrixEntry 1 0).contDiff))

private theorem normalizeQuaternionic_smooth_at (M : Matrix2) (hM : 0 < M.det.re) :
    ContDiffAt ℝ ∞ normalizeQuaternionic M := by
  have h := (Real.contDiffAt_sqrt hM.ne').comp M real_det_smooth.contDiffAt
  exact (h.inv (Real.sqrt_pos.2 hM).ne').smul contDiffAt_id

private theorem determinant_positive_near_unit :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix2, ‖M - 1‖ < δ → 0 < M.det.re := by
  have hOpen : IsOpen {M : Matrix2 | 0 < M.det.re} :=
    isOpen_lt continuous_const real_det_smooth.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen 1 (by simp)
  exact ⟨δ, hδ, fun M hM => hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩


private theorem derivativeRow_eventuallyEq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] g) (k : Fin 4) :
    derivativeRow f k x = derivativeRow g k x :=
  congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k))
    (h.fderiv_eq (𝕜 := ℝ))

private theorem derivativeRow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → ℝ} {g : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    derivativeRow (fun z => f z • g z) k x =
      f x • derivativeRow g k x + derivativeRow f k x • g x :=
  congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) (fderiv_fun_smul hf hg)


private theorem derivativeRow_finset_sum {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E4 → F) (x : E4) (k : Fin 4)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    derivativeRow (fun z => ∑ i ∈ s, f i z) k x = ∑ i ∈ s, derivativeRow (f i) k x := by
  have h := congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) (fderiv_fun_sum hf)
  exact h.trans (by simp only [_root_.sum_apply, derivativeRow])

open KnotHolonomy.Dots.Development.GaugeGeometry (su2Inverse_contDiffAt)

private def glueRegion : Set E4 :=
  {z | (9 / 16 : ℝ) < ‖z‖ ∧ ‖z‖ < 15 / 16}

private def glueClosedRegion : Set E4 :=
  {z | (9 / 16 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 15 / 16}

private theorem isOpen_glueRegion : IsOpen glueRegion :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem isClosed_glueClosedRegion : IsClosed glueClosedRegion :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem glueRegion_subset_closed : glueRegion ⊆ glueClosedRegion :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

private theorem isCompact_glueClosedRegion : IsCompact glueClosedRegion :=
  (isCompact_closedBall (0 : E4) (15 / 16)).of_isClosed_subset isClosed_glueClosedRegion
    (fun x hx => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2))

private theorem ordinary_annular_weights {I : Type} [Fintype I]
    (Ω : Set E4) (B : I → Set E4) (hΩ : IsOpen Ω) (hB : ∀ i, IsOpen (B i))
    (hK : glueClosedRegion ⊆ Ω) (hCov : Ω ⊆ ⋃ i, B i) :
    ∃ weight : I → E4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (weight i) ∧ (∀ z, 0 ≤ weight i z) ∧
        tsupport (weight i) ⊆ Ω ∩ B i) ∧
      (∀ z ∈ glueRegion, ∑ i, weight i z = 1) := by
  classical
  have hCover : glueClosedRegion ⊆ ⋃ i, Ω ∩ B i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCov (hK hz))
    exact mem_iUnion.mpr ⟨i, hK hz, hi⟩
  obtain ⟨ρ, hSub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E4)) isClosed_glueClosedRegion (fun i => Ω ∩ B i)
    (fun i => hΩ.inter (hB i)) hCover
  refine ⟨fun i z => ρ i z, ?_, ?_⟩
  · intro i
    exact ⟨contMDiff_iff_contDiff.mp (ρ i).contMDiff, ρ.nonneg i, hSub i⟩
  · intro z hz
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (glueRegion_subset_closed hz)

private theorem smooth_supported_annular_term
    (D W : Set E4) (hD : IsOpen D) (hW : IsOpen W) (p : E4 → ℝ) (H : E4 → Matrix2)
    (hp : ContDiff ℝ ∞ p) (hH : ContDiffOn ℝ ∞ H (D ∩ W))
    (hSupp : tsupport p ⊆ W) :
    ContDiffOn ℝ ∞ (fun x => p x • H x) D ∧
    ∀ x ∈ D, ∀ a, derivativeRow (fun y => p y • H y) a x =
        p x • derivativeRow H a x + derivativeRow p a x • H x := by
  have hNearZero (x : E4) (hx : x ∉ tsupport p) : p =ᶠ[𝓝 x] (fun _ => 0) := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∉ tsupport p := isClosed_closure.isOpen_compl.mem_nhds hx
    exact hNear.mono fun _ hy => by by_contra hz; exact hy (subset_tsupport p hz)
  have hNearTerm (x : E4) (hx : x ∉ tsupport p) :
      (fun y => p y • H y) =ᶠ[𝓝 x] (fun _ => 0) :=
    (hNearZero x hx).mono fun y hy => by simp [hy]
  constructor
  · intro x hx
    by_cases hs : x ∈ tsupport p
    · exact (hp.contDiffAt.smul (hH.contDiffAt
        ((hD.inter hW).mem_nhds ⟨hx, hSupp hs⟩))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hNearTerm x hs)).contDiffWithinAt
  · intro x hx a
    by_cases hs : x ∈ tsupport p
    · exact derivativeRow_smul (hp.contDiffAt.differentiableAt (by simp))
        ((hH.contDiffAt ((hD.inter hW).mem_nhds ⟨hx, hSupp hs⟩)).differentiableAt (by simp)) a
    · rw [derivativeRow_eventuallyEq (hNearTerm x hs), derivativeRow_eventuallyEq (hNearZero x hs),
        (hNearZero x hs).eq_of_nhds]
      simp [derivativeRow]

private def uniformlySmallOn {F : Type} [Norm F] (f : ℕ → E4 → F) (D : Set E4) : Prop :=
  ∀ ε > 0, ∀ᶠ n in (atTop : Filter ℕ), ∀ z ∈ D, ‖f n z‖ < ε

private theorem uniformlySmallOn_finset_sum {I F : Type} [NormedAddCommGroup F]
    (s : Finset I) (f : I → ℕ → E4 → F) (D : Set E4)
    (hf : ∀ i ∈ s, uniformlySmallOn (f i) D) :
    uniformlySmallOn (fun n z => ∑ i ∈ s, f i n z) D := by
  classical
  intro ε hε
  let c : ℝ := s.card + 1
  have hc : 0 < c := by positivity
  let δ := ε / c
  have hδ : 0 < δ := div_pos hε hc
  have hall : ∀ᶠ n in (atTop : Filter ℕ), ∀ i ∈ s, ∀ z ∈ D, ‖f i n z‖ < δ :=
    ((Filter.eventually_all_finset s).mpr (fun i hi => hf i hi δ hδ))
  exact hall.mono fun n hn z hz => by
    calc
      ‖∑ i ∈ s, f i n z‖ ≤ ∑ i ∈ s, ‖f i n z‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ s, δ := Finset.sum_le_sum (fun i hi => (hn i hi z hz).le)
      _ = (s.card : ℝ) * δ := by simp [nsmul_eq_mul]
      _ = ε - δ := by
        have hprod : c * δ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
        dsimp only [c] at hprod
        linarith
      _ < ε := sub_lt_self _ hδ

private theorem annular_supported_term_small
    (D W : Set E4) (hD : IsOpen D) (hW : IsOpen W) (hK : D ⊆ glueClosedRegion)
    (p : E4 → ℝ) (H : ℕ → E4 → Matrix2)
    (hp : ContDiff ℝ ∞ p) (hH : ∀ n, ContDiffOn ℝ ∞ (H n) (D ∩ W))
    (hSupp : tsupport p ⊆ W)
    (hSmall : uniformlySmallOn H (D ∩ W))
    (hRow : ∀ a, uniformlySmallOn (fun n z => derivativeRow (H n) a z) (D ∩ W)) :
    let f := fun n z => p z • H n z
    (∀ n, ContDiffOn ℝ ∞ (f n) D) ∧ uniformlySmallOn f D ∧
      ∀ a, uniformlySmallOn (fun n z => derivativeRow (f n) a z) D := by
  intro f
  have hRows n := smooth_supported_annular_term D W hD hW p (H n) hp (hH n) hSupp
  obtain ⟨M, hM⟩ := isCompact_glueClosedRegion.exists_bound_of_continuousOn
    hp.continuous.continuousOn
  have hM' : ∀ z ∈ D, ‖p z‖ ≤ max M 0 := fun z hz => (hM z (hK hz)).trans (le_max_left _ _)
  refine ⟨fun n => (hRows n).1, ?_, ?_⟩
  · intro ε hε
    let c : ℝ := max M 0 + 1
    have hc : 0 < c := by dsimp [c]; positivity
    have hδ : 0 < ε / c := div_pos hε hc
    filter_upwards [hSmall (ε / c) hδ] with n hn z hz
    by_cases hs : z ∈ tsupport p
    · change ‖p z • H n z‖ < ε
      rw [norm_smul]
      calc
        ‖p z‖ * ‖H n z‖ ≤ c * ‖H n z‖ :=
          mul_le_mul_of_nonneg_right ((hM' z hz).trans (by dsimp [c]; linarith)) (norm_nonneg _)
        _ < c * (ε / c) := mul_lt_mul_of_pos_left (hn z ⟨hz, hSupp hs⟩) hc
        _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
    · have hpz : p z = 0 := by by_contra h; exact hs (subset_tsupport p h)
      simpa [f, hpz] using hε
  · intro a ε hε
    have hCont : Continuous (fun z => derivativeRow p a z) :=
      (hp.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M₁, hM₁⟩ := isCompact_glueClosedRegion.exists_bound_of_continuousOn hCont.continuousOn
    let c : ℝ := max M 0 + max M₁ 0 + 1
    have hc : 0 < c := by dsimp [c]; positivity
    have hδ : 0 < ε / c := div_pos hε hc
    filter_upwards [hSmall (ε / c) hδ, hRow a (ε / c) hδ] with n hn hn' z hz
    change ‖derivativeRow (fun y => p y • H n y) a z‖ < ε
    rw [(hRows n).2 z hz a]
    by_cases hs : z ∈ tsupport p
    · have hz' : z ∈ D ∩ W := ⟨hz, hSupp hs⟩
      calc
        ‖p z • derivativeRow (H n) a z + derivativeRow p a z • H n z‖
            ≤ ‖p z‖ * ‖derivativeRow (H n) a z‖ + ‖derivativeRow p a z‖ * ‖H n z‖ := by
              simpa only [norm_smul] using norm_add_le
                (p z • derivativeRow (H n) a z) (derivativeRow p a z • H n z)
        _ ≤ max M 0 * (ε / c) + max M₁ 0 * (ε / c) :=
              add_le_add
                (mul_le_mul (hM' z hz) (hn' z hz').le (norm_nonneg _) (le_max_right _ _))
                (mul_le_mul ((hM₁ z (hK hz)).trans (le_max_left _ _)) (hn z hz').le
                  (norm_nonneg _) (le_max_right _ _))
        _ = ε - ε / c := by
              have hprod : c * (ε / c) = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
              dsimp only [c] at hprod
              rw [← add_mul]
              linarith [add_mul (max M 0 + max M₁ 0) 1 (ε / c)]
        _ < ε := sub_lt_self _ hδ
    · have hNear : ∀ᶠ y in 𝓝 z, y ∉ tsupport p := isClosed_closure.isOpen_compl.mem_nhds hs
      have hNearZero : p =ᶠ[𝓝 z] (fun _ => 0) :=
        hNear.mono fun _ hy => by by_contra hz'; exact hy (subset_tsupport p hz')
      rw [derivativeRow_eventuallyEq hNearZero, hNearZero.eq_of_nhds]
      simpa [derivativeRow] using hε

private theorem ordinary_annular_average_rows {I : Type} [Fintype I]
    (Ω : Set E4) (B : I → Set E4) (hΩ : IsOpen Ω) (hB : ∀ i, IsOpen (B i))
    (weight : I → E4 → ℝ)
    (hWeight : ∀ j, ContDiff ℝ ∞ (weight j) ∧ tsupport (weight j) ⊆ Ω ∩ B j)
    (hOne : ∀ z ∈ glueRegion, ∑ j, weight j z = 1)
    (h : ℕ → I → I → E4 → SU2)
    (hSmooth : ∀ l i j, ContDiffOn ℝ ∞ (fun z => (h l i j z : Matrix2)) (Ω ∩ (B i ∩ B j)))
    (hNear : ∀ i j, TendstoUniformlyOn (fun l z => h l i j z) (fun _ => 1)
      atTop (Ω ∩ (B i ∩ B j)))
    (hRow : ∀ i j a, uniformlySmallOn
      (fun l z => derivativeRow (fun y => (h l i j y : Matrix2)) a z) (Ω ∩ (B i ∩ B j))) :
    let avg := fun l i z => ∑ j, weight j z • (h l i j z : Matrix2)
    (∀ l i, ContDiffOn ℝ ∞ (avg l i) (glueRegion ∩ B i)) ∧
    (∀ i, uniformlySmallOn (fun l z => avg l i z - 1) (glueRegion ∩ B i)) ∧
    (∀ i a, uniformlySmallOn (fun l z => derivativeRow (avg l i) a z) (glueRegion ∩ B i)) := by
  classical
  intro avg
  let f (i j : I) (n : ℕ) (z : E4) := weight j z • ((h n i j z : Matrix2) - 1)
  let D (i : I) := glueRegion ∩ B i
  let P (j : I) := Ω ∩ B j
  have hD i : IsOpen (D i) := isOpen_glueRegion.inter (hB i)
  have hP j : IsOpen (P j) := hΩ.inter (hB j)
  have hSub (i j : I) : D i ∩ P j ⊆ Ω ∩ (B i ∩ B j) :=
    fun _ hz => ⟨hz.2.1, hz.1.2, hz.2.2⟩
  have term (i j : I) :
      (∀ n, ContDiffOn ℝ ∞ (f i j n) (D i)) ∧ uniformlySmallOn (f i j) (D i) ∧
        (∀ a, uniformlySmallOn (fun n z => derivativeRow (f i j n) a z) (D i)) := by
    apply annular_supported_term_small (D i) (P j) (hD i) (hP j)
      (fun _ hz => glueRegion_subset_closed hz.1) (weight j)
      (fun n z => (h n i j z : Matrix2) - 1) (hWeight j).1
      (fun n => ((hSmooth n i j).mono (hSub i j)).sub contDiffOn_const) (hWeight j).2
    · intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hNear i j) ε hε] with n hn z hz
      have hh := hn z (hSub i j hz)
      rw [dist_comm] at hh
      change dist (h n i j z : Matrix2) (1 : Matrix2) < ε at hh
      simpa only [dist_eq_norm] using hh
    · intro a ε hε
      filter_upwards [hRow i j a ε hε] with n hn z hz
      simpa only [derivativeRow, fderiv_sub_const] using hn z (hSub i j hz)
  have hEq (n : ℕ) (i : I) (z : E4) (hz : z ∈ glueRegion) :
      (∑ j, f i j n z) = avg n i z - 1 := by
    simp only [f, smul_sub, Finset.sum_sub_distrib, avg, ← Finset.sum_smul, hOne z hz, one_smul]
  have hAvgAt (n : ℕ) (i : I) (z : E4) (hz : z ∈ glueRegion) :
      avg n i =ᶠ[𝓝 z] (fun y => (∑ j, f i j n y) + 1) := by
    filter_upwards [isOpen_glueRegion.mem_nhds hz] with y hy
    rw [hEq n i y hy, sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · intro n i z hz
    have hSum : ContDiffOn ℝ ∞ (fun y => ∑ j, f i j n y) (D i) :=
      ContDiffOn.sum (fun j _ => (term i j).1 n)
    exact (((hSum.contDiffAt ((hD i).mem_nhds hz)).add contDiffAt_const).congr_of_eventuallyEq
      (hAvgAt n i z hz.1)).contDiffWithinAt
  · intro i ε hε
    filter_upwards [uniformlySmallOn_finset_sum Finset.univ (f i) (D i)
      (fun j _ => (term i j).2.1) ε hε] with n hn z hz
    simpa only [hEq n i z hz.1] using hn z hz
  · intro i a ε hε
    filter_upwards [uniformlySmallOn_finset_sum Finset.univ
      (fun j n z => derivativeRow (f i j n) a z) (D i)
      (fun j _ => (term i j).2.2 a) ε hε] with n hn z hz
    have hDiff : ∀ j ∈ (Finset.univ : Finset I), DifferentiableAt ℝ (f i j n) z := by
      intro j _
      exact (((term i j).1 n).contDiffAt ((hD i).mem_nhds hz)).differentiableAt (by simp)
    rw [derivativeRow_eventuallyEq (hAvgAt n i z hz.1)]
    have hConst : derivativeRow (fun y => (∑ j, f i j n y) + 1) a z =
        derivativeRow (fun y => ∑ j, f i j n y) a z := by
      simp only [derivativeRow, fderiv_add_const]
    rw [hConst, derivativeRow_finset_sum Finset.univ (fun j => f i j n) z a hDiff]
    exact hn z hz

private theorem normalized_derivative_bounded_near_one :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ M : Matrix2, ‖M - 1‖ < δ → ∀ V : Matrix2,
        ‖fderiv ℝ normalizeQuaternionic M V‖ ≤ C * ‖V‖ := by
  have hNear := normalizeQuaternionic_smooth_at (1 : Matrix2) (by simp)
  let center : Matrix2 × Matrix2 := (1, 0)
  have hGrad : ContinuousAt (fderiv ℝ normalizeQuaternionic) (1 : Matrix2) :=
    hNear.continuousAt_fderiv (by simp)
  have hFirst : ContinuousAt (fun p : Matrix2 × Matrix2 => p.1) center := continuousAt_fst
  have hSecond : ContinuousAt (fun p : Matrix2 × Matrix2 => p.2) center := continuousAt_snd
  have hGradFirst : ContinuousAt (fun p : Matrix2 × Matrix2 => fderiv ℝ normalizeQuaternionic p.1)
      center :=
    hGrad.comp_of_eq hFirst rfl
  have hEval : ContinuousAt (fun p : Matrix2 × Matrix2 => fderiv ℝ normalizeQuaternionic p.1 p.2)
      center :=
    hGradFirst.clm_apply hSecond
  obtain ⟨δ, hδ, hEst⟩ := Metric.continuousAt_iff.mp hEval 1 zero_lt_one
  refine ⟨δ, hδ, (δ / 2)⁻¹, by positivity, ?_⟩
  intro M hM V
  by_cases hv : V = 0
  · simp [hv]
  have hV : 0 < ‖V‖ := norm_pos_iff.mpr hv
  let r := (δ / 2) / ‖V‖
  have hr : 0 < r := div_pos (by positivity) hV
  have hScaled : ‖r • V‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact div_mul_cancel₀ _ hV.ne'
  have hDist : dist (M, r • V) ((1 : Matrix2), (0 : Matrix2)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right, hScaled]
    exact ⟨hM, by linarith⟩
  have hApplied := hEst hDist
  change dist (fderiv ℝ normalizeQuaternionic M (r • V))
    (fderiv ℝ normalizeQuaternionic (1 : Matrix2) 0) < 1 at hApplied
  rw [map_zero, dist_zero_right, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at hApplied
  have hProd : (δ / 2) * ‖fderiv ℝ normalizeQuaternionic M V‖ < ‖V‖ := by
    dsimp only [r] at hApplied
    rw [div_mul_eq_mul_div₀, div_lt_iff₀ hV, one_mul] at hApplied
    exact hApplied
  rw [mul_comm ((δ / 2)⁻¹) ‖V‖, ← div_eq_mul_inv]
  exact (lt_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hProd) |>.le

private theorem normalize_actual_first_rows
    (D : Set E4) (hD : IsOpen D) (avg : ℕ → E4 → Matrix2) (corr : ℕ → E4 → SU2)
    (N : ℕ) (hAvg : ∀ n, ContDiffOn ℝ ∞ (avg n) D)
    (hNear : uniformlySmallOn (fun n z => avg n z - 1) D)
    (hRow : ∀ a, uniformlySmallOn (fun n z => derivativeRow (avg n) a z) D)
    (hCorr : ∀ n, N ≤ n → ∀ z ∈ D, 0 < (avg n z).det.re ∧
      (corr n z : Matrix2) = normalizeQuaternionic (avg n z)) :
    (∀ n, N ≤ n → ContDiffOn ℝ ∞ (fun z => (corr n z : Matrix2)) D) ∧
    TendstoUniformlyOn (fun n z => (corr n z : Matrix2)) (fun _ => 1) atTop D ∧
    (∀ a, TendstoUniformlyOn (fun n z => derivativeRow (fun y => (corr n y : Matrix2)) a z)
      (fun _ => 0) atTop D) := by
  have hEq (n : ℕ) (hn : N ≤ n) (z : E4) (hz : z ∈ D) :
      (fun y => (corr n y : Matrix2)) =ᶠ[𝓝 z] (fun y => normalizeQuaternionic (avg n y)) :=
    by
      have hLocal : ∀ᶠ y in 𝓝 z, y ∈ D := hD.mem_nhds hz
      exact hLocal.mono fun y hy => (hCorr n hn y hy).2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn z hz
    have h := (normalizeQuaternionic_smooth_at _ (hCorr n hn z hz).1).comp z
      ((hAvg n).contDiffAt (hD.mem_nhds hz))
    exact (h.congr_of_eventuallyEq (hEq n hn z hz)).contDiffWithinAt
  · have hCont := (normalizeQuaternionic_smooth_at (1 : Matrix2) (by simp)).continuousAt
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hΔ⟩ := Metric.continuousAt_iff.mp hCont ε hε
    filter_upwards [hNear δ hδ, eventually_ge_atTop N] with n hn hLate z hz
    rw [dist_comm, (hCorr n hLate z hz).2, ← normalizeQuaternionic_one]
    exact hΔ (by simpa only [dist_eq_norm] using hn z hz)
  · intro a
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, C, hC, hCap⟩ := normalized_derivative_bounded_near_one
    filter_upwards [hNear δ hδ, hRow a (ε / C) (div_pos hε hC), eventually_ge_atTop N]
      with n hn hnRow hLate z hz
    have hAvg' := ((hAvg n).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    have hNorm' := (normalizeQuaternionic_smooth_at _ (hCorr n hLate z hz).1).differentiableAt (by simp)
    have hChain := hNorm'.hasFDerivAt.comp z hAvg'.hasFDerivAt
    have hCoord : derivativeRow (fun y => normalizeQuaternionic (avg n y)) a z =
        fderiv ℝ normalizeQuaternionic (avg n z) (derivativeRow (avg n) a z) :=
      congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis a)) hChain.fderiv
    rw [dist_comm, dist_zero_right, derivativeRow_eventuallyEq (hEq n hLate z hz), hCoord]
    calc
      _ ≤ C * ‖derivativeRow (avg n) a z‖ :=
        hCap _ (hn z hz) _
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hnRow z hz) hC
      _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']

private theorem ordinary_small_annular_gauge {I : Type} [Fintype I]
    (Ω : Set E4) (B : I → Set E4) (hΩ : IsOpen Ω) (hB : ∀ i, IsOpen (B i))
    (hK : glueClosedRegion ⊆ Ω) (hCov : Ω ⊆ ⋃ i, B i)
    (g0 : ℕ → I → E4 → SU2) (h0 : ℕ → I → I → E4 → SU2)
    (hG : ∀ l i, ContDiffOn ℝ ∞ (fun z => (g0 l i z : Matrix2)) (Ω ∩ B i))
    (hRel : ∀ l i j z, h0 l i j z = g0 l i z * (g0 l j z)⁻¹)
    (hSmooth : ∀ l i j, ContDiffOn ℝ ∞ (fun z => (h0 l i j z : Matrix2)) (Ω ∩ (B i ∩ B j)))
    (hNear : ∀ i j, TendstoUniformlyOn (fun l z => h0 l i j z) (fun _ => 1)
      atTop (Ω ∩ (B i ∩ B j)))
    (hRow : ∀ i j a, uniformlySmallOn
      (fun l z => derivativeRow (fun y => (h0 l i j y : Matrix2)) a z) (Ω ∩ (B i ∩ B j))) :
    ∃ (NGlue : ℕ) (weight : I → E4 → ℝ)
      (corr : ℕ → I → E4 → SU2) (gauge : ℕ → E4 → SU2),
      let avg := fun l i z => ∑ j, weight j z • (h0 l i j z : Matrix2)
      (∀ i, ContDiff ℝ ∞ (weight i) ∧ (∀ z, 0 ≤ weight i z) ∧
        tsupport (weight i) ⊆ Ω ∩ B i) ∧
      (∀ z ∈ glueRegion, ∑ j, weight j z = 1) ∧
      (∀ l i z, NGlue ≤ l → z ∈ glueRegion ∩ B i →
        0 < (avg l i z).det.re ∧
        (corr l i z : Matrix2) = (Real.sqrt (avg l i z).det.re)⁻¹ • avg l i z ∧
        gauge l z = (corr l i z)⁻¹ * g0 l i z) ∧
      (∀ l, NGlue ≤ l → ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2)) glueRegion) ∧
      (∀ i, TendstoUniformlyOn (fun l z => (corr l i z : Matrix2))
        (fun _ => 1) atTop (glueRegion ∩ B i)) ∧
      ∀ i a, TendstoUniformlyOn (fun l z => derivativeRow (fun y => (corr l i y : Matrix2)) a z)
        (fun _ => 0) atTop (glueRegion ∩ B i) := by
  classical
  obtain ⟨weight, hWeight, hOne⟩ := ordinary_annular_weights Ω B hΩ hB hK hCov
  let avg (l : ℕ) (i : I) (z : E4) := ∑ j, weight j z • (h0 l i j z : Matrix2)
  have hAverage := ordinary_annular_average_rows Ω B hΩ hB weight
    (fun i => ⟨(hWeight i).1, (hWeight i).2.2⟩) hOne h0 hSmooth hNear hRow
  obtain ⟨δ, hδ, hPos⟩ := determinant_positive_near_unit
  have hAll : ∀ᶠ l in (atTop : Filter ℕ), ∀ i z, z ∈ glueRegion ∩ B i → 0 < (avg l i z).det.re :=
    Filter.eventually_all.mpr fun i =>
      (hAverage.2.1 i δ hδ).mono fun _ hl z hz => hPos _ (hl z hz)
  obtain ⟨NGlue, hLate⟩ := Filter.eventually_atTop.mp hAll
  have hQuaternion (l : ℕ) (i : I) (z : E4) : avg l i z ∈ quaternionicCoefficients :=
    quaternionicCoefficients.sum_mem fun j _ =>
      quaternionicCoefficients.smul_mem (weight j z) (quaternionic_coefficients_su2 (h0 l i j z))
  let corr (l : ℕ) (i : I) (z : E4) : SU2 :=
    if h : 0 < (avg l i z).det.re then
      ⟨normalizeQuaternionic (avg l i z), normalizedQuaternionic_is_unit _ (hQuaternion l i z) h⟩
    else 1
  have hCorr (l : ℕ) (hl : NGlue ≤ l) (i : I) (z : E4) (hz : z ∈ glueRegion ∩ B i) :
      0 < (avg l i z).det.re ∧ (corr l i z : Matrix2) = normalizeQuaternionic (avg l i z) := by
    have hp := hLate l hl i z hz
    exact ⟨hp, by simp only [corr, dite_eq_left hp]⟩
  have hAverageTransfer (l : ℕ) (i j : I) (z : E4) :
      avg l i z = (h0 l i j z : Matrix2) * avg l j z := by
    simp only [avg, Finset.mul_sum, Matrix.mul_smul]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    have h := calc
      h0 l i t z = g0 l i z * (g0 l t z)⁻¹ := hRel l i t z
      _ = (g0 l i z * (g0 l j z)⁻¹) * (g0 l j z * (g0 l t z)⁻¹) := by group
      _ = h0 l i j z * h0 l j t z := by rw [hRel l i j z, hRel l j t z]
    exact congrArg (fun q : SU2 => (q : Matrix2)) h
  have hCorrTransfer (l : ℕ) (hl : NGlue ≤ l) (i j : I) (z : E4)
      (hi : z ∈ glueRegion ∩ B i) (hj : z ∈ glueRegion ∩ B j) :
      corr l i z = h0 l i j z * corr l j z := by
    apply Subtype.ext
    change (corr l i z : Matrix2) = (h0 l i j z : Matrix2) * (corr l j z : Matrix2)
    rw [(hCorr l hl i z hi).2, (hCorr l hl j z hj).2, hAverageTransfer l i j z]
    have hOneMatrix : ((1 : SU2) : Matrix2) = 1 := rfl
    simpa only [hOneMatrix, mul_one] using
      normalizeQuaternionic_twosided (h0 l i j z) (1 : SU2) (avg l j z)
  have hChart (z : E4) (hz : z ∈ glueRegion) : ∃ i, z ∈ B i :=
    mem_iUnion.mp (hCov (hK (glueRegion_subset_closed hz)))
  let gauge (l : ℕ) (z : E4) : SU2 :=
    if hz : z ∈ glueRegion then
      (corr l (hChart z hz).choose z)⁻¹ * g0 l (hChart z hz).choose z
    else 1
  have hGauge (l : ℕ) (i : I) (z : E4) (hl : NGlue ≤ l) (hz : z ∈ glueRegion ∩ B i) :
      gauge l z = (corr l i z)⁻¹ * g0 l i z := by
    simp only [gauge, dite_eq_left hz.1]
    let j := (hChart z hz.1).choose
    change (corr l j z)⁻¹ * g0 l j z = (corr l i z)⁻¹ * g0 l i z
    rw [hCorrTransfer l hl i j z hz ⟨hz.1, (hChart z hz.1).choose_spec⟩, hRel l i j z]
    group
  have hNormalized (i : I) := normalize_actual_first_rows (glueRegion ∩ B i)
    (isOpen_glueRegion.inter (hB i)) (fun l => avg l i) (fun l => corr l i) NGlue
    (fun l => hAverage.1 l i) (hAverage.2.1 i) (hAverage.2.2 i)
    (fun l hl z hz => hCorr l hl i z hz)
  refine ⟨NGlue, weight, corr, gauge, hWeight, hOne, ?_, ?_, ?_, ?_⟩
  · intro l i z hl hz
    exact ⟨(hCorr l hl i z hz).1, (hCorr l hl i z hz).2, hGauge l i z hl hz⟩
  · intro l hl z hz
    obtain ⟨i, hi⟩ := hChart z hz
    have hOpen : ∀ᶠ y in 𝓝 z, y ∈ glueRegion ∩ B i :=
      (isOpen_glueRegion.inter (hB i)).mem_nhds ⟨hz, hi⟩
    have hA := ((hNormalized i).1 l hl).contDiffAt hOpen
    have hB' := (hG l i).contDiffAt ((hΩ.inter (hB i)).mem_nhds
      (show z ∈ Ω ∩ B i from ⟨hK (glueRegion_subset_closed hz), hi⟩))
    have hExact : (fun y => (gauge l y : Matrix2)) =ᶠ[𝓝 z]
        (fun y => (((corr l i y)⁻¹ * g0 l i y : SU2) : Matrix2)) :=
      hOpen.mono fun y hy => congrArg (fun q : SU2 => (q : Matrix2)) (hGauge l i y hl hy)
    exact ((matrix_contDiffAt_mul_coordinates (su2Inverse_contDiffAt _ hA) hB').congr_of_eventuallyEq
      hExact).contDiffWithinAt
  · exact fun i => (hNormalized i).2.1
  · exact fun i a => (hNormalized i).2.2 a

open KnotHolonomy.Dots.Development.GaugeGeometry
  (matrix_differentiableAt_mul matrix_fderiv_mul_apply)

private theorem constant_bimultiplication_derivative
    (a b : Matrix2) (f : E4 → Matrix2) (y : E4) (k : Fin 4)
    (hf : DifferentiableAt ℝ f y) :
    derivativeRow (fun z => a * f z * b) k y = a * derivativeRow f k y * b := by
  have hA : DifferentiableAt ℝ (fun _ : E4 => a) y := differentiableAt_const _
  have hB : DifferentiableAt ℝ (fun _ : E4 => b) y := differentiableAt_const _
  have hProd := matrix_differentiableAt_mul hA hf
  have ha := matrix_fderiv_mul_apply hA hf (u := S4StereographicMetric.basis k)
  have hb := matrix_fderiv_mul_apply hProd hB (u := S4StereographicMetric.basis k)
  unfold derivativeRow
  rw [hb]
  change (fderiv ℝ (fun z => a * f z) y) (S4StereographicMetric.basis k) * b +
    (a * f y) * (fderiv ℝ (fun _ : E4 => b) y) (S4StereographicMetric.basis k) = _
  have hc := congrArg (fun M : Matrix2 => M * b) ha
  calc
    _ = (((fderiv ℝ (fun _ : E4 => a) y) (S4StereographicMetric.basis k)) * f y +
        a * ((fderiv ℝ f y) (S4StereographicMetric.basis k))) * b +
        a * f y * ((fderiv ℝ (fun _ : E4 => b) y) (S4StereographicMetric.basis k)) :=
      congrArg (fun M : Matrix2 => M + _) hc
    _ = _ := by
      simp
      rfl

private theorem annular_su2_bimultiplication_bound (L R : SU2) (M : Matrix2) :
    ‖(L : Matrix2) * M * (R : Matrix2)‖ ≤ mulBoundConst^2 * ‖M‖ := by
  have hL : ‖(L : Matrix2) * M‖ ≤ mulBoundConst * ‖M‖ :=
    (norm_matrix_mul_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (su2_norm_le_one L) mulBoundConst_pos.le) (norm_nonneg M))
  calc
    _ ≤ mulBoundConst * ‖(L : Matrix2) * M‖ * ‖(R : Matrix2)‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * ‖(L : Matrix2) * M‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (su2_norm_le_one R)
        (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
    _ ≤ mulBoundConst * (mulBoundConst * ‖M‖) := mul_le_mul_of_nonneg_left hL mulBoundConst_pos.le
    _ = _ := by ring


private theorem finite_flat_rad_factor (R : ℝ) (n : ℕ) (i : Fin 5) :
    (R / (2 : ℝ) ^ (n + i.val)) * (((2 : ℝ) ^ i.val) / 4) = R / (2 : ℝ) ^ (n + 2) := by
  rw [pow_add, pow_add]
  have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi : (2 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
  norm_num
  field_simp [hn, hi]

private theorem annular_pullback_row (r : ℝ) (A : E4 → Matrix2) (x : E4) (a : Fin 4)
    (hA : DifferentiableAt ℝ A (r • x)) :
    derivativeRow (fun y : E4 => A (r • y)) a x =
      r • derivativeRow A a (r • x) := by
  let L := r • ContinuousLinearMap.id ℝ E4
  have hL : HasFDerivAt (fun y : E4 => r • y) L x := L.hasFDerivAt
  have h := (hA.hasFDerivAt.comp x hL).fderiv
  calc
    _ = ((fderiv ℝ A (r • x)).comp L) (S4StereographicMetric.basis a) :=
      congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis a)) h
    _ = _ := by
      simp [L, derivativeRow]
      rfl

private theorem tendsto_picked_atTop {I L : Type}
    (stage : L → ℕ) (pick : ℕ → I → L) (k : ℕ → ℕ) (hk : StrictMono k)
    (hStage : ∀ n i, n ≤ stage (pick n i)) (i : I) :
    Tendsto (fun l => stage (pick (k l) i)) atTop atTop := by
  refine tendsto_atTop.2 (fun N => ?_)
  exact (tendsto_atTop.1 hk.tendsto_atTop N).mono fun l hl => hl.trans (hStage (k l) i)

private theorem physical_corrected_annular_rows {I L : Type}
    (stage : L → ℕ) (rad : ℕ → ℝ) (pick : ℕ → I → L)
    (base : ℕ → ℝ) (factor : I → ℝ) (phys : L → Set E4) (B : I → Set E4) (Ω : Set E4)
    (U : L → E4 → SU2) (k : ℕ → ℕ) (frame : I → E4 → SU2) (qbound : ℕ → ℝ) (coef : ℝ)
    (hk : StrictMono k) (hStage : ∀ n i, n ≤ stage (pick n i))
    (hRad : ∀ n i, rad (stage (pick n i)) * factor i = base n)
    (hPatch : ∀ n i, B i = (fun z : E4 => base n • z) ⁻¹' (phys (pick n i)))
    (hPhysOpen : ∀ i, IsOpen (phys i))
    (hU : ∀ i, ContDiffOn ℝ ∞ (fun y => (U i y : Matrix2)) (phys i))
    (hFrame : ∀ i z, z ∈ Ω ∩ B i → ∀ᶠ y in 𝓝 z, frame i y = frame i z)
    (hQ : Tendsto qbound atTop (𝓝 0)) :
    let D := fun i j => (fun z : E4 => rad (stage i) • z) ⁻¹' (phys i ∩ phys j)
    let hlate := fun i j y => U i y * (U j y)⁻¹
    let hAnn := fun i j z => hlate i j (rad (stage i) • z)
    (∀ i j, IsOpen (D i j) ∧ ContDiffOn ℝ ∞ (fun z => (hAnn i j z : Matrix2)) (D i j)) →
    (∀ i j z, z ∈ D i j → ∀ a, ‖derivativeRow (fun y => (hAnn i j y : Matrix2)) a z‖ ≤
      coef * (qbound (stage i) + qbound (stage j))) →
    let g0 := fun l i z => (frame i z)⁻¹ * U (pick (k l) i) (base (k l) • z)
    let h0 := fun l i j z =>
      (frame i z)⁻¹ * hlate (pick (k l) i) (pick (k l) j) (base (k l) • z) * frame j z
    (∀ l i, ContDiffOn ℝ ∞ (fun z => (g0 l i z : Matrix2)) (Ω ∩ B i)) ∧
    (∀ l i j z, h0 l i j z = g0 l i z * (g0 l j z)⁻¹) ∧
    (∀ l i j, ContDiffOn ℝ ∞ (fun z => (h0 l i j z : Matrix2)) (Ω ∩ (B i ∩ B j))) ∧
    (∀ i j a, uniformlySmallOn (fun l z => derivativeRow (fun y => (h0 l i j y : Matrix2)) a z)
      (Ω ∩ (B i ∩ B j))) := by
  intro D hlate hAnn hGeom hBound g0 h0
  have hPull (n : ℕ) (i : I) {z : E4} (hz : z ∈ B i) : base n • z ∈ phys (pick n i) :=
    show z ∈ (fun y : E4 => base n • y) ⁻¹' (phys (pick n i)) by rwa [← hPatch n i]
  have hScale (n : ℕ) (i : I) (z : E4) :
      rad (stage (pick n i)) • (factor i • z) = base n • z := by rw [smul_smul, hRad]
  have hInside (n : ℕ) (i j : I) {z : E4} (hz : z ∈ B i ∩ B j) :
      factor i • z ∈ D (pick n i) (pick n j) := by
    change rad (stage (pick n i)) • (factor i • z) ∈ phys (pick n i) ∩ phys (pick n j)
    rw [hScale]
    exact ⟨hPull n i hz.1, hPull n j hz.2⟩
  have hAt (n : ℕ) (i j : I) (z : E4) :
      hAnn (pick n i) (pick n j) (factor i • z) = hlate (pick n i) (pick n j) (base n • z) := by
    change hlate (pick n i) (pick n j) (rad (stage (pick n i)) • (factor i • z)) = _
    rw [hScale]
  have hSmoothScale (r : ℝ) : ContDiff ℝ ∞ (fun z : E4 => r • z) :=
    (r • ContinuousLinearMap.id ℝ E4).contDiff
  have hLoc (l : ℕ) (i j : I) (z : E4) (hz : z ∈ Ω ∩ (B i ∩ B j)) :
      (fun y => (h0 l i j y : Matrix2)) =ᶠ[𝓝 z] (fun y =>
        (((frame i z)⁻¹ : SU2) : Matrix2) *
          (hAnn (pick (k l) i) (pick (k l) j) (factor i • y) : Matrix2) * (frame j z : Matrix2)) := by
    filter_upwards [hFrame i z ⟨hz.1, hz.2.1⟩, hFrame j z ⟨hz.1, hz.2.2⟩] with y hi hj
    simp only [h0, hi, hj, hAt]
    rfl
  have hAnnAt (l : ℕ) (i j : I) (z : E4) (hz : z ∈ B i ∩ B j) :
      ContDiffAt ℝ ∞ (fun y => (hAnn (pick (k l) i) (pick (k l) j) y : Matrix2)) (factor i • z) :=
    (hGeom _ _).2.contDiffAt ((hGeom _ _).1.mem_nhds (hInside (k l) i j hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l i z hz
    have hA := (hU (pick (k l) i)).contDiffAt
      ((hPhysOpen _).mem_nhds (hPull (k l) i hz.2))
    have hEq : (fun y => (g0 l i y : Matrix2)) =ᶠ[𝓝 z] (fun y =>
        (((frame i z)⁻¹ : SU2) : Matrix2) * (U (pick (k l) i) (base (k l) • y) : Matrix2)) :=
      (hFrame i z hz).mono fun y hy => by simp only [g0, hy]; rfl
    exact ((matrix_contDiffAt_mul_coordinates contDiffAt_const
      (hA.comp z (hSmoothScale (base (k l))).contDiffAt)).congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro l i j z
    dsimp only [g0, h0, hlate]
    group
  · intro l i j z hz
    have hA := (hAnnAt l i j z hz.2).comp z (hSmoothScale (factor i)).contDiffAt
    exact ((matrix_contDiffAt_mul_coordinates
      (matrix_contDiffAt_mul_coordinates contDiffAt_const hA) contDiffAt_const).congr_of_eventuallyEq
      (hLoc l i j z hz)).contDiffWithinAt
  · intro i j a ε hε
    let C := mulBoundConst ^ 2 * ‖factor i‖
    have hqi := hQ.comp (tendsto_picked_atTop stage pick k hk hStage i)
    have hqj := hQ.comp (tendsto_picked_atTop stage pick k hk hStage j)
    have hRhs : Tendsto (fun l => C *
        (coef * (qbound (stage (pick (k l) i)) + qbound (stage (pick (k l) j))))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero, mul_zero] using
        (tendsto_const_nhds (x := C)).mul
          ((tendsto_const_nhds (x := coef)).mul (hqi.add hqj))
    filter_upwards [hRhs.eventually_lt_const hε] with l hl z hz
    let H := fun y => (hAnn (pick (k l) i) (pick (k l) j) y : Matrix2)
    have hA : DifferentiableAt ℝ H (factor i • z) :=
      (hAnnAt l i j z hz.2).differentiableAt (by simp)
    have hPull' : DifferentiableAt ℝ (fun y : E4 => H (factor i • y)) z :=
      hA.comp z ((hSmoothScale (factor i)).differentiable (by simp) z)
    rw [derivativeRow_eventuallyEq (hLoc l i j z hz),
      constant_bimultiplication_derivative _ _ _ _ a hPull', annular_pullback_row _ H _ a hA]
    calc
      _ ≤ mulBoundConst ^ 2 * ‖factor i • derivativeRow H a (factor i • z)‖ :=
        annular_su2_bimultiplication_bound (frame i z)⁻¹ (frame j z) _
      _ = C * ‖derivativeRow H a (factor i • z)‖ := by rw [norm_smul, mul_assoc]
      _ ≤ C * (coef * (qbound (stage (pick (k l) i)) + qbound (stage (pick (k l) j)))) :=
        mul_le_mul_of_nonneg_left
          (hBound _ _ _ (hInside (k l) i j hz.2) a) (by dsimp [C]; positivity)
      _ < ε := hl

open Lean Meta Elab Tactic in
private def isOrdinaryGlueLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def isOrdinaryGlueAttachment (anchor : Name) (target : Expr) : Bool :=
  isOrdinaryGlueLet anchor target &&
    (target.find? (isOrdinaryGlueLet `avg)).isSome

open Lean Meta Elab Tactic in
private def containsOrdinaryGlueAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isOrdinaryGlueAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryOrdinaryGlueSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isOrdinaryGlueAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsOrdinaryGlueAttachment anchor target then
        unless ← isDefEq target priorType do
          throwError "An original branch changed before the attachment:{indentExpr target}"
        goal.assign prior
        return []
      match target with
      | .letE name _ _ _ _ =>
        let (_, next) ← goal.intro name
        visit next prior
      | .forallE _ domain _ _ =>
        let .forallE _ priorDomain _ _ ← whnf priorType
          | throwError "An original universal binder changed"
        unless ← isDefEq domain priorDomain do
          throwError "An original premise changed:{indentExpr domain}"
        let (x, next) ← goal.intro1P
        visit next (mkApp prior (mkFVar x))
      | _ =>
        let head := target.getAppFn
        let args := target.getAppArgs
        let old ← whnf priorType
        if head.isConstOf ``_root_.And then
          unless old.getAppFn.isConstOf ``_root_.And do
            throwError "An original conjunction changed"
          let oldLeft := mkProj ``_root_.And 0 prior
          let oldRight := mkProj ``_root_.And 1 prior
          let leftUnchanged := !containsOrdinaryGlueAttachment anchor args[0]!
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptType := if leftUnchanged then args[0]! else args[1]!
          unless ← isDefEq keptType (← inferType kept) do
            throwError "An unchanged conjunct differs from its original proof"
          let keepName :=
            if isOrdinaryGlueLet `rad keptType && (keptType.find? (isOrdinaryGlueLet `invEnergy)).isSome then
              `hShell
            else
              .num `retained remaining
          let (hKept, next) ← goal.note keepName kept (some keptType)
          next.withContext do
            let args := (← next.getType).headBeta.getAppArgs
            let extra ← mkFreshExprSyntheticOpaqueMVar (if leftUnchanged then args[1]! else args[0]!)
            next.assign (mkAppN (mkConst ``_root_.And.intro) #[args[0]!, args[1]!,
              if leftUnchanged then mkFVar hKept else extra,
              if leftUnchanged then extra else mkFVar hKept])
            visit extra.mvarId! changed
        else if head.isConstOf ``_root_.Exists then
          unless old.getAppFn.isConstOf ``_root_.Exists do
            throwError "An original existence binder changed"
          let .lam name domain _ _ := args[1]!.consumeMData
            | throwError "An original witness binder is missing"
          let .lam _ oldDomain _ _ := old.getAppArgs[1]!.consumeMData
            | throwError "The preserved witness binder is missing"
          unless ← isDefEq domain oldDomain do
            throwError "The preserved witness has a different type"
          let (h, next) ← goal.note (.num `retainedExists remaining) prior (some old)
          let #[branch] ← next.cases h #[{varNames := [name, .num `retainedBody remaining]}]
            | throwError "Cannot recover the preserved witness"
          branch.mvarId.withContext do
            let witness := branch.fields[0]!
            let keep := (← branch.mvarId.getType).headBeta.consumeMData
            let args := keep.getAppArgs
            let child ← mkFreshExprSyntheticOpaqueMVar ((mkApp args[1]! witness).headBeta)
            branch.mvarId.assign (mkAppN (mkConst ``_root_.Exists.intro keep.getAppFn.constLevels!)
              #[args[0]!, args[1]!, witness, child])
            visit child.mvarId! branch.fields[1]!
        else if head.isConstOf ``_root_.Or then
          unless old.getAppFn.isConstOf ``_root_.Or do
            throwError "An original alternative changed"
          let (h, next) ← goal.note (.num `retainedOr remaining) prior (some old)
          let branches ← next.cases h
          unless branches.size == 2 do throwError "The original alternatives were not preserved"
          let mut goals := []
          for branch in branches do
            let added ← branch.mvarId.withContext do
              let isLeft := branch.ctorName == some ``_root_.Or.inl
              let args := (← branch.mvarId.getType).headBeta.getAppArgs
              let child ← mkFreshExprSyntheticOpaqueMVar (if isLeft then args[0]! else args[1]!)
              branch.mvarId.assign (mkApp3 (mkConst (if isLeft then ``_root_.Or.inl else ``_root_.Or.inr))
                args[0]! args[1]! child)
              visit child.mvarId! branch.fields[0]!
            goals := goals ++ added
          return goals
        else
          throwError "Unexpected fixed-contract node on the witness path:{indentExpr target}")
    limit initial source

open Lean Meta Elab Tactic in
elab "carry_prior_to_ordinary_glue" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryOrdinaryGlueSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo

private theorem attach_same_ordinary_annular_gauge
    (h : OriginalNormalizedInfinityTransitionsGiveTheirActualFlatFrames.ExpectedActualFlatFramesOfNormalizedInfinityTransitions) :
    ExpectedActualSmallAnnularGaugeFromNormalizedInfinityTransitions := by
  carry_prior_to_ordinary_glue h at rad
  intro rad patch punctured scale center W P Q Wphys Flate physicalGauge physicalA physicalF
    hlate Jphys actualFphys originalDensity Eann αbound qbound μW Pann Aann Jann
  obtain ⟨hEnergy₀, hEnergyTend, hBoundTend, hSize, hJet, hP, hQ, hPQ, hOpen, hCover, hExterior,
    hSmoothU, hSourceRow, hCurvature, hBall, hSmoothA, hClassical, hIntegral,
    hSmoothTransition, hIdentity, hComposition, hTransitionRow, hCurvatureTransition, hNormalized⟩ :=
    hPreviousTail
  refine ⟨hEnergy₀, hEnergyTend, hBoundTend, hSize, hJet, hP, hQ, hPQ, hOpen, hCover, hExterior,
    hSmoothU, hSourceRow, hCurvature, hBall, hSmoothA, hClassical, hIntegral, hSmoothTransition,
    hIdentity, hComposition, hTransitionRow, hCurvatureTransition, ?_⟩
  intro D hAnn Aref
  obtain ⟨Ktrans, hK, hGeometry, hStageGap, hNormalizedRow, hNormalizedSize, hOsc, hSmall,
    hAnnId, hAnnMul, hAnnInv, hFlat⟩ := hNormalized
  refine ⟨Ktrans, hK, hGeometry, hStageGap, hNormalizedRow, hNormalizedSize, hOsc, hSmall,
    hAnnId, hAnnMul, hAnnInv, ?_⟩
  intro Iflat Ω baseRad LateAt Bfix g
  obtain ⟨hBfix, hOpenConv, hCovers, k, gLim, hk, hGUniform, hGSelf, hGInv, hGTriple,
    frame, anchor, i₀, hSimplyConnected, hAnchor, hAnchorFrame, hFrame, hCompatibility, hUniform⟩ :=
    hFlat
  refine ⟨hBfix, hOpenConv, hCovers, k, gLim, hk, hGUniform, hGSelf, hGInv, hGTriple,
    frame, anchor, i₀, hSimplyConnected, hAnchor, hAnchorFrame, hFrame, hCompatibility, hUniform, ?_⟩
  let factor (i : Iflat) : ℝ := (2 : ℝ) ^ i.1.val / 4
  have hScale (n : ℕ) (i : Iflat) : rad (LateAt n i).1.1 * factor i = baseRad n :=
    finite_flat_rad_factor R (N₀ + n) i.1
  have hIndex (n : ℕ) (i : Iflat) : n ≤ (LateAt n i).1.1 := by
    change n ≤ N₀ + n + i.1.val
    exact (Nat.le_add_left n N₀).trans (Nat.le_add_right (N₀ + n) i.1.val)
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hBand : glueClosedRegion ⊆ Ω := by
    intro x hx
    change (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1
    exact ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hCharts := physical_corrected_annular_rows (fun (i : Late) => i.1.1) rad LateAt
    baseRad factor Wphys Bfix Ω physicalGauge k frame qbound (Ktrans / s)
    hk hIndex hScale hBfix hOpen hSmoothU hFrame hBoundTend
    (fun i j => ⟨(hGeometry i j).1, (hGeometry i j).2.2⟩) hNormalizedSize
  exact ordinary_small_annular_gauge Ω Bfix hΩ (fun i => (hOpenConv i).1) hBand hCovers
    (fun l i z => (frame i z)⁻¹ * physicalGauge (LateAt (k l) i) (baseRad (k l) • z))
    (fun l i j z => (frame i z)⁻¹ * g (k l) i j z * frame j z)
    hCharts.1 hCharts.2.1 hCharts.2.2.1 hUniform hCharts.2.2.2

theorem the_actual_normalized_infinity_transitions_glue_their_small_annular_gauge :
    ExpectedActualSmallAnnularGaugeFromNormalizedInfinityTransitions :=
  attach_same_ordinary_annular_gauge (OriginalNormalizedInfinityTransitionsGiveTheirActualFlatFrames.the_actual_normalized_infinity_transitions_give_their_flat_frames)

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
