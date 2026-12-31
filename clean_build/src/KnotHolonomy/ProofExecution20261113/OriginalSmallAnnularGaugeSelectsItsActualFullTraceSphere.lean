import KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeHasItsActualPhysicalSobolevRows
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere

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

def ExpectedActualFullTraceSphereOfSmallAnnularGauge : Prop :=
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
                                               (fun _ : E4 => (0 : Matrix2)) atTop (Ωg ∩ Bfix i)) ∧
                                             ∃ (aAnn : ℕ → Fin 4 → E4 → V),
                                               let closedBand := {z : E4 | (5 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 8}
                                               let bandVolume := (volume : Measure E4).restrict closedBand
                                               let nativeA := fun (l : ℕ) k₀ z =>
                                                 baseRad (k l) • B k₀ (baseRad (k l) • z)
                                               let nativeF := fun (l : ℕ) z p q =>
                                                 (baseRad (k l)) ^ 2 • Gv p q (baseRad (k l) • z)
                                               let Fgauge := fun (l : ℕ) z p q =>
                                                 actualAd (gauge l z) (nativeF l z p q)
                                               closedBand ⊆ Ωg ∧
                                               (∀ l, NGlue ≤ l →
                                                 (∀ j, ContDiffOn ℝ ∞ (aAnn l j) Ωg) ∧
                                                 (∀ z ∈ Ωg, ∀ j,
                                                   derivativeRow (fun y => (gauge l y : Matrix2)) j z =
                                                     overlapRelativeRow (fun y => (gauge l y : Matrix2))
                                                       (aAnn l) (nativeA l) j z) ∧
                                                 (∀ z ∈ Ωg, ∀ p q,
                                                   Fgauge l z p q =
                                                     curvatureRow (fun j => aAnn l j z)
                                                       (fun i j => derivativeRow (aAnn l j) i z) p q) ∧
                                                 (∀ z ∈ Ωg, ∀ i : Fin 6,
                                                   Fgauge l z (pairFirst i) (pairSecond i) +
                                                     Fgauge l z (pairFirst (complementaryPair i))
                                                       (pairSecond (complementaryPair i)) = 0) ∧
                                                 (∀ z ∈ Ωg, coordinateTwoSquare (Fgauge l z) =
                                                   (baseRad (k l)) ^ 4 * originalDensity (baseRad (k l) • z))) ∧
                                               (∀ ε' : ℝ, 0 < ε' → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                 (∀ j z, z ∈ closedBand → ‖aAnn l j z‖ ≤ ε') ∧
                                                 (∀ j, MemLp (aAnn l j) 6 bandVolume ∧
                                                   (eLpNorm (aAnn l j) 6 bandVolume).toReal ≤ ε') ∧
                                                 (∀ i j, MemLp (derivativeRow (aAnn l j) i) 6 bandVolume ∧
                                                   (eLpNorm (derivativeRow (aAnn l j) i) 6 bandVolume).toReal ≤ ε')) ∧
                                               ∃ (cutRadius : ℕ → Set.Ioi (0 : ℝ)),
                                                 let S := Metric.sphere (0 : E4) 1
                                                 let surf : Measure S := (volume : Measure E4).toSphere
                                                 let rcut := fun l => (cutRadius l : ℝ)
                                                 let cutPoint := fun l (θ : S) => rcut l • θ.1
                                                 let coeffTrace := fun l i (θ : S) => aAnn l i (cutPoint l θ)
                                                 let cutJet := fun l j i z => derivativeRow (aAnn l i) j z
                                                 let dTrace := fun l j i (θ : S) => rcut l •
                                                   (cutJet l j i (cutPoint l θ) -
                                                     θ.1 j • ∑ k₀ : Fin 4, θ.1 k₀ • cutJet l k₀ i (cutPoint l θ))
                                                 let normalTrace := fun l (θ : S) => ∑ i : Fin 4, θ.1 i • coeffTrace l i θ
                                                 let tangentialTrace := fun l i (θ : S) => coeffTrace l i θ - θ.1 i • normalTrace l θ
                                                 let projection := fun (j i : Fin 4) (θ : S) =>
                                                   (if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i
                                                 let dNormal := fun l j (θ : S) => ∑ i : Fin 4,
                                                   (projection j i θ • coeffTrace l i θ + θ.1 i • dTrace l j i θ)
                                                 let dTangential := fun l j i (θ : S) =>
                                                   dTrace l j i θ - projection j i θ • normalTrace l θ - θ.1 i • dNormal l j θ
                                                 let clutchRead := fun l (θ : S) => gauge l (cutPoint l θ)
                                                 let size₆ := fun (f : S → V) (ε : ℝ) =>
                                                   MemLp f 6 surf ∧ (eLpNorm f 6 surf).toReal ≤ ε
                                                 (∀ l, NGlue ≤ l →
                                                   (5 / 8 : ℝ) < rcut l ∧ rcut l < (7 / 8 : ℝ) ∧
                                                   (∀ θ : S, cutPoint l θ ∈ closedBand) ∧
                                                   Continuous (fun θ => (clutchRead l θ : Matrix2)) ∧
                                                   (∀ i θ, coeffTrace l i θ =
                                                     tangentialTrace l i θ + θ.1 i • normalTrace l θ)) ∧
                                                 (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                   size₆ (normalTrace l) ε ∧
                                                   (∀ i, size₆ (tangentialTrace l i) ε) ∧
                                                   (∀ j, size₆ (dNormal l j) ε) ∧
                                                   (∀ j i, size₆ (dTangential l j i) ε))))))))) ∧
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

open scoped NNReal

private abbrev CutSphere := Metric.sphere (0 : E4) 1

private abbrev cutSurface : Measure CutSphere := (volume : Measure E4).toSphere

private abbrev Radius := Set.Ioi (0 : ℝ)

private abbrev cutRadii : Set Radius := {r | (5 / 8 : ℝ) < r.1 ∧ r.1 < 7 / 8}

private abbrev radialVolume : Measure Radius := Measure.volumeIoiPow 3

private abbrev annularBand : Set E4 := {x | (5 / 8 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 7 / 8}

private abbrev annularVolume : Measure E4 := (volume : Measure E4).restrict annularBand

private lemma band_measurable : MeasurableSet annularBand :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

private lemma cut_radii_measurable : MeasurableSet cutRadii :=
  measurableSet_Ioo.preimage (measurable_subtype_coe : Measurable (Subtype.val : Radius → ℝ))

private lemma cut_radial_mem {r : ℝ} (hl : (5 / 8 : ℝ) < r) (hu : r < 7 / 8)
    (θ : CutSphere) : r • θ.1 ∈ annularBand := by
  have hθ := mem_sphere_zero_iff_norm.mp θ.property
  change (5 / 8 : ℝ) ≤ ‖r • θ.1‖ ∧ ‖r • θ.1‖ ≤ 7 / 8
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hθ, mul_one]
  exact ⟨hl.le, hu.le⟩

private lemma radial_mass_lower : (1 : ℝ≥0∞) ≤ 64 * radialVolume cutRadii := by
  have hImage : (Subtype.val : Radius → ℝ) '' cutRadii = Set.Ioo (5 / 8 : ℝ) (7 / 8) := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hr
      exact ⟨⟨r, (by norm_num : (0 : ℝ) < 5 / 8).trans hr.1⟩, hr, rfl⟩
  have hMass : radialVolume cutRadii =
      ∫⁻ r in Set.Ioo (5 / 8 : ℝ) (7 / 8), ENNReal.ofReal (r ^ 3) := by
    unfold radialVolume Measure.volumeIoiPow
    rw [withDensity_apply _ cut_radii_measurable]
    calc
      _ = ∫⁻ r in (Subtype.val : Radius → ℝ) '' cutRadii, ENNReal.ofReal (r ^ 3) ∂(volume : Measure ℝ) :=
        setLIntegral_subtype (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) cutRadii
          (fun r : ℝ => ENNReal.ofReal (r ^ 3))
      _ = _ := by rw [hImage]
  have hDensity : ENNReal.ofReal (((5 / 8 : ℝ) ^ 3) * (1 / 4)) ≤ radialVolume cutRadii := by
    rw [hMass]
    have hConst : (∫⁻ _ in Set.Ioo (5 / 8 : ℝ) (7 / 8),
        ENNReal.ofReal ((5 / 8 : ℝ) ^ 3)) =
        ENNReal.ofReal (((5 / 8 : ℝ) ^ 3) * (1 / 4)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (5 / 8 : ℝ)^3)]
      norm_num
    rw [← hConst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le 3)
  calc
    1 ≤ 64 * ENNReal.ofReal (((5 / 8 : ℝ) ^ 3) * (1 / 4)) := by
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (64 * (((5 / 8 : ℝ) ^ 3) * (1 / 4))) :=
          ENNReal.ofReal_le_ofReal (by norm_num)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hDensity (zero_le : (0 : ℝ≥0∞) ≤ 64)

private lemma polar_band_budget (F : E4 → ℝ≥0∞) (hF : Measurable F)
    (hOff : ∀ x ∉ annularBand, F x = 0) :
    (∫⁻ r in cutRadii, ∫⁻ θ : CutSphere, F (r.1 • θ.1) ∂cutSurface ∂radialVolume) ≤
      ∫⁻ x, F x ∂annularVolume := by
  let e := homeomorphUnitSphereProd E4
  let f : CutSphere × Radius → ℝ≥0∞ := fun p => F (p.2.1 • p.1.1)
  have hf : Measurable f := by
    apply hF.comp
    exact (measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)
  have hRank : Module.finrank ℝ E4 - 1 = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 = 3
    simp
  have hMap : MeasurePreserving e
      ((volume : Measure E4).comap (Subtype.val : ({0}ᶜ : Set E4) → E4))
      (cutSurface.prod radialVolume) := by
    simpa only [e, hRank] using
      (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd
  have hRead (x : ({0}ᶜ : Set E4)) : f (e x) = F x.1 := by
    change F ((e x).2.1 • (e x).1.1) = F x.1
    rw [← homeomorphUnitSphereProd_symm_apply_coe E4 (e x), e.symm_apply_apply]
  have hLocal : (annularBand.indicator F) = F := by
    funext x
    by_cases hx : x ∈ annularBand
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hOff x hx]
  calc
    _ ≤ ∫⁻ r : Radius, ∫⁻ θ : CutSphere, F (r.1 • θ.1) ∂cutSurface ∂radialVolume :=
      setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, f p ∂cutSurface.prod radialVolume := (lintegral_prod_symm' f hf).symm
    _ = ∫⁻ x : ({0}ᶜ : Set E4), F x.1 ∂(volume : Measure E4).comap (↑) := by
      rw [← hMap.lintegral_comp hf]
      exact lintegral_congr hRead
    _ = ∫⁻ x : E4, F x ∂volume := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by rw [← lintegral_indicator band_measurable, hLocal]

private lemma select_radial_energy (F : E4 → ℝ≥0∞) (hF : Measurable F)
    (hOff : ∀ x ∉ annularBand, F x = 0)
    (hFinite : (∫⁻ x, F x ∂annularVolume) < ⊤) :
    ∃ r ∈ cutRadii, (∫⁻ θ : CutSphere, F (r.1 • θ.1) ∂cutSurface) ≤
      64 * (∫⁻ x, F x ∂annularVolume) := by
  let A := ∫⁻ x, F x ∂annularVolume
  let energy := fun r : Radius => ∫⁻ θ : CutSphere, F (r.1 • θ.1) ∂cutSurface
  change ∃ r ∈ cutRadii, energy r ≤ 64 * A
  have hBudget : (∫⁻ r in cutRadii, energy r ∂radialVolume) ≤ A :=
    polar_band_budget F hF hOff
  have hMeas : Measurable energy := by
    apply Measurable.lintegral_prod_right
    apply hF.comp
    exact (measurable_subtype_coe.comp measurable_fst).smul
      (measurable_subtype_coe.comp measurable_snd)
  have hConst : (∫⁻ _ in cutRadii, 64 * A ∂radialVolume) ≠ ⊤ := by
    rw [setLIntegral_const]
    have hRadialFinite : radialVolume cutRadii < ⊤ := by
      let u : Radius := ⟨7 / 8, by norm_num⟩
      refine (measure_mono (show cutRadii ⊆ Set.Iio u from fun _ hr => hr.2)).trans_lt ?_
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hFinite) hRadialFinite).ne
  have hMass : radialVolume cutRadii ≠ 0 := by
    intro h
    have hl := radial_mass_lower
    rw [h, mul_zero] at hl
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hl
  by_contra! hNone
  have hLT := setLIntegral_strict_mono cut_radii_measurable hMass hMeas hConst
    (Filter.Eventually.of_forall hNone)
  have hLower : A ≤ ∫⁻ _ in cutRadii, 64 * A ∂radialVolume := by
    rw [setLIntegral_const]
    calc
      A = A * 1 := (mul_one A).symm
      _ ≤ A * (64 * radialVolume cutRadii) := mul_le_mul_of_nonneg_left radial_mass_lower (zero_le : 0 ≤ A)
      _ = _ := by ac_rfl
  exact (not_lt_of_ge hBudget) (hLower.trans_lt hLT)

private lemma derivativeRow_continuousOn {D : Set E4} (hD : IsOpen D)
    {a : E4 → V} (ha : ContDiffOn ℝ ∞ a D) (j : Fin 4) :
    ContinuousOn (derivativeRow a j) D :=
  (ha.continuousOn_fderiv_of_isOpen hD (by simp)).clm_apply continuousOn_const

private abbrev TraceSlot := Sum (Fin 4) (Fin 4 × Fin 4)

private def slotNorm (a : Fin 4 → E4 → V) : TraceSlot → E4 → ℝ
  | .inl i => fun x => ‖a i x‖
  | .inr (j, i) => fun x => ‖derivativeRow (a i) j x‖

private def traceEnvelope (a : Fin 4 → E4 → V) : E4 → ℝ :=
  ∑ t : TraceSlot, slotNorm a t

private def bandSlot (a : Fin 4 → E4 → V) (t : TraceSlot) : E4 → ℝ :=
  annularBand.indicator (slotNorm a t)

private def cutDensity (a : Fin 4 → E4 → V) (x : E4) : ℝ≥0∞ :=
  ∑ t : TraceSlot, ENNReal.ofReal ((bandSlot a t x)^6)

private lemma slot_nonneg (a : Fin 4 → E4 → V) (t : TraceSlot) (x : E4) : 0 ≤ slotNorm a t x := by
  cases t with
  | inl i => exact norm_nonneg _
  | inr ji => exact norm_nonneg _

private lemma envelope_nonneg (a : Fin 4 → E4 → V) (x : E4) : 0 ≤ traceEnvelope a x := by
  rw [traceEnvelope, Finset.sum_apply]
  exact Finset.sum_nonneg fun t _ => slot_nonneg a t x

private lemma slot_le_envelope (a : Fin 4 → E4 → V) (t : TraceSlot) (x : E4) :
    slotNorm a t x ≤ traceEnvelope a x := by
  rw [traceEnvelope, Finset.sum_apply]
  exact Finset.single_le_sum (fun k _ => slot_nonneg a k x) (Finset.mem_univ t)

private lemma band_slot_measurable {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D)
    (t : TraceSlot) : Measurable (bandSlot a t) := by
  classical
  have hCont : ContinuousOn (slotNorm a t) D := by
    cases t with
    | inl i => exact (ha i).continuousOn.norm
    | inr ji => exact (derivativeRow_continuousOn hD (ha ji.2) ji.1).norm
  have hEq : bandSlot a t = annularBand.piecewise (slotNorm a t) (0 : E4 → ℝ) := by
    funext x
    by_cases hx : x ∈ annularBand <;> simp [bandSlot, hx]
  rw [hEq]
  exact (hCont.mono hBand).measurable_piecewise
    (continuousOn_const : ContinuousOn (0 : E4 → ℝ) annularBandᶜ) band_measurable

private lemma cutDensity_measurable {a : Fin 4 → E4 → V}
    (hMeas : ∀ t, Measurable (bandSlot a t)) : Measurable (cutDensity a) :=
  Finset.measurable_sum _ fun t _ => ((hMeas t).pow_const _).ennreal_ofReal

private lemma cutDensity_zero_off {a : Fin 4 → E4 → V} (x : E4) (hx : x ∉ annularBand) :
    cutDensity a x = 0 := by
  simp [cutDensity, bandSlot, Set.indicator_of_notMem hx]

private lemma band_slot_nonneg (a : Fin 4 → E4 → V) (t : TraceSlot) (x : E4) :
    0 ≤ bandSlot a t x := by
  by_cases hx : x ∈ annularBand
  · simpa only [bandSlot, Set.indicator_of_mem hx] using slot_nonneg a t x
  · simp only [bandSlot, Set.indicator_of_notMem hx, le_refl]

private lemma sixth_moment {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 6) ∂μ) = (eLpNorm f 6 μ)^6 := by
  calc
    _ = ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ := by
      apply lintegral_congr
      intro x
      rw [Real.enorm_eq_ofReal (h0 x), ENNReal.ofReal_pow (h0 x)]
      exact (ENNReal.rpow_natCast _ 6).symm
    _ = _ := by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (6 : ℝ≥0))
        (by norm_num) hf).symm

private lemma ambient_density_bound {a : Fin 4 → E4 → V} {δ : ℝ}
    (hMeas : ∀ t, Measurable (bandSlot a t))
    (hCoeff : ∀ i, MemLp (a i) 6 annularVolume ∧ (eLpNorm (a i) 6 annularVolume).toReal ≤ δ)
    (hJet : ∀ j i, MemLp (derivativeRow (a i) j) 6 annularVolume ∧
      (eLpNorm (derivativeRow (a i) j) 6 annularVolume).toReal ≤ δ) :
    (∫⁻ x, cutDensity a x ∂annularVolume) ≤ 20 * (ENNReal.ofReal δ)^6 := by
  have hSlots (t : TraceSlot) : MemLp (slotNorm a t) 6 annularVolume ∧
      (eLpNorm (slotNorm a t) 6 annularVolume).toReal ≤ δ := by
    cases t with
    | inl i =>
      have hi := hCoeff i
      exact ⟨hi.1.norm, by
        change lpNorm (fun x => ‖a i x‖) 6 annularVolume ≤ δ
        rw [lpNorm_norm hi.1.aestronglyMeasurable 6]
        exact hi.2⟩
    | inr ji =>
      have hj := hJet ji.1 ji.2
      exact ⟨hj.1.norm, by
        change lpNorm (fun x => ‖derivativeRow (a ji.2) ji.1 x‖) 6 annularVolume ≤ δ
        rw [lpNorm_norm hj.1.aestronglyMeasurable 6]
        exact hj.2⟩
  have hCompare (t : TraceSlot) : eLpNorm (bandSlot a t) 6 annularVolume ≤ ENNReal.ofReal δ := by
    have heq : bandSlot a t =ᵐ[annularVolume] slotNorm a t := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) band_measurable] with x hx
      simp [bandSlot, hx]
    rw [eLpNorm_congr_ae heq, ← ENNReal.ofReal_toReal (hSlots t).1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hSlots t).2
  have hPower (t : TraceSlot) : (∫⁻ x, ENNReal.ofReal ((bandSlot a t x)^6) ∂annularVolume) ≤
      (ENNReal.ofReal δ)^6 := by
    rw [sixth_moment (hMeas t).aestronglyMeasurable (band_slot_nonneg a t)]
    exact pow_le_pow_left' (hCompare t) 6
  calc
    _ = ∑ t : TraceSlot, ∫⁻ x, ENNReal.ofReal ((bandSlot a t x)^6) ∂annularVolume := by
      simpa only [cutDensity] using
        (lintegral_finsetSum (μ := annularVolume) (Finset.univ : Finset TraceSlot)
          (f := fun t x => ENNReal.ofReal ((bandSlot a t x)^6))
          (fun t _ => ((hMeas t).pow_const _).ennreal_ofReal))
    _ ≤ ∑ _ : TraceSlot, (ENNReal.ofReal δ)^6 := Finset.sum_le_sum fun t _ => hPower t
    _ = _ := by simp [TraceSlot, nsmul_eq_mul]

private lemma selected_envelope_bound {a : Fin 4 → E4 → V} {r : Radius}
    (hr : r ∈ cutRadii) (hMeas : ∀ t, Measurable (bandSlot a t))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hEnergy : (∫⁻ θ : CutSphere, cutDensity a (r.1 • θ.1) ∂cutSurface) ≤
      64 * (20 * (ENNReal.ofReal δ)^6)) :
    let G := fun θ : CutSphere => traceEnvelope a (r.1 • θ.1)
    MemLp G 6 cutSurface ∧ lpNorm G 6 cutSurface ≤ 80 * δ := by
  intro G
  let s := fun t (θ : CutSphere) => slotNorm a t (r.1 • θ.1)
  have hRead (t : TraceSlot) (θ : CutSphere) : bandSlot a t (r.1 • θ.1) = s t θ :=
    Set.indicator_of_mem (cut_radial_mem hr.1 hr.2 θ) _
  have hsMeas (t : TraceSlot) : Measurable (s t) := by
    have hX : Continuous (fun θ : CutSphere => r.1 • θ.1) :=
      (continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul (r.1 : ℝ)
    simpa only [Function.comp_def, hRead] using (hMeas t).comp hX.measurable
  have hSlots (t : TraceSlot) : MemLp (s t) 6 cutSurface ∧ lpNorm (s t) 6 cutSurface ≤ 4 * δ := by
    have hPower : (eLpNorm (s t) 6 cutSurface)^6 ≤ (ENNReal.ofReal (4 * δ))^6 := by
      rw [← sixth_moment (hsMeas t).aestronglyMeasurable (fun θ => slot_nonneg a t _)]
      calc
        _ ≤ ∫⁻ θ : CutSphere, cutDensity a (r.1 • θ.1) ∂cutSurface := by
          apply lintegral_mono
          intro θ
          change ENNReal.ofReal (s t θ ^ 6) ≤
            ∑ k : TraceSlot, ENNReal.ofReal ((bandSlot a k (r.1 • θ.1))^6)
          rw [← hRead t θ]
          exact Finset.single_le_sum
            (f := fun k : TraceSlot => ENNReal.ofReal ((bandSlot a k (r.1 • θ.1))^6))
            (fun _ _ => zero_le) (Finset.mem_univ t)
        _ ≤ _ := hEnergy.trans (by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, mul_pow, ← mul_assoc]
          gcongr
          norm_num)
    have hMem : MemLp (s t) 6 cutSurface := by
      change eLpNorm (s t) 6 cutSurface < ⊤
      refine lt_top_iff_ne_top.mpr ?_
      intro heq
      have ht := hPower.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      simp [heq] at ht
    refine ⟨hMem, le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) (by positivity) ?_⟩
    have ht := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hPower
    change (eLpNorm (s t) 6 cutSurface).toReal ^ 6 ≤ (4 * δ)^6
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * δ)] using ht
  have hG : G = ∑ t : TraceSlot, s t := by
    funext θ
    simp only [G, traceEnvelope, Finset.sum_apply, s]
  rw [hG]
  refine ⟨memLp_finsetSum' _ fun t _ => (hSlots t).1, ?_⟩
  calc
    _ ≤ ∑ t : TraceSlot, lpNorm (s t) 6 cutSurface :=
      lpNorm_sum_le (fun t _ => (hSlots t).1) (by norm_num)
    _ ≤ ∑ _ : TraceSlot, 4 * δ := Finset.sum_le_sum fun t _ => (hSlots t).2
    _ = _ := by simp [TraceSlot, nsmul_eq_mul]; ring


private def sphereCoeff (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (θ : CutSphere) : V :=
  a i (r • θ.1)

private def sphereAngular (a : Fin 4 → E4 → V) (r : ℝ) (j i : Fin 4) (θ : CutSphere) : V :=
  r • (derivativeRow (a i) j (r • θ.1) -
    θ.1 j • ∑ k : Fin 4, θ.1 k • derivativeRow (a i) k (r • θ.1))

private def sphereNormal (a : Fin 4 → E4 → V) (r : ℝ) (θ : CutSphere) : V :=
  ∑ i : Fin 4, θ.1 i • sphereCoeff a r i θ

private def sphereTangent (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (θ : CutSphere) : V :=
  sphereCoeff a r i θ - θ.1 i • sphereNormal a r θ

private def sphereProjection (j i : Fin 4) (θ : CutSphere) : ℝ :=
  (if j = i then 1 else 0) - θ.1 j * θ.1 i

private def sphereDNormal (a : Fin 4 → E4 → V) (r : ℝ) (j : Fin 4) (θ : CutSphere) : V :=
  ∑ i : Fin 4, (sphereProjection j i θ • sphereCoeff a r i θ +
    θ.1 i • sphereAngular a r j i θ)

private def sphereDTangent (a : Fin 4 → E4 → V) (r : ℝ) (j i : Fin 4) (θ : CutSphere) : V :=
  sphereAngular a r j i θ - sphereProjection j i θ • sphereNormal a r θ -
    θ.1 i • sphereDNormal a r j θ

private lemma cut_abs_coord (θ : CutSphere) (i : Fin 4) : |θ.1 i| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← mem_sphere_zero_iff_norm.mp θ.property]
  exact PiLp.norm_apply_le θ.1 i

private lemma cut_smul_norm {c K B : ℝ} {v : V} (hc : |c| ≤ K) (hv : ‖v‖ ≤ B) :
    ‖c • v‖ ≤ K * B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hc hv (norm_nonneg _) ((abs_nonneg _).trans hc)

private lemma cut_sum_norm {F : Fin 4 → V} {B : ℝ} (h : ∀ i, ‖F i‖ ≤ B) :
    ‖∑ i : Fin 4, F i‖ ≤ 4 * B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp [nsmul_eq_mul]

private lemma cut_pointwise_size {a : Fin 4 → E4 → V}
    {r : ℝ} (hl : (5 / 8 : ℝ) < r) (hu : r < 7 / 8) (θ : CutSphere) :
    let G := traceEnvelope a (r • θ.1)
    ‖sphereNormal a r θ‖ ≤ 64 * G ∧ (∀ i, ‖sphereTangent a r i θ‖ ≤ 64 * G) ∧
      (∀ j, ‖sphereDNormal a r j θ‖ ≤ 64 * G) ∧
      (∀ j i, ‖sphereDTangent a r j i θ‖ ≤ 64 * G) := by
  intro G
  have hG : 0 ≤ G := envelope_nonneg _ _
  have hCoeff (i : Fin 4) : ‖sphereCoeff a r i θ‖ ≤ G :=
    slot_le_envelope a (.inl i) _
  have hJet (j i : Fin 4) : ‖derivativeRow (a i) j (r • θ.1)‖ ≤ G :=
    slot_le_envelope a (.inr (j, i)) _
  have hProj (j i : Fin 4) : |sphereProjection j i θ| ≤ 2 := by
    let kr : ℝ := if j = i then 1 else 0
    let q : ℝ := θ.1 j * θ.1 i
    have hk : |kr| ≤ 1 := by dsimp [kr]; split_ifs <;> norm_num
    have hq : |q| ≤ 1 := by
      dsimp [q]
      rw [abs_mul]
      simpa using mul_le_mul (cut_abs_coord θ j) (cut_abs_coord θ i) (abs_nonneg _) (zero_le_one (α := ℝ))
    change |kr - q| ≤ 2
    calc
      _ ≤ |kr| + |q| := by simpa [sub_eq_add_neg] using abs_add_le kr (-q)
      _ ≤ 2 := by linarith only [hk, hq]
  have hAngular (j i : Fin 4) : ‖sphereAngular a r j i θ‖ ≤ 7 * G := by
    have hSum : ‖∑ k : Fin 4, θ.1 k • derivativeRow (a i) k (r • θ.1)‖ ≤ 4 * G :=
      cut_sum_norm (fun k => by simpa only [one_mul] using cut_smul_norm (cut_abs_coord θ k) (hJet k i))
    have hSecond := cut_smul_norm (cut_abs_coord θ j) hSum
    have hSub := (norm_sub_le _ _).trans (add_le_add (hJet j i) hSecond)
    have h0r : 0 ≤ r := by linarith only [hl]
    have hr : |r| ≤ 5 / 4 := by
      rw [abs_of_nonneg h0r]
      linarith only [hu]
    refine (cut_smul_norm hr hSub).trans ?_
    ring_nf
    linarith
  have hNormal : ‖sphereNormal a r θ‖ ≤ 4 * G :=
    cut_sum_norm (fun i => by simpa only [one_mul] using cut_smul_norm (cut_abs_coord θ i) (hCoeff i))
  have hTan (i : Fin 4) : ‖sphereTangent a r i θ‖ ≤ 5 * G := by
    refine (norm_sub_le _ _).trans ((add_le_add (hCoeff i) (cut_smul_norm (cut_abs_coord θ i) hNormal)).trans ?_)
    ring_nf
    exact le_rfl
  have hNormalD (j : Fin 4) : ‖sphereDNormal a r j θ‖ ≤ 36 * G := by
    unfold sphereDNormal
    have hTerm (i : Fin 4) :
        ‖sphereProjection j i θ • sphereCoeff a r i θ + θ.1 i • sphereAngular a r j i θ‖ ≤ 9 * G := by
      refine (norm_add_le _ _).trans ((add_le_add (cut_smul_norm (hProj j i) (hCoeff i))
        (cut_smul_norm (cut_abs_coord θ i) (hAngular j i))).trans ?_)
      ring_nf
      exact le_rfl
    exact (cut_sum_norm hTerm).trans_eq (by ring)
  have hTanD (j i : Fin 4) : ‖sphereDTangent a r j i θ‖ ≤ 51 * G := by
    unfold sphereDTangent
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hAngular j i) (cut_smul_norm (hProj j i) hNormal)))
      (cut_smul_norm (cut_abs_coord θ i) (hNormalD j))).trans ?_)
    ring_nf
    exact le_rfl
  exact ⟨hNormal.trans (by linarith), fun i => (hTan i).trans (by linarith),
    fun j => (hNormalD j).trans (by linarith), fun j i => (hTanD j i).trans (by linarith)⟩

private def sphereSize (f : CutSphere → V) (ε : ℝ) : Prop :=
  MemLp f 6 cutSurface ∧ lpNorm f 6 cutSurface ≤ ε

private lemma cut_all_sizes {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D)
    {r : ℝ} (hl : (5 / 8 : ℝ) < r) (hu : r < 7 / 8)
    {ε : ℝ} (hG : MemLp (fun θ : CutSphere => traceEnvelope a (r • θ.1)) 6 cutSurface)
    (hNorm : 64 * lpNorm (fun θ : CutSphere => traceEnvelope a (r • θ.1)) 6 cutSurface ≤ ε) :
    sphereSize (sphereNormal a r) ε ∧ (∀ i, sphereSize (sphereTangent a r i) ε) ∧
      (∀ j, sphereSize (sphereDNormal a r j) ε) ∧
      ∀ j i, sphereSize (sphereDTangent a r j i) ε := by
  let X := fun θ : CutSphere => r • θ.1
  have hX : Continuous X :=
    (continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul r
  have hXd : MapsTo X univ D := fun θ _ => hBand (cut_radial_mem hl hu θ)
  have hCoeff (i : Fin 4) : Continuous (sphereCoeff a r i) :=
    continuousOn_univ.mp ((ha i).continuousOn.comp hX.continuousOn hXd)
  have hJet (j i : Fin 4) : Continuous (fun θ : CutSphere => derivativeRow (a i) j (r • θ.1)) :=
    continuousOn_univ.mp ((derivativeRow_continuousOn hD (ha i) j).comp hX.continuousOn hXd)
  have hCoord (i : Fin 4) : Continuous (fun θ : CutSphere => θ.1 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hAngular (j i : Fin 4) : Continuous (sphereAngular a r j i) := by
    unfold sphereAngular
    exact ((hJet j i).sub ((hCoord j).smul
      (continuous_finsetSum _ fun k _ => (hCoord k).smul (hJet k i)))).const_smul r
  have hProjection (j i : Fin 4) : Continuous (sphereProjection j i) :=
    continuous_const.sub ((hCoord j).mul (hCoord i))
  have hNormal : Continuous (sphereNormal a r) :=
    continuous_finsetSum _ fun i _ => (hCoord i).smul (hCoeff i)
  have hTangential (i : Fin 4) : Continuous (sphereTangent a r i) :=
    (hCoeff i).sub ((hCoord i).smul hNormal)
  have hDNormal (j : Fin 4) : Continuous (sphereDNormal a r j) :=
    continuous_finsetSum _ fun i _ => ((hProjection j i).smul (hCoeff i)).add ((hCoord i).smul (hAngular j i))
  have hDTangential (j i : Fin 4) : Continuous (sphereDTangent a r j i) :=
    ((hAngular j i).sub ((hProjection j i).smul hNormal)).sub ((hCoord i).smul (hDNormal j))
  have hDom := hG.const_smul (64 : ℝ)
  have hSize {f : CutSphere → V} (hf : Continuous f)
      (hle : ∀ θ, ‖f θ‖ ≤ 64 * traceEnvelope a (r • θ.1)) : sphereSize f ε := by
    exact ⟨hDom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hle),
      (lpNorm_mono_real hDom hle).trans (by
        rw [lpNorm_const_smul]
        change ‖(64 : ℝ)‖ * _ ≤ ε
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
        exact hNorm)⟩
  have hBound := cut_pointwise_size (a := a) hl hu
  exact ⟨hSize hNormal (fun θ => (hBound θ).1),
    fun i => hSize (hTangential i) (fun θ => (hBound θ).2.1 i),
    fun j => hSize (hDNormal j) (fun θ => (hBound θ).2.2.1 j),
    fun j i => hSize (hDTangential j i) (fun θ => (hBound θ).2.2.2 j i)⟩

private theorem same_annular_cut_sphere {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    (NGlue : ℕ) (gauge : ℕ → E4 → SU2) (aAnn : ℕ → Fin 4 → E4 → V)
    (hGauge : ∀ l, NGlue ≤ l → ContDiffOn ℝ ∞ (fun x => (gauge l x : Matrix2)) D)
    (hSmooth : ∀ l, NGlue ≤ l → ∀ i, ContDiffOn ℝ ∞ (aAnn l i) D)
    (hSmall : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
      (∀ i, MemLp (aAnn l i) 6 annularVolume ∧ (eLpNorm (aAnn l i) 6 annularVolume).toReal ≤ δ) ∧
      (∀ j i, MemLp (derivativeRow (aAnn l i) j) 6 annularVolume ∧
        (eLpNorm (derivativeRow (aAnn l i) j) 6 annularVolume).toReal ≤ δ)) :
    ∃ cutRadius : ℕ → Radius,
      (∀ l, NGlue ≤ l →
        (5 / 8 : ℝ) < (cutRadius l).1 ∧ (cutRadius l).1 < (7 / 8 : ℝ) ∧
        (∀ θ : CutSphere, (cutRadius l).1 • θ.1 ∈ annularBand) ∧
        Continuous (fun θ : CutSphere => (gauge l ((cutRadius l).1 • θ.1) : Matrix2)) ∧
        (∀ i θ, sphereCoeff (aAnn l) (cutRadius l).1 i θ =
          sphereTangent (aAnn l) (cutRadius l).1 i θ + θ.1 i • sphereNormal (aAnn l) (cutRadius l).1 θ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
        sphereSize (sphereNormal (aAnn l) (cutRadius l).1) ε ∧
        (∀ i, sphereSize (sphereTangent (aAnn l) (cutRadius l).1 i) ε) ∧
        (∀ j, sphereSize (sphereDNormal (aAnn l) (cutRadius l).1 j) ε) ∧
        (∀ j i, sphereSize (sphereDTangent (aAnn l) (cutRadius l).1 j i) ε)) := by
  classical
  obtain ⟨N₁, hN₁, hAt₁⟩ := hSmall 1 (by norm_num)
  have hSlots (l : ℕ) (hl : NGlue ≤ l) (t : TraceSlot) : Measurable (bandSlot (aAnn l) t) :=
    band_slot_measurable hD hBand (hSmooth l hl) t
  let Good (l : ℕ) (r : Radius) := r ∈ cutRadii ∧
    (∫⁻ θ : CutSphere, cutDensity (aAnn l) (r.1 • θ.1) ∂cutSurface) ≤
      64 * (∫⁻ x, cutDensity (aAnn l) x ∂annularVolume)
  have hChoose (l : ℕ) (hl : N₁ ≤ l) : ∃ r, Good l r := by
    have hM := hSlots l (hN₁.trans hl)
    obtain ⟨hCoeff, hJet⟩ := hAt₁ l hl
    have hBound := ambient_density_bound hM hCoeff hJet
    have hFinite := hBound.trans_lt (show (20 : ℝ≥0∞) * (ENNReal.ofReal 1)^6 < ⊤ by simp)
    exact select_radial_energy (cutDensity (aAnn l)) (cutDensity_measurable hM)
      cutDensity_zero_off hFinite
  let fallback : Radius := ⟨3 / 4, by norm_num⟩
  let cutRadius := fun l => if hl : N₁ ≤ l then (hChoose l hl).choose else fallback
  have hGood (l : ℕ) (hl : N₁ ≤ l) : Good l (cutRadius l) := by
    rw [show cutRadius l = (hChoose l hl).choose from dite_eq_left hl]
    exact (hChoose l hl).choose_spec
  have hRange (l : ℕ) : cutRadius l ∈ cutRadii := by
    by_cases hl : N₁ ≤ l
    · exact (hGood l hl).1
    · change (5 / 8 : ℝ) < (cutRadius l).1 ∧ (cutRadius l).1 < 7 / 8
      norm_num [cutRadius, hl, fallback]
  refine ⟨cutRadius, ?_, ?_⟩
  · intro l hl
    obtain ⟨hlo, hhi⟩ := hRange l
    have hMem (θ : CutSphere) : (cutRadius l).1 • θ.1 ∈ annularBand := cut_radial_mem hlo hhi θ
    refine ⟨hlo, hhi, hMem, ?_, fun i θ => ?_⟩
    · have hX : Continuous (fun θ : CutSphere => (cutRadius l).1 • θ.1) :=
        (continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul ((cutRadius l).1 : ℝ)
      exact continuousOn_univ.mp ((hGauge l hl).continuousOn.comp hX.continuousOn
        (fun θ _ => hBand (hMem θ)))
    · exact (sub_add_cancel _ _).symm
  · intro ε hε
    let δ := ε / (64 * 80)
    have hδ : 0 < δ := div_pos hε (by norm_num)
    obtain ⟨Nδ, hNδ, hAtδ⟩ := hSmall δ hδ
    refine ⟨max Nδ N₁, hNδ.trans (le_max_left _ _), ?_⟩
    intro l hl
    have hlδ := (le_max_left Nδ N₁).trans hl
    have hl₁ := (le_max_right Nδ N₁).trans hl
    have hlGlue := hNδ.trans hlδ
    have hM := hSlots l hlGlue
    obtain ⟨hCoeff, hJet⟩ := hAtδ l hlδ
    have hAmbient := ambient_density_bound hM hCoeff hJet
    obtain ⟨hr, hEnergy⟩ := hGood l hl₁
    have hEnv := selected_envelope_bound hr hM hδ.le (hEnergy.trans (mul_le_mul_of_nonneg_left hAmbient (zero_le : (0 : ℝ≥0∞) ≤ 64)))
    refine cut_all_sizes hD hBand (hSmooth l hlGlue) hr.1 hr.2 hEnv.1 ?_
    calc
      _ ≤ 64 * (80 * δ) := mul_le_mul_of_nonneg_left hEnv.2 (by norm_num)
      _ = ε := by dsimp [δ]; ring

private theorem extend_same_physical_trace_sphere
    (parent : OriginalSmallAnnularGaugeHasItsActualPhysicalSobolevRows.ExpectedActualPhysicalSobolevRowsOfSmallAnnularGauge) :
    ExpectedActualFullTraceSphereOfSmallAnnularGauge := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ := parent m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas, hCSecAtlas, ?_⟩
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
    hαPositive, hαGlobal, hLocalExterior, hPhysicalFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, hLocalExterior, ?_⟩
  obtain ⟨Gu, Av, hAnchorUnit, hGuSmooth, hGuChange, hAvSmooth, hFrameEq, hFChange,
    hFClassical, hFDensity, hFIntegrable, hSphereConstruction⟩ := hPhysicalFrame
  refine ⟨Gu, Av, hAnchorUnit, hGuSmooth, hGuChange, hAvSmooth, hFrameEq, hFChange,
    hFClassical, hFDensity, hFIntegrable, ?_⟩
  obtain ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hShell⟩ := hSphereConstruction
  refine ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
  intro ρ hρ
  obtain ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
    R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData, N₀, Eboot, Zboot, Qboot,
    Cboot₃, Cboot₆, CbootSec, Csup, Ulate, Alate,
    hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup, hCharts, hLateCharts,
    hPhysical⟩ := hShell ρ hρ
  refine ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
    R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData, N₀, Eboot, Zboot, Qboot,
    Cboot₃, Cboot₆, CbootSec, Csup, Ulate, Alate,
    hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup, hCharts, hLateCharts, ?_⟩
  obtain ⟨hEnergyNonneg, hEnergyZero, hqZero, hValue, hJet, hP, hQP, hPQ, hWOpen,
    hCover, hPatchSubset, hGaugeSmooth, hGaugeRow, hCurvature, hPatchBound, hASmooth,
    hLocalCurvature, hEnergyChange, hTransitionSmooth, hTransitionId, hTransitionTriple,
    hTransitionRow, hTransitionCurvature, hNeighbors⟩ := hPhysical
  refine ⟨hEnergyNonneg, hEnergyZero, hqZero, hValue, hJet, hP, hQP, hPQ, hWOpen,
    hCover, hPatchSubset, hGaugeSmooth, hGaugeRow, hCurvature, hPatchBound, hASmooth,
    hLocalCurvature, hEnergyChange, hTransitionSmooth, hTransitionId, hTransitionTriple,
    hTransitionRow, hTransitionCurvature, ?_⟩
  obtain ⟨Ktrans, hKtrans, hD, hNeighborScale, hDerivative, hDerivativeBound, hLipschitz,
    hTendsZero, hAnnSelf, hAnnTriple, hAnnInverse, hFrames⟩ := hNeighbors
  refine ⟨Ktrans, hKtrans, hD, hNeighborScale, hDerivative, hDerivativeBound, hLipschitz,
    hTendsZero, hAnnSelf, hAnnTriple, hAnnInverse, ?_⟩
  obtain ⟨hScaleEq, hFixedOpen, hFixedCover, hCocycleData⟩ := hFrames
  refine ⟨hScaleEq, hFixedOpen, hFixedCover, ?_⟩
  obtain ⟨k, gLim, hk, hUniform, hLimitSelf, hLimitInv, hLimitTriple, hFrameData⟩ := hCocycleData
  refine ⟨k, gLim, hk, hUniform, hLimitSelf, hLimitInv, hLimitTriple, ?_⟩
  obtain ⟨frame, anchor, i₀, hTrivializationData⟩ := hFrameData
  refine ⟨frame, anchor, i₀, ?_⟩
  obtain ⟨hSimple, hAnchorMem, hFrameUnit, hFrameConst, hFrameOverlap, NGlue,
    hCorrectedGaugeData⟩ := hTrivializationData
  refine ⟨hSimple, hAnchorMem, hFrameUnit, hFrameConst, hFrameOverlap, NGlue, ?_⟩
  obtain ⟨weight, corr, gauge, hAnalyticData⟩ := hCorrectedGaugeData
  refine ⟨weight, corr, gauge, ?_⟩
  obtain ⟨hWeight, hPartition, hCorrection, hGauge, hCorrLim, hCorrJets, hConnectionRows⟩ := hAnalyticData
  refine ⟨hWeight, hPartition, hCorrection, hGauge, hCorrLim, hCorrJets, ?_⟩
  obtain ⟨aAnn, hClosedBand, hPhysicalRows, hSmall⟩ := hConnectionRows
  refine ⟨aAnn, hClosedBand, hPhysicalRows, hSmall, ?_⟩

  have hOpen : IsOpen {z : E4 | (9 / 16 : ℝ) < ‖z‖ ∧ ‖z‖ < 15 / 16} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  apply same_annular_cut_sphere hOpen hClosedBand NGlue gauge aAnn hGauge
    (fun l hl => (hPhysicalRows l hl).1)
  intro η hη
  obtain ⟨N, hN, hLate⟩ := hSmall η hη
  exact ⟨N, hN, fun l hl => (hLate l hl).2⟩


theorem the_actual_small_annular_gauge_selects_its_actual_full_trace_sphere : ExpectedActualFullTraceSphereOfSmallAnnularGauge :=
  extend_same_physical_trace_sphere OriginalSmallAnnularGaugeHasItsActualPhysicalSobolevRows.the_actual_small_annular_gauge_has_its_actual_physical_sobolev_rows

end KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeSelectsItsActualFullTraceSphere

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
