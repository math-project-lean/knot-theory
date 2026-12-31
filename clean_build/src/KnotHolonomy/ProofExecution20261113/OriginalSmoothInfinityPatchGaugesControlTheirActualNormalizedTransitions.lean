import Mathlib.Analysis.Calculus.MeanValue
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesControlTheirActualNormalizedTransitions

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

def ExpectedSameActualNormalizedInfinityTransitions : Prop :=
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
                                        hAnn j i ((rad i.1.1 / rad j.1.1) • z) = (hAnn i j z)⁻¹))))))) ∧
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


open KnotHolonomy.Dots.Development.BoundaryTransport
  (boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology)
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private norm_matrix_mul_le mulBoundConst mulBoundConst_pos su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private physicalMatrixRead from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

private theorem normalized_matrix_read_smul (a : ℝ) (v : V) :
    matrixRead (a • v) = a • matrixRead v := by
  exact physicalMatrixRead.map_smul a v

private theorem normalized_transition_row_norm (K : ℝ)
    (hK : mulBoundConst * ‖physicalMatrixRead.toContinuousLinearMap‖ ≤ K) (G : SU2) (a b : V) :
    ‖(G : Matrix2) * matrixRead a - matrixRead b * (G : Matrix2)‖ ≤
      K * ‖a‖ + K * ‖b‖ := by
  have hM (v : V) : ‖matrixRead v‖ ≤ ‖physicalMatrixRead.toContinuousLinearMap‖ * ‖v‖ :=
    physicalMatrixRead.toContinuousLinearMap.le_opNorm v
  have h₁ : ‖(G : Matrix2) * matrixRead a‖ ≤ K * ‖a‖ := by
    calc
      _ ≤ mulBoundConst * ‖(G : Matrix2)‖ * ‖matrixRead a‖ := norm_matrix_mul_le _ _
      _ ≤ mulBoundConst * ‖matrixRead a‖ := by
        exact mul_le_mul_of_nonneg_right
          (by
            have hG := mul_le_mul_of_nonneg_left (su2_norm_le_one G) mulBoundConst_pos.le
            simpa only [mul_one] using hG) (norm_nonneg _)
      _ ≤ (mulBoundConst * ‖physicalMatrixRead.toContinuousLinearMap‖) * ‖a‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM a) mulBoundConst_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have h₂ : ‖matrixRead b * (G : Matrix2)‖ ≤ K * ‖b‖ := by
    calc
      _ ≤ mulBoundConst * ‖matrixRead b‖ * ‖(G : Matrix2)‖ := norm_matrix_mul_le _ _
      _ ≤ mulBoundConst * ‖matrixRead b‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (su2_norm_le_one G)
          (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
      _ ≤ (mulBoundConst * ‖physicalMatrixRead.toContinuousLinearMap‖) * ‖b‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM b) mulBoundConst_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private theorem normalized_transition_basis_eq (k : Fin 4) :
    S4StereographicMetric.basis k = EuclideanSpace.basisFun (Fin 4) ℝ k := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem normalized_transition_fderiv_bound (L : E4 →L[ℝ] Matrix2) (t : ℝ)
    (h : ∀ k, ‖L (S4StereographicMetric.basis k)‖ ≤ t) :
    ‖L‖ ≤ 4 * t := by
  have ht : 0 ≤ t := (norm_nonneg _).trans (h 0)
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun x => ?_
  have hb : (∑ k : Fin 4, x k • S4StereographicMetric.basis k) = x := by
    simpa only [normalized_transition_basis_eq, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ k : Fin 4, x k • L (S4StereographicMetric.basis k)‖ := by
      exact congrArg (fun w : Matrix2 => ‖w‖) ((congrArg L hb.symm).trans (by
        simp only [map_sum, map_smul]))
    _ ≤ ∑ k : Fin 4, ‖x k • L (S4StereographicMetric.basis k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 4, ‖x‖ * t := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (PiLp.norm_apply_le x k) (h k) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * t * ‖x‖ := by simp; ring

private theorem normalized_transition_chain_row (r : ℝ) (f : E4 → Matrix2) (x : E4)
    (k : Fin 4) (hf : DifferentiableAt ℝ f (r • x)) :
    derivativeRow (fun z => f (r • z)) k x = r • derivativeRow f k (r • x) := by
  let L := r • ContinuousLinearMap.id ℝ E4
  have hL : HasFDerivAt (fun z : E4 => r • z) L x := L.hasFDerivAt
  have h := (hf.hasFDerivAt.comp x hL).fderiv
  calc
    _ = ((fderiv ℝ f (r • x)).comp L) (S4StereographicMetric.basis k) :=
      congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis k)) h
    _ = _ := by
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, L,
        ContinuousLinearMap.id_apply, map_smul, derivativeRow]

private theorem normalized_patch_image_convex (c : E4) (s : ℝ) {W : Set E4} (hW : Convex ℝ W) :
    Convex ℝ ((fun x : E4 => c + s • x) '' W) := by
  let f : E4 →ᵃ[ℝ] E4 :=
    { toFun := fun x => c + s • x
      linear := s • LinearMap.id
      map_vadd' := by intro p v; simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]; abel }
  exact hW.affine_image f

private theorem normalized_dyadic_ratio (R : ℝ) (hR : 0 < R) {n m : ℕ} (h : m < n + 3) :
    (R / (2 : ℝ)^n) / (R / (2 : ℝ)^m) ≤ 4 := by
  have hn : 0 < (2 : ℝ)^n := pow_pos (by norm_num) _
  have hm : 0 < (2 : ℝ)^m := pow_pos (by norm_num) _
  have hpow : (2 : ℝ)^m ≤ (2 : ℝ)^n * 4 := by
    simpa only [pow_add, show (2 : ℝ)^2 = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m ≤ n + 2))
  have hRatio : (R / (2 : ℝ)^n) / (R / (2 : ℝ)^m) = (2 : ℝ)^m / (2 : ℝ)^n := by
    field_simp [hR.ne',hn.ne',hm.ne']
  rw [hRatio, div_le_iff₀ hn, mul_comm 4]
  exact hpow

private theorem normalized_patch_coefficient_norm (r t s : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s)
    (v : V) :
    ‖r • ((t * s)⁻¹ • v)‖ = (r / t) * (s⁻¹ * ‖v‖) := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (inv_nonneg.2 (mul_nonneg ht.le hs.le)), mul_inv, div_eq_mul_inv]
  ring


/-- The physical overlap is pulled back by the first shell radius. The same
physical connection, gauge and cocycle are read after that dilation. -/
private theorem assemble_same_normalized_transitions {I : Type}
    (n : I → ℕ) (c : I → E4) (R s : ℝ) (hR : 0 < R) (hs : 0 < s)
    (W : Set E4) (hW : Convex ℝ W) (hW₀ : W.Nonempty)
    (P : I → E4 → E4) (Q : I → E4 → E4) (ann : ℕ → Set E4)
    (A : I → Fin 4 → E4 → V) (h : I → I → E4 → SU2) (q : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) :
    let rad := fun m : ℕ => R / (2 : ℝ)^m
    let Wphys := fun i => P i '' W
    let physA := fun i k y => (rad (n i) * s)⁻¹ • A i k (Q i y)
    (∀ i x, P i x = rad (n i) • (c i + s • x)) →
    (∀ i x, Q i (P i x) = x) →
    (∀ i, IsOpen (Wphys i)) →
    (∀ i, Wphys i ⊆ ann (n i)) →
    (∀ m p, m + 3 ≤ p → Disjoint (ann m) (ann p)) →
    (∀ i k x, x ∈ W → ‖A i k x‖ ≤ q (n i)) →
    (∀ i j, ContDiffOn ℝ ∞ (fun y => (h i j y : Matrix2)) (Wphys i ∩ Wphys j)) →
    (∀ i j y, y ∈ Wphys i → y ∈ Wphys j → ∀ k,
      derivativeRow (fun z => (h i j z : Matrix2)) k y =
        (h i j y : Matrix2) * matrixRead (physA j k y) -
          matrixRead (physA i k y) * (h i j y : Matrix2)) →
    (∀ i y, h i i y = 1) →
    (∀ i j k y, h i j y * h j k y = h i k y) →
    let D := fun i j => (fun z : E4 => rad (n i) • z) ⁻¹' (Wphys i ∩ Wphys j)
    let hAnn := fun i j z => h i j (rad (n i) • z)
    let Aref := fun i j k z => rad (n i) • physA j k (rad (n i) • z)
    let Aann := fun i k z => rad (n i) • physA i k (rad (n i) • z)
    ∃ Ktrans : ℝ, 0 < Ktrans ∧
      (∀ i j, IsOpen (D i j) ∧ Convex ℝ (D i j) ∧
        ContDiffOn ℝ ∞ (fun z => (hAnn i j z : Matrix2)) (D i j)) ∧
      (∀ i j z, z ∈ D i j → n i < n j + 3 ∧ n j < n i + 3 ∧ rad (n i) / rad (n j) ≤ 4) ∧
      (∀ i j z, z ∈ D i j → ∀ k,
        derivativeRow (fun z => (hAnn i j z : Matrix2)) k z =
          (hAnn i j z : Matrix2) * matrixRead (Aref i j k z) -
            matrixRead (Aann i k z) * (hAnn i j z : Matrix2)) ∧
      (∀ i j z, z ∈ D i j → ∀ k, ‖derivativeRow (fun x => (hAnn i j x : Matrix2)) k z‖ ≤
        (Ktrans / s) * (q (n i) + q (n j))) ∧
      (∀ i j z w, z ∈ D i j → w ∈ D i j →
        ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤
          (Ktrans / s) * (q (n i) + q (n j)) * ‖z-w‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ i j, N ≤ n i → N ≤ n j →
        ∀ z w, z ∈ D i j → w ∈ D i j →
          ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤ ε * ‖z-w‖) ∧
      (∀ i z, hAnn i i z = 1) ∧
      (∀ i j k z, hAnn i j z * hAnn j k ((rad (n i) / rad (n j)) • z) = hAnn i k z) ∧
      (∀ i j z, hAnn j i ((rad (n i) / rad (n j)) • z) = (hAnn i j z)⁻¹) := by
  intro rad Wphys physA hP hQ hOpen hInside hDis hSize hSmooth hRow hOne hMul
    D hAnn Aref Aann
  have hr (i : I) : 0 < rad (n i) := div_pos hR (pow_pos (by norm_num) _)
  have hq₀ (i : I) : 0 ≤ q (n i) := by
    obtain ⟨x, hx⟩ := hW₀
    exact (norm_nonneg _).trans (hSize i 0 x hx)
  have hDil (i : I) : ContDiff ℝ ∞ (fun z : E4 => rad (n i) • z) :=
    (contDiff_id : ContDiff ℝ ∞ (id : E4 → E4)).const_smul _
  have hPhysConv (i : I) : Convex ℝ (Wphys i) := by
    have he : P i = fun x => rad (n i) • c i + (rad (n i) * s) • x := by
      funext x
      rw [hP,smul_add,smul_smul]
    change Convex ℝ (P i '' W)
    rw [he]
    exact normalized_patch_image_convex _ _ hW
  have hGeom (i j : I) : IsOpen (D i j) ∧ Convex ℝ (D i j) ∧
      ContDiffOn ℝ ∞ (fun z => (hAnn i j z : Matrix2)) (D i j) :=
    ⟨((hOpen i).inter (hOpen j)).preimage (hDil i).continuous,
      ((hPhysConv i).inter (hPhysConv j)).smul_preimage _,
      (hSmooth i j).comp (hDil i).contDiffOn (fun _ hz => hz)⟩
  have hGap (i j : I) (z : E4) (hz : z ∈ D i j) :
      n i < n j + 3 ∧ n j < n i + 3 ∧ rad (n i) / rad (n j) ≤ 4 := by
    have hi : rad (n i) • z ∈ ann (n i) := hInside i hz.1
    have hj : rad (n i) • z ∈ ann (n j) := hInside j hz.2
    have hi' : n i < n j + 3 := by
      by_contra hbad
      exact Set.disjoint_left.mp (hDis (n j) (n i) (by omega)) hj hi
    have hj' : n j < n i + 3 := by
      by_contra hbad
      exact Set.disjoint_left.mp (hDis (n i) (n j) (by omega)) hi hj
    exact ⟨hi',hj',normalized_dyadic_ratio R hR hj'⟩
  have hExact (i j : I) (z : E4) (hz : z ∈ D i j) (k : Fin 4) :
      derivativeRow (fun x => (hAnn i j x : Matrix2)) k z =
        (hAnn i j z : Matrix2) * matrixRead (Aref i j k z) -
          matrixRead (Aann i k z) * (hAnn i j z : Matrix2) := by
    let r := rad (n i)
    have hDiff : DifferentiableAt ℝ (fun y => (h i j y : Matrix2)) (r • z) :=
      ((hSmooth i j).contDiffAt (((hOpen i).inter (hOpen j)).mem_nhds hz)).differentiableAt (by simp)
    have he := normalized_transition_chain_row r (fun y => (h i j y : Matrix2)) z k hDiff
    change derivativeRow (fun x => (hAnn i j x : Matrix2)) k z =
      r • derivativeRow (fun y => (h i j y : Matrix2)) k (r • z) at he
    rw [he, hRow i j (r • z) hz.1 hz.2 k]
    change r • ((h i j (r • z) : Matrix2) * matrixRead (physA j k (r • z)) -
        matrixRead (physA i k (r • z)) * (h i j (r • z) : Matrix2)) =
      (h i j (r • z) : Matrix2) * matrixRead (r • physA j k (r • z)) -
        matrixRead (r • physA i k (r • z)) * (h i j (r • z) : Matrix2)
    simp only [normalized_matrix_read_smul, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  have hPulled (i j : I) (k : Fin 4) (y : E4) (hy : y ∈ Wphys j)
      (hratio : rad (n i) / rad (n j) ≤ 4) : ‖rad (n i) • physA j k y‖ ≤ (4 / s) * q (n j) := by
    obtain ⟨x,hx,rfl⟩ := hy
    change ‖rad (n i) • ((rad (n j)*s)⁻¹ • A j k (Q j (P j x)))‖ ≤ _
    rw [hQ,normalized_patch_coefficient_norm _ _ _ (hr i) (hr j) hs]
    calc
      _ ≤ 4 * (s⁻¹ * q (n j)) := mul_le_mul hratio
        (mul_le_mul_of_nonneg_left (hSize j k x hx) (inv_nonneg.2 hs.le)) (by positivity) (by norm_num)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  let K : ℝ := max 1 (mulBoundConst * ‖physicalMatrixRead.toContinuousLinearMap‖)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hEstimate (i j : I) (z : E4) (hz : z ∈ D i j) (k : Fin 4) :
      ‖derivativeRow (fun x => (hAnn i j x : Matrix2)) k z‖ ≤
        (4 * K / s) * (q (n i) + q (n j)) := by
    have hSelf : rad (n i) / rad (n i) ≤ 4 := by rw [div_self (hr i).ne']; norm_num
    have h_i : ‖Aann i k z‖ ≤ (4 / s) * q (n i) :=
      hPulled i i k _ hz.1 hSelf
    have h_j : ‖Aref i j k z‖ ≤ (4 / s) * q (n j) :=
      hPulled i j k _ hz.2 (hGap i j z hz).2.2
    rw [hExact i j z hz k]
    calc
      _ ≤ K * ‖Aref i j k z‖ + K * ‖Aann i k z‖ :=
        normalized_transition_row_norm K (le_max_right _ _) (hAnn i j z) _ _
      _ ≤ K * ((4 / s) * q (n j)) + K * ((4 / s) * q (n i)) :=
        add_le_add (mul_le_mul_of_nonneg_left h_j hK.le) (mul_le_mul_of_nonneg_left h_i hK.le)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hOsc (i j : I) (z w : E4) (hz : z ∈ D i j) (hw : w ∈ D i j) :
      ‖(hAnn i j z : Matrix2) - (hAnn i j w : Matrix2)‖ ≤
        (16 * K / s) * (q (n i) + q (n j)) * ‖z-w‖ := by
    let f := fun x => (hAnn i j x : Matrix2)
    obtain ⟨ho,hc,hd⟩ := hGeom i j
    have hf (x : E4) (hx : x ∈ D i j) : DifferentiableAt ℝ f x :=
      (hd.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have hL (x : E4) (hx : x ∈ D i j) : ‖fderiv ℝ f x‖ ≤ (16*K/s) * (q (n i) + q (n j)) := by
      refine (normalized_transition_fderiv_bound _ _ (hEstimate i j x hx)).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hf hL hc hw hz
  have hMove (i j : I) (z : E4) :
      rad (n j) • ((rad (n i) / rad (n j)) • z) = rad (n i) • z := by
    have he : rad (n j) * (rad (n i) / rad (n j)) = rad (n i) := by
      field_simp [(hr j).ne']
    rw [smul_smul,he]
  have hAnnOne (i : I) (z : E4) : hAnn i i z = 1 := hOne _ _
  have hAnnMul (i j k : I) (z : E4) :
      hAnn i j z * hAnn j k ((rad (n i) / rad (n j)) • z) = hAnn i k z := by
    change h i j (rad (n i) • z) * h j k (rad (n j) • ((rad (n i) / rad (n j)) • z)) =
      h i k (rad (n i) • z)
    rw [hMove,hMul]
  refine ⟨16*K,by positivity,hGeom,hGap,hExact,?_,hOsc,?_,hAnnOne,hAnnMul,?_⟩
  · intro i j z hz k
    apply (hEstimate i j z hz k).trans
    have hle : 4*K ≤ 16*K := by nlinarith [hK.le]
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hs).2 hle)
      (add_nonneg (hq₀ i) (hq₀ j))
  · intro ε hε
    let δ := ε * s / (32*K)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.1 hq).2 δ hδ)
    filter_upwards [eventually_ge_atTop N] with m hm
    intro i j hi hj z w hz hw
    apply (hOsc i j z w hz hw).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ (16*K/s) * (δ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hN _ (hm.trans hi)).le (hN _ (hm.trans hj)).le)
          (by positivity)
      _ = ε := by
        dsimp only [δ]
        field_simp [hs.ne',hK.ne']
        ring
  · intro i j z
    have hprod := (hAnnMul i j i z).trans (hAnnOne i z)
    exact eq_inv_of_mul_eq_one_right hprod


open Lean Meta Elab Tactic in
private def isNamedTransitionLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def isTransitionAttachment (anchor : Name) (target : Expr) : Bool :=
  isNamedTransitionLet anchor target &&
    (target.find? (isNamedTransitionLet `D)).isSome

open Lean Meta Elab Tactic in
private def containsTransitionAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isTransitionAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryTransitionSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isTransitionAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsTransitionAttachment anchor target then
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
          let leftUnchanged := !containsTransitionAttachment anchor args[0]!
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptType := if leftUnchanged then args[0]! else args[1]!
          unless ← isDefEq keptType (← inferType kept) do
            throwError "An unchanged conjunct differs from its original proof"
          let keepName :=
            if isNamedTransitionLet `rad keptType && (keptType.find? (isNamedTransitionLet `invEnergy)).isSome then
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
elab "carry_prior_to_normalized_transitions" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryTransitionSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo



private theorem attach_the_same_normalized_transitions
    (h : OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges.ExpectedActualObservedCountableConnectionKeepsItsSameSmallNormalizedInfinityPatches) :
    ExpectedSameActualNormalizedInfinityTransitions := by
  carry_prior_to_normalized_transitions h at rad
  intro rad patch punctured scale center W P Q Wphys Flate physicalGauge physicalA physicalF
    hlate Jphys actualFphys originalDensity Eann αbound qbound μW Pann Aann Jann
  obtain ⟨hEnergy₀, hEnergyTend, hBoundTend, hSize, hJet, hP, hQ, hPQ, hOpen, hCover, hExterior,
    hSmoothU, hSourceRow, hCurvature, hBall, hSmoothA, hClassical, hIntegral,
    hSmoothTransition, hIdentity, hComposition, hTransitionRow, hCurvatureTransition⟩ := hPreviousTail
  refine ⟨hEnergy₀, hEnergyTend, hBoundTend, hSize, hJet, hP, hQ, hPQ, hOpen, hCover, hExterior,
    hSmoothU, hSourceRow, hCurvature, hBall, hSmoothA, hClassical, hIntegral, hSmoothTransition,
    hIdentity, hComposition, hTransitionRow, hCurvatureTransition, ?_⟩
  intro D hAnn Aref
  have hRpos : 0 < R := by assumption
  have hspos : 0 < s := by assumption
  let ann := fun m : ℕ => {y : E4 | rad m / 4 < ‖y‖ ∧ ‖y‖ < 2 * rad m}
  obtain ⟨_,_,_,_,_,hDis,hClosed,_,_,_,_,_⟩ := hShell
  have hInside (i : Late) : Wphys i ⊆ ann i.1.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ClosedBall := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1) hx)
    exact hClosed i.1.1 i.2.1 i.2.2 ⟨x, hx', (hP i x).symm⟩
  have hP' (i : Late) (x : E4) : P i x = rad i.1.1 • (i.2.1 + s • x) := hP i x
  exact assemble_same_normalized_transitions (fun (i : Late) => i.1.1) (fun i => i.2.1)
    R s hRpos hspos W (convex_ball _ _) ⟨0, Metric.mem_ball_self (by norm_num)⟩
    P Q ann Alate hlate qbound hBoundTend hP' hQ hOpen hInside hDis
    (fun i k x hx => (hSize i k x hx).1) hSmoothTransition hTransitionRow hIdentity hComposition


theorem the_same_smooth_infinity_patch_gauges_control_their_actual_normalized_transitions : ExpectedSameActualNormalizedInfinityTransitions :=
  attach_the_same_normalized_transitions KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges.the_actual_observed_countable_connection_keeps_its_same_small_normalized_infinity_patches

end KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesControlTheirActualNormalizedTransitions

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
