import KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeExtendsItsActualExteriorClutch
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeGluesItsActualFullTrace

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

def ExpectedActualFullTraceGlueOfSmallAnnularGauge : Prop :=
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
                                                   (∀ j i, size₆ (dTangential l j i) ε)) ∧
                                                 ∃ (cutoff : ℝ → ℝ) (unitRead : E4 → S),
                                                   let fill := fun l i (x : E4) =>
                                                     cutoff (‖x‖ / rcut l) •
                                                       ((rcut l / ‖x‖) • tangentialTrace l i (unitRead x) +
                                                         (unitRead x).1 i • normalTrace l (unitRead x))
                                                   let fillJet := fun l j i => derivativeRow (fill l i) j
                                                   let fillCurvature := fun l x i j =>
                                                     curvatureRow (fun k => fill l k x) (fun q k => fillJet l q k x) i j
                                                   let innerVolume := fun l =>
                                                     (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (rcut l))
                                                   let sizeAt := fun l (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) =>
                                                     MemLp f p (innerVolume l) ∧ (eLpNorm f p (innerVolume l)).toReal ≤ ε
                                                   cutoff = (fun t => Real.smoothTransition (4 * (t - 1 / 2))) ∧
                                                   ContDiff ℝ ∞ cutoff ∧
                                                   (∀ t, 0 ≤ cutoff t ∧ cutoff t ≤ 1) ∧
                                                   (∀ t ≤ (1 / 2 : ℝ), cutoff t = 0) ∧
                                                   (∀ t ≥ (3 / 4 : ℝ), cutoff t = 1) ∧
                                                   (∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x) ∧
                                                   (∀ l, NGlue ≤ l →
                                                     (∀ i, ContDiff ℝ ∞ (fill l i) ∧
                                                       ∀ x, ‖x‖ ≤ rcut l / 2 → fill l i x = 0) ∧
                                                     (∀ i θ, fill l i (cutPoint l θ) = coeffTrace l i θ)) ∧
                                                   (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                     (∀ i, sizeAt l (fill l i) 2 ε ∧ sizeAt l (fill l i) 4 ε) ∧
                                                     (∀ j i, sizeAt l (fillJet l j i) 2 ε) ∧
                                                     (∀ i j, sizeAt l (fun x => fillCurvature l x i j) 2 ε)) ∧
                                                   ∃ (gap : ℕ → ℝ) (radiusExt : ℕ → ℝ → ℝ)
                                                     (outerField : ℕ → Fin 4 → E4 → V),
                                                     let Pout := {x : E4 | x ≠ 0}
                                                     let outsideGauge := fun l (x : E4) =>
                                                       gauge l ((radiusExt l ‖x‖) • (unitRead x).1)
                                                     let outsideMatrix := fun l x => (outsideGauge l x : Matrix2)
                                                     let outsideJet := fun l j k => derivativeRow (outerField l k) j
                                                     let outsideF := fun l x i j =>
                                                       curvatureRow (fun k => outerField l k x) (fun q k => outsideJet l q k x) i j
                                                     (∀ l, NGlue ≤ l →
                                                       0 < gap l ∧ (9 / 16 : ℝ) < rcut l - 2 * gap l ∧
                                                       rcut l + 2 * gap l < (15 / 16 : ℝ) ∧
                                                       ContDiff ℝ ∞ (radiusExt l) ∧
                                                       (∀ t, (9 / 16 : ℝ) < radiusExt l t ∧ radiusExt l t < 15 / 16) ∧
                                                       (∀ t, |t - rcut l| < gap l → radiusExt l t = t) ∧
                                                       (∀ t, rcut l + 2 * gap l ≤ t → radiusExt l t = rcut l) ∧
                                                       ContDiffOn ℝ ∞ (outsideMatrix l) Pout ∧
                                                       (∀ x ∈ Pout, |‖x‖ - rcut l| < gap l →
                                                         outsideGauge l x = gauge l x) ∧
                                                       (∀ (θ : S) t, rcut l + 2 * gap l ≤ t →
                                                         outsideGauge l (t • θ.1) = clutchRead l θ) ∧
                                                       (∀ i, ContDiffOn ℝ ∞ (outerField l i) Pout) ∧
                                                       (∀ i x, x ∈ Pout → |‖x‖ - rcut l| < gap l →
                                                         outerField l i x = aAnn l i x) ∧
                                                       (∀ i x, x ∈ Pout →
                                                         derivativeRow (outsideMatrix l) i x =
                                                           overlapRelativeRow (outsideMatrix l) (outerField l) (nativeA l) i x) ∧
                                                       (∀ x ∈ Pout,
                                                         (∀ i j, outsideF l x i j = actualAd (outsideGauge l x) (nativeF l x i j)) ∧
                                                         (∀ q : Fin 6,
                                                           outsideF l x (pairFirst q) (pairSecond q) +
                                                           outsideF l x (pairFirst (complementaryPair q))
                                                             (pairSecond (complementaryPair q)) = 0) ∧
                                                         coordinateTwoSquare (outsideF l x) =
                                                           (baseRad (k l)) ^ 4 * originalDensity (baseRad (k l) • x))) ∧
                                                     (let physicalScale := fun l => baseRad (k l)
                                                      let physicalCut := fun l => physicalScale l * rcut l
                                                      let coordinate := fun l (x : E4) => (physicalScale l)⁻¹ • x
                                                      let joined := fun l i (x : E4) => (physicalScale l)⁻¹ •
                                                        (if ‖x‖ ≤ physicalCut l then fill l i (coordinate l x)
                                                          else outerField l i (coordinate l x))
                                                      let joinedJet := fun l j i (x : E4) => ((physicalScale l)⁻¹) ^ 2 •
                                                        (if ‖x‖ ≤ physicalCut l then fillJet l j i (coordinate l x)
                                                          else outsideJet l j i (coordinate l x))
                                                      let joinedF := fun l x i j =>
                                                        curvatureRow (fun p => joined l p x) (fun q p => joinedJet l q p x) i j
                                                      let joinedPlus := fun l (q : Fin 6) x =>
                                                        joinedF l x (pairFirst q) (pairSecond q) +
                                                          joinedF l x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
                                                      Tendsto physicalCut atTop (𝓝 0) ∧
                                                      (∀ l, NGlue ≤ l → 0 < physicalCut l) ∧
                                                      (∀ l, NGlue ≤ l → ∀ i x, ‖x‖ = physicalCut l →
                                                        fill l i (coordinate l x) = outerField l i (coordinate l x)) ∧
                                                      (∀ l, NGlue ≤ l → ∀ Rb : ℝ, 0 < Rb →
                                                        let Kb := Metric.closedBall (0 : E4) Rb
                                                        let Ob := Metric.ball (0 : E4) Rb
                                                        let μb := (volume : Measure E4).restrict Kb
                                                        OriginalNativeAffineWeakRows Kb Ob (joined l) (joinedJet l) ∧
                                                        (∀ i, MemLp (joined l i) 4 μb) ∧
                                                        (∀ i j, MemLp (fun x => joinedF l x i j) 2 μb) ∧
                                                        Integrable (fun x => coordinateTwoSquare (joinedF l x)) μb) ∧
                                                      (∀ l, NGlue ≤ l → ∀ x, physicalCut l < ‖x‖ →
                                                        (∀ i j, joinedF l x i j = actualAd (outsideGauge l (coordinate l x)) (Gv i j x)) ∧
                                                        (∀ q, joinedPlus l q x = 0) ∧ coordinateTwoSquare (joinedF l x) = originalDensity x) ∧
                                                      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l →
                                                        (∫ x in Metric.closedBall (0 : E4) (physicalCut l),
                                                          coordinateTwoSquare (joinedF l x) ∂(volume : Measure E4)) ≤ ε ∧
                                                        ∀ q, MemLp (joinedPlus l q) 2 (volume : Measure E4) ∧
                                                          (eLpNorm (joinedPlus l q) 2 (volume : Measure E4)).toReal ≤ ε))))))))) ∧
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

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open scoped NNReal Pointwise

open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

private def seamPiece {Y : Type} (r : ℝ) (a b : E4 → Y) (x : E4) : Y :=
  if ‖x‖ ≤ r then a x else b x

private theorem seam_smooth_compact_lipschitz {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E4 → Y} (hF : ContDiff ℝ ∞ f) (hC : HasCompactSupport f) :
    ∃ M : ℝ≥0, LipschitzWith M f := by
  have hc : Continuous (fderiv ℝ f) := hF.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ f) :=
    hC.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  refine ⟨⟨max M 0, le_max_right _ _⟩, lipschitzWith_iff_dist_le_mul.2 ?_⟩
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hF.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => (hM z).trans (le_max_left _ _)) (Set.mem_univ y) (Set.mem_univ x)

/-- Agreement on the actual sphere controls every chord, using its
intersection with that sphere for endpoints on different sides. -/
private theorem seam_lipschitz {Y : Type} [MetricSpace Y] (r : ℝ) (a b : E4 → Y)
    (M : ℝ≥0) (ha : LipschitzWith M a) (hb : LipschitzWith M b)
    (hEq : ∀ x : E4, ‖x‖ = r → a x = b x) : LipschitzWith M (seamPiece r a b) := by
  apply lipschitzWith_iff_dist_le_mul.2
  have hAcross (x y : E4) (hx : ‖x‖ ≤ r) (hy : r < ‖y‖) :
      dist (seamPiece r a b x) (seamPiece r a b y) ≤ M * dist x y := by
    let γ : ℝ → E4 := fun t => x + t • (y - x)
    have hγ : Continuous (fun t => ‖γ t‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hγ₀ : γ 0 = x := by simp [γ]
    have hγ₁ : γ 1 = y := by dsimp [γ]; simp only [one_smul]; abel
    have hr : r ∈ Icc (‖γ 0‖) (‖γ 1‖) := by
      rw [hγ₀, hγ₁]
      exact ⟨hx, hy.le⟩
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hγ.continuousOn hr
    simp only [seamPiece, ite_eq_left hx, ite_eq_right hy.not_ge]
    calc
      dist (a x) (b y) ≤ dist (a x) (a (γ t)) + dist (a (γ t)) (b y) := dist_triangle _ _ _
      _ ≤ M * dist x (γ t) + M * dist (γ t) y :=
        add_le_add (ha.dist_le_mul x (γ t)) (by
          rw [hEq (γ t) ht]
          exact hb.dist_le_mul (γ t) y)
      _ = _ := by
        rw [show dist x (γ t) = t * dist x y by
          rw [dist_comm x (γ t), dist_eq_norm, dist_comm x y, dist_eq_norm]
          change ‖x + t • (y - x) - x‖ = t * ‖y - x‖
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀],
          show dist (γ t) y = (1 - t) * dist x y by
          rw [dist_eq_norm, dist_comm x y, dist_eq_norm]
          change ‖x + t • (y - x) - y‖ = _ 
          rw [show x + t • (y - x) - y = (t - 1) • (y - x) by
            rw [sub_smul, one_smul]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht₁), neg_sub]]
        ring
  intro x y
  by_cases hx : ‖x‖ ≤ r <;> by_cases hy : ‖y‖ ≤ r
  · simpa only [seamPiece, ite_eq_left hx, ite_eq_left hy] using ha.dist_le_mul x y
  · exact hAcross x y hx (lt_of_not_ge hy)
  · exact (dist_comm _ _).le.trans ((hAcross y x hy (lt_of_not_ge hx)).trans_eq
      (congrArg (fun d : ℝ => (M : ℝ) * d) (dist_comm y x)))
  · simpa only [seamPiece, ite_eq_right hx, ite_eq_right hy] using hb.dist_le_mul x y

/-- Directional integration by parts for a compactly supported Lipschitz
coefficient, with the actual almost everywhere derivative. -/
private theorem seam_integral_derivative_zero {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {F D : E4 → Y} {M : ℝ≥0}
    (hF : LipschitzWith M F) (hFC : HasCompactSupport F) (e : E4)
    (hD : ∀ᵐ x ∂(volume : Measure E4), HasDerivAt (fun t : ℝ => F (x + t • e)) (D x) 0) :
    (∫ x : E4, D x ∂(volume : Measure E4)) = 0 := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k => by positivity
  have ht_le : ∀ k, t k ≤ 1 := fun k => div_le_one_of_le₀ (by linarith) (by positivity)
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G : ℕ → E4 → Y := fun k x => (t k)⁻¹ • (F (x + t k • e) - F x)
  have hF_int : Integrable F (volume : Measure E4) := hF.continuous.integrable_of_hasCompactSupport hFC
  have hG_int_zero : ∀ k, (∫ x : E4, G k x ∂(volume : Measure E4)) = 0 := by
    intro k
    have hshift : Integrable (fun x : E4 => F (x + t k • e)) (volume : Measure E4) :=
      hF_int.comp_add_right (t k • e)
    dsimp only [G]
    rw [integral_smul, integral_sub hshift hF_int, integral_add_right_eq_self F (t k • e),
      sub_self, smul_zero]
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) (volume : Measure E4) := fun k =>
    (((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).const_smul
      (t k)⁻¹).aestronglyMeasurable
  have hG_lim : ∀ᵐ x ∂(volume : Measure E4), Tendsto (fun k => G k x) atTop (𝓝 (D x)) := by
    filter_upwards [hD] with x hx
    have ht_nhdsNE : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (Eventually.of_forall fun k => (ht_pos k).ne')
    have hcomp := hx.tendsto_slope_zero.comp ht_nhdsNE
    refine hcomp.congr fun k => ?_
    dsimp only [G]
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero]
  let S : Set E4 := tsupport F + Metric.closedBall (0 : E4) ‖e‖
  have hS_comp : IsCompact S := IsCompact.add hFC (isCompact_closedBall (0 : E4) ‖e‖)
  let bound : E4 → ℝ := S.indicator (fun _ => (M : ℝ) * ‖e‖)
  have hbound_int : Integrable bound (volume : Measure E4) :=
    (integrable_indicator_iff hS_comp.isClosed.measurableSet).mpr
      (integrableOn_const (hs := hS_comp.measure_lt_top.ne))
  have hG_bound : ∀ k, ∀ᵐ x ∂(volume : Measure E4), ‖G k x‖ ≤ bound x := by
    intro k
    refine Eventually.of_forall fun x => ?_
    by_cases hxS : x ∈ S
    · dsimp only [G, bound]
      rw [Set.indicator_of_mem hxS, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos k))]
      have hmvt : ‖F (x + t k • e) - F x‖ ≤ (M : ℝ) * ‖(x + t k • e) - x‖ := by
        simpa only [dist_eq_norm] using hF.dist_le_mul (x + t k • e) x
      have hdiff_norm : ‖(x + t k • e) - x‖ = t k * ‖e‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k)]
      rw [hdiff_norm] at hmvt
      have hmul := mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr (ht_pos k)).le
      have hsimp : (t k)⁻¹ * ((M : ℝ) * (t k * ‖e‖)) = (M : ℝ) * ‖e‖ := by
        field_simp [(ht_pos k).ne']
      rwa [hsimp] at hmul
    · have hx_not : x ∉ tsupport F := fun hxF =>
        hxS ⟨x, hxF, 0, Metric.mem_closedBall_self (norm_nonneg _), add_zero x⟩
      have hxt_not : x + t k • e ∉ tsupport F := by
        intro hxtF
        refine hxS ⟨x + t k • e, hxtF, -(t k • e), ?_, by abel⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ht_pos k)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht_le k) (norm_nonneg e)
      have hF1 : F x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      have hF2 : F (x + t k • e) = 0 := image_eq_zero_of_notMem_tsupport hxt_not
      dsimp only [G, bound]
      rw [hF1, hF2, sub_self, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg M.coe_nonneg (norm_nonneg _)) x
  have hlim := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bound hG_lim
  have hzero_lim : Tendsto (fun k => ∫ x : E4, G k x ∂(volume : Measure E4)) atTop (𝓝 0) := by
    simp_rw [hG_int_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero_lim

/-- Multiplying by a compact test extends the exterior representative
smoothly through the puncture, with exact agreement at and outside the cut. -/
private theorem seam_compact_exterior_test
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ) (hr : 0 < r) (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (b : E4 → Y)
    (hb : ContDiffOn ℝ ∞ b {x : E4 | x ≠ 0}) :
    ∃ F : E4 → Y, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      EqOn F (fun x => φ x • b x) {x : E4 | r ≤ ‖x‖} := by
  let P : Set E4 := {x : E4 | x ≠ 0}
  let K : Set E4 := tsupport φ ∩ {x : E4 | r ≤ ‖x‖}
  have hK : IsCompact K := hC.inter_right (isClosed_le continuous_const continuous_norm)
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  have hKP : K ⊆ P := by
    intro x hx h0
    have hh : r ≤ ‖x‖ := hx.2
    rw [h0, norm_zero] at hh
    exact hr.not_ge hh
  obtain ⟨χ, U, _, hKU, _, hχ, hχC, hχsupp, hχone⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K P hK hP hKP
  let F := fun x => χ x • (φ x • b x)
  have hFC : HasCompactSupport F :=
    hχC.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left χ (fun x => φ x • b x))
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, hFC, ?_⟩
  · intro x
    by_cases hx : x ∈ P
    · exact hχ.contDiffAt.smul (hφ.contDiffAt.smul (hb.contDiffAt (hP.mem_nhds hx)))
    · have hχ0 : x ∉ tsupport χ := fun hh => hx (hχsupp hh)
      have hEv : F =ᶠ[𝓝 x] (0 : E4 → Y) := by
        have ht : ∀ᶠ y in 𝓝 x, y ∈ (tsupport χ)ᶜ :=
          (isClosed_tsupport χ).isOpen_compl.mem_nhds hχ0
        filter_upwards [ht] with y hy
        change χ y • (φ y • b y) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : E4 → Y) x).congr_of_eventuallyEq hEv
  · intro x hx
    by_cases hS : x ∈ tsupport φ
    · have h1 := hχone x (hKU (show x ∈ K from ⟨hS, hx⟩))
      change χ x • (φ x • b x) = φ x • b x
      rw [h1, one_smul]
    · change χ x • (φ x • b x) = φ x • b x
      rw [image_eq_zero_of_notMem_tsupport hS, zero_smul, smul_zero]

private theorem seam_weighted_ibp
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (r Rb : ℝ) (hr : 0 < r) (a b : E4 → Y)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiffOn ℝ ∞ b {x : E4 | x ≠ 0})
    (hab : ∀ x, ‖x‖ = r → a x = b x)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ Metric.ball (0 : E4) Rb) (i : Fin 4)
    (hValue : MemLp (seamPiece r a b) 2 ((volume : Measure E4).restrict (Metric.closedBall 0 Rb)))
    (hJet : MemLp (seamPiece r (derivativeRow a i) (derivativeRow b i)) 2
      ((volume : Measure E4).restrict (Metric.closedBall 0 Rb))) :
    let ν := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) Rb)
    (∫ x, φ x • seamPiece r (derivativeRow a i) (derivativeRow b i) x ∂ν) =
      -(∫ x, derivativeRow φ i x • seamPiece r a b x ∂ν) := by
  intro ν
  let e := S4StereographicMetric.basis i
  let A := fun x => φ x • a x
  obtain ⟨B, hB, hBC, hBEq⟩ := seam_compact_exterior_test r hr φ hφ hφc b hb
  have hA : ContDiff ℝ ∞ A := hφ.smul ha
  have hAC : HasCompactSupport A :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left φ a)
  obtain ⟨M₁, hM₁⟩ := seam_smooth_compact_lipschitz hA hAC
  obtain ⟨M₂, hM₂⟩ := seam_smooth_compact_lipschitz hB hBC
  have hEqAB (x : E4) (hx : ‖x‖ = r) : A x = B x := by
    rw [hBEq (show r ≤ ‖x‖ from hx.ge)]
    exact congrArg (φ x • ·) (hab x hx)
  let F := seamPiece r A B
  have hF : LipschitzWith (max M₁ M₂) F :=
    seam_lipschitz r A B (max M₁ M₂) (hM₁.weaken (le_max_left _ _))
      (hM₂.weaken (le_max_right _ _)) hEqAB
  have hFC : HasCompactSupport F := by
    apply (hAC.union hBC).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport A).union (isClosed_tsupport B))
    intro x hx
    by_contra h
    have hA0 : A x = 0 := image_eq_zero_of_notMem_tsupport (fun k => h (Or.inl k))
    have hB0 : B x = 0 := image_eq_zero_of_notMem_tsupport (fun k => h (Or.inr k))
    exact hx (by simp [F, seamPiece, hA0, hB0])
  let g := fun x => φ x • seamPiece r (derivativeRow a i) (derivativeRow b i) x
  let h := fun x => derivativeRow φ i x • seamPiece r a b x
  have hNe : ∀ᵐ x : E4 ∂(volume : Measure E4), ‖x‖ ≠ r := by
    apply ae_iff.2
    have he : {x : E4 | ¬ ‖x‖ ≠ r} = Metric.sphere (0 : E4) r := by
      ext x
      simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_zero_right]
    rw [he]
    exact Measure.addHaar_sphere (volume : Measure E4) (0 : E4) r
  have hAlong (x : E4) : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e
    simpa only [one_smul] using h1.const_add x
  have hCL (x : E4) : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by simp) x).hasFDerivAt
  have hFdiv : ∀ᵐ x ∂(volume : Measure E4),
      HasDerivAt (fun t : ℝ => F (x + t • e)) (g x + h x) 0 := by
    filter_upwards [hNe] with x hnx
    rcases lt_or_gt_of_ne hnx with hlt | hgt
    · have hN : ∀ᶠ y in 𝓝 x, ‖y‖ < r :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      have hf : F =ᶠ[𝓝 x] A := hN.mono fun y hy => ite_eq_left hy.le
      have hAder := (hCL x).smul (𝕜' := ℝ) ((ha.differentiable (by simp) x).hasFDerivAt)
      have hAd : HasFDerivAt F _ x := hAder.congr_of_eventuallyEq hf
      have hCL0 : HasFDerivAt F
          (φ x • fderiv ℝ a x + (fderiv ℝ φ x).smulRight (a x)) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hAd
      have hxD := hCL0.comp_hasDerivAt 0 (hAlong x)
      change HasDerivAt (fun t : ℝ => F (x + t • e)) _ 0 at hxD
      simpa only [g, h, seamPiece, ite_eq_left hlt.le, derivativeRow, e, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply, add_comm] using hxD
    · have hN : ∀ᶠ y in 𝓝 x, r < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      have hf : F =ᶠ[𝓝 x] fun y => φ y • b y := by
        filter_upwards [hN] with y hy
        exact (ite_eq_right hy.not_ge).trans (hBEq hy.le)
      have hP : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
      have hNonzero : x ≠ 0 := by
        intro h0
        exact (hr.trans hgt).ne' (by simp [h0])
      have hBder := (hCL x).smul (𝕜' := ℝ)
        ((hb.contDiffAt (hP.mem_nhds hNonzero)).differentiableAt (by simp)).hasFDerivAt
      have hBd : HasFDerivAt F _ x := hBder.congr_of_eventuallyEq hf
      have hCL0 : HasFDerivAt F
          (φ x • fderiv ℝ b x + (fderiv ℝ φ x).smulRight (b x)) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hBd
      have hxD := hCL0.comp_hasDerivAt 0 (hAlong x)
      change HasDerivAt (fun t : ℝ => F (x + t • e)) _ 0 at hxD
      simpa only [g, h, seamPiece, ite_eq_right hgt.not_ge, derivativeRow, e, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply, add_comm] using hxD
  have hz := seam_integral_derivative_zero hF hFC e hFdiv
  have hGzero : ∀ x ∉ Metric.closedBall (0 : E4) Rb, g x = 0 := fun x hx => by
    change φ x • _ = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h0 => hx (Metric.ball_subset_closedBall (hSupp h0))), zero_smul]
  have hHs : tsupport (derivativeRow φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ e
  have hHzero : ∀ x ∉ Metric.closedBall (0 : E4) Rb, h x = 0 := fun x hx => by
    change derivativeRow φ i x • _ = 0
    rw [image_eq_zero_of_notMem_tsupport
      (fun h0 => hx (Metric.ball_subset_closedBall (hSupp (hHs h0)))), zero_smul]
  obtain ⟨C₁, hC₁⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hDφ : Continuous (derivativeRow φ i) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφc : HasCompactSupport (derivativeRow φ i) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hHs
  obtain ⟨C₂, hC₂⟩ := hDφc.exists_bound_of_continuous hDφ
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : E4) Rb).measure_lt_top⟩
  have hg : Integrable g ν := (hJet.integrable (by norm_num)).bdd_smul C₁
    hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC₁)
  have hh : Integrable h ν := (hValue.integrable (by norm_num)).bdd_smul C₂
    hDφ.aestronglyMeasurable (Eventually.of_forall hC₂)
  have hZero (x : E4) (hx : x ∉ Metric.closedBall (0 : E4) Rb) : g x + h x = 0 := by
    rw [hGzero x hx, hHzero x hx, zero_add]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero, integral_add hg hh] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem seam_memLp_compact {Y : Type} [NormedAddCommGroup Y]
    (K : Set E4) (hK : IsCompact K) (a : E4 → Y) (ha : ContinuousOn a K) (p : ℝ≥0∞) :
    MemLp a p ((volume : Measure E4).restrict K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ha
  refine MemLp.of_bound (ha.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet) M ?_
  exact (ae_restrict_mem (μ := (volume : Measure E4)) hK.isClosed.measurableSet).mono hM

/-- The two actual branches are bounded on each fixed physical ball. -/
private theorem seam_memLp_local {Y : Type} [NormedAddCommGroup Y] (r Rb : ℝ)
    (hr : 0 < r) (a b : E4 → Y) (ha : Continuous a)
    (hb : ContinuousOn b {x : E4 | x ≠ 0}) (p : ℝ≥0∞) :
    MemLp (seamPiece r a b) p ((volume : Measure E4).restrict (Metric.closedBall (0 : E4) Rb)) := by
  classical
  let K := Metric.closedBall (0 : E4) Rb
  let I : Set E4 := {x | ‖x‖ ≤ r}
  let E : Set E4 := {x | r ≤ ‖x‖}
  have hI : MeasurableSet I := (isClosed_le continuous_norm continuous_const).measurableSet
  have hK : IsCompact K := isCompact_closedBall _ _
  have hE : IsCompact (E ∩ K) := by
    rw [inter_comm]
    exact hK.inter_right (isClosed_le continuous_const continuous_norm)
  have hNE : E ∩ K ⊆ {x : E4 | x ≠ 0} := by
    intro x hx h0
    have hle : r ≤ ‖x‖ := hx.1
    rw [h0, norm_zero] at hle
    exact hr.not_ge hle
  have hInner : MemLp a p (((volume : Measure E4).restrict K).restrict I) :=
    (seam_memLp_compact K hK a ha.continuousOn p).mono_measure Measure.restrict_le_self
  have hOuter : MemLp b p (((volume : Measure E4).restrict K).restrict Iᶜ) := by
    rw [Measure.restrict_restrict hI.compl]
    have hSub : Iᶜ ∩ K ⊆ E ∩ K := by
      intro x hx
      have hn : ¬ ‖x‖ ≤ r := hx.1
      exact ⟨(lt_of_not_ge hn).le, hx.2⟩
    exact (seam_memLp_compact (E ∩ K) hE b (hb.mono hNE) p).mono_measure
      (Measure.restrict_mono hSub le_rfl)
  exact MemLp.piecewise hI hInner hOuter

private def seamDilation (s : ℝ) : E4 →L[ℝ] E4 :=
  s • ContinuousLinearMap.id ℝ E4

private theorem seam_scaled_derivative (s : ℝ) (a : E4 → V) (x : E4)
    (ha : DifferentiableAt ℝ a (s • x)) (i : Fin 4) :
    derivativeRow (fun y : E4 => s • a (s • y)) i x =
      s ^ 2 • derivativeRow a i (s • x) := by
  have h := ((ha.hasFDerivAt.comp x (seamDilation s).hasFDerivAt).const_smul s).fderiv
  change fderiv ℝ (fun y : E4 => s • a (s • y)) x =
    s • (fderiv ℝ a (s • x)).comp (seamDilation s) at h
  change fderiv ℝ (fun y : E4 => s • a (s • y)) x (S4StereographicMetric.basis i) =
    s ^ 2 • fderiv ℝ a (s • x) (S4StereographicMetric.basis i)
  rw [h]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, seamDilation,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two]

/-- The exact physical seam inherits the given coordinate trace at its
physical radius. The same sphere read is used on both sides. -/
private theorem seam_physical_trace
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (fill outer c : Fin 4 → E4 → V)
    (hFill : ∀ k (θ : Metric.sphere (0 : E4) 1), fill k (r • θ.1) = c k (r • θ.1))
    (hOuter : ∀ k y, ‖y‖ = r → outer k y = c k y) :
    ∀ k x, ‖x‖ = s * r → fill k (s⁻¹ • x) = outer k (s⁻¹ • x) := by
  intro k x hx
  let y := s⁻¹ • x
  have hy : ‖y‖ = r := by
    rw [show ‖y‖ = s⁻¹ * ‖x‖ by
      simp only [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]]
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hUnit : ‖r⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hy, inv_mul_cancel₀ hr.ne']
  let θ : Metric.sphere (0 : E4) 1 :=
    ⟨r⁻¹ • y, by simpa only [Metric.mem_sphere, dist_zero_right] using hUnit⟩
  have hScale : r • θ.1 = y := by
    change r • (r⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hFill' := hFill k θ
  rw [hScale] at hFill'
  exact hFill'.trans (hOuter k y hy).symm

open private affine_curvature_scale from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

private theorem seam_curvature_branch (r s : ℝ) (a b : Fin 4 → E4 → V)
    (x : E4) (i j : Fin 4) :
    curvatureRow (fun k => s • seamPiece r (a k) (b k) x)
      (fun l k => s ^ 2 • seamPiece r (derivativeRow (a k) l) (derivativeRow (b k) l) x) i j =
    s ^ 2 • seamPiece r
      (fun y => curvatureRow (fun k => a k y) (fun l k => derivativeRow (a k) l y) i j)
      (fun y => curvatureRow (fun k => b k y) (fun l k => derivativeRow (b k) l y) i j) x := by
  rw [affine_curvature_scale]
  by_cases hx : ‖x‖ ≤ r <;> simp [seamPiece, hx]

open private affineHomeomorph map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem seam_critical_curvature_rescale
    (s r : ℝ) (hs : 0 < s) (F : E4 → V)
    (hF : MemLp F 2 ((volume : Measure E4).restrict (Metric.closedBall (0 : E4) r))) :
    let μr := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) r)
    let μs := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (s * r))
    let G := fun x : E4 => (s⁻¹) ^ 2 • F (s⁻¹ • x)
    MemLp G 2 μs ∧ eLpNorm G 2 μs = eLpNorm F 2 μr := by
  intro μr μs G
  let ψ : E4 → E4 := fun x => s⁻¹ • x
  let C : ℝ≥0∞ := ENNReal.ofReal (s ^ 4)
  have hC : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hEmb : MeasurableEmbedding ψ := by
    exact (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')).measurableEmbedding
  have hPre : ψ ⁻¹' Metric.closedBall (0 : E4) r = Metric.closedBall (0 : E4) (s * r) := by
    ext x
    change s⁻¹ • x ∈ Metric.closedBall (0 : E4) r ↔ x ∈ Metric.closedBall (0 : E4) (s * r)
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    simpa only [mul_comm s⁻¹, ← div_eq_mul_inv, mul_comm r s] using
      (div_le_iff₀ hs : ‖x‖ / s ≤ r ↔ ‖x‖ ≤ r * s)
  have hMapAll : Measure.map ψ (volume : Measure E4) = C • volume := by
    have h := map_affine_volume (0 : E4) s⁻¹ (inv_pos.mpr hs)
    simpa only [zero_add, inv_pow, inv_inv] using h
  have hMap : MeasurePreserving ψ μs (C • μr) := by
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map ψ ((volume : Measure E4).restrict (Metric.closedBall 0 (s * r))) = _
    rw [← hPre, ← hEmb.restrict_map, hMapAll, Measure.restrict_smul]
  have hWeighted : MemLp F 2 (C • μr) := hF.smul_measure ENNReal.ofReal_ne_top
  have hLp : MemLp G 2 μs :=
    (hWeighted.comp_measurePreserving hMap).const_smul (s⁻¹ ^ 2 : ℝ)
  refine ⟨hLp, ?_⟩
  have hScale := eLpNorm_const_smul (s⁻¹ ^ 2) (F ∘ ψ) 2 μs
  change eLpNorm G 2 μs = ‖s⁻¹ ^ 2‖ₑ * eLpNorm (F ∘ ψ) 2 μs at hScale
  rw [hScale, eLpNorm_comp_measurePreserving hWeighted.aestronglyMeasurable hMap,
    eLpNorm_smul_measure_of_ne_zero hC, smul_eq_mul]
  have hRoot : C ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal (s ^ 2) := by
    have hExp : (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by norm_num
    have hC' : C = (ENNReal.ofReal (s ^ 2)) ^ (2 : ℕ) := by
      rw [← ENNReal.ofReal_pow (sq_nonneg s), ← pow_mul]
    rw [hExp, hC']
    exact ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) _
  have hNorm : ‖s⁻¹ ^ 2‖ₑ = (ENNReal.ofReal (s ^ 2))⁻¹ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), inv_pow,
      ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero hs.ne')]
  rw [hRoot, hNorm, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hs.ne'))
      ENNReal.ofReal_ne_top, one_mul]

private theorem seam_memLp_norm_sq {Y : Type} [NormedAddCommGroup Y]
    {μ : Measure E4} {F : E4 → Y} (hF : MemLp F 2 μ) :
    Integrable (fun x => ‖F x‖ ^ 2) μ ∧
    (∫ x, ‖F x‖ ^ 2 ∂μ) = (eLpNorm F 2 μ).toReal ^ 2 := by
  have hInt := hF.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hi : Integrable (fun x => ‖F x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hInt
  let E : ℝ := ∫ x, ‖F x‖ ^ 2 ∂μ
  have hE : 0 ≤ E := integral_nonneg fun x => sq_nonneg ‖F x‖
  have hRaw : eLpNorm F 2 μ = ENNReal.ofReal (E ^ ((2 : ℝ)⁻¹)) := by
    have he := hF.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, E] using he
  have hEq : (eLpNorm F 2 μ).toReal = Real.sqrt E := by
    calc
      _ = (ENNReal.ofReal (E ^ ((2 : ℝ)⁻¹))).toReal := congrArg ENNReal.toReal hRaw
      _ = E ^ ((2 : ℝ)⁻¹) := ENNReal.toReal_ofReal (Real.rpow_nonneg hE _)
      _ = Real.sqrt E := by rw [Real.sqrt_eq_rpow, one_div]
  exact ⟨hi, (Real.sq_sqrt hE).symm.trans (congrArg (fun a : ℝ => a ^ 2) hEq.symm)⟩

private theorem seam_inside_energy_bound {μ : Measure E4}
    (F : E4 → Fin 4 → Fin 4 → V) (η : ℝ) (_hη : 0 ≤ η)
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 μ)
    (hNorm : ∀ i j, (eLpNorm (fun x => F x i j) 2 μ).toReal ≤ η) :
    Integrable (fun x => coordinateTwoSquare (F x)) μ ∧
    (∫ x, coordinateTwoSquare (F x) ∂μ) ≤ 8 * η ^ 2 := by
  have hI (i j : Fin 4) := (seam_memLp_norm_sq (hF i j)).1
  have hIx (i : Fin 4) : Integrable (fun x => ∑ j, ‖F x i j‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hI i j)
  have hT : Integrable (fun x => ∑ i, ∑ j, ‖F x i j‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hIx i)
  refine ⟨hT.const_mul _, ?_⟩
  have hj (i j : Fin 4) : (∫ x, ‖F x i j‖ ^ 2 ∂μ) ≤ η ^ 2 := by
    rw [(seam_memLp_norm_sq (hF i j)).2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hNorm i j) _
  simp only [coordinateTwoSquare, integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => hIx i)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hI _ j)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin 4, ∑ _ : Fin 4, η ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hj i j)
        (by norm_num)
    _ = _ := by simp; ring

private theorem seam_projected_error_from_inside
    (r : ℝ) (F : E4 → Fin 4 → Fin 4 → V) (η : ℝ) (_hη : 0 ≤ η)
    (hGate : ∀ i j, MemLp (fun x => F x i j) 2
      ((volume : Measure E4).restrict (Metric.closedBall (0 : E4) r)))
    (hNorm : ∀ i j, (eLpNorm (fun x => F x i j) 2
      ((volume : Measure E4).restrict (Metric.closedBall (0 : E4) r))).toReal ≤ η)
    (hOutside : ∀ x, r < ‖x‖ → ∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
      F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) :
    ∀ q : Fin 6,
      let ξ := fun x => F x (pairFirst q) (pairSecond q) +
        F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
      MemLp ξ 2 (volume : Measure E4) ∧ (eLpNorm ξ 2 (volume : Measure E4)).toReal ≤ 2 * η := by
  intro q ξ
  let K := Metric.closedBall (0 : E4) r
  let ν := (volume : Measure E4).restrict K
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hf := hGate (pairFirst q) (pairSecond q)
  have hg := hGate (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
  have hLp : MemLp ξ 2 ν := hf.add hg
  have he : K.indicator ξ = ξ := by
    funext x
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx ξ
    · have hx' : r < ‖x‖ := lt_of_not_ge
        (fun hh => hx (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hh))
      rw [Set.indicator_of_notMem hx]
      exact (hOutside x hx' q).symm
  have hLpV := (memLp_indicator_iff_restrict hK).2 hLp
  rw [he] at hLpV
  refine ⟨hLpV, ?_⟩
  have hRestrict : eLpNorm ξ 2 (volume : Measure E4) = eLpNorm ξ 2 ν := by
    calc
      _ = eLpNorm (K.indicator ξ) 2 (volume : Measure E4) :=
        congrArg (fun f : E4 → V => eLpNorm f 2 (volume : Measure E4)) he.symm
      _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hK
  rw [hRestrict]
  have htri := eLpNorm_add_le (μ := ν)
    (f := fun x => F x (pairFirst q) (pairSecond q))
    (g := fun x => F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)))
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩) htri
  rw [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at ht
  have hb := add_le_add (hNorm (pairFirst q) (pairSecond q))
    (hNorm (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)))
  rw [← two_mul] at hb
  exact ht.trans hb



private theorem seam_tail_from_inside
    (Ntail : ℕ) (cut : ℕ → ℝ) (F : ℕ → E4 → Fin 4 → Fin 4 → V)
    (hSmall : ∀ η : ℝ, 0 < η → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
      let μs := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (cut n))
      ∀ i j, MemLp (fun x => F n x i j) 2 μs ∧ (eLpNorm (fun x => F n x i j) 2 μs).toReal ≤ η)
    (hOutside : ∀ n, Ntail ≤ n → ∀ x, cut n < ‖x‖ → ∀ q : Fin 6,
      F n x (pairFirst q) (pairSecond q) +
        F n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
      (∫ x in Metric.closedBall (0 : E4) (cut n),
        coordinateTwoSquare (F n x) ∂(volume : Measure E4)) ≤ ε ∧
      ∀ q : Fin 6,
        let ξ := fun x => F n x (pairFirst q) (pairSecond q) +
          F n x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
        MemLp ξ 2 (volume : Measure E4) ∧ (eLpNorm ξ 2 (volume : Measure E4)).toReal ≤ ε := by
  intro ε hε
  let η := min (1 : ℝ) (ε / 8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
  have hEight : 8 * η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).1 hηε
  have hSquare : η ^ 2 ≤ η :=
    by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη.le
  obtain ⟨N, hN, hSmallN⟩ := hSmall η hη
  refine ⟨N, hN, fun n hn => ?_⟩
  have hMem (i j : Fin 4) := (hSmallN n hn i j).1
  have hNorm (i j : Fin 4) := (hSmallN n hn i j).2
  have hEnergy := (seam_inside_energy_bound (F n) η hη.le hMem hNorm).2
  refine ⟨hEnergy.trans ((mul_le_mul_of_nonneg_left hSquare (by norm_num : (0 : ℝ) ≤ 8)).trans
    hEight), ?_⟩
  intro q
  obtain ⟨hm, hb⟩ :=
    seam_projected_error_from_inside (cut n) (F n) η hη.le hMem hNorm (hOutside n (hN.trans hn)) q
  have hTwo : 2 * η ≤ 8 * η := mul_le_mul_of_nonneg_right (by norm_num) hη.le
  exact ⟨hm, hb.trans (hTwo.trans hEight)⟩

private def seamPhysicalValue (s r : ℝ) (fill outer : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  s⁻¹ • (if ‖x‖ ≤ s * r then fill i (s⁻¹ • x) else outer i (s⁻¹ • x))

private def seamPhysicalJet (s r : ℝ) (fill outer : Fin 4 → E4 → V) (j i : Fin 4) (x : E4) : V :=
  s⁻¹ ^ 2 • (if ‖x‖ ≤ s * r then derivativeRow (fill i) j (s⁻¹ • x)
    else derivativeRow (outer i) j (s⁻¹ • x))

private def seamPhysicalCurvature (s r : ℝ) (fill outer : Fin 4 → E4 → V)
    (x : E4) (i j : Fin 4) : V :=
  curvatureRow (fun k => seamPhysicalValue s r fill outer k x)
    (fun l k => seamPhysicalJet s r fill outer l k x) i j

/-- Genuine physical rescaling on each side of the same cut. -/
private theorem seam_physical_weak_rows
    (s r Rb : ℝ) (hs : 0 < s) (hr : 0 < r)
    (fill outer : Fin 4 → E4 → V)
    (hFill : ∀ i, ContDiff ℝ ∞ (fill i))
    (hOuter : ∀ i, ContDiffOn ℝ ∞ (outer i) {x : E4 | x ≠ 0})
    (hTrace : ∀ k x, ‖x‖ = s * r → fill k (s⁻¹ • x) = outer k (s⁻¹ • x)) :
    let K := Metric.closedBall (0 : E4) Rb
    let O := Metric.ball (0 : E4) Rb
    let ν := (volume : Measure E4).restrict K
    OriginalNativeAffineWeakRows K O (seamPhysicalValue s r fill outer)
      (seamPhysicalJet s r fill outer) ∧
    ∀ i, MemLp (seamPhysicalValue s r fill outer i) 4 ν := by
  classical
  intro K O ν
  let cut := s * r
  let P : Set E4 := {x | x ≠ 0}
  let z : E4 → E4 := fun x => s⁻¹ • x
  let a := fun i (x : E4) => s⁻¹ • fill i (z x)
  let b := fun i (x : E4) => s⁻¹ • outer i (z x)
  have hCut : 0 < cut := mul_pos hs hr
  have hOpen : IsOpen P := isClosed_singleton.isOpen_compl
  have hz : MapsTo z P P := fun _ hx => smul_ne_zero (inv_ne_zero hs.ne') hx
  have hZ : ContDiff ℝ ∞ z := contDiff_id.const_smul _
  have hAS (i : Fin 4) : ContDiff ℝ ∞ (a i) := ((hFill i).comp hZ).const_smul _
  have hBS (i : Fin 4) : ContDiffOn ℝ ∞ (b i) P :=
    ((hOuter i).comp hZ.contDiffOn hz).const_smul _
  have hAJ (j i : Fin 4) (x : E4) :
      derivativeRow (a i) j x = s⁻¹ ^ 2 • derivativeRow (fill i) j (z x) :=
    seam_scaled_derivative s⁻¹ (fill i) x ((hFill i).differentiable (by simp) _) j
  have hBJ (j i : Fin 4) (x : E4) (hx : x ∈ P) :
      derivativeRow (b i) j x = s⁻¹ ^ 2 • derivativeRow (outer i) j (z x) :=
    seam_scaled_derivative s⁻¹ (outer i) x
      (((hOuter i).contDiffAt (hOpen.mem_nhds (hz hx))).differentiableAt (by simp)) j
  have hv (i : Fin 4) : seamPhysicalValue s r fill outer i = seamPiece cut (a i) (b i) := by
    funext x
    simp [seamPhysicalValue, seamPiece, a, b, cut, z]
  have hj (j i : Fin 4) : seamPhysicalJet s r fill outer j i =
      seamPiece cut (derivativeRow (a i) j) (derivativeRow (b i) j) := by
    funext x
    by_cases hx : ‖x‖ ≤ cut
    · change s⁻¹ ^ 2 • (if ‖x‖ ≤ cut then derivativeRow (fill i) j (z x)
        else derivativeRow (outer i) j (z x)) = seamPiece cut _ _ x
      simp only [seamPiece, ite_eq_left hx, hAJ]
    · have hx0 : x ∈ P := by
        intro h0
        exact hx (by simp [h0, hCut.le])
      change s⁻¹ ^ 2 • (if ‖x‖ ≤ cut then derivativeRow (fill i) j (z x)
        else derivativeRow (outer i) j (z x)) = seamPiece cut _ _ x
      simp only [seamPiece, ite_eq_right hx, hBJ j i x hx0]
  have hDsa (j i : Fin 4) : Continuous (derivativeRow (a i) j) :=
    ((hAS i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDsb' (j i : Fin 4) : ContDiffOn ℝ ∞ (derivativeRow (b i) j) P :=
    ((hBS i).fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  have hV (i : Fin 4) (p : ℝ≥0∞) :
      MemLp (seamPhysicalValue s r fill outer i) p ν := by
    rw [hv]
    exact seam_memLp_local cut Rb hCut (a i) (b i) (hAS i).continuous (hBS i).continuousOn p
  have hD (j i : Fin 4) : MemLp (seamPhysicalJet s r fill outer j i) 2 ν := by
    rw [hj]
    exact seam_memLp_local cut Rb hCut _ _ (hDsa j i) (hDsb' j i).continuousOn _
  refine ⟨⟨fun i => hV i 2, hD, ?_⟩, fun i => hV i 4⟩
  intro φ hφ hφc hSupp j i
  have hVal := hV i 2
  have hJet := hD j i
  rw [hv] at hVal ⊢
  rw [hj] at hJet ⊢
  have hTr (x : E4) (hx : ‖x‖ = cut) : a i x = b i x :=
    congrArg (s⁻¹ • ·) (hTrace i x hx)
  exact seam_weighted_ibp cut Rb hCut (a i) (b i) (hAS i) (hBS i) hTr φ hφ hφc hSupp j hVal hJet

private theorem seam_curvature_inside (s r : ℝ) (fill outer : Fin 4 → E4 → V)
    (x : E4) (hx : ‖x‖ ≤ s * r) (i j : Fin 4) :
    seamPhysicalCurvature s r fill outer x i j =
      s⁻¹ ^ 2 • curvatureRow (fun k => fill k (s⁻¹ • x))
        (fun l k => derivativeRow (fill k) l (s⁻¹ • x)) i j := by
  unfold seamPhysicalCurvature seamPhysicalValue seamPhysicalJet
  simp only [ite_eq_left hx, affine_curvature_scale]

private theorem seam_curvature_outside (s r : ℝ) (fill outer : Fin 4 → E4 → V)
    (x : E4) (hx : s * r < ‖x‖) (i j : Fin 4) :
    seamPhysicalCurvature s r fill outer x i j =
      s⁻¹ ^ 2 • curvatureRow (fun k => outer k (s⁻¹ • x))
        (fun l k => derivativeRow (outer k) l (s⁻¹ • x)) i j := by
  unfold seamPhysicalCurvature seamPhysicalValue seamPhysicalJet
  simp only [ite_eq_right hx.not_ge, affine_curvature_scale]

private theorem seam_physical_curvature_L2
    (s r Rb : ℝ) (hs : 0 < s) (hr : 0 < r) (fill outer : Fin 4 → E4 → V)
    (hFill : ∀ i, ContDiff ℝ ∞ (fill i))
    (hOuter : ∀ i, ContDiffOn ℝ ∞ (outer i) {x : E4 | x ≠ 0}) :
    let ν := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) Rb)
    let F := seamPhysicalCurvature s r fill outer
    (∀ i j, MemLp (fun x => F x i j) 2 ν) ∧
    Integrable (fun x => coordinateTwoSquare (F x)) ν := by
  intro ν F
  let P : Set E4 := {x | x ≠ 0}
  let z : E4 → E4 := fun x => s⁻¹ • x
  have hOpen : IsOpen P := isClosed_singleton.isOpen_compl
  have hz : MapsTo z P P := fun _ hx => smul_ne_zero (inv_ne_zero hs.ne') hx
  have hZ : Continuous z :=
    (continuous_const : Continuous (fun _ : E4 => (s⁻¹ : ℝ))).smul continuous_id
  have hDfill (l k : Fin 4) : Continuous (derivativeRow (fill k) l) :=
    ((hFill k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDouter' (l k : Fin 4) : ContDiffOn ℝ ∞ (derivativeRow (outer k) l) P :=
    ((hOuter k).fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  have hF (i j : Fin 4) : MemLp (fun x => F x i j) 2 ν := by
    let f : E4 → V := fun x => curvatureRow (fun k => fill k x)
      (fun l k => derivativeRow (fill k) l x) i j
    let g : E4 → V := fun x => curvatureRow (fun k => outer k x)
      (fun l k => derivativeRow (outer k) l x) i j
    have hf : Continuous f := ((hDfill i j).sub (hDfill j i)).add
      ((bracket.continuous.comp (hFill i).continuous).clm_apply (hFill j).continuous)
    have hg : ContinuousOn g P := (((hDouter' i j).continuousOn).sub
      (hDouter' j i).continuousOn).add
      ((bracket.continuous.comp_continuousOn (hOuter i).continuousOn).clm_apply (hOuter j).continuousOn)
    let a := fun x => s⁻¹ ^ 2 • f (z x)
    let b := fun x => s⁻¹ ^ 2 • g (z x)
    have he : (fun x => F x i j) = seamPiece (s * r) a b := by
      funext x
      by_cases hx : ‖x‖ ≤ s * r
      · rw [seamPiece, ite_eq_left hx]
        exact seam_curvature_inside s r fill outer x hx i j
      · rw [seamPiece, ite_eq_right hx]
        exact seam_curvature_outside s r fill outer x (lt_of_not_ge hx) i j
    rw [he]
    have hReal : Continuous (fun _ : E4 => (s⁻¹ ^ 2 : ℝ)) := continuous_const
    have ha : Continuous a := hReal.smul (hf.comp hZ)
    have hb : ContinuousOn b P := hReal.continuousOn.smul (hg.comp hZ.continuousOn hz)
    exact seam_memLp_local (s * r) Rb (mul_pos hs hr) a b ha hb 2
  refine ⟨hF, ?_⟩
  have hI (i j : Fin 4) := (seam_memLp_norm_sq (hF i j)).1
  have hT : Integrable (fun x => ∑ i, ∑ j, ‖F x i j‖ ^ 2) ν :=
    integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hI i j))
  exact hT.const_mul _

private theorem seam_physical_exterior
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (fill outer : Fin 4 → E4 → V)
    (outside : E4 → SU2) (Finv : E4 → Fin 4 → Fin 4 → V)
    (hCurv : ∀ x, x ≠ 0 → ∀ i j,
      curvatureRow (fun k => outer k x) (fun l k => derivativeRow (outer k) l x) i j =
        actualAd (outside x) (s ^ 2 • Finv (s • x) i j))
    (hASD : ∀ x, x ≠ 0 → ∀ q : Fin 6,
      curvatureRow (fun k => outer k x) (fun l k => derivativeRow (outer k) l x)
        (pairFirst q) (pairSecond q) +
      curvatureRow (fun k => outer k x) (fun l k => derivativeRow (outer k) l x)
        (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) :
    ∀ x, s * r < ‖x‖ →
      let F := seamPhysicalCurvature s r fill outer
      (∀ i j, F x i j = actualAd (outside (s⁻¹ • x)) (Finv x i j)) ∧
      (∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
        F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (F x) = coordinateTwoSquare (Finv x) := by
  intro x hx F
  have hx0 : x ≠ 0 := by
    intro he
    exact ((mul_pos hs hr).trans hx).ne' (by simp [he])
  have hz : s⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hx0
  have hScale : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hOut (i j : Fin 4) : F x i j = actualAd (outside (s⁻¹ • x)) (Finv x i j) := by
    change seamPhysicalCurvature s r fill outer x i j = _
    rw [seam_curvature_outside s r fill outer x hx, hCurv _ hz,
      hScale, map_smul, smul_smul, show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp, one_smul]
  refine ⟨hOut, ?_, ?_⟩
  · intro q
    have hPulled (i j : Fin 4) :
        F x i j = s⁻¹ ^ 2 • curvatureRow (fun k => outer k (s⁻¹ • x))
          (fun l k => derivativeRow (outer k) l (s⁻¹ • x)) i j :=
      seam_curvature_outside s r fill outer x hx i j
    rw [hPulled, hPulled, ← smul_add, hASD _ hz q, smul_zero]
  · rw [show F x = fun i j => actualAd (outside (s⁻¹ • x)) (Finv x i j) from funext fun i => funext (hOut i)]
    simp only [coordinateTwoSquare, (actualAd (outside (s⁻¹ • x))).norm_map]

private theorem seam_physical_inside
    (s r : ℝ) (hs : 0 < s) (fill outer : Fin 4 → E4 → V) (i j : Fin 4) :
    let F := seamPhysicalCurvature s r fill outer
    let FillF := fun x => curvatureRow (fun k => fill k x) (fun l k => derivativeRow (fill k) l x) i j
    let μr := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) r)
    let μs := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (s * r))
    MemLp FillF 2 μr →
    MemLp (fun x => F x i j) 2 μs ∧ eLpNorm (fun x => F x i j) 2 μs = eLpNorm FillF 2 μr := by
  intro F FillF μr μs hFillF
  have hAffine := seam_critical_curvature_rescale s r hs FillF hFillF
  have hEq : (fun x => F x i j) =ᵐ[μs] fun x => s⁻¹ ^ 2 • FillF (s⁻¹ • x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isClosed_closedBall.measurableSet]
      with x hx
    exact seam_curvature_inside s r fill outer x
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx) i j
  exact ⟨hAffine.1.ae_eq hEq.symm, (eLpNorm_congr_ae hEq).trans hAffine.2⟩

private theorem same_ordinary_physical_cut_limit (R : ℝ) (t : ℕ → ℕ) (ht : StrictMono t)
    (r : ℕ → ℝ) (N : ℕ) (hR : 0 < R)
    (hr : ∀ l, N ≤ l → 0 < r l ∧ r l ≤ 5 / 4) :
    Tendsto (fun l => (R / (2 : ℝ) ^ t l) * r l) atTop (𝓝 0) := by
  have hp : Tendsto (fun l => ((2 : ℝ)⁻¹) ^ t l) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).comp
      ht.tendsto_atTop
  have hs : Tendsto (fun l => R / (2 : ℝ) ^ t l) atTop (𝓝 0) := by
    simpa only [inv_pow, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul hp :
        Tendsto (fun l => R * ((2 : ℝ)⁻¹) ^ t l) atTop (𝓝 (R * 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hs.mul_const (5 / 4 : ℝ))
  · filter_upwards [eventually_ge_atTop N] with l hl
    exact mul_nonneg (by positivity) (hr l hl).1.le
  · filter_upwards [eventually_ge_atTop N] with l hl
    exact mul_le_mul_of_nonneg_left (hr l hl).2 (by positivity)

private theorem same_ordinary_full_trace_glue
    (N : ℕ) (scale rcut : ℕ → ℝ)
    (fill outer ann : ℕ → Fin 4 → E4 → V) (outside : ℕ → E4 → SU2)
    (G : E4 → Fin 4 → Fin 4 → V)
    (hScale : ∀ l, 0 < scale l) (hRadius : ∀ l, 0 < rcut l)
    (hCut : Tendsto (fun l => scale l * rcut l) atTop (𝓝 0))
    (hFill : ∀ l, N ≤ l →
      (∀ i, ContDiff ℝ ∞ (fill l i)) ∧
      (∀ i (θ : Metric.sphere (0 : E4) 1), fill l i (rcut l • θ.1) = ann l i (rcut l • θ.1)))
    (hOutside : ∀ l, N ≤ l →
      (∀ i, ContDiffOn ℝ ∞ (outer l i) {x : E4 | x ≠ 0}) ∧
      (∀ i y, ‖y‖ = rcut l → outer l i y = ann l i y) ∧
      (∀ y, y ≠ 0 →
        (∀ i j, curvatureRow (fun p => outer l p y)
          (fun q p => derivativeRow (outer l p) q y) i j =
          actualAd (outside l y) ((scale l) ^ 2 • G (scale l • y) i j)) ∧
        (∀ q : Fin 6, curvatureRow (fun p => outer l p y)
          (fun a b => derivativeRow (outer l b) a y) (pairFirst q) (pairSecond q) +
          curvatureRow (fun p => outer l p y) (fun a b => derivativeRow (outer l b) a y)
            (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0)))
    (hSmall : ∀ η : ℝ, 0 < η → ∃ K : ℕ, N ≤ K ∧ ∀ l, K ≤ l →
      let μr := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (rcut l))
      ∀ i j,
        let F (x : E4) :=
          curvatureRow (fun k => fill l k x) (fun q k => derivativeRow (fill l k) q x) i j
        MemLp F 2 μr ∧ (eLpNorm F 2 μr).toReal ≤ η) :
    let cut := fun l => scale l * rcut l
    let B := fun l => seamPhysicalValue (scale l) (rcut l) (fill l) (outer l)
    let J := fun l => seamPhysicalJet (scale l) (rcut l) (fill l) (outer l)
    let F := fun l => seamPhysicalCurvature (scale l) (rcut l) (fill l) (outer l)
    let plus := fun l (q : Fin 6) x =>
      F l x (pairFirst q) (pairSecond q) +
        F l x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))
    Tendsto cut atTop (𝓝 0) ∧
    (∀ l, N ≤ l → 0 < cut l) ∧
    (∀ l, N ≤ l → ∀ i x, ‖x‖ = cut l →
      fill l i ((scale l)⁻¹ • x) = outer l i ((scale l)⁻¹ • x)) ∧
    (∀ l, N ≤ l → ∀ Rb : ℝ, 0 < Rb →
      let Kb := Metric.closedBall (0 : E4) Rb
      let Ob := Metric.ball (0 : E4) Rb
      let μb := (volume : Measure E4).restrict Kb
      OriginalNativeAffineWeakRows Kb Ob (B l) (J l) ∧
      (∀ i, MemLp (B l i) 4 μb) ∧
      (∀ i j, MemLp (fun x => F l x i j) 2 μb) ∧
      Integrable (fun x => coordinateTwoSquare (F l x)) μb) ∧
    (∀ l, N ≤ l → ∀ x, cut l < ‖x‖ →
      (∀ i j, F l x i j = actualAd (outside l ((scale l)⁻¹ • x)) (G x i j)) ∧
      (∀ q, plus l q x = 0) ∧ coordinateTwoSquare (F l x) = coordinateTwoSquare (G x)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, N ≤ K ∧ ∀ l, K ≤ l →
      (∫ x in Metric.closedBall (0 : E4) (cut l),
        coordinateTwoSquare (F l x) ∂(volume : Measure E4)) ≤ ε ∧
      ∀ q, MemLp (plus l q) 2 (volume : Measure E4) ∧
        (eLpNorm (plus l q) 2 (volume : Measure E4)).toReal ≤ ε) := by
  intro cut B J F plus
  have hTrace (l : ℕ) (hl : N ≤ l) :=
    seam_physical_trace (scale l) (rcut l) (hScale l) (hRadius l) (fill l) (outer l)
      (ann l) (hFill l hl).2 (hOutside l hl).2.1
  have hExterior (l : ℕ) (hl : N ≤ l) :=
    seam_physical_exterior (scale l) (rcut l) (hScale l) (hRadius l) (fill l) (outer l)
      (outside l) G (fun y hy => ((hOutside l hl).2.2 y hy).1)
      (fun y hy => ((hOutside l hl).2.2 y hy).2)
  refine ⟨hCut, fun l _ => mul_pos (hScale l) (hRadius l), hTrace, ?_, hExterior, ?_⟩
  · intro l hl Rb _ Kb Ob μb
    have hw := seam_physical_weak_rows (scale l) (rcut l) Rb (hScale l) (hRadius l)
      (fill l) (outer l) (hFill l hl).1 (hOutside l hl).1 (hTrace l hl)
    have hf := seam_physical_curvature_L2 (scale l) (rcut l) Rb (hScale l) (hRadius l)
      (fill l) (outer l) (hFill l hl).1 (hOutside l hl).1
    exact ⟨hw.1, hw.2, hf.1, hf.2⟩
  · apply seam_tail_from_inside N cut F
    · intro η hη
      obtain ⟨K, hK, hSmallK⟩ := hSmall η hη
      refine ⟨K, hK, fun l hl i j => ?_⟩
      have hRaw := hSmallK l hl i j
      have hRes := seam_physical_inside (scale l) (rcut l) (hScale l) (fill l) (outer l) i j hRaw.1
      refine ⟨hRes.1, ?_⟩
      change (eLpNorm
        (fun x => seamPhysicalCurvature (scale l) (rcut l) (fill l) (outer l) x i j) 2
        (volume.restrict (Metric.closedBall 0 (scale l * rcut l)))).toReal ≤ η
      rw [hRes.2]
      exact hRaw.2
    · exact fun l hl x hx => (hExterior l hl x hx).2.1

open Lean Meta Elab Tactic in
private def isOrdinaryFullTraceGlueLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def isOrdinaryFullTraceGlueAttachment (anchor : Name) (target : Expr) : Bool :=
  isOrdinaryFullTraceGlueLet anchor target &&
    (target.find? (isOrdinaryFullTraceGlueLet `physicalCut)).isSome

open Lean Meta Elab Tactic in
private def containsOrdinaryFullTraceGlueAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isOrdinaryFullTraceGlueAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryOrdinaryFullTraceGlueSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isOrdinaryFullTraceGlueAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsOrdinaryFullTraceGlueAttachment anchor target then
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
          let leftUnchanged := !containsOrdinaryFullTraceGlueAttachment anchor args[0]!
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptType := if leftUnchanged then args[0]! else args[1]!
          unless ← isDefEq keptType (← inferType kept) do
            throwError "An unchanged conjunct differs from its original proof"
          let keepName := .num `retained remaining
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
elab "carry_prior_to_ordinary_full_trace_glue" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryOrdinaryFullTraceGlueSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo

private theorem attach_same_ordinary_full_trace_glue
    (h : OriginalSmallAnnularGaugeExtendsItsActualExteriorClutch.ExpectedActualExteriorClutchOfSmallAnnularGauge) :
    ExpectedActualFullTraceGlueOfSmallAnnularGauge := by
  carry_prior_to_ordinary_full_trace_glue h at closedBand
  intro closedBand bandVolume nativeA nativeF Fgauge
  obtain ⟨hClosedBand, hRows, hOnBand, cutRadius, hCutData⟩ := hPreviousTail
  refine ⟨hClosedBand, hRows, hOnBand, cutRadius, ?_⟩
  intro S surf rcut cutPoint coeffTrace cutJet dTrace normalTrace tangentialTrace
    projection dNormal dTangential clutchRead size₆
  obtain ⟨hCutRows, hCutSmall, cutoff, unitRead, hFillData⟩ := hCutData
  refine ⟨hCutRows, hCutSmall, cutoff, unitRead, ?_⟩
  intro fill fillJet fillCurvature innerVolume sizeAt
  obtain ⟨hFormula, hCutoffSmooth, hCutoffRange, hCutoffZero, hCutoffOne, hUnit, hFillRows,
    hSmallFill, gap, radiusExt, outerField, hOutsideData⟩ := hFillData
  refine ⟨hFormula, hCutoffSmooth, hCutoffRange, hCutoffZero, hCutoffOne, hUnit, hFillRows,
    hSmallFill, gap, radiusExt, outerField, ?_⟩
  intro Pout outsideGauge outsideMatrix outsideJet outsideF
  refine ⟨hOutsideData, ?_⟩
  have hR : 0 < R := by assumption
  have hk : StrictMono k := by assumption
  have ht : StrictMono (fun l => N₀ + k l + 2) := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left (hk hij) N₀) 2
  have hScale (l : ℕ) : 0 < baseRad (k l) := by
    change 0 < R / (2 : ℝ) ^ (N₀ + k l + 2)
    exact div_pos hR (pow_pos (by norm_num) _)
  have hRadius (l : ℕ) : 0 < rcut l := (cutRadius l).property
  have hLimit : Tendsto (fun l => baseRad (k l) * rcut l) atTop (𝓝 0) := by
    change Tendsto (fun l => (R / (2 : ℝ) ^ (N₀ + k l + 2)) * rcut l) atTop (𝓝 0)
    refine same_ordinary_physical_cut_limit R (fun l => N₀ + k l + 2) ht rcut NGlue hR ?_
    intro l hl
    exact ⟨hRadius l, (hCutRows l hl).2.1.le.trans (by norm_num : (7 / 8 : ℝ) ≤ 5 / 4)⟩
  refine same_ordinary_full_trace_glue NGlue (fun l => baseRad (k l)) rcut fill outerField aAnn
    outsideGauge (fun x i j => Gv i j x) hScale hRadius hLimit ?_ ?_ ?_
  · intro l hl
    exact ⟨fun i => ((hFillRows l hl).1 i).1, (hFillRows l hl).2⟩
  · intro l hl
    obtain ⟨hGap, _, _, _, _, _, _, _, _, _, hSmooth, hMatch, _, hCurvature⟩ := hOutsideData l hl
    refine ⟨hSmooth, ?_, fun x hx => ⟨(hCurvature x hx).1, (hCurvature x hx).2.1⟩⟩
    intro i y hy
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy
      exact (hRadius l).ne' hy.symm
    exact hMatch i y hy0 (by
      change |‖y‖ - rcut l| < gap l
      simpa only [hy, sub_self, abs_zero] using hGap)
  · intro ε hε
    obtain ⟨N, hN, hSmall⟩ := hSmallFill ε hε
    exact ⟨N, hN, fun l hl => (hSmall l hl).2.2⟩

theorem the_actual_small_annular_gauge_glues_its_full_trace : ExpectedActualFullTraceGlueOfSmallAnnularGauge :=
  attach_same_ordinary_full_trace_glue OriginalSmallAnnularGaugeExtendsItsActualExteriorClutch.the_actual_small_annular_gauge_extends_its_exterior_clutch

end KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeGluesItsActualFullTrace


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
