import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges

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

def ExpectedActualObservedCountableConnectionKeepsItsSamePlateauMass : Prop :=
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
                                  ∃ (N₀ : ℕ) (Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec : ℝ),
                                    0 < Eboot ∧ 0 ≤ Zboot ∧ 0 ≤ Qboot ∧ 0 < Cboot₃ ∧ 0 < Cboot₆ ∧ 0 < CbootSec ∧
                                  ∀ (n : ℕ), let r := R / (2 : ℝ)^n
                                    ∀ c ∈ centers,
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
                                          ∃ Asmooth : Fin 4 → E4 → V,
                                            let Osmall := Metric.ball (0 : E4) (3 / 16)
                                            let Wsmall := Metric.ball (0 : E4) (1 / 8)
                                            let μsmall := (volume : Measure E4).restrict Wsmall
                                            let Jsmooth := fun j k => derivativeRow (Asmooth k) j
                                            let Fsmooth := fun x =>
                                              curvatureRow (fun k => Asmooth k x) (fun j k => Jsmooth j k x)
                                            (∀ k, ContDiffOn ℝ ∞ (Asmooth k) Osmall) ∧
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
                                                Fsmooth x i j = actualAd (Usharp x) (H i j x))))))) ∧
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


open TopologicalSpace
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
set_option backward.isDefEq.respectTransparency false

local instance gaugeMatrixContinuousENorm : ContinuousENorm Matrix2 :=
  SeminormedAddGroup.toContinuousENorm
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26
    the_actual_weak_gauges_restrict_to_their_original_overlap
    the_actual_relative_rows_are_its_bounded_weak_first_jet
    the_actual_relative_first_row_differentiates_to_its_ordered_second_row)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (MatrixOverlapJet the_actual_compact_overlap_has_its_common_supported_cutoff
    the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (the_actual_local_weak_six_rows_have_their_same_supported_product_jet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (readClosed the_same_second_weak_jet_has_its_actual_continuous_representative)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    the_actual_relative_gauge_rows_make_the_same_transition_smooth actualTransitionDerivative)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalInfinityTransitionHasItsActualConformalJacobian
  (the_actual_infinity_transition_has_its_same_conformal_jacobian)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open private readClosed_continuousOn from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
open private mem_closed_on_open_of_ae isClosed_SU2 from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
open private su2_inv_eq_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem direction_continuous {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    Continuous (direction φ i) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem direction_support_subset (φ : E4 → ℝ) (i : Fin 4) :
    tsupport (direction φ i) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)

private theorem tested_zero_off {W : Set E4} {φ : E4 → ℝ} (f : E4 → Matrix2)
    (hφ : tsupport φ ⊆ W) {x : E4} (hx : x ∉ W) : φ x • f x = 0 := by
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), zero_smul]

private theorem integrable_test_on_open {W : Set E4} {φ : E4 → ℝ} {f : E4 → Matrix2}
    (hW : IsOpen W) (hφ : Continuous φ) (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ W)
    (hf : ContinuousOn f W) : Integrable (fun x => φ x • f x) (volume : Measure E4) := by
  have hC' : HasCompactSupport (fun x => φ x • f x) :=
    hC.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left φ f)
  have hc : Continuous (fun x => φ x • f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hφ.continuousAt.smul (hf.continuousAt (hW.mem_nhds hx))
    · have hx' : x ∈ (tsupport φ)ᶜ := fun hy => hx (hS hy)
      have hZero : (fun y => φ y • f y) =ᶠ[𝓝 x] (fun _ => (0 : Matrix2)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact continuousAt_const.congr hZero.symm
  exact hc.integrable_of_hasCompactSupport hC'

private theorem smooth_matrix_direction_continuous {W : Set E4} {f : E4 → Matrix2}
    (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W) (i : Fin 4) :
    ContinuousOn (derivativeRow f i) W :=
  (hf.fderiv_of_isOpen (m := 0) hW (by norm_num)).continuousOn.clm_apply continuousOn_const

private theorem classical_integral_by_parts {W : Set E4} {h : E4 → Matrix2}
    (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) (i : Fin 4)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ W) :
    (∫ x, φ x • derivativeRow h i x ∂((volume : Measure E4).restrict W)) =
      -(∫ x, direction φ i x • h x ∂((volume : Measure E4).restrict W)) := by
  have hS' : tsupport (direction φ i) ⊆ W := (direction_support_subset φ i).trans hS
  have hLeft := integrable_test_on_open hW hφ.continuous hC hS (smooth_matrix_direction_continuous hW hh i)
  have hRight := integrable_test_on_open hW (direction_continuous hφ i)
    (hC.fderiv_apply ℝ (S4StereographicMetric.basis i)) hS' hh.continuousOn
  have hBase := integrable_test_on_open hW hφ.continuous hC hS hh.continuousOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => tested_zero_off _ hS hx),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => tested_zero_off _ hS' hx)]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hRight hLeft hBase
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hh.contDiffAt (hW.mem_nhds (hS hx))).differentiableAt (by norm_num))

private theorem compact_continuous_top {W K : Set E4} {f : E4 → V}
    (hWK : W ⊆ K) (hK : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f ⊤ ((volume : Measure E4).restrict W) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hKtop : MemLp f ⊤ ((volume : Measure E4).restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
    refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) M ?_
    filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
    exact hM ⟨x, hx, rfl⟩
  exact hKtop.mono_measure (Measure.restrict_mono hWK le_rfl)

private theorem smooth_direction_on {W : Set E4} (hW : IsOpen W) {f : E4 → V}
    (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f i) W :=
  (hf.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

private theorem smooth_color_matrix_weak {W : Set E4} (hW : IsOpen W) {f : E4 → V}
    (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    overlapWeakDerivative W (fun x => matrixRead (f x))
      (fun x => matrixRead (derivativeRow f i x)) i := by
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hSmooth : ContDiffOn ℝ 1 (fun x => matrixRead (f x)) W := by
    simpa only [Function.comp_def, hRead] using read.contDiff.comp_contDiffOn (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  have hDir (x : E4) (hx : x ∈ W) :
      derivativeRow (fun y => matrixRead (f y)) i x = matrixRead (derivativeRow f i x) := by
    have hD := (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hFun : (fun y => matrixRead (f y)) = read ∘ f := funext fun y => (hRead (f y)).symm
    rw [hFun]
    change fderiv ℝ (read ∘ f) x (S4StereographicMetric.basis i) = _
    have hCLM := (read.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
    exact (congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis i)) hCLM).trans (hRead _)
  intro φ hφ hC hS
  let ν : Measure E4 := (volume : Measure E4).restrict W
  have hRows : ContinuousOn (fun x => matrixRead (derivativeRow f i x)) W := by
    simpa only [Function.comp_def, hRead] using read.continuous.comp_continuousOn (smooth_direction_on hW hf i).continuousOn
  have hPhiDerivC : HasCompactSupport (OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.direction φ i) :=
    hC.fderiv_apply ℝ (S4StereographicMetric.basis i)
  refine ⟨(integrable_test_on_open hW hφ.continuous hC hS hRows).norm.restrict,
    (integrable_test_on_open hW (direction_continuous hφ i) hPhiDerivC
      ((direction_support_subset φ i).trans hS) hSmooth.continuousOn).norm.restrict, ?_⟩
  rw [← classical_integral_by_parts hW hSmooth i φ hφ hC hS]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx
  rw [hDir x hx]

private theorem weak_gauge_same_six_rows
    {W O K : Set E4} (hW : IsOpen W) (hO : IsOpen O) (hWK : W ⊆ K)
    (hK : IsCompact K) (hKO : K ⊆ O) (hWB : W ⊆ Ball)
    (u : E4 → SU2) (v : GaugeSecondJet) (a b : Fin 4 → E4 → V)
    (hv : weakMatrixSecond v) (hRead : (fun x => v.1 x) =ᵐ[μ] fun x => (u x : Matrix2))
    (hSmooth : ∀ k, ContDiffOn ℝ ∞ (a k) O ∧ ContDiffOn ℝ ∞ (b k) O)
    (hRows : ∀ᵐ x ∂(volume : Measure E4).restrict W, ∀ k,
      v.2.1 k x = overlapRelativeRow (fun y => (u y : Matrix2)) a b k x) :
    overlapRelativeW26 W (fun x => (u x : Matrix2)) a b
      (fun j i => derivativeRow (a i) j) (fun j i => derivativeRow (b i) j) := by
  let ν : Measure E4 := (volume : Measure E4).restrict W
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWB).trans_lt measure_ball_lt_top⟩
  obtain ⟨hUTop, hWeakRows⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap W v u hW hWB hv hRead
  have hTop (i : Fin 4) : MemLp (a i) ⊤ ν ∧ MemLp (b i) ⊤ ν :=
    ⟨compact_continuous_top hWK hK ((hSmooth i).1.continuousOn.mono hKO),
     compact_continuous_top hWK hK ((hSmooth i).2.continuousOn.mono hKO)⟩
  have hExactFirst := the_actual_relative_rows_are_its_bounded_weak_first_jet W
    (fun x => (u x : Matrix2)) a b (fun i x => v.2.1 i x) hW hWB hUTop hTop
    (fun i => ⟨(hWeakRows i).2, hRows.mono fun x hx => hx i⟩)
  apply the_actual_relative_first_row_differentiates_to_its_ordered_second_row W
    (fun x => (u x : Matrix2)) a b (fun j i => derivativeRow (a i) j)
    (fun j i => derivativeRow (b i) j) hW hWB hUTop hTop
    (fun i => (hExactFirst.2 i).2)
  intro j i
  exact ⟨(compact_continuous_top hWK hK ((smooth_direction_on hO (hSmooth i).1 j).continuousOn.mono hKO)).mono_exponent le_top,
    (compact_continuous_top hWK hK ((smooth_direction_on hO (hSmooth i).2 j).continuousOn.mono hKO)).mono_exponent le_top,
    smooth_color_matrix_weak hW ((hSmooth i).1.mono (hWK.trans hKO)) j,
    smooth_color_matrix_weak hW ((hSmooth i).2.mono (hWK.trans hKO)) j⟩

private theorem weak_six_gives_local_continuous_matrix
    {W : Set E4} (hW : IsOpen W) (hWB : W ⊆ Ball)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2)
    (hJet : MatrixOverlapJet W f P Q)
    (K : Set E4) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ g : E4 → Matrix2, ContinuousOn g K ∧ g =ᵐ[(volume : Measure E4).restrict K] f := by
  classical
  obtain ⟨χ, W', _, hKW', _, hχ, hχc, hχW, hχone⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K W hK hW hKW
  let a := fun x => χ x • f x
  let b := fun i x => D χ i x • f x + χ x • P i x
  let q := fun j i x => D (D χ i) j x • f x + D χ i x • P j x + D χ j x • P i x + χ x • Q j i x
  obtain ⟨ha, hb, hq, _⟩ := the_actual_local_weak_six_rows_have_their_same_supported_product_jet
    Matrix2 W χ f P Q hW hWB hχ hχc hχW
    hJet.1 (fun i => ⟨(hJet.2.1 i).1, fun φ hφ hφc hφW => ((hJet.2.1 i).2 φ hφ hφc hφW).2.2⟩)
    (fun j i => ⟨(hJet.2.2 j i).1, fun φ hφ hφc hφW => ((hJet.2.2 j i).2 φ hφ hφc hφW).2.2⟩)
  let : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure E4).restrict Ball) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let a₃ : MemLp a 3 μ := ha.mono_exponent (by norm_num)
  let b₃ (i : Fin 4) : MemLp (b i) 3 μ := (hb i).1.mono_exponent (by norm_num)
  let q₃ (j i : Fin 4) : MemLp (q j i) 3 μ := (hq j i).1.mono_exponent (by norm_num)
  let jet : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.Jet Matrix2 :=
    ⟨a₃.toLp a, fun i => (b₃ i).toLp (b i), fun i j => (q₃ j i).toLp (q j i)⟩
  have hWeak : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet jet := by
    constructor
    · intro i φ hφ hc hSupp
      change (∫ x, φ x • ((b₃ i).toLp (b i)) x ∂μ) = -(∫ x, D φ i x • (a₃.toLp a) x ∂μ)
      rw [integral_congr_ae ((b₃ i).coeFn_toLp.mono fun x hx => congrArg (φ x • ·) hx),
        integral_congr_ae (a₃.coeFn_toLp.mono fun x hx => congrArg (D φ i x • ·) hx)]
      exact (hb i).2 φ hφ hc hSupp
    · intro i j φ hφ hc hSupp
      change (∫ x, φ x • ((q₃ j i).toLp (q j i)) x ∂μ) =
        -(∫ x, D φ j x • ((b₃ i).toLp (b i)) x ∂μ)
      rw [integral_congr_ae ((q₃ j i).coeFn_toLp.mono fun x hx => congrArg (φ x • ·) hx),
        integral_congr_ae ((b₃ i).coeFn_toLp.mono fun x hx => congrArg (D φ j x • ·) hx)]
      exact (hq j i).2 φ hφ hc hSupp
  obtain ⟨_, _, hRep⟩ := the_same_second_weak_jet_has_its_actual_continuous_representative Matrix2
  obtain ⟨g, _, hg, _⟩ := hRep jet hWeak
  refine ⟨readClosed g, (readClosed_continuousOn g).mono
    ((hKW.trans hWB).trans Metric.ball_subset_closedBall), ?_⟩
  have he : readClosed g =ᵐ[μ] a := hg.trans a₃.coeFn_toLp
  have hKae := ae_mono (Measure.restrict_mono (hKW.trans hWB) le_rfl) he
  filter_upwards [hKae, ae_restrict_mem (μ := volume) hK.measurableSet] with x hx hxK
  simpa only [a, hχone x (hKW' hxK), one_smul] using hx

private theorem continuous_matrix_on_exhaustion
    (W : Set E4) (_hW : IsOpen W) (L : ℕ → Set E4) (hL : ∀ n, IsOpen (L n))
    (hCover : (⋃ n, L n) = W) (f : E4 → Matrix2)
    (hLocal : ∀ n, ∃ g : E4 → Matrix2, ContinuousOn g (L n) ∧
      g =ᵐ[(volume : Measure E4).restrict (L n)] f) :
    ∃ g : E4 → Matrix2, ContinuousOn g W ∧ g =ᵐ[(volume : Measure E4).restrict W] f := by
  classical
  choose g hGcont hGae using hLocal
  have hSame (i j : ℕ) : EqOn (g i) (g j) (L i ∩ L j) := by
    have hi : g i =ᵐ[(volume : Measure E4).restrict (L i ∩ L j)] f :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hGae i)
    have hj : g j =ᵐ[(volume : Measure E4).restrict (L i ∩ L j)] f :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hGae j)
    exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
      (L i ∩ L j) (g i) (g j) ((hL i).inter (hL j))
      ((hGcont i).mono inter_subset_left) ((hGcont j).mono inter_subset_right) (hi.trans hj.symm)
  have pick (x : E4) (hx : x ∈ W) : ∃ n, x ∈ L n := by
    rw [← hCover] at hx
    exact Set.mem_iUnion.mp hx
  let G : E4 → Matrix2 := fun x => if hx : x ∈ W then g (pick x hx).choose x else 0
  have hRestr (n : ℕ) : EqOn G (g n) (L n) := by
    intro x hx
    have hxW : x ∈ W := hCover ▸ Set.mem_iUnion.mpr ⟨n, hx⟩
    simp only [G, dite_eq_left hxW]
    exact hSame _ n ⟨(pick x hxW).choose_spec, hx⟩
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := pick x hx
    apply ContinuousAt.continuousWithinAt
    have he : G =ᶠ[𝓝 x] g n := Filter.eventually_of_mem ((hL n).mem_nhds hn) (hRestr n)
    exact ((hGcont n).continuousAt ((hL n).mem_nhds hn)).congr he.symm
  · rw [← hCover, Filter.EventuallyEq, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [hGae n, ae_restrict_mem (μ := volume) (hL n).measurableSet] with x hx hxL
    exact (hRestr n hxL).trans hx

private theorem weak_six_gives_same_continuous_on_small_ball
    {r : ℝ} (_hr : 0 < r) (hr₁ : r ≤ 1)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2)
    (hJet : MatrixOverlapJet (Metric.ball 0 r) f P Q) :
    ∃ g : E4 → Matrix2, ContinuousOn g (Metric.ball 0 r) ∧
      g =ᵐ[(volume : Measure E4).restrict (Metric.ball 0 r)] f := by
  let ρ : ℕ → ℝ := fun n => r - 1 / ((n : ℝ) + 1)
  let L : ℕ → Set E4 := fun n => Metric.ball 0 (ρ n)
  have hρ (n : ℕ) : ρ n < r := sub_lt_self _ (one_div_pos.mpr (by positivity))
  have hCover : (⋃ n, L n) = Metric.ball (0 : E4) r := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hx⟩
      exact Metric.ball_subset_ball (hρ n).le hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hx))
      refine ⟨n, mem_ball_zero_iff.mpr ?_⟩
      dsimp [ρ]
      linarith
  apply continuous_matrix_on_exhaustion _ Metric.isOpen_ball L (fun _ => Metric.isOpen_ball) hCover f
  intro n
  let K := Metric.closedBall (0 : E4) (ρ n)
  have hLK : L n ⊆ K := Metric.ball_subset_closedBall
  obtain ⟨g, hg, hAe⟩ := weak_six_gives_local_continuous_matrix
    Metric.isOpen_ball (Metric.ball_subset_ball hr₁) f P Q hJet K (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (hρ n))
  exact ⟨g, hg.mono hLK, ae_mono (Measure.restrict_mono hLK le_rfl) hAe⟩

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

private theorem same_global_curvature_smooth
    (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hF : ∀ x i j, matrixRead (F x i j) =
      nativeMatrixCurvature (fun k x => matrixRead (A k x))
        (fun l k => derivativeRow (fun x => matrixRead (A k x)) l) i j x) :
    ∀ i j, ContDiff ℝ ∞ (fun x => F x i j) := by
  obtain ⟨read, project, hRead, _, hInv, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨mulR, _, _, hMul, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let B := fun i x => matrixRead (A i x)
  have hB (i : Fin 4) : ContDiff ℝ ∞ (B i) := by
    simpa only [B, Function.comp_def, hRead] using read.contDiff.comp (hA i)
  have hD (i j : Fin 4) : ContDiff ℝ ∞ (derivativeRow (B j) i) :=
    ((hB j).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hm (i j : Fin 4) : ContDiff ℝ ∞ (fun x => B i x * B j x) := by
    simpa only [Function.comp_def, hMul] using (mulR.contDiff.comp (hB i)).clm_apply (hB j)
  intro i j
  have hMatrix : ContDiff ℝ ∞ (nativeMatrixCurvature B (fun l k => derivativeRow (B k) l) i j) :=
    ((hD i j).sub (hD j i)).add ((hm i j).sub (hm j i))
  have he : (fun x => project (nativeMatrixCurvature B (fun l k => derivativeRow (B k) l) i j x)) =
      fun x => F x i j := by
    funext x
    rw [← hF x i j, ← hRead]
    exact congrArg (fun L : V →L[ℝ] V => L (F x i j)) hInv
  exact he ▸ project.contDiff.comp hMatrix

private theorem same_infinity_patch_source_curvature_smooth
    (O : Set E4) (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (c : E4) (r s : ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hF : ∀ i j, ContDiff ℝ ∞ (fun x => F x i j))
    (hAway : ∀ x ∈ O, r • (c + s • x) ≠ 0) :
    let y := fun x : E4 => r • (c + s • x)
    let Apatch := fun i x => s • (r • ∑ k : Fin 4, jacobian (y x) k i • A k (transition (y x)))
    let Hpatch := fun i j x => s ^ 2 • (r ^ 2 • ∑ k : Fin 4, ∑ l : Fin 4,
      (jacobian (y x) k i * jacobian (y x) l j) • F (transition (y x)) k l)
    (∀ i, ContDiffOn ℝ ∞ (Apatch i) O) ∧ (∀ i j, ContDiffOn ℝ ∞ (Hpatch i j) O) := by
  intro y Apatch Hpatch
  let E := S4StereographicTransitionPositive.b
  let P : Set E4 := {x | x ≠ 0}
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  obtain ⟨_, hT, _, _, _⟩ := the_actual_infinity_transition_has_its_same_conformal_jacobian
  have hy : ContDiff ℝ ∞ y := by
    dsimp [y]
    fun_prop
  have hMap : MapsTo y O P := hAway
  have hComp : ContDiffOn ℝ ∞ (fun x => transition (y x)) O :=
    hT.comp hy.contDiffOn hMap
  have hj (k i : Fin 4) : ContDiffOn ℝ ∞ (fun x => jacobian (y x) k i) O := by
    let L : E4 →L[ℝ] ℝ := (E.coord k).toContinuousLinearMap
    have hSlot : ContDiffOn ℝ ∞ (fun x => L (fderiv ℝ transition x (E i))) P :=
      L.contDiff.comp_contDiffOn ((hT.fderiv_of_isOpen hP (by simp)).clm_apply contDiffOn_const)
    have hEqual : (fun x : E4 => jacobian x k i) =
        fun x => L (fderiv ℝ transition x (E i)) := by
      funext x
      change LinearMap.toMatrix E E (fderiv ℝ transition x).toLinearMap k i =
        L (fderiv ℝ transition x (E i))
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [show (fun x => jacobian (y x) k i) = (fun z => jacobian z k i) ∘ y from rfl, hEqual]
    exact hSlot.comp hy.contDiffOn hMap
  constructor
  · intro i
    change ContDiffOn ℝ ∞ (fun x => s • (r • ∑ k : Fin 4, jacobian (y x) k i • A k (transition (y x)))) O
    have hh : ContDiffOn ℝ ∞ (fun x => ∑ k : Fin 4, jacobian (y x) k i • A k (transition (y x))) O := by
      apply ContDiffOn.sum
      intro k _
      exact (hj k i).smul ((hA k).comp_contDiffOn hComp)
    exact (contDiffOn_const (c := s)).smul ((contDiffOn_const (c := r)).smul hh)
  · intro i j
    change ContDiffOn ℝ ∞ (fun x => s ^ 2 • (r ^ 2 • ∑ k : Fin 4, ∑ l : Fin 4,
      (jacobian (y x) k i * jacobian (y x) l j) • F (transition (y x)) k l)) O
    have hh : ContDiffOn ℝ ∞ (fun x => ∑ k : Fin 4, ∑ l : Fin 4,
        (jacobian (y x) k i * jacobian (y x) l j) • F (transition (y x)) k l) O := by
      apply ContDiffOn.sum
      intro k _
      apply ContDiffOn.sum
      intro l _
      exact ((hj k i).mul (hj l j)).smul ((hF k l).comp_contDiffOn hComp)
    exact (contDiffOn_const (c := s ^ 2)).smul ((contDiffOn_const (c := r ^ 2)).smul hh)

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

private theorem overlap_weak_congr
    {W : Set E4} {u u' P P' : E4 → Matrix2} {j : Fin 4}
    (h : overlapWeakDerivative W u P j)
    (hu : u =ᵐ[(volume : Measure E4).restrict W] u')
    (hP : P =ᵐ[(volume : Measure E4).restrict W] P') :
    overlapWeakDerivative W u' P' j := by
  intro φ hφ hc hs
  obtain ⟨h1,h2,h3⟩ := h φ hφ hc hs
  have he1 := hP.mono (fun x hx => congrArg (φ x • ·) hx)
  have he2 := hu.mono (fun x hx => congrArg (direction φ j x • ·) hx)
  exact ⟨h1.congr (he1.mono fun x hx => congrArg norm hx),
    h2.congr (he2.mono fun x hx => congrArg norm hx),
    (integral_congr_ae he1).symm.trans (h3.trans (congrArg Neg.neg (integral_congr_ae he2)))⟩

private theorem same_small_patch_gauge_is_smooth
    (U : E4 → SU2) (v : GaugeSecondJet) (a b : Fin 4 → E4 → V)
    (H : Fin 4 → Fin 4 → E4 → V)
    (hv : weakMatrixSecond v) (hRead : (fun x => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hSmooth : ∀ k, ContDiffOn ℝ ∞ (a k) (Metric.ball 0 (3 / 16)) ∧
      ContDiffOn ℝ ∞ (b k) (Metric.ball 0 (3 / 16)))
    (hHSmooth : ∀ i j, ContDiffOn ℝ ∞ (H i j) (Metric.ball 0 (3 / 16)))
    (hRow : ∀ᵐ x ∂(volume : Measure E4).restrict (Metric.ball 0 (1 / 8)), ∀ k,
      v.2.1 k x = overlapRelativeRow (fun y => (U y : Matrix2)) a b k x)
    (hCurvature : ∀ᵐ x ∂(volume : Measure E4).restrict (Metric.ball 0 (1 / 8)), ∀ i j,
      curvatureRow (fun k => a k x) (fun l k => derivativeRow (a k) l x) i j =
        actualAd (U x) (H i j x)) :
    let W := Metric.ball (0 : E4) (1 / 8)
    let ν := (volume : Measure E4).restrict W
    ∃ Usharp : E4 → SU2,
      let mat := fun x => (Usharp x : Matrix2)
      ContDiffOn ℝ ∞ mat W ∧ mat =ᵐ[ν] (fun x => (U x : Matrix2)) ∧
      (∀ x ∈ W, ∀ k, derivativeRow mat k x =
        mat x * matrixRead (b k x) - matrixRead (a k x) * mat x) ∧
      (∀ᵐ x ∂ν, ∀ k, derivativeRow mat k x = v.2.1 k x) ∧
      (∀ x ∈ W, ∀ i j, curvatureRow (fun k => a k x) (fun l k => derivativeRow (a k) l x) i j =
        actualAd (Usharp x) (H i j x)) := by
  classical
  intro W ν
  let O := Metric.ball (0 : E4) (3 / 16)
  let K := Metric.closedBall (0 : E4) (1 / 8)
  let u := fun x => (U x : Matrix2)
  let J := fun l k => derivativeRow (a k) l
  let Jb := fun l k => derivativeRow (b k) l
  have hW : IsOpen W := Metric.isOpen_ball
  have hO : IsOpen O := Metric.isOpen_ball
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hKO : K ⊆ O := Metric.closedBall_subset_ball (by norm_num)
  have hWB : W ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hJet : MatrixOverlapJet W u (overlapRelativeRow u a b)
      (overlapRelativeSecondRow u a b J Jb) :=
    weak_gauge_same_six_rows hW hO hWK (isCompact_closedBall _ _) hKO hWB U v a b hv hRead hSmooth hRow
  obtain ⟨g, hg, hgu⟩ :=
    weak_six_gives_same_continuous_on_small_ball (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
      u (overlapRelativeRow u a b) (overlapRelativeSecondRow u a b J Jb) hJet
  have hGroup : ∀ x ∈ W, g x ∈ (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
    apply mem_closed_on_open_of_ae hW hg isClosed_SU2
    filter_upwards [hgu] with x hx
    rw [hx]
    exact (U x).property
  let Usharp : E4 → SU2 := fun x => if hx : x ∈ W then ⟨g x, hGroup x hx⟩ else U x
  let mat := fun x => (Usharp x : Matrix2)
  have hEq : EqOn mat g W := by
    intro x hx
    simp only [mat, Usharp, dite_eq_left hx]
  have hMatCont : ContinuousOn mat W := hg.congr hEq
  have hMatAE : mat =ᵐ[ν] u := by
    filter_upwards [hgu, ae_restrict_mem (μ := volume) hW.measurableSet] with x hx hW'
    exact (hEq hW').trans hx
  have hAeP (i : Fin 4) : overlapRelativeRow u a b i =ᵐ[ν] overlapRelativeRow mat a b i :=
    hMatAE.symm.mono fun x hx => by simp only [overlapRelativeRow, hx]
  have hAeQ (j i : Fin 4) : overlapRelativeSecondRow u a b J Jb j i =ᵐ[ν]
      overlapRelativeSecondRow mat a b J Jb j i :=
    hMatAE.symm.mono fun x hx => by simp only [overlapRelativeSecondRow, overlapRelativeRow, hx]
  have hMatJet : MatrixOverlapJet W mat (overlapRelativeRow mat a b)
      (overlapRelativeSecondRow mat a b J Jb) :=
    ⟨hJet.1.ae_eq hMatAE.symm,
      fun i => ⟨(hJet.2.1 i).1.ae_eq (hAeP i),
        overlap_weak_congr (hJet.2.1 i).2 hMatAE.symm (hAeP i)⟩,
      fun j i => ⟨(hJet.2.2 j i).1.ae_eq (hAeQ j i),
        overlap_weak_congr (hJet.2.2 j i).2 (hAeP i) (hAeQ j i)⟩⟩
  obtain ⟨read, _, hReadMap, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨mulR, starR, _, hMul, hStar, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hWO : W ⊆ O := hWK.trans hKO
  have hColorRows (k : Fin 4) : ContDiffOn ℝ ∞ (fun x => matrixRead (a k x)) W ∧
      ContDiffOn ℝ ∞ (fun x => matrixRead (b k x)) W := by
    simpa only [Function.comp_def, hReadMap] using
      And.intro (read.contDiff.comp_contDiffOn ((hSmooth k).1.mono hWO))
        (read.contDiff.comp_contDiffOn ((hSmooth k).2.mono hWO))
  have hMulCont {f g : E4 → Matrix2} (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
      ContinuousOn (fun x => f x * g x) W := by
    simpa only [Function.comp_def, hMul] using (mulR.continuous.comp_continuousOn hf).clm_apply hg
  have hRowCont (k : Fin 4) : ContinuousOn (overlapRelativeRow mat a b k) W :=
    (hMulCont hMatCont (hColorRows k).2.continuousOn).sub
      (hMulCont (hColorRows k).1.continuousOn hMatCont)
  have hDeriv := (the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
    W mat (overlapRelativeRow mat a b) (overlapRelativeSecondRow mat a b J Jb)
      hW hWB hMatCont hRowCont hMatJet).1
  obtain ⟨hMatSmooth, _, hClassical⟩ := the_actual_relative_gauge_rows_make_the_same_transition_smooth
    W Usharp (fun k x => matrixRead (a k x)) (fun k x => matrixRead (b k x)) hW hColorRows hDeriv
  refine ⟨Usharp, hMatSmooth, hMatAE, hClassical, ?_, ?_⟩
  · filter_upwards [hMatAE, hRow, ae_restrict_mem (μ := volume) hW.measurableSet] with x hEqU hWeak hx
    intro k
    change D (fun y => (Usharp y : Matrix2)) k x = v.2.1 k x
    rw [hClassical x hx k, hWeak k]
    change mat x * matrixRead (b k x) - matrixRead (a k x) * mat x =
      u x * matrixRead (b k x) - matrixRead (a k x) * u x
    rw [hEqU]
  · intro x hx i j
    let F := fun y => curvatureRow (fun k => a k y) (fun l k => J l k y) i j
    let F₂ := fun y => actualAd (Usharp y) (H i j y)
    have hF : ContinuousOn (fun y => matrixRead (F y)) W := by
      have hJa (d k : Fin 4) := smooth_direction_on hO (hSmooth k).1 d
      have hFsm : ContDiffOn ℝ ∞ F O :=
        ((hJa i j).sub (hJa j i)).add ((bracket.contDiff.comp_contDiffOn (hSmooth i).1).clm_apply (hSmooth j).1)
      simpa only [Function.comp_def, hReadMap] using read.continuous.comp_continuousOn (hFsm.continuousOn.mono hWO)
    have hHread : ContinuousOn (fun y => matrixRead (H i j y)) W := by
      simpa only [Function.comp_def, hReadMap] using read.continuous.comp_continuousOn ((hHSmooth i j).continuousOn.mono hWO)
    have hF₂ : ContinuousOn (fun y => matrixRead (F₂ y)) W := by
      have hStarMat : ContinuousOn (fun y => star (mat y)) W := by
        simpa only [Function.comp_def, hStar] using starR.continuous.comp_continuousOn hMatCont
      simpa only [F₂, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2,
        su2_inv_eq_star, mat] using hMulCont (hMulCont hMatCont hHread) hStarMat
    have hFAE : (fun y => matrixRead (F y)) =ᵐ[ν] fun y => matrixRead (F₂ y) := by
      filter_upwards [hMatAE, hCurvature] with y hEqU hr
      have hb : Usharp y = U y := Subtype.ext hEqU
      simp only [F, F₂, J, hb, hr i j]
    exact the_original_adjoint_rows_read_the_same_unitary_matrix.1
      ((the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
        W _ _ hW hF hF₂ hFAE) hx)

theorem the_actual_observed_countable_connection_has_its_same_smooth_infinity_patch_gauges :
    ExpectedActualObservedCountableConnectionKeepsItsSamePlateauMass := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows.the_actual_observed_countable_connection_has_its_same_smooth_infinity_patch_rows
      m basisColor ν ell K₀ O U θ g₀ A J M E₀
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
    hαPositive, hαGlobal, hInfinity, hFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, hInfinity, ?_⟩
  obtain ⟨Gu, Av, hNormalize, hSmoothGu, hTransition, hSmoothAv, hFrameRows,
    hFrameCurvature, hExactRows, hFrameEnergy, hFrameIntegral, hDyadic⟩ := hFrame
  refine ⟨Gu, Av, hNormalize, hSmoothGu, hTransition, hSmoothAv, hFrameRows,
    hFrameCurvature, hExactRows, hFrameEnergy, hFrameIntegral, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let p (i : Option I) (x : E4) : E4 := r⁻¹ • (x - centerAll i)
  let aLim (i : Option I) : Fin 4 → E4 → V := nativeLimitValue basisColor (L i)
  let Fcl (i : Option I) (x : E4) : Fin 4 → Fin 4 → V :=
    curvatureRow (fun k => aLim i k x) (fun d k => derivativeRow (aLim i k) d x)
  let Fv (i : Option I) (x : E4) (k l : Fin 4) : V :=
    r⁻¹ ^ 2 • Fcl i (p i x) k l
  let Fglobal (x : E4) (k l : Fin 4) : V :=
    actualAd ((Gu (indexAt x) x)⁻¹) (Fv (indexAt x) x k l)
  obtain ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hFamily⟩ := hDyadic
  refine ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
  intro radius hRadius a a' b' b band outer B Gv Br Gr gFlat dFlat
  obtain ⟨sPatch, δ, patchCenters, hsPatch, hsPatchLe, hδ, hδOuter, hCentersBand, hBandCover,
    hClosedPatch, Rnew, hRnew, hRδ, hPartition, hPatchCover, hPatchEnergy, hCoulomb⟩ :=
    hFamily radius hRadius
  refine ⟨sPatch, δ, patchCenters, hsPatch, hsPatchLe, hδ, hδOuter, hCentersBand, hBandCover,
    hClosedPatch, Rnew, hRnew, hRδ, hPartition, hPatchCover, hPatchEnergy, ?_⟩
  obtain ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
    hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCoulomb⟩ := hCoulomb
  refine ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
    hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, ?_⟩
  intro n rPatch c hc ψ Jpatch Hpatch energy
  obtain ⟨AinPatch, aPatch, Fchart, gaugeJet, UPatch, a₄, hAin, hJ, hFchart, hEnergyInt,
    hEnergy, hSmall, hJet, hMeas, hRead, hGaugeDiff, hNormal, hDelta, hRead₄,
    hSmall₄, hBound, hCurvature, hTail⟩ := hCoulomb n c hc
  refine ⟨AinPatch, aPatch, Fchart, gaugeJet, UPatch, a₄, hAin, hJ, hFchart, hEnergyInt,
    hEnergy, hSmall, hJet, hMeas, hRead, hGaugeDiff, hNormal, hDelta, hRead₄,
    hSmall₄, hBound, hCurvature, ?_⟩
  intro hn
  obtain ⟨hW16, aSmooth, hASmooth, hASAe, hFlat⟩ := hTail hn
  refine ⟨hW16, aSmooth, hASmooth, hASAe, hFlat, ?_⟩
  let Osmall := Metric.ball (0 : E4) (3 / 16)
  let Wsmall := Metric.ball (0 : E4) (1 / 8)
  let νsmall := (volume : Measure E4).restrict Wsmall
  let source := fun k x => sPatch • Br rPatch k (ψ x)
  have hWBall : Wsmall ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hSub : νsmall ≤ μ := Measure.restrict_mono hWBall le_rfl
  have hrPos : 0 < rPatch := div_pos hRnew (by positivity)
  have hAway : ∀ x ∈ Osmall, rPatch • (c + sPatch • x) ≠ 0 := by
    intro x hx
    have hBall : x ∈ Ball := Metric.ball_subset_ball (by norm_num : (3 / 16 : ℝ) ≤ 1) hx
    have hy : ψ x ∈ outer := hClosedPatch c hc ⟨x, Metric.ball_subset_closedBall hBall, rfl⟩
    apply smul_ne_zero hrPos.ne'
    intro hz
    have hf : (1 / 4 : ℝ) < ‖ψ x‖ := hy.1
    rw [show ψ x = 0 from hz, norm_zero] at hf
    norm_num at hf
  have hFglobal := same_global_curvature_smooth Av Fglobal hSmoothAv
    (fun x i j => ((hExactRows x).1 i j).1)
  have hGeometry : (∀ i, ContDiffOn ℝ ∞ (source i) Osmall) ∧
      (∀ i j, ContDiffOn ℝ ∞ (Hpatch i j) Osmall) :=
    same_infinity_patch_source_curvature_smooth Osmall Av Fglobal c rPatch sPatch hSmoothAv hFglobal hAway
  have hIn : ∀ᵐ x ∂νsmall, ∀ k, (AinPatch k).val.1 x = source k x :=
    ae_mono hSub (ae_all_iff.mpr hAin)
  have hGaugeRow : ∀ᵐ x ∂νsmall, ∀ k,
      gaugeJet.2.1 k x = overlapRelativeRow (fun y => (UPatch y : Matrix2)) aSmooth source k x := by
    filter_upwards [ae_mono hSub hGaugeDiff, hIn, hASAe] with x hDiff hA hS
    intro k
    rw [hDiff k, hA k, ← hS.1 k]
    rfl
  exact same_small_patch_gauge_is_smooth UPatch gaugeJet aSmooth source Hpatch hJet hRead
    (fun k => ⟨hASmooth k, hGeometry.1 k⟩) hGeometry.2 hGaugeRow
    (hASAe.mono fun _ hS => hS.2.2)


end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges

-- Keep the proof's recursion allowance for the separately appended whole-type check.
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
