import KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesRecoverTheirActualPhysicalCurvatureRows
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

def ExpectedActualObservedCountableConnectionKeepsItsSameSmallNormalizedInfinityPatches : Prop :=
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
                                     physicalF i y k l = actualAd (hlate i j y) (physicalF j y k l))))))) ∧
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


open OriginalGoodBallCoulombHasItsSameHolderFields
  (innerBall SameGraph6 the_same_actual_color_rows_have_one_holder_subsequence)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead fieldColor derivativeColor)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem fixed_ball_color_sum_l6 {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (μW : Measure E4) (g : Fin m → E4 → ℝ) (L : ℝ)
    (hg : ∀ c, MemLp (g c) 6 μW)
    (hL : ∀ c, (eLpNorm (g c) 6 μW).toReal ≤ L) :
    MemLp (fun x => ∑ c : Fin m, g c x • b c) 6 μW ∧
      (eLpNorm (fun x => ∑ c : Fin m, g c x • b c) 6 μW).toReal ≤ (m : ℝ) * L := by
  let f (c : Fin m) (x : E4) := g c x • b c
  have hfMeas (c : Fin m) : AEStronglyMeasurable (f c) μW := (hg c).aestronglyMeasurable.smul_const (b c)
  have hf (c : Fin m) : eLpNorm (f c) 6 μW = eLpNorm (g c) 6 μW := by
    apply eLpNorm_congr_norm_ae (hfMeas c) (hg c).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by simp [f, norm_smul, b.norm_eq_one])
  have hMem (c : Fin m) : MemLp (f c) 6 μW :=
    (hf c).trans_lt (hg c).eLpNorm_lt_top
  have hSum : MemLp (fun x => ∑ c : Fin m, f c x) 6 μW :=
    memLp_finsetSum _ (fun c _ => hMem c)
  have hLe : eLpNorm (∑ c : Fin m, f c) 6 μW ≤ ∑ c : Fin m, eLpNorm (f c) 6 μW :=
    eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 6)
  have hFinite : (∑ c : Fin m, eLpNorm (f c) 6 μW) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun c _ => (hMem c).eLpNorm_ne_top
  have hBound : (eLpNorm (∑ c : Fin m, f c) 6 μW).toReal ≤ (m : ℝ) * L := by
    calc
      _ ≤ (∑ c : Fin m, eLpNorm (f c) 6 μW).toReal := ENNReal.toReal_mono hFinite hLe
      _ = ∑ c : Fin m, (eLpNorm (g c) 6 μW).toReal := by
        rw [ENNReal.toReal_sum (fun c _ => (hMem c).eLpNorm_ne_top)]
        simp only [hf]
      _ ≤ ∑ _ : Fin m, L := Finset.sum_le_sum (fun c _ => hL c)
      _ = _ := by simp
  have hApply : (∑ c : Fin m, f c) = (fun x => ∑ c : Fin m, f c x) := by
    funext x
    simp only [Finset.sum_apply]
  rw [hApply] at hBound
  exact ⟨hSum, hBound⟩

private theorem same_smooth_rows_have_uniform_size {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (E Z Q C₃ C₆ Csec : ℝ) (hE : 0 < E) (hZ : 0 ≤ Z) (hQ : 0 ≤ Q)
    (hC₃ : 0 < C₃) (hC₆ : 0 < C₆) (hCsec : 0 < Csec) :
    ∃ Csup : ℝ, 0 < Csup ∧
    ∀ (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (Asmooth : Fin 4 → E4 → V),
      let O := Metric.ball (0 : E4) (3 / 16)
      let W := Metric.ball (0 : E4) (1 / 8)
      let μW := (volume : Measure E4).restrict W
      let J := fun j k => derivativeRow (Asmooth k) j
      SamePhysicalLocalW16 b a a₄ (fun _ => 1) E Z Q C₃ C₆ Csec 0 →
      (∀ k, ContDiffOn ℝ ∞ (Asmooth k) O) →
      (∀ᵐ x ∂μW, (∀ k, Asmooth k x = (a k).val.1 x) ∧
        ∀ j k, J j k x = (a k).val.2 j x) →
      (∀ k x, x ∈ W → ‖Asmooth k x‖ ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) ∧
      (∀ j k, MemLp (J j k) 6 μW ∧
        (eLpNorm (J j k) 6 μW).toReal ≤ Csup * (‖a₄‖ + ‖a₄‖ ^ 2)) := by
  classical
  let K := Metric.closedBall (0 : E4) (1 / 8)
  let μK := (volume : Measure E4).restrict K
  let μI := (volume : Measure E4).restrict innerBall
  have hKI : K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC, hHolder⟩ :=
    the_same_actual_color_rows_have_one_holder_subsequence K (isCompact_closedBall _ _) hKI
  let A₁ := C₃ * (1 + E + Z) * ((2 : ℝ) ^ (1 / 4 : ℝ) * 2)
  let B₀ := Csec * A₁
  let D₁ := C₆ * (1 + E + Z) * A₁
  let D₂ := C₆ * Q * A₁ ^ 2
  let B₁ := D₁ + D₂
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hB₁ : 0 ≤ B₁ := add_nonneg hD₁ hD₂
  let Csup := 1 + (m : ℝ) * (C * (B₀ + 4 * B₁) + B₁)
  have hCsup : 0 < Csup := by dsimp [Csup]; positivity
  have hSup₀ : (m : ℝ) * (C * (B₀ + 4 * B₁)) ≤ Csup := by
    dsimp [Csup]
    rw [mul_add]
    linarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hB₁]
  have hSup₁ : (m : ℝ) * B₁ ≤ Csup := by
    dsimp [Csup]
    rw [mul_add]
    have h : 0 ≤ (m : ℝ) * (C * (B₀ + 4 * B₁)) := by positivity
    linarith
  refine ⟨Csup, hCsup, ?_⟩
  intro a a₄ Asmooth O W μW J hW16 hSmooth hSame
  let t := ‖a₄‖
  let S := t + t ^ 2
  have ht : 0 ≤ t := norm_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have htS : t ≤ S := by dsimp [S]; linarith [sq_nonneg t]
  have ht₂S : t ^ 2 ≤ S := by dsimp [S]; linarith
  let u := fieldColor b a
  let d := derivativeColor b a
  obtain ⟨_, _, hu, hd, _, _, huBound, hdBound, _, _, _, _, _, v, _, _, _, hv, hvd⟩ := hW16
  have huSix (c : Fin m) (k : Fin 4) : (eLpNorm (u c k) 6 μI).toReal ≤ B₀ * S := by
    calc
      _ = ‖(hu c k).toLp (u c k)‖ := (Lp.norm_toLp _ _).symm
      _ ≤ B₀ * t := by
        convert huBound c k using 1
        dsimp [B₀, A₁, t]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htS hB₀
  have hdSix (c : Fin m) (j k : Fin 4) : (eLpNorm (d c j k) 6 μI).toReal ≤ B₁ * S := by
    have hRaw : ‖(hd c j k).toLp (d c j k)‖ ≤ D₁ * t + D₂ * t ^ 2 := by
      convert hdBound c j k using 1
      dsimp [D₁, D₂, A₁, t]
      ring
    calc
      _ = ‖(hd c j k).toLp (d c j k)‖ := (Lp.norm_toLp _ _).symm
      _ ≤ D₁ * t + D₂ * t ^ 2 := hRaw
      _ ≤ D₁ * S + D₂ * S :=
        add_le_add (mul_le_mul_of_nonneg_left htS hD₁) (mul_le_mul_of_nonneg_left ht₂S hD₂)
      _ = _ := (add_mul _ _ _).symm
  obtain ⟨w, _, _, _, hwAe, hwNorm, _⟩ :=
    hHolder m (fun _ => u) (fun _ => d) (B₀ * S) (B₁ * S)
      (mul_nonneg hB₀ hS) (mul_nonneg hB₁ hS)
      (fun _ c => ⟨v c, hv c, hvd c⟩) (fun _ => huSix) (fun _ => hdSix)
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hWO : W ⊆ O := Metric.ball_subset_ball (by norm_num)
  have hμWK : μW ≤ μK := Measure.restrict_mono hWK le_rfl
  have hμWI : μW ≤ μI := hμWK.trans (Measure.restrict_mono hKI le_rfl)
  constructor
  · intro k x hx
    have hColor (c : Fin m) : colorRead b c (Asmooth k x) = w 0 c k ⟨x, hWK hx⟩ := by
      let Wread (y : E4) := if hy : y ∈ K then w 0 c k ⟨y, hy⟩ else 0
      have hRead : ContinuousOn Wread W := by
        let R : W → K := fun y => ⟨y, hWK y.2⟩
        have hR : Continuous R := continuous_subtype_val.subtype_mk _
        apply continuousOn_iff_continuous_domRestrict.mpr
        exact ((w 0 c k).continuous.comp hR).congr (fun y => by
          simp [Wread, R, hWK y.2])
      have hSmoothRead : ContinuousOn (fun y => colorRead b c (Asmooth k y)) W :=
        (colorRead b c).continuous.comp_continuousOn ((hSmooth k).continuousOn.mono hWO)
      have hAe : (fun y => colorRead b c (Asmooth k y)) =ᵐ[μW] Wread := by
        filter_upwards [hSame, ae_mono hμWK (hwAe 0 c k),
          ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet]
          with y hy hwy hyW
        rw [hy.1 k]
        simpa only [u, fieldColor, Wread, dite_eq_left (hWK hyW)] using (hwy (hWK hyW)).symm
      have hEq := Measure.eqOn_open_of_ae_eq hAe Metric.isOpen_ball hSmoothRead hRead hx
      simpa only [Wread, dite_eq_left (hWK hx)] using hEq
    calc
      ‖Asmooth k x‖ = ‖∑ c : Fin m, colorRead b c (Asmooth k x) • b c‖ := by
        congr 1
        exact (b.sum_repr _).symm
      _ ≤ ∑ c : Fin m, ‖colorRead b c (Asmooth k x) • b c‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, C * (B₀ * S + 4 * (B₁ * S)) := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [norm_smul, b.norm_eq_one, mul_one, hColor c] using hwNorm 0 c k ⟨x, hWK hx⟩
      _ = ((m : ℝ) * (C * (B₀ + 4 * B₁))) * S := by simp; ring
      _ ≤ Csup * S := mul_le_mul_of_nonneg_right hSup₀ hS
  · intro j k
    have hdSmall (c : Fin m) : MemLp (d c j k) 6 μW := (hd c j k).mono_measure hμWI
    have hNormSmall (c : Fin m) : (eLpNorm (d c j k) 6 μW).toReal ≤ B₁ * S :=
      (ENNReal.toReal_mono (hd c j k).eLpNorm_ne_top (eLpNorm_mono_measure _ hμWI)).trans
        (hdSix c j k)
    have hJh : J j k =ᵐ[μW] fun x => ∑ c : Fin m, d c j k x • b c := by
      filter_upwards [hSame] with x hx
      change J j k x = ∑ c : Fin m, colorRead b c ((a k).val.2 j x) • b c
      rw [hx.2 j k]
      exact (b.sum_repr _).symm
    obtain ⟨hMem, hNorm⟩ := fixed_ball_color_sum_l6 b μW (fun c => d c j k) (B₁ * S) hdSmall hNormSmall
    refine ⟨hMem.ae_eq hJh.symm, ?_⟩
    rw [eLpNorm_congr_ae hJh]
    exact hNorm.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSup₁ hS)


open private physical_coordinate_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesRecoverTheirActualPhysicalCurvatureRows

private theorem fixed_annular_energy_controls_the_same_patches
    (centers : Finset E4) (f : ℕ → E4 → E4 → ℝ)
    (hNonneg : ∀ n c x, 0 ≤ f n c x)
    (hInt : ∀ n c, c ∈ centers → IntegrableOn (f n c) ClosedBall (volume : Measure E4))
    (hSum : Summable (fun n => ∑ c ∈ centers, ∫ x in ClosedBall, f n c x ∂(volume : Measure E4))) :
    let energy := fun n => ∑ c ∈ centers, ∫ x in ClosedBall, f n c x ∂(volume : Measure E4)
    (∀ n, 0 ≤ energy n) ∧ Tendsto energy atTop (𝓝 0) ∧
    ∀ n c, c ∈ centers → (∫ x in Ball, f n c x ∂(volume : Measure E4)) ≤ energy n := by
  intro energy
  have hClosedNonneg (n : ℕ) (c : E4) :
      0 ≤ ∫ x in ClosedBall, f n c x ∂(volume : Measure E4) :=
    integral_nonneg (hNonneg n c)
  refine ⟨fun n => Finset.sum_nonneg (fun c _ => hClosedNonneg n c), hSum.tendsto_atTop_zero, ?_⟩
  intro n c hc
  calc
    (∫ x in Ball, f n c x ∂(volume : Measure E4)) ≤
        (∫ x in ClosedBall, f n c x ∂(volume : Measure E4)) :=
      setIntegral_mono_set (hInt n c hc) (Filter.Eventually.of_forall (hNonneg n c))
        (Filter.Eventually.of_forall Metric.ball_subset_closedBall)
    _ ≤ energy n := Finset.single_le_sum (fun c' _ => hClosedNonneg n c') hc

private theorem fixed_annular_size_tends_to_zero
    (energy : ℕ → ℝ) (C Csup : ℝ) (hEnergy : Tendsto energy atTop (𝓝 0)) :
    Tendsto (fun n => Csup * (C * Real.sqrt (energy n) + (C * Real.sqrt (energy n)) ^ 2))
      atTop (𝓝 0) := by
  have hRoot := (Real.continuous_sqrt.continuousAt.tendsto.comp hEnergy)
  have hAlpha : Tendsto (fun n => C * Real.sqrt (energy n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using tendsto_const_nhds.mul hRoot
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
    tendsto_const_nhds.mul (hAlpha.add (hAlpha.pow 2))

private theorem same_normalized_annular_patch_bounds
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (c : E4) (a : E4 → V) (B : ℝ)
    (hSmooth : ContDiffOn ℝ ∞ a (Metric.ball (0 : E4) (3 / 16)))
    (hValue : ∀ x ∈ Metric.ball (0 : E4) (1 / 8), ‖a x‖ ≤ B) :
    let W := Metric.ball (0 : E4) (1 / 8)
    let μW : Measure E4 := volume.restrict W
    let P := fun (x : E4) => c + s • x
    let aAnn := fun (z : E4) => r • ((r * s)⁻¹ • a ((r * s)⁻¹ • (r • z - r • c)))
    let jAnn := fun j x => derivativeRow aAnn j (P x)
    (∀ j, MemLp (derivativeRow a j) 6 μW ∧ (eLpNorm (derivativeRow a j) 6 μW).toReal ≤ B) →
    (∀ x ∈ W, aAnn (P x) = s⁻¹ • a x ∧ ‖aAnn (P x)‖ ≤ s⁻¹ * B) ∧
    ∀ j, (∀ x ∈ W, jAnn j x = (s^2)⁻¹ • derivativeRow a j x) ∧
      MemLp (jAnn j) 6 μW ∧ (eLpNorm (jAnn j) 6 μW).toReal ≤ (s^2)⁻¹ * B := by
  intro W μW P aAnn jAnn hJet
  have hScale : r * (r * s)⁻¹ = s⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hScale' : (r * s)⁻¹ * r = s⁻¹ := by rw [mul_comm, hScale]
  have haAnn : aAnn = fun z => s⁻¹ • a (s⁻¹ • (z - c)) := by
    funext z
    simp only [aAnn, ← smul_sub, smul_smul, hScale, hScale']
  have hCoord (x : E4) : s⁻¹ • (P x - c) = x := by
    simp only [P, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  constructor
  · intro x hx
    have hRead : aAnn (P x) = s⁻¹ • a x := by
      rw [haAnn]
      exact congrArg (fun y => s⁻¹ • a y) (hCoord x)
    refine ⟨hRead, ?_⟩
    rw [hRead, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact mul_le_mul_of_nonneg_left (hValue x hx) (inv_nonneg.mpr hs.le)
  · intro j
    have hRead (x : E4) (hx : x ∈ W) : jAnn j x = (s^2)⁻¹ • derivativeRow a j x := by
      have hIn : s⁻¹ • (P x - c) ∈ Metric.ball (0 : E4) (3 / 16) := by
        rw [hCoord]
        exact Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 3 / 16) hx
      have hRow := (physical_coordinate_pullback a (Metric.ball (0 : E4) (3 / 16))
        Metric.isOpen_ball hSmooth s⁻¹ c (P x) hIn).2 j
      change derivativeRow aAnn j (P x) = (s^2)⁻¹ • derivativeRow a j x
      rw [haAnn, hRow, hCoord, inv_pow]
    have hAe : jAnn j =ᵐ[μW] ((s^2)⁻¹ • derivativeRow a j) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet] with x hx
      exact hRead x hx
    have hScaled : MemLp ((s^2)⁻¹ • derivativeRow a j) 6 μW :=
      (hJet j).1.const_smul (s^2)⁻¹
    refine ⟨hRead, hScaled.ae_eq hAe.symm, ?_⟩
    rw [eLpNorm_congr_ae hAe, eLpNorm_const_smul ((s^2)⁻¹) (derivativeRow a j) 6 μW,
      ENNReal.toReal_mul, toReal_enorm,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    exact mul_le_mul_of_nonneg_left (hJet j).2 (inv_nonneg.mpr (sq_nonneg s))



open Lean Meta Elab Tactic in
private def isQuantitativeAttachment (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | .app (.app (.const name _) _) (.lam binder _ _ _) =>
    name == ``_root_.Exists && binder.eraseMacroScopes == anchor

  | _ => false

open Lean Meta Elab Tactic in
private def containsQuantitativeAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isQuantitativeAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryQuantitativeSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isQuantitativeAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsQuantitativeAttachment anchor target then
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
          let leftUnchanged := !containsQuantitativeAttachment anchor args[0]!
          let kept := if leftUnchanged then oldLeft else oldRight
          let changed := if leftUnchanged then oldRight else oldLeft
          let keptType := if leftUnchanged then args[0]! else args[1]!
          unless ← isDefEq keptType (← inferType kept) do
            throwError "An unchanged conjunct differs from its original proof"
          let keepName :=
            if isQuantitativeAttachment `rad keptType && containsQuantitativeAttachment `invEnergy keptType then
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
elab "carry_prior_to_uniform_bound" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryQuantitativeSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo



private theorem attach_the_same_quantitative_annular_patches
    (h : ExpectedActualObservedCountableConnectionKeepsItsSamePhysicalInfinityCurvatureRows) :
    ExpectedActualObservedCountableConnectionKeepsItsSameSmallNormalizedInfinityPatches := by
  carry_prior_to_uniform_bound h at Csup
  obtain ⟨Ulate, Alate, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hStages, hPhysical⟩ :=
    hPreviousTail
  obtain ⟨Csup, hCsup, hNorms⟩ := same_smooth_rows_have_uniform_size (X := X) basisColor
    Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec hEboot hZboot hQboot hCboot₃ hCboot₆ hCbootSec
  refine ⟨Csup, ?_⟩
  intro Late
  refine ⟨Ulate, Alate, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup, ?_, ?_⟩
  · intro n r c hc ψ J H energy
    obtain ⟨Ain, a, Fchart, v, U, a₄, hAin, hJ, hFchart, hInt, hEnergy, hEnergySmall,
      hJet, hMeas, hRead, hGaugeDiff, hNormal, hDelta, hRead₄, hSmall₄, hBound, hCurvature,
      hTail⟩ := hStages n c hc
    refine ⟨Ain, a, Fchart, v, U, a₄, hAin, hJ, hFchart, hInt, hEnergy, hEnergySmall,
      hJet, hMeas, hRead, hGaugeDiff, hNormal, hDelta, hRead₄, hSmall₄, hBound, hCurvature, ?_⟩
    intro hn
    obtain ⟨hW16, Asmooth, hSmooth, hSame, hASD, hGauge⟩ := hTail hn
    obtain ⟨hValueSize, hJetSize⟩ := hNorms a a₄ Asmooth hW16 hSmooth
      (hSame.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
    exact ⟨hW16, Asmooth, hSmooth, hValueSize, hJetSize, hSame, hASD, hGauge⟩
  · intro rad patch punctured scale center W P Q Wphys Flate physicalGauge physicalA physicalF
      hlate Jphys actualFphys originalDensity Eann αbound qbound μW Pann Aann Jann
    obtain ⟨_, _, _, hRad, _, _, _, _, hChange, _, _, hSum⟩ := hShell
    have hs : 0 < s := by assumption
    have hC : 0 < C := by assumption
    let f (n : ℕ) (c x : E4) :=
      coordinateTwoSquare (fun k l => (rad n * s)^2 • Gv k l (patch n c x))
    have hF0 (n : ℕ) (c x : E4) : 0 ≤ f n c x := by
      unfold f coordinateTwoSquare
      positivity
    have hInt (n : ℕ) (c : E4) (hc : c ∈ centers) :
        IntegrableOn (f n c) ClosedBall (volume : Measure E4) :=
      (hChange n c hc ClosedBall Metric.isClosed_closedBall.measurableSet (Subset.rfl)).1
    obtain ⟨hEnergy0, hEnergyTend, hEnergyPatch⟩ :=
      fixed_annular_energy_controls_the_same_patches centers f hF0 hInt hSum
    have hStageEnergy (i : Late) :
        (∫ x, coordinateTwoSquare (fun j k => s ^ 2 • Gr (rad i.1.1) j k (Pann i x)) ∂μ) ≤
          Eann i.1.1 := by
      have hScalar : s ^ 2 * (rad i.1.1)^2 = (rad i.1.1 * s)^2 := by ring
      change (∫ x in Ball, coordinateTwoSquare (fun j k => s ^ 2 •
        Gr (rad i.1.1) j k (Pann i x)) ∂(volume : Measure E4)) ≤ Eann i.1.1
      calc
        _ = (∫ x in Ball, f i.1.1 i.2.1 x ∂(volume : Measure E4)) := by
          apply integral_congr_ae
          exact .of_forall fun x => by simp only [f, Gr, Pann, patch, smul_smul, hScalar]
        _ ≤ _ := hEnergyPatch i.1.1 i.2.1 i.2.2
    have hLate (i : Late) :
        (∀ k, ContDiffOn ℝ ∞ (Alate i k) (Metric.ball (0 : E4) (3 / 16))) ∧
        (∀ k x, x ∈ W → ‖Alate i k x‖ ≤ qbound i.1.1) ∧
        (∀ j k, MemLp (derivativeRow (Alate i k) j) 6 μW ∧
          (eLpNorm (derivativeRow (Alate i k) j) 6 μW).toReal ≤ qbound i.1.1) := by
      obtain ⟨_, a, _, _, _, a₄, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBound, _, hAt⟩ :=
        hStages i.1.1 i.2.1 i.2.2
      obtain ⟨hW16, Asmooth, hSmooth, hSame, _, _, _, _, _, _, _, _, hSaved⟩ := hAt i.1.2
      have hAlpha : ‖a₄‖ ≤ αbound i.1.1 := by
        refine le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hBound.trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hStageEnergy i)) hC.le
      have hSize : Csup * (‖a₄‖ + ‖a₄‖ ^ 2) ≤ qbound i.1.1 := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add hAlpha (pow_le_pow_left₀ (norm_nonneg _) hAlpha 2)) hCsup.le
      obtain ⟨hValue, hJet⟩ := hNorms a a₄ Asmooth hW16 hSmooth
        (hSame.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
      rw [hSaved] at hSmooth hValue hJet
      exact ⟨hSmooth, fun k x hx => (hValue k x hx).trans hSize, fun j k =>
        ⟨(hJet j k).1, (hJet j k).2.trans hSize⟩⟩
    have hNormalized (i : Late) (k : Fin 4) :=
      same_normalized_annular_patch_bounds (rad i.1.1) s (hRad i.1.1).1 hs i.2.1
        (Alate i k) (qbound i.1.1) ((hLate i).1 k) ((hLate i).2.1 k)
        (fun j => (hLate i).2.2 j k)
    refine ⟨hEnergy0, hEnergyTend, fixed_annular_size_tends_to_zero Eann C Csup hEnergyTend,
      ?_, ?_, hPhysical⟩
    · intro i k x hx
      exact ⟨(hLate i).2.1 k x hx, (hNormalized i k).1 x hx⟩
    · intro i j k
      exact ⟨(hLate i).2.2 j k |>.1, (hLate i).2.2 j k |>.2, (hNormalized i k).2 j⟩

theorem the_actual_observed_countable_connection_keeps_its_same_small_normalized_infinity_patches :
    ExpectedActualObservedCountableConnectionKeepsItsSameSmallNormalizedInfinityPatches :=
  attach_the_same_quantitative_annular_patches
    the_actual_observed_countable_connection_keeps_its_same_physical_infinity_curvature_rows


end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 18000000
