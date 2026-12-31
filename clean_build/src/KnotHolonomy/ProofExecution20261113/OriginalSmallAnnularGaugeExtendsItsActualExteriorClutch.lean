import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian
import KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeFillsItsActualFullTraceSphere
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeExtendsItsActualExteriorClutch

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

def ExpectedActualExteriorClutchOfSmallAnnularGauge : Prop :=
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
                                                     ∀ l, NGlue ≤ l →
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
                                                           (baseRad (k l)) ^ 4 * originalDensity (baseRad (k l) • x))))))))) ∧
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

open private matrixEntry from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

open KnotHolonomy.Dots.Development.GaugeGeometry
  (matrix_contDiffAt_mul_coordinates matrix_differentiableAt_mul matrix_fderiv_mul_apply)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (actualSpecialUnitaryVelocity firstDet the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeWeakGaugeValue)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix transformedValue)
open private actualRead actualRead_eq actualProject read_actualProject
  actualRead_injective realStar matrixRead_spec skewTracePart_fixed from
  KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open private su2_inv_eq_star su2_inv_mul_self su2_mul_inv_self from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private second_row_symmetry from KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature

private theorem classical_overlap_curvature (S : Set E4) (hS : IsOpen S)
    (g : E4 → Matrix2) (A D : Fin 4 → E4 → Matrix2)
    (hg : ContDiffOn ℝ ∞ g S) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) S)
    (hD : ∀ k, ContDiffOn ℝ ∞ (D k) S)
    (hUnit : ∀ y ∈ S, g y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hRows : ∀ y ∈ S, ∀ k, derivativeRow g k y = g y * D k y - A k y * g y)
    (y : E4) (hy : y ∈ S) (k l : Fin 4) :
    nativeMatrixCurvature A (fun d i => derivativeRow (A i) d) k l y =
      g y * nativeMatrixCurvature D (fun d i => derivativeRow (D i) d) k l y * (g y)ᴴ := by
  have hNy : S ∈ 𝓝 y := hS.mem_nhds hy
  have hgAt := (hg.contDiffAt hNy).differentiableAt (by simp)
  have hAAt (i : Fin 4) := ((hA i).contDiffAt hNy).differentiableAt (by simp)
  have hDAt (i : Fin 4) := ((hD i).contDiffAt hNy).differentiableAt (by simp)
  let R (i j : Fin 4) : Matrix2 :=
    (g y * D i y - A i y * g y) * D j y + g y * derivativeRow (D j) i y -
      (derivativeRow (A j) i y * g y + A j y * (g y * D i y - A i y * g y))
  have hSecond (i j : Fin 4) : derivativeRow (derivativeRow g j) i y = R i j := by
    have hEq : derivativeRow g j =ᶠ[𝓝 y] fun z => g z * D j z - A j z * g z :=
      Filter.mem_of_superset hNy (fun z hz => hRows z hz j)
    have hSub := fderiv_fun_sub (𝕜 := ℝ) (f := fun z => g z * D j z) (g := fun z => A j z * g z)
      (matrix_differentiableAt_mul hgAt (hDAt j)) (matrix_differentiableAt_mul (hAAt j) hgAt)
    let read : (E4 →L[ℝ] Matrix2) → Matrix2 := fun L => L (S4StereographicMetric.basis i)
    have hFirst : derivativeRow (derivativeRow g j) i y =
        derivativeRow (fun z => g z * D j z) i y - derivativeRow (fun z => A j z * g z) i y :=
      congrArg read ((hEq.fderiv_eq (𝕜 := ℝ)).trans hSub)
    have hGD : derivativeRow (fun z => g z * D j z) i y =
        derivativeRow g i y * D j y + g y * derivativeRow (D j) i y :=
      matrix_fderiv_mul_apply hgAt (hDAt j)
    have hAG : derivativeRow (fun z => A j z * g z) i y =
        derivativeRow (A j) i y * g y + A j y * derivativeRow g i y :=
      matrix_fderiv_mul_apply (hAAt j) hgAt
    rw [hFirst, hGD, hAG, hRows y hy]
  have hSym : R l k = R k l :=
    (hSecond l k).symm.trans ((second_row_symmetry hS hg hy l k).trans (hSecond k l))
  have hComm : nativeMatrixCurvature A (fun d i => derivativeRow (A i) d) k l y * g y =
      g y * nativeMatrixCurvature D (fun d i => derivativeRow (D i) d) k l y := by
    apply sub_eq_zero.mp
    calc
      _ = R l k - R k l := by
        dsimp only [nativeMatrixCurvature, R]
        noncomm_ring
      _ = 0 := sub_eq_zero.mpr hSym
  have hInverse : g y * (g y)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hUnit y hy).1
  calc
    _ = (nativeMatrixCurvature A (fun d i => derivativeRow (A i) d) k l y * g y) * (g y)ᴴ := by
      rw [Matrix.mul_assoc, hInverse, Matrix.mul_one]
    _ = _ := by rw [hComm]


private theorem actualProject_read (a : V) : actualProject (matrixRead a) = a := by
  exact actualRead_injective (by
    rw [read_actualProject, actualRead_eq]
    exact skewTracePart_fixed _ (matrixRead_spec a))

/-- Real coordinate differentiation of the exact two defining SU2 equations. -/
private theorem classical_su2_velocity (u : E4 → SU2) (x : E4)
    (hU : DifferentiableAt ℝ (fun y => (u y : Matrix2)) x) (k : Fin 4) :
    actualSpecialUnitaryVelocity (u x) (derivativeRow (fun y => (u y : Matrix2)) k x) := by
  let U : E4 → Matrix2 := fun y => u y
  let P := derivativeRow U k x
  let Ustar : E4 → Matrix2 := fun y => star (U y)
  have hU' : DifferentiableAt ℝ U x := hU
  have hStar := (realStar.hasFDerivAt.comp x hU'.hasFDerivAt)
  have hDS : derivativeRow Ustar k x = star P := by
    change (fderiv ℝ (realStar ∘ U) x) (S4StereographicMetric.basis k) = _
    exact congrArg (fun f : E4 →L[ℝ] Matrix2 => f (S4StereographicMetric.basis k)) hStar.fderiv
  have hUnit : (fun y => U y * Ustar y) = fun _ : E4 => (1 : Matrix2) := by
    funext y
    exact Unitary.mul_star_self_of_mem (u y).property.1
  have hUnitDer := matrix_fderiv_mul_apply hU hStar.differentiableAt (u := S4StereographicMetric.basis k)
  change derivativeRow (fun y => U y * Ustar y) k x =
    P * Ustar x + U x * derivativeRow Ustar k x at hUnitDer
  rw [hUnit, hDS] at hUnitDer
  have hFirst : P * Ustar x + U x * star P = 0 := by
    simpa only [derivativeRow, fderiv_const_apply, _root_.zero_apply] using hUnitDer.symm
  refine ⟨hFirst, ?_⟩
  have he (i j : Fin 2) := (matrixEntry i j).hasFDerivAt.comp x hU.hasFDerivAt
  have hDet := (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).fderiv
  have hConst : (fun y => U y 0 0 * U y 1 1 - U y 0 1 * U y 1 0) =
      fun _ : E4 => (1 : ℂ) := by
    funext y
    exact (Matrix.det_fin_two (U y)).symm.trans (u y).property.2
  change fderiv ℝ (fun y => U y 0 0 * U y 1 1 - U y 0 1 * U y 1 0) x = _ at hDet
  rw [hConst, fderiv_const_apply] at hDet
  have h := congrArg (fun L : E4 →L[ℝ] ℂ => L (S4StereographicMetric.basis k)) hDet
  change 0 = (U x 0 0 * P 1 1 + U x 1 1 * P 0 0) -
      (U x 0 1 * P 1 0 + U x 1 0 * P 0 1) at h
  change firstDet (U x) P = 0
  unfold firstDet
  linear_combination -h

private theorem directionalRow_smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W) (v : E) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) W := by
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
    ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hf).2

private def annularGaugeRow (u : E4 → SU2) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) : Matrix2 :=
  nativeWeakGaugeValue (fun z => (u z : Matrix2)) (fun j y => matrixRead (A j y))
    (fun j => derivativeRow (fun z => (u z : Matrix2)) j) k x

private theorem annularGaugeRow_formula (u : E4 → SU2) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) :
    annularGaugeRow u A k x =
      ((u x : Matrix2) * matrixRead (A k x) - derivativeRow (fun z => (u z : Matrix2)) k x) *
        ((u x)⁻¹ : SU2).val := by
  rw [su2_inv_eq_star]
  rfl

private def annularGaugeConnection (u : E4 → SU2) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) : V :=
  actualProject (annularGaugeRow u A k x)

private theorem annularGaugeConnection_matrix {W : Set E4} (hW : IsOpen W)
    (u : E4 → SU2) (A : Fin 4 → E4 → V)
    (hu : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)) W)
    (k : Fin 4) (x : E4) (hx : x ∈ W) :
    matrixRead (annularGaugeConnection u A k x) = annularGaugeRow u A k x := by
  have hU := (hu.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hVelocity := classical_su2_velocity u x hU k
  obtain ⟨a, ha, _⟩ := the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value
    (u x) (A k x) _ hVelocity
  have hRow : annularGaugeRow u A k x = matrixRead a := by
    rw [ha, annularGaugeRow_formula, transformedValue, sub_mul]
  change matrixRead (actualProject (annularGaugeRow u A k x)) = annularGaugeRow u A k x
  rw [hRow, actualProject_read]

private theorem annularGaugeConnection_smooth {W : Set E4} (hW : IsOpen W)
    (u : E4 → SU2) (A : Fin 4 → E4 → V)
    (hu : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)) W)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) W) :
    ∀ k, ContDiffOn ℝ ∞ (annularGaugeConnection u A k) W := by
  intro k
  have hRead : ContDiffOn ℝ ∞ (fun y => matrixRead (A k y)) W := by
    simp_rw [← actualRead_eq]
    exact actualRead.contDiff.comp_contDiffOn (hA k)
  have hUstar : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)ᴴ) W :=
    realStar.contDiff.comp_contDiffOn hu
  have hDeriv := directionalRow_smooth hW hu (S4StereographicMetric.basis k)
  apply actualProject.contDiff.comp_contDiffOn
  intro x hx
  have hx' := hW.mem_nhds hx
  have hProduct := matrix_contDiffAt_mul_coordinates (hu.contDiffAt hx') (hRead.contDiffAt hx')
  have hGauge := matrix_contDiffAt_mul_coordinates
    (hProduct.sub (hDeriv.contDiffAt hx')) (hUstar.contDiffAt hx')
  exact hGauge.contDiffWithinAt

private theorem annularGaugeConnection_relativeRow {W : Set E4} (hW : IsOpen W)
    (u : E4 → SU2) (A : Fin 4 → E4 → V)
    (hu : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)) W)
    (k : Fin 4) (x : E4) (hx : x ∈ W) :
    derivativeRow (fun z => (u z : Matrix2)) k x =
      overlapRelativeRow (fun z => (u z : Matrix2)) (annularGaugeConnection u A) A k x := by
  rw [overlapRelativeRow, annularGaugeConnection_matrix hW u A hu k x hx, annularGaugeRow_formula,
    mul_assoc, su2_inv_mul_self, mul_one]
  abel

private theorem annularGaugeConnection_curvature {W : Set E4} (hW : IsOpen W)
    (u : E4 → SU2) (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hu : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)) W)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) W)
    (hF : ∀ x ∈ W, ∀ k l, matrixRead (F x k l) =
      nativeMatrixCurvature (fun i y => matrixRead (A i y))
        (fun j i => derivativeRow (fun y => matrixRead (A i y)) j) k l x) :
    let a := annularGaugeConnection u A
    let ar := fun i y => matrixRead (a i y)
    ∀ x ∈ W, ∀ k l, matrixRead (actualAd (u x) (F x k l)) =
      nativeMatrixCurvature ar (fun j i => derivativeRow (ar i) j) k l x := by
  intro a ar x hx k l
  let sr := fun i y => matrixRead (A i y)
  have hR (B : Fin 4 → E4 → V) (hB : ∀ k, ContDiffOn ℝ ∞ (B k) W)
      (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => matrixRead (B i y)) W := by
    simp_rw [← actualRead_eq]
    exact actualRead.contDiff.comp_contDiffOn (hB i)
  have hRows (y : E4) (hy : y ∈ W) (i : Fin 4) :
      derivativeRow (fun z => (u z : Matrix2)) i y =
        (u y : Matrix2) * sr i y - ar i y * (u y : Matrix2) :=
    annularGaugeConnection_relativeRow hW u A hu i y hy
  have hClassical := classical_overlap_curvature W hW (fun y => (u y : Matrix2))
    ar sr hu (hR a (annularGaugeConnection_smooth hW u A hu hA)) (hR A hA)
    (fun y _ => (u y).property) hRows x hx k l
  rw [hClassical, ← hF x hx k l,
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2, su2_inv_eq_star,
    Matrix.star_eq_conjTranspose]

private def annularScaleA (r : ℝ) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) : V :=
  r • A k (r • x)

private def annularScaleF (r : ℝ) (F : E4 → Fin 4 → Fin 4 → V) (x : E4) (k l : Fin 4) : V :=
  r^2 • F (r • x) k l

private theorem annularScaleA_smooth (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V) (W : Set E4)
    (hW : ∀ x ∈ W, x ≠ 0) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) {x | x ≠ (0 : E4)}) :
    ∀ k, ContDiffOn ℝ ∞ (annularScaleA r A k) W := by
  intro k
  exact ((hA k).comp ((contDiff_id : ContDiff ℝ ∞ (id : E4 → E4)).const_smul r).contDiffOn
    (fun x hx => smul_ne_zero hr.ne' (hW x hx))).const_smul r

private theorem annularScale_matrix_direction (r : ℝ) (A : E4 → Matrix2) (x : E4) (j : Fin 4)
    (hA : DifferentiableAt ℝ A (r • x)) :
    derivativeRow (fun y : E4 => r • A (r • y)) j x =
      r^2 • derivativeRow A j (r • x) := by
  let L := r • ContinuousLinearMap.id ℝ E4
  have hL : HasFDerivAt (fun y : E4 => r • y) L x := L.hasFDerivAt
  have h := ((hA.hasFDerivAt.comp x hL).const_smul r).fderiv
  calc
    _ = (r • ((fderiv ℝ A (r • x)).comp L)) (S4StereographicMetric.basis j) :=
      congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis j)) h
    _ = _ := by
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.id_apply,
        map_smul, smul_smul, pow_two, derivativeRow]
      rfl

private theorem annularScaleF_native_curvature
    (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) {x | x ≠ (0 : E4)})
    (hF : ∀ x, x ≠ 0 → ∀ k l, matrixRead (F x k l) =
      nativeMatrixCurvature (fun k x => matrixRead (A k x))
        (fun j k => derivativeRow (fun y => matrixRead (A k y)) j) k l x) :
    ∀ x, x ≠ 0 → ∀ k l, matrixRead (annularScaleF r F x k l) =
      nativeMatrixCurvature (fun k x => matrixRead (annularScaleA r A k x))
        (fun j k => derivativeRow (fun y => matrixRead (annularScaleA r A k y)) j) k l x := by
  intro x hx k l
  let Aₘ := fun k x => matrixRead (A k x)
  have hOpen : IsOpen {x | x ≠ (0 : E4)} := isClosed_singleton.isOpen_compl
  have hDiff (k : Fin 4) : DifferentiableAt ℝ (Aₘ k) (r • x) := by
    have hReg : ContDiffOn ℝ ∞ (Aₘ k) {x | x ≠ (0 : E4)} := by
      dsimp only [Aₘ]
      simp_rw [← actualRead_eq]
      exact actualRead.contDiff.comp_contDiffOn (hA k)
    exact (hReg.contDiffAt (hOpen.mem_nhds (smul_ne_zero hr.ne' hx))).differentiableAt (by simp)
  have hRead (a : ℝ) (v : V) : matrixRead (a • v) = a • matrixRead v := by
    simp only [← actualRead_eq, map_smul]
  have hRow (i j : Fin 4) : derivativeRow (fun y => matrixRead (annularScaleA r A i y)) j x =
      r^2 • derivativeRow (Aₘ i) j (r • x) := by
    simpa only [annularScaleA, hRead, Aₘ] using annularScale_matrix_direction r (Aₘ i) x j (hDiff i)
  simp only [annularScaleF, hRead, hF (r • x) (smul_ne_zero hr.ne' hx), nativeMatrixCurvature]
  rw [hRow l k, hRow k l]
  simp only [annularScaleA, hRead, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← pow_two, smul_add, smul_sub, Aₘ]

private theorem annularGaugeCurvature_energy
    (r : ℝ) (u : E4 → SU2) (F : E4 → Fin 4 → Fin 4 → V) (f : E4 → ℝ)
    (hF : ∀ x, x ≠ 0 → coordinateTwoSquare (F x) = f x)
    (hr : 0 < r) (x : E4) (hx : x ≠ 0) :
    coordinateTwoSquare (fun k l => actualAd (u x) (annularScaleF r F x k l)) =
      r^4 * f (r • x) := by
  rw [← hF (r • x) (smul_ne_zero hr.ne' hx)]
  have hN (k l : Fin 4) :
      ‖actualAd (u x) (annularScaleF r F x k l)‖^2 = r^4 * ‖F (r • x) k l‖^2 := by
    rw [LinearIsometryEquiv.norm_map, annularScaleF, norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
    ring
  unfold coordinateTwoSquare
  simp only [hN, ← Finset.mul_sum]
  ring

open private smoothToOperator smoothToElementwise elementwise_derivative_eq_native nativeDerivativeRow from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
open OriginalInfinityTransitionHasItsActualConformalJacobian
  (the_actual_infinity_transition_has_its_same_conformal_jacobian)
open OriginalInfinityPullbackKeepsItsActualClassicalCurvature
  (the_actual_infinity_pullback_keeps_its_same_classical_curvature)
open OriginalInfinityJacobianKeepsItsActualASDEnergy
  (the_actual_infinity_jacobian_keeps_its_same_asd_energy)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative in the color space and its actual matrix read have the same
coordinate direction. -/
private theorem ordinary_read_direction (a : E4 → V) (z : E4) (j : Fin 4)
    (ha : DifferentiableAt ℝ a z) :
    derivativeRow (fun z => matrixRead (a z)) j z = matrixRead (derivativeRow a j z) := by
  simp only [derivativeRow, ← actualRead_eq]
  change (fderiv ℝ (actualRead ∘ a) z) (S4StereographicMetric.basis j) = _
  exact congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j))
    (actualRead.hasFDerivAt.comp z ha.hasFDerivAt).fderiv

private theorem ordinary_native_curvature_read
    (A : Fin 4 → E4 → V) (x : E4) (hA : ∀ j, DifferentiableAt ℝ (A j) x)
    (p q : Fin 4) :
    matrixRead (curvatureRow (fun j => A j x) (fun i j => derivativeRow (A j) i x) p q) =
      nativeMatrixCurvature (fun j z => matrixRead (A j z))
        (fun i j => derivativeRow (fun z => matrixRead (A j z)) i) p q x := by
  let algebra := the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [curvatureRow, nativeMatrixCurvature, ordinary_read_direction _ _ _ (hA q),
    ordinary_read_direction _ _ _ (hA p), algebra.2.2.1, algebra.2.1, algebra.2.2.2.1]

set_option backward.isDefEq.respectTransparency false in
/-- The same globally smooth coefficients and skew ASD curvature are pulled back
under the fixed stereographic transition. -/
private theorem ordinary_same_native_inversion
    (A : Fin 4 → E4 → V) (F : E4 → Fin 4 → Fin 4 → V)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hF : ∀ x p q, matrixRead (F x p q) =
      nativeMatrixCurvature (fun j z => matrixRead (A j z))
        (fun i j => derivativeRow (fun z => matrixRead (A j z)) i) p q x)
    (hSkew : ∀ x p q, F x p q = -F x q p)
    (hASD : ∀ x (i : Fin 6), F x (pairFirst i) (pairSecond i) +
      F x (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0) :
    let P := {x : E4 | x ≠ 0}
    let B := fun j x => ∑ a : Fin 4, jacobian x a j • A a (transition x)
    let G := fun x p q => ∑ a : Fin 4, ∑ b : Fin 4,
      (jacobian x a p * jacobian x b q) • F (transition x) a b
    (∀ j, ContDiffOn ℝ ∞ (B j) P) ∧
    (∀ x ∈ P, ∀ p q, matrixRead (G x p q) =
      nativeMatrixCurvature (fun j z => matrixRead (B j z))
        (fun i j => derivativeRow (fun z => matrixRead (B j z)) i) p q x) ∧
    (∀ x ∈ P, ∀ i : Fin 6, G x (pairFirst i) (pairSecond i) +
      G x (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0) := by
  classical
  intro P B G
  let Ar := fun j x => matrixRead (A j x)
  let Br := fun i x => ∑ a : Fin 4, jacobian x a i • Ar a (transition x)
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  obtain ⟨_, hTrans, _, hConformal, _⟩ :=
    the_actual_infinity_transition_has_its_same_conformal_jacobian
  have hAr (j : Fin 4) : ContDiffOn ℝ ∞ (Ar j) Set.univ := by
    have he : Ar j = actualRead ∘ A j := funext fun x => (actualRead_eq (A j x)).symm
    rw [he]
    exact (actualRead.contDiff.comp (hA j)).contDiffOn
  obtain ⟨hBr, hCurv⟩ := the_actual_infinity_pullback_keeps_its_same_classical_curvature
    Set.univ P Ar isOpen_univ hP Subset.rfl (fun _ _ => Set.mem_univ _) hTrans (fun j => smoothToOperator (hAr j))
  have hReadB (j : Fin 4) : (fun x => matrixRead (B j x)) = Br j := by
    funext x
    change matrixRead (∑ a : Fin 4, jacobian x a j • A a (transition x)) = _
    simp only [Br, Ar, ← actualRead_eq, map_sum, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have he : B j = actualProject ∘ Br j := by
      funext x
      change B j x = actualProject (Br j x)
      rw [← congrFun (hReadB j) x, actualProject_read]
    rw [he]
    exact actualProject.contDiff.comp_contDiffOn (smoothToElementwise (hBr j))
  · intro x hx p q
    have hReadAr (y : E4) (a b : Fin 4) :
        matrixRead (F y a b) = nativeMatrixCurvature Ar
          (fun j i => nativeDerivativeRow (Ar i) j) a b y := by
      rw [hF]
      change nativeMatrixCurvature Ar (fun j i => derivativeRow (Ar i) j) a b y = _
      have hj (j i : Fin 4) : derivativeRow (Ar i) j y = nativeDerivativeRow (Ar i) j y :=
        elementwise_derivative_eq_native isOpen_univ (smoothToOperator (hAr i)) (Set.mem_univ y) j
      change derivativeRow (Ar b) a y - derivativeRow (Ar a) b y + _ =
        nativeDerivativeRow (Ar b) a y - nativeDerivativeRow (Ar a) b y + _
      rw [hj a b, hj b a]
    have hReadBr : (fun j z => matrixRead (B j z)) = Br := funext hReadB
    have hDerivBr : (fun j i => derivativeRow (Br i) j x) =
        (fun j i => nativeDerivativeRow (Br i) j x) :=
      funext fun j => funext fun i => elementwise_derivative_eq_native hP (hBr i) hx j
    calc
      matrixRead (G x p q) = ∑ a : Fin 4, ∑ b : Fin 4,
          (jacobian x a p * jacobian x b q) • matrixRead (F (transition x) a b) := by
        simp only [G, ← actualRead_eq, map_sum, map_smul]
      _ = nativeMatrixCurvature Br (fun j i => nativeDerivativeRow (Br i) j) p q x := by
        simp_rw [hReadAr]
        exact (hCurv x hx p q).symm
      _ = _ := by
        simp only [nativeMatrixCurvature, hReadB]
        rw [congrFun (congrFun hDerivBr p) q, congrFun (congrFun hDerivBr q) p]
        rfl
  · intro x hx
    obtain ⟨_, _, _, _, hm, _, _⟩ := hConformal x hx
    exact (the_actual_infinity_jacobian_keeps_its_same_asd_energy.{0} V x
      (F (transition x)) hx hm (hSkew (transition x))).2.2 (hASD (transition x))

/-- Use the given coalesced gauge as a single actual connection on the open
annulus. The same curvature and the exact scale are carried throughout. -/
private theorem ordinary_same_gauge_physical_rows
    (Ωg : Set E4) (hΩg : IsOpen Ωg) (hNZ : ∀ x ∈ Ωg, x ≠ 0)
    (B : Fin 4 → E4 → V) (G : E4 → Fin 4 → Fin 4 → V)
    (r : ℕ → ℝ) (N : ℕ) (gauge : ℕ → E4 → SU2)
    (hr : ∀ l, 0 < r l)
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) {x : E4 | x ≠ 0})
    (hG : ∀ x, x ≠ 0 → ∀ p q, matrixRead (G x p q) =
      nativeMatrixCurvature (fun j z => matrixRead (B j z))
        (fun i j => derivativeRow (fun z => matrixRead (B j z)) i) p q x)
    (hASD : ∀ x, x ≠ 0 → ∀ i : Fin 6, G x (pairFirst i) (pairSecond i) +
      G x (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0)
    (hGauge : ∀ l, N ≤ l → ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2)) Ωg) :
    let nativeA := fun l => annularScaleA (r l) B
    let nativeF := fun l => annularScaleF (r l) G
    let aAnn := fun l => annularGaugeConnection (gauge l) (nativeA l)
    let Fgauge := fun l z p q => actualAd (gauge l z) (nativeF l z p q)
    ∀ l, N ≤ l →
      (∀ j, ContDiffOn ℝ ∞ (aAnn l j) Ωg) ∧
      (∀ z ∈ Ωg, ∀ j, derivativeRow (fun y => (gauge l y : Matrix2)) j z =
        overlapRelativeRow (fun y => (gauge l y : Matrix2)) (aAnn l) (nativeA l) j z) ∧
      (∀ z ∈ Ωg, ∀ p q, Fgauge l z p q = curvatureRow (fun j => aAnn l j z)
        (fun i j => derivativeRow (aAnn l j) i z) p q) ∧
      (∀ z ∈ Ωg, ∀ i : Fin 6, Fgauge l z (pairFirst i) (pairSecond i) +
        Fgauge l z (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0) ∧
      (∀ z ∈ Ωg, coordinateTwoSquare (Fgauge l z) =
        (r l)^4 * coordinateTwoSquare (G (r l • z))) := by
  intro nativeA nativeF aAnn Fgauge l hl
  have hA : ∀ j, ContDiffOn ℝ ∞ (nativeA l j) Ωg :=
    annularScaleA_smooth (r l) (hr l) B Ωg hNZ hB
  have hu := hGauge l hl
  have ha : ∀ j, ContDiffOn ℝ ∞ (aAnn l j) Ωg :=
    annularGaugeConnection_smooth hΩg (gauge l) (nativeA l) hu hA
  have hCurv := annularGaugeConnection_curvature hΩg (gauge l) (nativeA l) (nativeF l)
    hu hA (fun z hz => annularScaleF_native_curvature (r l) (hr l) B G hB hG z (hNZ z hz))
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · intro z hz j
    exact annularGaugeConnection_relativeRow hΩg (gauge l) (nativeA l) hu j z hz
  · intro z hz p q
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    exact (hCurv z hz p q).trans
      (ordinary_native_curvature_read (aAnn l) z
        (fun j => ((ha j).contDiffAt (hΩg.mem_nhds hz)).differentiableAt (by simp)) p q).symm
  · intro z hz i
    change actualAd (gauge l z) ((r l)^2 • G (r l • z) (pairFirst i) (pairSecond i)) +
      actualAd (gauge l z) ((r l)^2 • G (r l • z)
        (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) = 0
    rw [← map_add, ← smul_add, hASD _ (smul_ne_zero (hr l).ne' (hNZ z hz)) i,
      smul_zero, map_zero]
  · intro z hz
    exact annularGaugeCurvature_energy (r l) (gauge l) G (fun y => coordinateTwoSquare (G y))
      (fun _ _ => rfl) (hr l) z (hNZ z hz)

private theorem smooth_ordinary_exterior_radius (r : ℝ) (hrLower : (5 / 8 : ℝ) < r) (hrUpper : r < 7 / 8) :
    ∃ (g : ℝ) (R : ℝ → ℝ),
      0 < g ∧ (9 / 16 : ℝ) < r - 2 * g ∧ r + 2 * g < (15 / 16 : ℝ) ∧
      ContDiff ℝ ∞ R ∧ (∀ t, (9 / 16 : ℝ) < R t ∧ R t < (15 / 16 : ℝ)) ∧
      (∀ t, |t - r| < g → R t = t) ∧ (∀ t, r + 2 * g ≤ t → R t = r) := by
  let g : ℝ := 1 / 64
  have hg : 0 < g := by norm_num [g]
  have hg₁ : (9 / 16 : ℝ) < r - 2 * g := by norm_num [g]; linarith
  have hg₂ : r + 2 * g < (15 / 16 : ℝ) := by norm_num [g]; linarith
  have hr₁ : (9 / 16 : ℝ) < r := by linarith
  have hr₂ : r < (15 / 16 : ℝ) := by linarith
  let l (t : ℝ) := Real.smoothTransition ((t - (r - 2 * g)) / g)
  let u (t : ℝ) := Real.smoothTransition (((r + 2 * g) - t) / g)
  let R (t : ℝ) := r + (t - r) * (l t * u t)
  have hls : ContDiff ℝ ∞ l :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hus : ContDiff ℝ ∞ u :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hCs : ContDiff ℝ ∞ R :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul (hls.mul hus))
  have hsL (t : ℝ) (ht : t ≤ r - 2 * g) : l t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hg.le)
  have hsU (t : ℝ) (ht : r + 2 * g ≤ t) : u t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hg.le)
  have hfar (t : ℝ) (ht : r + 2 * g ≤ t) : R t = r := by simp [R, hsU t ht]
  refine ⟨g, R, hg, hg₁, hg₂, hCs, ?_, ?_, hfar⟩
  · intro t
    by_cases hl : t ≤ r - 2 * g
    · simpa only [R, hsL t hl, zero_mul, mul_zero, add_zero] using And.intro hr₁ hr₂
    by_cases hu : r + 2 * g ≤ t
    · rw [hfar t hu]
      exact ⟨hr₁, hr₂⟩
    have hwt₀ : 0 ≤ l t * u t :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hwt₁ : l t * u t ≤ 1 :=
      calc
        _ ≤ 1 * u t := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact Real.smoothTransition.le_one _
    have habs : |(t - r) * (l t * u t)| < 2 * g := by
      rw [abs_mul, abs_of_nonneg hwt₀]
      exact (mul_le_of_le_one_right (abs_nonneg _) hwt₁).trans_lt
        (abs_lt.mpr ⟨by linarith [lt_of_not_ge hl], by linarith [lt_of_not_ge hu]⟩)
    have ha := abs_lt.mp habs
    change (9 / 16 : ℝ) < r + (t - r) * (l t * u t) ∧
      r + (t - r) * (l t * u t) < (15 / 16 : ℝ)
    have hlower : r - 2 * g < r + (t - r) * (l t * u t) := by
      simpa only [sub_eq_add_neg, add_comm] using (add_lt_add_left ha.1 r)
    have hupper : r + (t - r) * (l t * u t) < r + 2 * g := by
      simpa only [add_comm] using (add_lt_add_left ha.2 r)
    exact ⟨hg₁.trans hlower, hupper.trans hg₂⟩
  · intro t ht
    have hh := abs_lt.mp ht
    have hl : l t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hg).2 (by linarith))
    have hu : u t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hg).2 (by linarith))
    simp [R, hl, hu]


private theorem unit_ray_direction
    (unitRead : E4 → Metric.sphere (0 : E4) 1)
    (hUnit : ∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x)
    (θ : Metric.sphere (0 : E4) 1) (t : ℝ) (ht : 0 < t) :
    ‖t • θ.1‖ = t ∧ (unitRead (t • θ.1)).1 = θ.1 := by
  have hn : ‖θ.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have htNorm : ‖t • θ.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
  have hNotZero : t • θ.1 ≠ 0 := norm_pos_iff.mp (htNorm.symm ▸ ht)
  refine ⟨htNorm, ?_⟩
  rw [hUnit _ hNotZero, htNorm, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private theorem same_ordinary_exterior_clutch
    (N : ℕ) (rcut : ℕ → ℝ) (unitRead : E4 → Metric.sphere (0 : E4) 1)
    (B : Fin 4 → E4 → V) (G : E4 → Fin 4 → Fin 4 → V) (r : ℕ → ℝ)
    (gauge : ℕ → E4 → SU2) (aAnn : ℕ → Fin 4 → E4 → V)
    (hCut : ∀ l, N ≤ l → (5 / 8 : ℝ) < rcut l ∧ rcut l < (7 / 8 : ℝ))
    (hUnit : ∀ x : E4, x ≠ 0 → (unitRead x).1 = ‖x‖⁻¹ • x)
    (hr : ∀ l, 0 < r l)
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) {x : E4 | x ≠ 0})
    (hG : ∀ x, x ≠ 0 → ∀ p q, matrixRead (G x p q) =
      nativeMatrixCurvature (fun j z => matrixRead (B j z))
        (fun i j => derivativeRow (fun z => matrixRead (B j z)) i) p q x)
    (hASD : ∀ x, x ≠ 0 → ∀ i : Fin 6, G x (pairFirst i) (pairSecond i) +
      G x (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0)
    (hGauge : ∀ l, N ≤ l → ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2))
      {x : E4 | (9 / 16 : ℝ) < ‖x‖ ∧ ‖x‖ < (15 / 16 : ℝ)})
    (hAnn : ∀ l, N ≤ l →
      ∀ x ∈ {x : E4 | (9 / 16 : ℝ) < ‖x‖ ∧ ‖x‖ < (15 / 16 : ℝ)}, ∀ i,
        derivativeRow (fun z => (gauge l z : Matrix2)) i x =
          overlapRelativeRow (fun z => (gauge l z : Matrix2)) (aAnn l)
            (annularScaleA (r l) B) i x) :
    ∃ (gap : ℕ → ℝ) (radiusExt : ℕ → ℝ → ℝ) (outerField : ℕ → Fin 4 → E4 → V),
      let Pout := {x : E4 | x ≠ 0}
      let outsideGauge := fun l (x : E4) => gauge l ((radiusExt l ‖x‖) • (unitRead x).1)
      let outsideMatrix := fun l x => (outsideGauge l x : Matrix2)
      let outsideJet := fun l j k => derivativeRow (outerField l k) j
      let outsideF := fun l x i j =>
        curvatureRow (fun k => outerField l k x) (fun q k => outsideJet l q k x) i j
      ∀ l, N ≤ l →
        0 < gap l ∧ (9 / 16 : ℝ) < rcut l - 2 * gap l ∧ rcut l + 2 * gap l < (15 / 16 : ℝ) ∧
        ContDiff ℝ ∞ (radiusExt l) ∧
        (∀ t, (9 / 16 : ℝ) < radiusExt l t ∧ radiusExt l t < 15 / 16) ∧
        (∀ t, |t - rcut l| < gap l → radiusExt l t = t) ∧
        (∀ t, rcut l + 2 * gap l ≤ t → radiusExt l t = rcut l) ∧
        ContDiffOn ℝ ∞ (outsideMatrix l) Pout ∧
        (∀ x ∈ Pout, |‖x‖ - rcut l| < gap l → outsideGauge l x = gauge l x) ∧
        (∀ (θ : Metric.sphere (0 : E4) 1) t, rcut l + 2 * gap l ≤ t →
          outsideGauge l (t • θ.1) = gauge l (rcut l • θ.1)) ∧
        (∀ i, ContDiffOn ℝ ∞ (outerField l i) Pout) ∧
        (∀ i x, x ∈ Pout → |‖x‖ - rcut l| < gap l → outerField l i x = aAnn l i x) ∧
        (∀ i x, x ∈ Pout → derivativeRow (outsideMatrix l) i x =
          overlapRelativeRow (outsideMatrix l) (outerField l) (annularScaleA (r l) B) i x) ∧
        (∀ x ∈ Pout,
          (∀ i j, outsideF l x i j = actualAd (outsideGauge l x) (annularScaleF (r l) G x i j)) ∧
          (∀ q : Fin 6, outsideF l x (pairFirst q) (pairSecond q) +
            outsideF l x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
          coordinateTwoSquare (outsideF l x) = (r l)^4 * coordinateTwoSquare (G (r l • x))) := by
  classical
  have hRadius : ∀ l, ∃ (g : ℝ) (R : ℝ → ℝ), N ≤ l →
      0 < g ∧ (9 / 16 : ℝ) < rcut l - 2 * g ∧ rcut l + 2 * g < (15 / 16 : ℝ) ∧
      ContDiff ℝ ∞ R ∧ (∀ t, (9 / 16 : ℝ) < R t ∧ R t < 15 / 16) ∧
      (∀ t, |t - rcut l| < g → R t = t) ∧ (∀ t, rcut l + 2 * g ≤ t → R t = rcut l) := by
    intro l
    by_cases hl : N ≤ l
    · obtain ⟨g, R, h⟩ := smooth_ordinary_exterior_radius (rcut l) (hCut l hl).1 (hCut l hl).2
      exact ⟨g, R, fun _ => h⟩
    · exact ⟨1, id, fun h => (hl h).elim⟩
  choose gap radiusExt hRadius using hRadius
  let Pout : Set E4 := {x | x ≠ 0}
  let Ωg : Set E4 := {x | (9 / 16 : ℝ) < ‖x‖ ∧ ‖x‖ < (15 / 16 : ℝ)}
  let arg (l : ℕ) (x : E4) : E4 := radiusExt l ‖x‖ • (unitRead x).1
  let outsideGauge (l : ℕ) (x : E4) : SU2 := gauge l (arg l x)
  let outerField l := annularGaugeConnection (outsideGauge l) (annularScaleA (r l) B)
  have hOpen : IsOpen Pout := isClosed_singleton.isOpen_compl
  have hArgMem (l : ℕ) (hl : N ≤ l) (x : E4) : arg l x ∈ Ωg := by
    have hn : ‖(unitRead x).1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (unitRead x).property
    have hRange := (hRadius l hl).2.2.2.2.1 ‖x‖
    have hPos : 0 < radiusExt l ‖x‖ := (by norm_num : (0 : ℝ) < 9 / 16).trans hRange.1
    change (9 / 16 : ℝ) < ‖radiusExt l ‖x‖ • (unitRead x).1‖ ∧
      ‖radiusExt l ‖x‖ • (unitRead x).1‖ < (15 / 16 : ℝ)
    rw [norm_smul, Real.norm_of_nonneg hPos.le, hn, mul_one]
    exact hRange
  have hArgSmooth (l : ℕ) (hl : N ≤ l) : ContDiffOn ℝ ∞ (arg l) Pout := by
    have hn : ContDiffOn ℝ ∞ (fun x : E4 => ‖x‖) Pout :=
      fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt
    have hi := hn.inv fun x hx => (norm_pos_iff.mpr hx).ne'
    have hR := (hRadius l hl).2.2.2.1.comp_contDiffOn hn
    apply ((hR.mul hi).smul contDiffOn_id).congr
    intro x hx
    change radiusExt l ‖x‖ • (unitRead x).1 = (radiusExt l ‖x‖ * ‖x‖⁻¹) • x
    rw [hUnit x hx, smul_smul]
  have hOutsideSmooth : ∀ l, N ≤ l → ContDiffOn ℝ ∞ (fun x => (outsideGauge l x : Matrix2)) Pout := by
    intro l hl
    exact (hGauge l hl).comp (hArgSmooth l hl) (fun x _ => hArgMem l hl x)
  have hArgNear (l : ℕ) (hl : N ≤ l) (x : E4) (hx : x ∈ Pout)
      (hNear : |‖x‖ - rcut l| < gap l) : arg l x = x := by
    change radiusExt l ‖x‖ • (unitRead x).1 = x
    rw [(hRadius l hl).2.2.2.2.2.1 _ hNear, hUnit x hx, smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul]
  have hNear (l : ℕ) (hl : N ≤ l) (x : E4) (hx : x ∈ Pout)
      (hNear : |‖x‖ - rcut l| < gap l) : outsideGauge l x = gauge l x :=
    congrArg (gauge l) (hArgNear l hl x hx hNear)
  have hFar (l : ℕ) (hl : N ≤ l) (θ : Metric.sphere (0 : E4) 1) (t : ℝ)
      (hFar : rcut l + 2 * gap l ≤ t) : outsideGauge l (t • θ.1) = gauge l (rcut l • θ.1) := by
    have ht : 0 < t := by linarith [(hCut l hl).1, (hRadius l hl).1]
    obtain ⟨htNorm, hθ⟩ := unit_ray_direction unitRead hUnit θ t ht
    change gauge l (radiusExt l ‖t • θ.1‖ • (unitRead (t • θ.1)).1) = _
    rw [htNorm, hθ, (hRadius l hl).2.2.2.2.2.2 _ hFar]
  have hPhysical := ordinary_same_gauge_physical_rows Pout hOpen (fun _ hx => hx)
    B G r N outsideGauge hr hB hG hASD hOutsideSmooth
  refine ⟨gap, radiusExt, outerField, ?_⟩
  intro Pout' outsideGauge' outsideMatrix outsideJet outsideF l hl
  obtain ⟨hg, hLow, hHigh, hSmooth, hRange, hId, hFixed⟩ := hRadius l hl
  obtain ⟨hField, hRows, hCurv, hPure, hEnergy⟩ := hPhysical l hl
  refine ⟨hg, hLow, hHigh, hSmooth, hRange, hId, hFixed, hOutsideSmooth l hl, hNear l hl,
    hFar l hl, hField, ?_, fun i x hx => hRows x hx i, ?_⟩
  · intro i x hx hh
    let S := Pout ∩ {y : E4 | |‖y‖ - rcut l| < gap l}
    have hS : IsOpen S := hOpen.inter
      (isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const)
    have hEq : (fun y => (outsideGauge l y : Matrix2)) =ᶠ[𝓝 x] fun y => (gauge l y : Matrix2) :=
      mem_of_superset (hS.mem_nhds ⟨hx, hh⟩) fun y hy =>
        congrArg (fun v : SU2 => (v : Matrix2)) (hNear l hl y hy.1 hy.2)
    have hd : derivativeRow (fun y => (outsideGauge l y : Matrix2)) i x =
        derivativeRow (fun y => (gauge l y : Matrix2)) i x := by
      unfold derivativeRow
      exact congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis i))
        (hEq.fderiv_eq (𝕜 := ℝ))
    have hInside : x ∈ Ωg := (hArgNear l hl x hx hh) ▸ hArgMem l hl x
    have hRowsEq := (hRows x hx i).symm.trans (hd.trans (hAnn l hl x hInside i))
    simp only [overlapRelativeRow, hNear l hl x hx hh] at hRowsEq
    have hMat : matrixRead (outerField l i x) * (gauge l x : Matrix2) =
        matrixRead (aAnn l i x) * (gauge l x : Matrix2) := sub_right_inj.mp hRowsEq
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    have hCancel := congrArg (fun M : Matrix2 => M * (((gauge l x)⁻¹ : SU2) : Matrix2)) hMat
    simpa only [mul_assoc, su2_mul_inv_self (gauge l x), mul_one] using hCancel
  · intro x hx
    have hEq : outsideF l x = fun i j => actualAd (outsideGauge l x) (annularScaleF (r l) G x i j) :=
      funext fun i => funext fun j => (hCurv x hx i j).symm
    refine ⟨fun i j => (hCurv x hx i j).symm, ?_, ?_⟩
    · rw [hEq]
      exact hPure x hx
    · rw [hEq]
      exact hEnergy x hx

open Lean Meta Elab Tactic in
private def isOrdinaryExteriorLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def isOrdinaryExteriorAttachment (anchor : Name) (target : Expr) : Bool :=
  isOrdinaryExteriorLet anchor target &&
    (target.find? (isOrdinaryExteriorLet `outsideGauge)).isSome

open Lean Meta Elab Tactic in
private def containsOrdinaryExteriorAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isOrdinaryExteriorAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryOrdinaryExteriorSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isOrdinaryExteriorAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsOrdinaryExteriorAttachment anchor target then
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
          let leftUnchanged := !containsOrdinaryExteriorAttachment anchor args[0]!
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
elab "carry_prior_to_ordinary_exterior" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryOrdinaryExteriorSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo

private theorem attach_same_ordinary_exterior_clutch
    (h : OriginalSmallAnnularGaugeFillsItsActualFullTraceSphere.ExpectedActualFullTraceFillOfSmallAnnularGauge) :
    ExpectedActualExteriorClutchOfSmallAnnularGauge := by
  carry_prior_to_ordinary_exterior h at closedBand
  intro closedBand bandVolume nativeA nativeF Fgauge
  obtain ⟨hClosedBand, hRows, hOnBand, cutRadius, hCutData⟩ := hPreviousTail
  refine ⟨hClosedBand, hRows, hOnBand, cutRadius, ?_⟩
  intro S surf rcut cutPoint coeffTrace cutJet dTrace normalTrace tangentialTrace
    projection dNormal dTangential clutchRead size₆
  obtain ⟨hCutRows, hCutSmall, cutoff, unitRead, hFillData⟩ := hCutData
  refine ⟨hCutRows, hCutSmall, cutoff, unitRead, ?_⟩
  intro fill fillJet fillCurvature innerVolume sizeAt
  obtain ⟨hFormula, hCutoffSmooth, hCutoffRange, hCutoffZero, hCutoffOne, hUnit, hFillRows, hSmallFill⟩ := hFillData
  refine ⟨hFormula, hCutoffSmooth, hCutoffRange, hCutoffZero, hCutoffOne, hUnit, hFillRows, hSmallFill, ?_⟩
  have hAv : ∀ j, ContDiff ℝ ∞ (Av j) := by assumption
  have hF : ∀ y, (∀ p q, matrixRead (Fglobal y p q) = Fm p q y ∧
      Fglobal y p q = -Fglobal y q p) ∧
      ∀ i : Fin 6, Fglobal y (pairFirst i) (pairSecond i) +
        Fglobal y (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) = 0 := by
    assumption
  have hGauge : ∀ l, NGlue ≤ l → ContDiffOn ℝ ∞ (fun z => (gauge l z : Matrix2)) Ωg := by
    assumption
  have hR : 0 < R := by assumption
  have hBase (l : ℕ) : 0 < baseRad (k l) := by
    change 0 < R / (2 : ℝ) ^ (N₀ + k l + 2)
    exact div_pos hR (pow_pos (by norm_num) _)
  obtain ⟨hB, hG, hASD⟩ := ordinary_same_native_inversion Av Fglobal hAv
    (fun y p q => ((hF y).1 p q).1) (fun y p q => ((hF y).1 p q).2) (fun y => (hF y).2)
  exact same_ordinary_exterior_clutch NGlue rcut unitRead B (fun x i j => Gv i j x)
    (fun l => baseRad (k l)) gauge aAnn (fun l hl => ⟨(hCutRows l hl).1, (hCutRows l hl).2.1⟩)
    hUnit hBase hB hG hASD hGauge (fun l hl x hx i => (hRows l hl).2.1 x hx i)

theorem the_actual_small_annular_gauge_extends_its_exterior_clutch : ExpectedActualExteriorClutchOfSmallAnnularGauge :=
  attach_same_ordinary_exterior_clutch (OriginalSmallAnnularGaugeFillsItsActualFullTraceSphere.the_actual_small_annular_gauge_fills_its_full_trace_sphere)

end KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeExtendsItsActualExteriorClutch


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
