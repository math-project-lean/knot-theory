import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGluesItsSameAxisInfinityFullTrace
import KnotHolonomy.ProofExecution20261113.OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
import Mathlib.Analysis.Calculus.BumpFunction.Basic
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

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSmoothsItsSameFilledAxisInfinityCore

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open S4StereographicTransitionPositive (transition jacobian)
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

def ExpectedActualObservedCountableAtlasSmoothsItsSameFilledAxisInfinityCore : Prop :=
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
                                                                         (𝓝 (∫ x, fInv x ∂μb)))))))))) ∨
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


set_option maxHeartbeats 1300000


set_option backward.isDefEq.respectTransparency false

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (smoothRead)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  (the_same_actual_affine_connection_enters_its_trace_graph_and_curvature)
open OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
  (the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open private derivative_of_dilated_connection continuousOn_curvature_expression from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
open private actualAd_mul from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev coreVolume (r : ℝ) : Measure E4 :=
  (volume : Measure E4).restrict (Metric.closedBall 0 r)

private theorem coreClosed_eq_open {r : ℝ} (hr : 0 < r) :
    coreVolume r = (volume : Measure E4).restrict (Metric.ball 0 r) := by
  apply Measure.restrict_congr_set
  have hNull : (volume : Measure E4) (Metric.sphere 0 r) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (volume : Measure E4) 0 hr.ne'
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with x hx
  apply propext
  rw [Metric.mem_closedBall, Metric.mem_ball]
  exact ⟨fun hh => lt_of_le_of_ne hh (fun h => hx (Metric.mem_sphere.mpr h)), le_of_lt⟩

private theorem coreVolume_scale (s r : ℝ) (hs : 0 < s) :
    Measure.map (fun x : E4 => s • x) (coreVolume r) =
      ENNReal.ofReal (s ^ 4)⁻¹ • coreVolume (s * r) := by
  have hDimension : Module.finrank ℝ E4 = 4 := by simp [E4, S4StereographicMetric.E4]
  let T : E4 → E4 := fun x => s • x
  have hT : Measurable T := (continuous_const_smul s).measurable
  have hPre : T ⁻¹' Metric.closedBall (0 : E4) (s * r) = Metric.closedBall (0 : E4) r := by
    ext x
    change s • x ∈ Metric.closedBall (0 : E4) (s * r) ↔ x ∈ Metric.closedBall (0 : E4) r
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_iff_right₀ hs
  have hMap : Measure.map T (volume : Measure E4) =
      ENNReal.ofReal (s ^ 4)⁻¹ • (volume : Measure E4) := by
    have h := Measure.map_addHaar_smul (volume : Measure E4) hs.ne'
    rw [hDimension, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le 4))] at h
    exact h
  have hRestrict :
      Measure.map T (coreVolume r) = (Measure.map T (volume : Measure E4)).restrict
        (Metric.closedBall (0 : E4) (s * r)) := by
    ext u hu
    rw [coreVolume, Measure.map_apply hT hu, Measure.restrict_apply (hT hu),
      Measure.restrict_apply hu, Measure.map_apply hT (hu.inter Metric.isClosed_closedBall.measurableSet),
      Set.preimage_inter, hPre]
  rw [hRestrict, hMap, Measure.restrict_smul, coreVolume]

private theorem coreLp_rescale (r c : ℝ) (hr : 0 < r) (p : ℝ≥0∞) (hp : p ≠ (⊤ : ℝ≥0∞))
    (f : ℕ → E4 → V) (hF : ∀ n, MemLp (f n) p μ)
    (h : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0)) :
    (∀ n, MemLp (fun x => c • f n (r⁻¹ • x)) p (coreVolume r)) ∧
    Tendsto (fun n => eLpNorm (fun x => c • f n (r⁻¹ • x)) p (coreVolume r)) atTop (𝓝 0) := by
  let D : E4 → E4 := fun x => r⁻¹ • x
  let m := ENNReal.ofReal ((r⁻¹ : ℝ) ^ 4)⁻¹
  let C : ℝ≥0∞ := ‖c‖ₑ * m ^ (1 / p).toReal
  have hD := (continuous_const_smul r⁻¹).measurable.aemeasurable (μ := coreVolume r)
  have hm : m ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hC : C ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top enorm_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hm)
  have hMap : Measure.map D (coreVolume r) = m • μ := by
    rw [coreVolume_scale r⁻¹ r (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne', coreClosed_eq_open zero_lt_one]
    rfl
  have hMem (n : ℕ) : AEStronglyMeasurable (f n) (Measure.map D (coreVolume r)) := by
    rw [hMap]
    exact (hF n).aestronglyMeasurable.smul_measure m
  have hLe (n : ℕ) : eLpNorm (fun x => c • f n (r⁻¹ • x)) p (coreVolume r) ≤ C * eLpNorm (f n) p μ := by
    change eLpNorm (c • (f n ∘ D)) p (coreVolume r) ≤ _
    refine (eLpNorm_const_smul_le (c := c) (f := f n ∘ D) (p := p) (μ := coreVolume r)).trans ?_
    rw [← eLpNorm_map_measure (p := p) (hMem n) hD, hMap,
      eLpNorm_smul_measure_of_ne_top hp _ _ (hF n).aestronglyMeasurable]
    change ‖c‖ₑ * (m ^ (1 / p).toReal * eLpNorm (f n) p μ) ≤
      (‖c‖ₑ * m ^ (1 / p).toReal) * eLpNorm (f n) p μ
    exact (mul_assoc _ _ _).symm.le
  have hlim : Tendsto (fun n => C * eLpNorm (f n) p μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hC)
  exact ⟨fun n => (hLe n).trans_lt (ENNReal.mul_lt_top hC.lt_top (hF n).eLpNorm_lt_top),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hLe⟩

private theorem coreLp_of_reads {m : Measure E4} {p : ℝ≥0∞} [Fact (1 ≤ p)] (G : ℕ → Lp V p m) (g : Lp V p m)
    (h : Tendsto G atTop (𝓝 g)) (F : ℕ → E4 → V) (f : E4 → V)
    (hF : ∀ n, (fun x : E4 => G n x) =ᵐ[m] F n) (hf : (fun x : E4 => g x) =ᵐ[m] f) :
    (∀ n, MemLp (fun x => F n x - f x) p m) ∧
    Tendsto (fun n => eLpNorm (fun x => F n x - f x) p m) atTop (𝓝 0) := by
  have hM (n : ℕ) : MemLp (F n) p m := MemLp.ae_eq (hF n) (Lp.memLp (G n))
  have hm : MemLp f p m := MemLp.ae_eq hf (Lp.memLp g)
  have hEq (n : ℕ) : (hM n).toLp (F n) = G n := by
    apply Lp.ext
    exact (hM n).coeFn_toLp.trans (hF n).symm
  have heq : hm.toLp f = g := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans hf.symm
  refine ⟨fun n => (hM n).sub hm, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hM f hm).mp
  simpa only [hEq, heq] using h

private theorem coreDeck_coefficient (R : E4 ≃ₗᵢ[ℝ] E4) (j i : Fin 4) :
    rotationEntry R j i = (R (EuclideanSpace.basisFun (Fin 4) ℝ i)) j := by
  simp [rotationEntry, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis,
    EuclideanSpace.inner_single_left]

private theorem coreAdjoint_cancel (U : SU2) (c : V) : actualAd U⁻¹ (actualAd U c) = c := by
  rw [← actualAd_mul, inv_mul_cancel]
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  simpa using the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 (1 : SU2) c

private theorem corePullback_ae {Γ : Type*} (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (f : Fin 4 → E4 → V) (d : Γ) (i : Fin 4)
    (h : ∀ x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • f j (O d x)) =
      actualAd (τ d) (f i x)) :
    ∀ x, f i x = ∑ j : Fin 4, rotationEntry (O d) j i • actualAd (τ d)⁻¹ (f j (O d x)) := by
  intro x
  have hx := congrArg (fun v : V => actualAd (τ d)⁻¹ v) (h x)
  simpa only [map_sum, map_smul, coreAdjoint_cancel, coreDeck_coefficient] using hx.symm


open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)

private theorem coreNormalizedDeck {Γ : Type*} (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (f : Fin 4 → E4 → V) (r : ℝ)
    (h : ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • f j (O d x)) =
      actualAd (τ d) (f i x)) :
    ∀ d i x, dilatedConnection r f i x =
      ∑ j : Fin 4, rotationEntry (O d) j i •
        actualAd (τ d)⁻¹ (dilatedConnection r f j (O d x)) := by
  intro d i x
  have hx := corePullback_ae O τ f d i (h d i) (r • x)
  change r • f i (r • x) =
    ∑ j : Fin 4, rotationEntry (O d) j i • actualAd (τ d)⁻¹ (r • f j (r • O d x))
  rw [hx, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(O d).map_smul, map_smul, smul_comm r (rotationEntry (O d) j i)]

private theorem coreRescaledDeck {Γ : Type*} (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (f : Fin 4 → E4 → V) (r : ℝ)
    (h : ∀ d x i, f i x = ∑ j : Fin 4, rotationEntry (O d) j i • actualAd (τ d)⁻¹ (f j (O d x))) :
    ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j •
      dilatedConnection r f j (O d x)) = actualAd (τ d) (dilatedConnection r f i x) := by
  intro d i x
  have hCancel (v : V) : actualAd (τ d) (actualAd (τ d)⁻¹ v) = v := by
    simpa only [inv_inv] using coreAdjoint_cancel ((τ d)⁻¹) v
  have hEq := congrArg (fun v : V => actualAd (τ d) v) (h d (r • x) i)
  simp only [map_sum, map_smul, hCancel, (O d).map_smul] at hEq
  simp only [← coreDeck_coefficient, dilatedConnection, map_smul, hEq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private theorem coreApproximation {Γ : Type*} [Group Γ] [Fintype Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hAd : ∀ d e v, actualAd (τ (d * e))⁻¹ v = actualAd (τ e)⁻¹ (actualAd (τ d)⁻¹ v))
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (hX : actualTraceGraph X tr)
    (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hA : OriginalNativeAffineWeakRows (Metric.closedBall 0 r) (Metric.ball 0 r) A J)
    (hDeck : ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • A j (O d x)) =
      actualAd (τ d) (A i x)) :
    ∃ F : ℕ → Fin 4 → E4 → V,
      (∀ n i, ContDiff ℝ ∞ (F n i)) ∧
      (∀ n d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • F n j (O d x)) =
        actualAd (τ d) (F n i x)) ∧
      (∀ i p, p = 2 ∨ p = 4 →
        (∀ n, MemLp (fun x => F n i x - A i x) p (coreVolume r)) ∧
        Tendsto (fun n => eLpNorm (fun x => F n i x - A i x) p (coreVolume r)) atTop (𝓝 0)) ∧
      (∀ j i, (∀ n, MemLp (fun x => derivativeRow (F n i) j x - J j i x) 2 (coreVolume r)) ∧
        Tendsto (fun n => eLpNorm (fun x => derivativeRow (F n i) j x - J j i x)
          2 (coreVolume r)) atTop (𝓝 0)) := by
  let Ar := dilatedConnection r A
  let Jr (j i : Fin 4) (x : E4) := r ^ 2 • J j i (r • x)
  have hMaps : (fun x : E4 => (0 : E4) + r • x) '' Ball ⊆ Metric.ball 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    change (0 : E4) + r • x ∈ Metric.ball 0 r
    rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx' hr
  obtain ⟨a, hAread₀, hJread₀, _⟩ := the_same_actual_affine_connection_enters_its_trace_graph_and_curvature
    (Metric.closedBall 0 r) (Metric.ball 0 r) A J 0 r X tr (isCompact_closedBall _ _) Metric.isOpen_ball
    Metric.ball_subset_closedBall hr hMaps hA hX
  have hAread (i : Fin 4) : (fun x : E4 => (a i).val.1 x) =ᵐ[μ] Ar i := by
    exact (hAread₀ i).mono fun x hx => by
      change (a i).val.1 x = r • A i (r • x)
      simpa only [zero_add] using hx
  have hJread (j i : Fin 4) : (fun x : E4 => (a i).val.2 j x) =ᵐ[μ] Jr j i := by
    simpa only [Jr, zero_add] using hJread₀ j i
  have hAdeck (d : Γ) (i : Fin 4) : (fun x : E4 => (a i).val.1 x) =ᵐ[μ] fun x =>
      ∑ j : Fin 4, rotationEntry (O d) j i • actualAd (τ d)⁻¹ ((a j).val.1 (O d x)) := by
    have hAt : ∀ᵐ x ∂μ, ∀ j : Fin 4, (a j).val.1 (O d x) = Ar j (O d x) :=
      (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume (O d)).quasiMeasurePreserving.ae
        (eventually_all.2 hAread)
    filter_upwards [hAread i, hAt] with x hx ha
    rw [hx]
    simpa only [ha] using coreNormalizedDeck O τ A r hDeck d i x
  obtain ⟨G, z, q, qₙ, _, _, hG, hGdeck, hz, hq, hqₙ, hqLim, _, _, _⟩ :=
    the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit
      Γ O τ hO hAd X tr hX a hAdeck
  let F (n : ℕ) := dilatedConnection r⁻¹ (G n)
  have hF (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (F n i) := by
    have hT : ContDiff ℝ ∞ (fun x : E4 => r⁻¹ • x) :=
      (r⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff
    exact (((hG n i).1).comp hT).const_smul r⁻¹
  have hAunscaled (i : Fin 4) (x : E4) : r⁻¹ • Ar i (r⁻¹ • x) = A i x := by
    simp only [Ar, dilatedConnection, smul_smul, inv_mul_cancel₀ hr.ne', mul_inv_cancel₀ hr.ne', one_smul]
  have hJUnscaled (j i : Fin 4) (x : E4) : (r⁻¹) ^ 2 • Jr j i (r⁻¹ • x) = J j i x := by
    simp only [Jr, smul_smul, ← mul_pow, inv_mul_cancel₀ hr.ne', mul_inv_cancel₀ hr.ne', one_pow, one_smul]
  have hA₂ (i : Fin 4) :
      (∀ n, MemLp (fun x => G n i x - Ar i x) 2 μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n i x - Ar i x) 2 μ) atTop (𝓝 0) :=
    coreLp_of_reads (fun n => (z n i).val.1) (a i).val.1
      (((continuous_fst.comp continuous_subtype_val).tendsto (a i)).comp
        (tendsto_pi_nhds.1 hz i)) (fun n => G n i) (Ar i) (fun n => (hG n i).2.2.1) (hAread i)
  have hA₄ (i : Fin 4) :
      (∀ n, MemLp (fun x => G n i x - Ar i x) 4 μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n i x - Ar i x) 4 μ) atTop (𝓝 0) :=
    coreLp_of_reads (fun n => qₙ n i) (q i) (tendsto_pi_nhds.1 hqLim i) (fun n => G n i)
      (Ar i) (fun n => hqₙ n i) ((hq i).trans (hAread i))
  refine ⟨F, hF, fun n => coreRescaledDeck O τ (G n) r⁻¹ (hGdeck n), ?_, ?_⟩
  · intro i p hp
    have hP : p ≠ (⊤ : ℝ≥0∞) := by rcases hp with rfl | rfl <;> norm_num
    have hM : (∀ n, MemLp (fun x => G n i x - Ar i x) p μ) ∧
        Tendsto (fun n => eLpNorm (fun x => G n i x - Ar i x) p μ) atTop (𝓝 0) := by
      rcases hp with rfl | rfl
      · exact hA₂ i
      · exact hA₄ i
    have hMul (n : ℕ) : (fun x => r⁻¹ • (G n i (r⁻¹ • x) - Ar i (r⁻¹ • x))) =
        fun x => F n i x - A i x := funext fun x => by
      rw [smul_sub, hAunscaled]
      rfl
    obtain ⟨hMem, hLim⟩ := coreLp_rescale r r⁻¹ hr p hP
      (fun n x => G n i x - Ar i x) hM.1 hM.2
    exact ⟨fun n => hMul n ▸ hMem n,
      hLim.congr (fun n => congrArg (fun H : E4 → V => eLpNorm H p (coreVolume r)) (hMul n))⟩
  · intro j i
    have hJLim : Tendsto (fun n => (z n i).val.2 j) atTop (𝓝 ((a i).val.2 j)) := by
      have hContinuity : Continuous (fun f : X => f.val.2 j) :=
        (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
      exact (hContinuity.tendsto (a i)).comp (tendsto_pi_nhds.1 hz i)
    obtain ⟨hJmem, hJt⟩ := coreLp_of_reads (fun n => (z n i).val.2 j) ((a i).val.2 j)
      hJLim (fun n => derivativeRow (G n i) j) (Jr j i) (fun n => (hG n i).2.2.2 j) (hJread j i)
    obtain ⟨hMem, hLim⟩ := coreLp_rescale r ((r⁻¹) ^ 2) hr 2 (by norm_num)
      (fun n x => derivativeRow (G n i) j x - Jr j i x) hJmem hJt
    have hMul (n : ℕ) : (fun x => (r⁻¹) ^ 2 •
        (derivativeRow (G n i) j (r⁻¹ • x) - Jr j i (r⁻¹ • x))) =
        fun x => derivativeRow (F n i) j x - J j i x := funext fun x => by
      have hDer : derivativeRow (F n i) j x = (r⁻¹) ^ 2 •
          derivativeRow (G n i) j (r⁻¹ • x) :=
        derivative_of_dilated_connection isOpen_univ (fun k => (hG n k).1.contDiffOn)
          r⁻¹ x (mem_univ _) i (S4StereographicMetric.basis j)
      rw [hDer, smul_sub, hJUnscaled]
    exact ⟨fun n => hMul n ▸ hMem n,
      hLim.congr (fun n => congrArg (fun H : E4 → V => eLpNorm H 2 (coreVolume r)) (hMul n))⟩


private theorem coreRadialCutoff (c : ℝ) (hc : 0 < c) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ‖x‖ ≤ (3 / 2 : ℝ) * c → χ x = 1) ∧
      (∀ x, 2 * c ≤ ‖x‖ → χ x = 0) ∧
      (∀ (R : E4 ≃ₗᵢ[ℝ] E4) x, χ (R x) = χ x) := by
  let bump : ContDiffBump (0 : ℝ) :=
    ⟨((3 / 2 : ℝ) * c) ^ 2, (2 * c) ^ 2, by positivity,
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)⟩
  let χ (x : E4) := bump (‖x‖ ^ 2)
  refine ⟨χ, bump.contDiff.comp (contDiff_norm_sq ℝ), ?_, ?_, ?_⟩
  · intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  · intro x hx
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact pow_le_pow_left₀ (by positivity) hx _
  · intro R x
    simp only [χ, R.norm_map]

private def coreSplice (χ : E4 → ℝ) (F A : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  χ x • F i x + (1 - χ x) • A i x

private theorem coreSplice_error (χ : E4 → ℝ) (F A : Fin 4 → E4 → V) (i : Fin 4) (x : E4) :
    coreSplice χ F A i x - A i x = χ x • (F i x - A i x) := by
  unfold coreSplice
  all_goals module

private theorem coreSplice_geometry (c : ℝ) (hc : 0 < c)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOne : ∀ x, ‖x‖ ≤ (3 / 2 : ℝ) * c → χ x = 1)
    (hZero : ∀ x, 2 * c ≤ ‖x‖ → χ x = 0)
    (F A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) {x | c < ‖x‖})
    (hJ : ∀ j i x, c < ‖x‖ → derivativeRow (A i) j x = J j i x) :
    (∀ i, ContDiff ℝ ∞ (coreSplice χ F A i)) ∧
    (∀ i x, 3 * c ≤ ‖x‖ → coreSplice χ F A i x = A i x) ∧
    (∀ j i x, derivativeRow (coreSplice χ F A i) j x - J j i x =
      χ x • (derivativeRow (F i) j x - J j i x) + derivativeRow χ j x • (F i x - A i x)) ∧
    (∀ j i x, 3 * c < ‖x‖ → derivativeRow (coreSplice χ F A i) j x = J j i x) := by
  have hExt : IsOpen {x : E4 | c < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hInner {x : E4} (hx : ‖x‖ ≤ c) :
      χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    have hO : IsOpen {y : E4 | ‖y‖ < (3 / 2 : ℝ) * c} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hO.mem_nhds (show ‖x‖ < (3 / 2 : ℝ) * c by linarith)] with y hy
    exact hOne y hy.le
  have hAgree {x : E4} (i : Fin 4) (hx : ‖x‖ ≤ c) :
      coreSplice χ F A i =ᶠ[𝓝 x] F i :=
    (hInner hx).mono fun y hy => by simp [coreSplice, hy]
  have hOutside {x : E4} (i : Fin 4) (hx : 2 * c < ‖x‖) :
      coreSplice χ F A i =ᶠ[𝓝 x] A i := by
    have hO : IsOpen {y : E4 | 2 * c < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hO.mem_nhds hx] with y hy
    simp [coreSplice, hZero y hy.le]
  have hRewrite (i : Fin 4) : coreSplice χ F A i = fun x => A i x + χ x • (F i x - A i x) := by
    funext x
    unfold coreSplice
    all_goals module
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : c < ‖x‖
    · rw [hRewrite]
      exact ((hA i).contDiffAt (hExt.mem_nhds hx)).add
        (hχ.contDiffAt.smul ((hF i).contDiffAt.sub ((hA i).contDiffAt (hExt.mem_nhds hx))))
    · exact (hF i).contDiffAt.congr_of_eventuallyEq (hAgree i (le_of_not_gt hx))
  · intro i x hx
    simp [coreSplice, hZero x (by linarith)]
  · intro j i x
    by_cases hx : c < ‖x‖
    · have ha := ((hA i).contDiffAt (hExt.mem_nhds hx)).differentiableAt (by simp)
      have hf := (hF i).differentiable (by simp) x
      have hdiff := ((hχ.differentiable (by simp)) x).hasFDerivAt.smul (hf.hasFDerivAt.sub ha.hasFDerivAt)
      have hder := (ha.hasFDerivAt.add hdiff).fderiv
      rw [hRewrite]
      unfold derivativeRow
      have hder' : fderiv ℝ (fun y => A i y + χ y • (F i y - A i y)) x =
          fderiv ℝ (A i) x + (χ x • (fderiv ℝ (F i) x - fderiv ℝ (A i) x) +
            (fderiv ℝ χ x).smulRight ((F i - A i) x)) := hder
      have hJA : fderiv ℝ (A i) x (S4StereographicMetric.basis j) = J j i x := hJ j i x hx
      rw [hder']
      simp only [_root_.add_apply, _root_.sub_apply,
        ContinuousLinearMap.smulRight_apply, _root_.smul_apply, hJA, Pi.sub_apply]
      all_goals module
    · have hχx := hInner (le_of_not_gt hx)
      have hχ' : derivativeRow χ j x = 0 := by
        unfold derivativeRow
        rw [hχx.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
      have hV : χ x = 1 := hχx.eq_of_nhds
      have hS : derivativeRow (coreSplice χ F A i) j x = derivativeRow (F i) j x :=
        congrArg (fun L : E4 →L[ℝ] V => L (S4StereographicMetric.basis j))
          ((hAgree i (le_of_not_gt hx)).fderiv_eq (𝕜 := ℝ))
      rw [hχ', hV, hS, zero_smul, one_smul, add_zero]
  · intro j i x hx
    have heq := (hOutside i (show 2 * c < ‖x‖ by linarith)).fderiv_eq (𝕜 := ℝ)
    exact (congrArg (fun L : E4 →L[ℝ] V => L (S4StereographicMetric.basis j)) heq).trans
      (hJ j i x (by linarith))

private theorem coreSplice_equivariant {Γ : Type*} (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (χ : E4 → ℝ) (hχ : ∀ (R : E4 ≃ₗᵢ[ℝ] E4) x, χ (R x) = χ x) (F A : Fin 4 → E4 → V)
    (hF : ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • F j (O d x)) =
      actualAd (τ d) (F i x))
    (hA : ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • A j (O d x)) =
      actualAd (τ d) (A i x)) :
    ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j •
      coreSplice χ F A j (O d x)) = actualAd (τ d) (coreSplice χ F A i x) := by
  intro d i x
  simp only [coreSplice, hχ, smul_add, Finset.sum_add_distrib, map_add, map_smul]
  rw [← hF d i x, ← hA d i x, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private theorem coreTransferLp (r R : ℝ) (hrR : r ≤ R) (p : ℝ≥0∞) (f : E4 → V)
    (hf : MemLp f p (coreVolume r)) (hSupport : ∀ x, r < ‖x‖ → f x = 0) :
    MemLp f p (coreVolume R) ∧
      eLpNorm f p (coreVolume R) = eLpNorm f p (coreVolume r) := by
  have hK : MeasurableSet (Metric.closedBall (0 : E4) r) := Metric.isClosed_closedBall.measurableSet
  have hS : Function.support f ⊆ Metric.closedBall 0 r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (hSupport x h)
  have hEq : (Metric.closedBall (0 : E4) r).indicator f = f := indicator_eq_self.mpr hS
  have hm : MemLp f p (volume : Measure E4) := by
    rw [← hEq]
    exact (memLp_indicator_iff_restrict hK).mpr hf
  exact ⟨hm.mono_measure Measure.restrict_le_self,
    (eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable
      (hS.trans (Metric.closedBall_subset_closedBall hrR))).trans
      (eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hS).symm⟩

private theorem coreMultiplyLp (r : ℝ) (p : ℝ≥0∞) (ψ : E4 → ℝ)
    (hψ : Continuous ψ) (F : ℕ → E4 → V) (hF : ∀ n, MemLp (F n) p (coreVolume r))
    (h : Tendsto (fun n => eLpNorm (F n) p (coreVolume r)) atTop (𝓝 0)) :
    (∀ n, MemLp (fun x => ψ x • F n x) p (coreVolume r)) ∧
    Tendsto (fun n => eLpNorm (fun x => ψ x • F n x) p (coreVolume r)) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E4) r).exists_bound_of_continuousOn hψ.continuousOn
  let M := max 0 M₀
  have hM : ∀ᵐ x ∂coreVolume r, ‖ψ x‖ ≤ M :=
    (ae_restrict_mem (μ := volume) Metric.isClosed_closedBall.measurableSet).mono
      (fun x hx => (hM₀ x hx).trans (le_max_right _ _))
  have hBound (n : ℕ) : ∀ᵐ x ∂coreVolume r, ‖ψ x • F n x‖ ≤ M * ‖F n x‖ :=
    hM.mono fun x hx => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => ψ x • F n x) (coreVolume r) :=
    hψ.aestronglyMeasurable.smul (hF n).aestronglyMeasurable
  refine ⟨fun n => (hF n).of_le_mul (hMeas n) (hBound n), ?_⟩
  have hLim : Tendsto (fun n => ‖M‖ₑ * eLpNorm (F n) p (coreVolume r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr enorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) fun n => ?_
  have hLe : eLpNorm (fun x => ψ x • F n x) p (coreVolume r) ≤
      eLpNorm (M • F n) p (coreVolume r) := by
    apply eLpNorm_mono_ae (hMeas n)
    exact (hBound n).mono fun x hx => by
      change ‖ψ x • F n x‖ ≤ ‖M • F n x‖
      rw [norm_smul M, Real.norm_of_nonneg (show 0 ≤ M from le_max_left _ _)]
      exact hx
  exact hLe.trans eLpNorm_const_smul_le


section CurvatureEstimates

private def coreCurvature (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (x : E4) (i j : Fin 4) : V :=
  curvatureRow (fun k => A k x) (fun l k => J l k x) i j

private def corePlus (F : E4 → Fin 4 → Fin 4 → V) (q : Fin 6) (x : E4) : V :=
  F x (pairFirst q) (pairSecond q) +
    F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))

private abbrev CoreTwo (m : Measure E4) := Lp V 2 m
private abbrev CoreFour (m : Measure E4) := Lp V 4 m

private def coreCurvatureLp {m : Measure E4} (Q J : Fin 4 → Fin 4 → CoreTwo m)
    (i k : Fin 4) : CoreTwo m :=
  J i k - J k i + Q i k

private theorem coreCurvatureLp_read {m : Measure E4} (Q : Fin 4 → Fin 4 → CoreTwo m)
    (a : Fin 4 → CoreFour m) (j : Fin 4 → Fin 4 → CoreTwo m)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hQ : ∀ i k, (fun x : E4 => Q i k x) =ᵐ[m] fun x =>
      OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (a i x) (a k x))
    (ha : ∀ i, (fun x : E4 => a i x) =ᵐ[m] A i) (hj : ∀ i k, (fun x : E4 => j i k x) =ᵐ[m] J i k)
    (i k : Fin 4) : (fun x : E4 => coreCurvatureLp Q j i k x) =ᵐ[m] fun x => coreCurvature A J x i k := by
  filter_upwards [Lp.coeFn_add (j i k - j k i) (Q i k),
    Lp.coeFn_sub (j i k) (j k i), hQ i k, ha i, ha k, hj i k, hj k i]
    with x hAdd hSub hBracket hi hk hD₁ hD₂
  change (j i k - j k i + Q i k) x = _
  rw [hAdd, Pi.add_apply, hSub, Pi.sub_apply, hBracket, hi, hk, hD₁, hD₂]
  rfl

private theorem coreNormSquare_integral {m : Measure E4} (f : CoreTwo m) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  have h : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂m) := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.aestronglyMeasurable f), Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem coreEnergyLp_read {m : Measure E4} (F : E4 → Fin 4 → Fin 4 → V)
    (f : Fin 4 → Fin 4 → CoreTwo m) (hRead : ∀ i j, (fun x : E4 => f i j x) =ᵐ[m] fun x => F x i j) :
    (∫ x, coordinateTwoSquare (F x) ∂m) =
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖f i j‖ ^ 2 := by
  have hInt (i j : Fin 4) : Integrable (fun x => ‖f i j x‖ ^ 2) m :=
    (Lp.memLp (f i j)).integrable_norm_pow (by norm_num)
  have hAe : ∀ᵐ x ∂m, ∀ i j, f i j x = F x i j :=
    eventually_all.2 fun i => eventually_all.2 (hRead i)
  have hEq : (fun x => coordinateTwoSquare (F x)) =ᵐ[m]
      fun x => (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖f i j x‖ ^ 2 :=
    hAe.mono (fun x hx => by simp only [coordinateTwoSquare, ← hx])
  rw [integral_congr_ae hEq, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hInt i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ => hInt i j)]
  exact Finset.sum_congr rfl fun j _ => (coreNormSquare_integral (f i j)).symm

private theorem coreCurvatureApprox {m : Measure E4}
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (B : ℕ → Fin 4 → E4 → V)
    (hA : ∀ i, MemLp (A i) 4 m) (hJ : ∀ i j, MemLp (J i j) 2 m)
    (hB : ∀ n i, MemLp (B n i) 4 m)
    (hBJ : ∀ n i j, MemLp (derivativeRow (B n j) i) 2 m)
    (hLim : ∀ i, Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) 4 m) atTop (𝓝 0))
    (hDLim : ∀ i j, Tendsto (fun n => eLpNorm (fun x => derivativeRow (B n j) i x - J i j x) 2 m)
      atTop (𝓝 0)) :
    let F := coreCurvature A J
    let G := fun n => coreCurvature (B n) (fun i j => derivativeRow (B n j) i)
    (∀ i j, (∀ n, MemLp (fun x => G n x i j - F x i j) 2 m) ∧
      Tendsto (fun n => eLpNorm (fun x => G n x i j - F x i j) 2 m) atTop (𝓝 0)) ∧
    (∀ q, (∀ n, MemLp (fun x => corePlus (G n) q x - corePlus F q x) 2 m) ∧
      Tendsto (fun n => eLpNorm (fun x => corePlus (G n) q x - corePlus F q x) 2 m) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ x, coordinateTwoSquare (G n x) ∂m) atTop
      (𝓝 (∫ x, coordinateTwoSquare (F x) ∂m)) := by
  let a (i : Fin 4) := (hA i).toLp (A i)
  let j (i k : Fin 4) := (hJ i k).toLp (J i k)
  let b (n : ℕ) (i : Fin 4) := (hB n i).toLp (B n i)
  let k (n : ℕ) (i j : Fin 4) := (hBJ n i j).toLp (derivativeRow (B n j) i)
  let F := coreCurvature A J
  let G := fun n => coreCurvature (B n) (fun i j => derivativeRow (B n j) i)
  obtain ⟨Q, hQ, _, _, hQBound⟩ :=
    OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts.the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate m
  let f := coreCurvatureLp (Q a) j
  let g (n : ℕ) := coreCurvatureLp (Q (b n)) (k n)
  have hBl (i : Fin 4) : Tendsto (fun n => b n i) atTop (𝓝 (a i)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => B n i) (fun n => hB n i) (A i) (hA i)).mpr (hLim i)
  have hJl (i j : Fin 4) : Tendsto (fun n => k n i j) atTop (𝓝 ((hJ i j).toLp (J i j))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hBJ n i j) _ (hJ i j)).mpr (hDLim i j)
  have hb : Tendsto b atTop (𝓝 a) := tendsto_pi_nhds.mpr hBl
  have hQlim : Tendsto (fun n => Q (b n)) atTop (𝓝 (Q a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let C : ℝ := ‖OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket‖
    have hTwo : Tendsto (fun n => ‖b n‖ + ‖a‖) atTop (𝓝 (‖a‖ + ‖a‖)) :=
      (hb.norm).add tendsto_const_nhds
    have hZero : Tendsto (fun n => ‖b n - a‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hb
    have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have hUpper : Tendsto (fun n => C * (‖b n‖ + ‖a‖) * ‖b n - a‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hC.mul hTwo).mul hZero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ => norm_nonneg _) (fun n => hQBound (b n) a)
  have hG (i l : Fin 4) : Tendsto (fun n => g n i l) atTop (𝓝 (f i l)) := by
    have ht : Tendsto (fun n => Q (b n) i l) atTop (𝓝 (Q a i l)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQlim i) l
    exact ((hJl i l).sub (hJl l i)).add ht
  have hFread (i l : Fin 4) : (fun x : E4 => f i l x) =ᵐ[m] fun x => F x i l :=
    coreCurvatureLp_read (Q a) a j A J (hQ a) (fun z => (hA z).coeFn_toLp)
      (fun y z => (hJ y z).coeFn_toLp) i l
  have hGread (n : ℕ) (i l : Fin 4) : (fun x : E4 => g n i l x) =ᵐ[m] fun x => G n x i l :=
    coreCurvatureLp_read (Q (b n)) (b n) (k n) (B n) (fun i j => derivativeRow (B n j) i)
      (hQ (b n)) (fun z => (hB n z).coeFn_toLp) (fun y z => (hBJ n y z).coeFn_toLp) i l
  refine ⟨fun i j => coreLp_of_reads (fun n => g n i j) (f i j) (hG i j)
    (fun n x => G n x i j) (fun x => F x i j) (fun n => hGread n i j) (hFread i j), ?_, ?_⟩
  · intro q
    let i := pairFirst q
    let j := pairSecond q
    let k := pairFirst (complementaryPair q)
    let l := pairSecond (complementaryPair q)
    have hReadG (n : ℕ) : (fun x : E4 => (g n i j + g n k l) x) =ᵐ[m] corePlus (G n) q := by
      filter_upwards [Lp.coeFn_add (g n i j) (g n k l), hGread n i j, hGread n k l] with x ha hi hk
      exact ha.trans (congrArg₂ (· + ·) hi hk)
    have hReadF : (fun x : E4 => (f i j + f k l) x) =ᵐ[m] corePlus F q := by
      filter_upwards [Lp.coeFn_add (f i j) (f k l), hFread i j, hFread k l] with x ha hi hk
      exact ha.trans (congrArg₂ (· + ·) hi hk)
    exact coreLp_of_reads (fun n => g n i j + g n k l) (f i j + f k l)
      ((hG i j).add (hG k l)) (fun n => corePlus (G n) q) (corePlus F q) hReadG hReadF
  · have hL : Tendsto (fun n => (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖g n i j‖ ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖f i j‖ ^ 2)) :=
      (tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
        (fun j _ => (hG i j).norm.pow 2))).const_mul _
    rw [coreEnergyLp_read F f hFread]
    exact hL.congr fun n => (coreEnergyLp_read (G n) (g n) (hGread n)).symm

end CurvatureEstimates


set_option synthInstance.maxHeartbeats 20000

private def coreSmall {W : Type*} [NormedAddCommGroup W] (r : ℝ) (p : ℝ≥0∞)
    (ε : ℝ) (f : E4 → W) : Prop :=
  MemLp f p (coreVolume r) ∧ (eLpNorm f p (coreVolume r)).toReal ≤ ε

private theorem coreEventuallySmall (r : ℝ) (p : ℝ≥0∞) (ε : ℝ) (hε : 0 < ε)
    (f : ℕ → E4 → V) (hF : ∀ n, MemLp (f n) p (coreVolume r))
    (h : Tendsto (fun n => eLpNorm (f n) p (coreVolume r)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, coreSmall r p ε (f n) := by
  filter_upwards [(tendsto_order.mp h).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with n hn
  exact ⟨hF n, by
    simpa only [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le⟩

private theorem coreRelativeStep {Γ : Type*} [Group Γ] [Fintype Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hAd : ∀ d e v, actualAd (τ (d * e))⁻¹ v = actualAd (τ e)⁻¹ (actualAd (τ d)⁻¹ v))
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (hX : actualTraceGraph X tr)
    (c R ε : ℝ) (hc : 0 < c) (hcr : 4 * c < R) (hε : 0 < ε)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hLocal : OriginalNativeAffineWeakRows (Metric.closedBall 0 (3 * c)) (Metric.ball 0 (3 * c)) A J)
    (hA₄ : ∀ i, MemLp (A i) 4 (coreVolume R)) (hJ₂ : ∀ i j, MemLp (J i j) 2 (coreVolume R))
    (hDeck : ∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • A j (O d x)) =
      actualAd (τ d) (A i x))
    (hOuter : ∀ i, ContDiffOn ℝ ∞ (A i) {x | c < ‖x‖})
    (hOuterJet : ∀ j i x, c < ‖x‖ → derivativeRow (A i) j x = J j i x) :
    ∃ B : Fin 4 → E4 → V,
      let K := fun j i => derivativeRow (B i) j
      let F := coreCurvature A J
      let G := coreCurvature B K
      (∀ i, ContDiff ℝ ∞ (B i)) ∧
      (∀ i x, 3 * c ≤ ‖x‖ → B i x = A i x) ∧
      (∀ i j x, 3 * c < ‖x‖ → G x i j = F x i j) ∧
      (∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • B j (O d x)) =
        actualAd (τ d) (B i x)) ∧
      (∀ i, coreSmall R 2 ε (fun x => B i x - A i x) ∧ coreSmall R 4 ε (fun x => B i x - A i x)) ∧
      (∀ j i, coreSmall R 2 ε (fun x => K j i x - J j i x)) ∧
      (∀ i j, coreSmall R 2 ε (fun x => G x i j - F x i j)) ∧
      (∀ q, coreSmall R 2 ε (fun x => corePlus G q x - corePlus F q x)) ∧
      |(∫ x, coordinateTwoSquare (G x) ∂coreVolume R) -
        (∫ x, coordinateTwoSquare (F x) ∂coreVolume R)| ≤ ε := by
  let r := 3 * c
  have hrR : r ≤ R := by dsimp [r]; linarith
  obtain ⟨S, hS, hSDeck, hSValue, hSJet⟩ :=
    coreApproximation O τ hO hAd X tr hX r (by dsimp [r]; positivity) A J hLocal hDeck
  obtain ⟨χ, hχ, hOne, hZero, hχDeck⟩ := coreRadialCutoff c hc
  let B (n : ℕ) := coreSplice χ (S n) A
  let D (n : ℕ) (i j : Fin 4) := derivativeRow (B n j) i
  let F := coreCurvature A J
  let G (n : ℕ) := coreCurvature (B n) (D n)
  have hGeo (n : ℕ) := coreSplice_geometry c hc χ hχ hOne hZero (S n) A J (hS n) hOuter hOuterJet
  have hBVal (i : Fin 4) (p : ℝ≥0∞) (hp : p = 2 ∨ p = 4) :
      (∀ n, MemLp (fun x => B n i x - A i x) p (coreVolume R)) ∧
        Tendsto (fun n => eLpNorm (fun x => B n i x - A i x) p (coreVolume R)) atTop (𝓝 0) := by
    have hV := hSValue i p hp
    obtain ⟨hSψ, hSψt⟩ := coreMultiplyLp r p χ hχ.continuous
      (fun n x => S n i x - A i x) hV.1 hV.2
    have hEq (n : ℕ) : (fun x => B n i x - A i x) =
        fun x => χ x • (S n i x - A i x) := funext (coreSplice_error χ (S n) A i)
    have hTrans (n : ℕ) := coreTransferLp r R hrR p (fun x => B n i x - A i x)
      ((hEq n).symm ▸ hSψ n)
      (fun x hx => sub_eq_zero.mpr ((hGeo n).2.1 i x hx.le))
    exact ⟨fun n => (hTrans n).1, hSψt.congr (fun n => by
      rw [(hTrans n).2, hEq n])⟩
  have hDVal (j i : Fin 4) :
      (∀ n, MemLp (fun x => D n j i x - J j i x) 2 (coreVolume R)) ∧
        Tendsto (fun n => eLpNorm (fun x => D n j i x - J j i x) 2 (coreVolume R)) atTop (𝓝 0) := by
    have hJD := hSJet j i
    have hSV := hSValue i 2 (Or.inl rfl)
    have hχ₁ : Continuous (derivativeRow χ j) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    let P (n : ℕ) (x : E4) := χ x • (derivativeRow (S n i) j x - J j i x)
    let Q (n : ℕ) (x : E4) := derivativeRow χ j x • (S n i x - A i x)
    obtain ⟨hPMem, hP⟩ := coreMultiplyLp r 2 χ hχ.continuous _ hJD.1 hJD.2
    obtain ⟨hQMem, hQ⟩ := coreMultiplyLp r 2 (derivativeRow χ j) hχ₁ _ hSV.1 hSV.2
    have hEq (n : ℕ) : (fun x => D n j i x - J j i x) = P n + Q n :=
      funext ((hGeo n).2.2.1 j i)
    have hMem (n : ℕ) : MemLp (fun x => D n j i x - J j i x) 2 (coreVolume r) :=
      (hEq n).symm ▸ (hPMem n).add (hQMem n)
    have hTrans (n : ℕ) := coreTransferLp r R hrR 2 (fun x => D n j i x - J j i x)
      (hMem n) (fun x hx => sub_eq_zero.mpr ((hGeo n).2.2.2 j i x hx))
    have hLim : Tendsto (fun n => eLpNorm (P n + Q n) 2 (coreVolume r)) atTop (𝓝 0) := by
      have hUpper : Tendsto (fun n => eLpNorm (P n) 2 (coreVolume r) + eLpNorm (Q n) 2 (coreVolume r))
          atTop (𝓝 0) := by simpa using hP.add hQ
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => bot_le)
        (fun n => eLpNorm_add_le (by norm_num))
    exact ⟨fun n => (hTrans n).1, hLim.congr (fun n => by rw [(hTrans n).2, hEq n])⟩
  have hBMem (n : ℕ) (i : Fin 4) : MemLp (B n i) 4 (coreVolume R) := by
    have h := ((hBVal i 4 (Or.inr rfl)).1 n).add (hA₄ i)
    exact MemLp.ae_eq (Eventually.of_forall fun x => sub_add_cancel (B n i x) (A i x)) h
  have hDMem (n : ℕ) (i j : Fin 4) : MemLp (D n i j) 2 (coreVolume R) := by
    have h := ((hDVal i j).1 n).add (hJ₂ i j)
    exact MemLp.ae_eq (Eventually.of_forall fun x => sub_add_cancel (D n i j x) (J i j x)) h
  obtain ⟨hCurv, hPlus, hEnergy⟩ := coreCurvatureApprox A J B hA₄ hJ₂ hBMem hDMem
    (fun i => (hBVal i 4 (Or.inr rfl)).2) (fun i j => (hDVal i j).2)
  have hR₁ : ∀ᶠ n in atTop, ∀ i : Fin 4,
      coreSmall R 2 ε (fun x => B n i x - A i x) ∧ coreSmall R 4 ε (fun x => B n i x - A i x) :=
    eventually_all.2 fun i => (coreEventuallySmall R 2 ε hε _ (hBVal i 2 (Or.inl rfl)).1
      (hBVal i 2 (Or.inl rfl)).2).and (coreEventuallySmall R 4 ε hε _
        (hBVal i 4 (Or.inr rfl)).1 (hBVal i 4 (Or.inr rfl)).2)
  have hR₂ : ∀ᶠ n in atTop, ∀ i j : Fin 4, coreSmall R 2 ε (fun x => D n i j x - J i j x) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      coreEventuallySmall R 2 ε hε _ (hDVal i j).1 (hDVal i j).2
  have hRc : ∀ᶠ n in atTop, ∀ i j : Fin 4, coreSmall R 2 ε (fun x => G n x i j - F x i j) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      coreEventuallySmall R 2 ε hε _ (hCurv i j).1 (hCurv i j).2
  have hRp : ∀ᶠ n in atTop, ∀ q : Fin 6, coreSmall R 2 ε (fun x => corePlus (G n) q x - corePlus F q x) :=
    eventually_all.2 fun q => coreEventuallySmall R 2 ε hε _ (hPlus q).1 (hPlus q).2
  have hE : ∀ᶠ n in atTop, |(∫ x, coordinateTwoSquare (G n x) ∂coreVolume R) -
      ∫ x, coordinateTwoSquare (F x) ∂coreVolume R| < ε := by
    change Tendsto (fun n => ∫ x, coordinateTwoSquare (G n x) ∂coreVolume R)
      atTop (𝓝 (∫ x, coordinateTwoSquare (F x) ∂coreVolume R)) at hEnergy
    have hConst : Tendsto (fun _ : ℕ => ∫ x, coordinateTwoSquare (F x) ∂coreVolume R)
        atTop (𝓝 (∫ x, coordinateTwoSquare (F x) ∂coreVolume R)) := tendsto_const_nhds
    have ht : Tendsto (fun n => |(∫ x, coordinateTwoSquare (G n x) ∂coreVolume R) -
        ∫ x, coordinateTwoSquare (F x) ∂coreVolume R|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hEnergy.sub hConst).abs
    exact (tendsto_order.mp ht).2 ε hε
  obtain ⟨n, hn₁, hn₂, hnc, hnp, hnE⟩ := (hR₁.and (hR₂.and (hRc.and (hRp.and hE)))).exists
  refine ⟨B n, (hGeo n).1, (hGeo n).2.1, ?_,
    coreSplice_equivariant O τ χ hχDeck (S n) A (hSDeck n) hDeck,
    hn₁, hn₂, hnc, hnp, hnE.le⟩
  intro i j x hx
  change coreCurvature (B n) (D n) x i j = coreCurvature A J x i j
  unfold coreCurvature
  have hConn : (fun k => B n k x) = fun k => A k x :=
    funext fun k => (hGeo n).2.1 k x hx.le
  have hJet : (fun j i => D n j i x) = fun j i => J j i x :=
    funext fun j => funext fun i => (hGeo n).2.2.2 j i x hx
  rw [hConn, hJet]
private theorem coreExterior (c s : ℝ) (hc : 0 < c) (hs : s ≠ 0)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (B : Fin 4 → E4 → V)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) {x | x ≠ (0 : E4)})
    (hA : ∀ i x, c < ‖x‖ → A i x = s⁻¹ • B i (s⁻¹ • x))
    (hJ : ∀ j i x, c < ‖x‖ → J j i x = (s⁻¹) ^ 2 • derivativeRow (B i) j (s⁻¹ • x)) :
    (∀ i, ContDiffOn ℝ ∞ (A i) {x | c < ‖x‖}) ∧
    ∀ j i x, c < ‖x‖ → derivativeRow (A i) j x = J j i x := by
  have hOpen : IsOpen {x : E4 | c < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hP : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
  have hMap : MapsTo (fun x : E4 => s⁻¹ • x) {x | c < ‖x‖} {x | x ≠ 0} := by
    intro x hx
    exact smul_ne_zero (inv_ne_zero hs) (norm_pos_iff.mp (lt_trans hc hx))
  have hD : ContDiff ℝ ∞ (fun x : E4 => s⁻¹ • x) :=
    (s⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff
  refine ⟨fun i => (((hB i).comp hD.contDiffOn hMap).const_smul s⁻¹).congr
    (fun x hx => hA i x hx), ?_⟩
  intro j i x hx
  have hN : ∀ᶠ y in 𝓝 x, c < ‖y‖ := hOpen.mem_nhds hx
  have hEq : A i =ᶠ[𝓝 x] dilatedConnection s⁻¹ B i :=
    hN.mono (fun y hy => hA i y hy)
  rw [hJ j i x hx]
  unfold derivativeRow
  rw [hEq.fderiv_eq]
  exact derivative_of_dilated_connection hP hB s⁻¹ x (hMap hx) i (S4StereographicMetric.basis j)

private theorem coreVolume_punctured (r : ℝ) :
    (volume : Measure E4).restrict (Metric.closedBall 0 r \ {(0 : E4)}) = coreVolume r := by
  have hNull : ∀ᵐ x : E4 ∂volume, x ∉ ({0} : Set E4) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : E4))
  exact Measure.restrict_congr_set (by filter_upwards [hNull] with x hx; exact propext (and_iff_left hx))

private def coreDyadic (n : ℕ) : ℝ := 1 / 2 ^ n

private theorem coreDyadic_pos (n : ℕ) : 0 < coreDyadic n := by
  unfold coreDyadic
  positivity

private theorem coreDyadic_limit : Tendsto coreDyadic atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  change Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0)
  simpa only [one_div, inv_pow] using h

private theorem coreJoinedEnergy_limit (fInv : E4 → ℝ) (R : ℝ) (hR : 0 < R)
    (cut : ℕ → ℝ) (N₀ : ℕ) (hc : Tendsto cut atTop (𝓝 0))
    (E : ℕ → E4 → ℝ) (hNonneg : ∀ n x, 0 ≤ E n x)
    (hInt : ∀ n, N₀ ≤ n → Integrable (E n) (coreVolume R))
    (hSame : ∀ n, N₀ ≤ n → ∀ x, cut n < ‖x‖ → E n x = fInv x)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n →
      (∫ x, E n x ∂coreVolume (cut n)) ≤ ε)
    (hInv : ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x | x ≠ (0 : E4)} →
      IntegrableOn fInv Q volume)
    (hInvSmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Set E4, MeasurableSet Q →
      Q ⊆ {x | x ≠ (0 : E4)} ∩ Metric.ball 0 δ →
        0 ≤ (∫ x in Q, fInv x) ∧ (∫ x in Q, fInv x) < ε) :
    Tendsto (fun n => ∫ x, E n x ∂coreVolume R) atTop (𝓝 (∫ x, fInv x ∂coreVolume R)) := by
  have hFInt (r : ℝ) : Integrable fInv (coreVolume r) := by
    rw [← coreVolume_punctured r]
    exact hInv _ (Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton (0 : E4)))
      (fun _ hx => hx.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN, hIn⟩ := hSmall (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hTail⟩ := hInvSmall (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N, (tendsto_order.mp hc).2 R hR,
    (tendsto_order.mp hc).2 δ hδ] with n hn hCutR hCutδ
  have hnr := hN.trans hn
  have hMu : coreVolume (cut n) ≤ coreVolume R :=
    Measure.restrict_mono (Metric.closedBall_subset_closedBall hCutR.le) le_rfl
  have hTailCut := hTail (Metric.closedBall 0 (cut n) \ {(0 : E4)})
    (Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton (0 : E4)))
    (fun _ hx => ⟨hx.2, Metric.closedBall_subset_ball hCutδ hx.1⟩)
  change 0 ≤ (∫ x, fInv x ∂((volume : Measure E4).restrict (Metric.closedBall 0 (cut n) \ {0}))) ∧
    (∫ x, fInv x ∂((volume : Measure E4).restrict (Metric.closedBall 0 (cut n) \ {0}))) < ε / 2 at hTailCut
  rw [coreVolume_punctured] at hTailCut
  have hRestrict : (coreVolume R).restrict (Metric.closedBall 0 (cut n)) = coreVolume (cut n) := by
    rw [coreVolume, Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
      inter_eq_left.mpr (Metric.closedBall_subset_closedBall hCutR.le)]
  have hEq :
      (∫ x, E n x - fInv x ∂coreVolume (cut n)) =
        (∫ x, E n x - fInv x ∂coreVolume R) := by
    rw [← hRestrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hSame n hnr x (lt_of_not_ge (fun h => hx (by simpa [Metric.mem_closedBall, dist_zero_right] using h))),
        sub_self])
  rw [integral_sub ((hInt n hnr).mono_measure hMu) (hFInt _),
    integral_sub (hInt n hnr) (hFInt _)] at hEq
  rw [Real.dist_eq, ← hEq]
  have h₁ : 0 ≤ (∫ x, E n x ∂coreVolume (cut n)) := integral_nonneg (hNonneg n)
  exact abs_lt.mpr ⟨by linarith [hIn n hn, hTailCut.1, hTailCut.2],
    by linarith [hIn n hn, hTailCut.1, hTailCut.2]⟩

private theorem coreRelativeFamily {Γ : Type*} [Group Γ] [Fintype Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hAd : ∀ d e v, actualAd (τ (d * e))⁻¹ v = actualAd (τ e)⁻¹ (actualAd (τ d)⁻¹ v))
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (hX : actualTraceGraph X tr)
    (R : ℝ) (hR : 0 < R) (c : ℕ → ℝ) (Ntail : ℕ) (hc : Tendsto c atTop (𝓝 0))
    (hPos : ∀ n, Ntail ≤ n → 0 < c n)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (fInv : E4 → ℝ)
    (hWeak : ∀ n, Ntail ≤ n → ∀ r, 0 < r →
      OriginalNativeAffineWeakRows (Metric.closedBall 0 r) (Metric.ball 0 r) (A n) (J n) ∧
      (∀ i, MemLp (A n i) 4 (coreVolume r)) ∧
      (∀ i j, MemLp (fun x => coreCurvature (A n) (J n) x i j) 2 (coreVolume r)) ∧
      Integrable (fun x => coordinateTwoSquare (coreCurvature (A n) (J n) x)) (coreVolume r))
    (hDeck : ∀ n, Ntail ≤ n → ∀ d i x,
      (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • A n j (O d x)) =
        actualAd (τ d) (A n i x))
    (hOutside : ∀ n, Ntail ≤ n → (∀ i, ContDiffOn ℝ ∞ (A n i) {x | c n < ‖x‖}) ∧
      ∀ j i x, c n < ‖x‖ → derivativeRow (A n i) j x = J n j i x)
    (hSame : ∀ n, Ntail ≤ n → ∀ x, c n < ‖x‖ → coordinateTwoSquare (coreCurvature (A n) (J n) x) = fInv x)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
      (∫ x, coordinateTwoSquare (coreCurvature (A n) (J n) x) ∂coreVolume (c n)) ≤ ε ∧
      ∀ q, MemLp (corePlus (coreCurvature (A n) (J n)) q) 2 (volume : Measure E4) ∧
        (eLpNorm (corePlus (coreCurvature (A n) (J n)) q) 2 (volume : Measure E4)).toReal ≤ ε)
    (hInv : ∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x | x ≠ (0 : E4)} → IntegrableOn fInv Q volume)
    (hInvSmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Set E4, MeasurableSet Q →
      Q ⊆ {x | x ≠ (0 : E4)} ∩ Metric.ball 0 δ →
        0 ≤ (∫ x in Q, fInv x) ∧ (∫ x in Q, fInv x) < ε) :
    ∃ (Nsoft : ℕ) (B : ℕ → Fin 4 → E4 → V),
      let K := fun n j i => derivativeRow (B n i) j
      let G := fun n => coreCurvature (B n) (K n)
      let F := fun n => coreCurvature (A n) (J n)
      Ntail ≤ Nsoft ∧
      (∀ n, Nsoft ≤ n →
        4 * c n < R ∧ (∀ i, ContDiff ℝ ∞ (B n i)) ∧
        (∀ i x, 3 * c n ≤ ‖x‖ → B n i x = A n i x) ∧
        (∀ i j x, 3 * c n < ‖x‖ → G n x i j = F n x i j) ∧
        (∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • B n j (O d x)) =
          actualAd (τ d) (B n i x)) ∧
        (∀ i, coreSmall R 2 (coreDyadic n) (fun x => B n i x - A n i x) ∧
          coreSmall R 4 (coreDyadic n) (fun x => B n i x - A n i x)) ∧
        (∀ j i, coreSmall R 2 (coreDyadic n) (fun x => K n j i x - J n j i x)) ∧
        ∀ i j, coreSmall R 2 (coreDyadic n) (fun x => G n x i j - F n x i j)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Nsoft ≤ N ∧ ∀ n, N ≤ n → ∀ q,
        coreSmall R 2 ε (corePlus (G n) q)) ∧
      Tendsto (fun n => ∫ x, coordinateTwoSquare (G n x) ∂coreVolume R) atTop
        (𝓝 (∫ x, fInv x ∂coreVolume R)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.mp hc).2 (R / 4) (by positivity))
  let S := max Ntail T
  have hStart : Ntail ≤ S := le_max_left _ _
  have hCut (n : ℕ) (hn : S ≤ n) : 4 * c n < R := by
    linarith [hT n ((le_max_right Ntail T).trans hn)]
  let F (n : ℕ) := coreCurvature (A n) (J n)
  let K (B : Fin 4 → E4 → V) := fun j i => derivativeRow (B i) j
  let G (B : Fin 4 → E4 → V) := coreCurvature B (K B)
  let Ready (n : ℕ) (B : Fin 4 → E4 → V) : Prop :=
      (∀ i, ContDiff ℝ ∞ (B i)) ∧
      (∀ i x, 3 * c n ≤ ‖x‖ → B i x = A n i x) ∧
      (∀ i j x, 3 * c n < ‖x‖ → G B x i j = F n x i j) ∧
      (∀ d i x, (∑ j : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ i)) j • B j (O d x)) =
        actualAd (τ d) (B i x)) ∧
      (∀ i, coreSmall R 2 (coreDyadic n) (fun x => B i x - A n i x) ∧
        coreSmall R 4 (coreDyadic n) (fun x => B i x - A n i x)) ∧
      (∀ j i, coreSmall R 2 (coreDyadic n) (fun x => K B j i x - J n j i x)) ∧
      (∀ i j, coreSmall R 2 (coreDyadic n) (fun x => G B x i j - F n x i j)) ∧
      (∀ q, coreSmall R 2 (coreDyadic n) (fun x => corePlus (G B) q x - corePlus (F n) q x)) ∧
      |(∫ x, coordinateTwoSquare (G B x) ∂coreVolume R) -
        (∫ x, coordinateTwoSquare (F n x) ∂coreVolume R)| ≤ coreDyadic n
  have hStage (n : ℕ) : ∃ B : Fin 4 → E4 → V, S ≤ n → Ready n B := by
    by_cases hn : S ≤ n
    · have hnt := hStart.trans hn
      have hcPos := hPos n hnt
      have hm := hWeak n hnt R hR
      obtain ⟨B, hb⟩ := coreRelativeStep O τ hO hAd X tr hX (c n) R (coreDyadic n) hcPos
        (hCut n hn) (coreDyadic_pos n) (A n) (J n)
        (hWeak n hnt (3 * c n) (by positivity)).1 hm.2.1 hm.1.2.1
        (hDeck n hnt) (hOutside n hnt).1 (hOutside n hnt).2
      exact ⟨B, fun _ => hb⟩
    · exact ⟨0, fun hn' => (hn hn').elim⟩
  choose B hB using hStage
  refine ⟨S, B, hStart, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hSmooth, hVal, hCurv, hD, hA, hJ, hF, _, _⟩ := hB n hn
    exact ⟨hCut n hn, hSmooth, hVal, hCurv, hD, hA, hJ, hF⟩
  · intro ε hε
    obtain ⟨M, hM, hIn⟩ := hSmall (ε / 2) (half_pos hε)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.mp coreDyadic_limit).2 (ε / 2) (half_pos hε))
    refine ⟨max S (max M T), le_max_left _ _, fun n hn q => ?_⟩
    have hnS : S ≤ n := (le_max_left _ _).trans hn
    have hnM : M ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnT : T ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    obtain ⟨_, _, _, _, _, _, _, hPlus, _⟩ := hB n hnS
    obtain ⟨hE, hEbound⟩ := hPlus q
    have hRaw := (hIn n hnM).2 q
    have hRawMem : MemLp (corePlus (F n) q) 2 (coreVolume R) :=
      hRaw.1.mono_measure Measure.restrict_le_self
    have hRawBound : (eLpNorm (corePlus (F n) q) 2 (coreVolume R)).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono hRaw.1.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hRaw.2
    have hEq : (fun x => corePlus (G (B n)) q x - corePlus (F n) q x) + corePlus (F n) q =
        corePlus (G (B n)) q := funext fun x => sub_add_cancel _ _
    have hSum : MemLp (corePlus (G (B n)) q) 2 (coreVolume R) := hEq ▸ hE.add hRawMem
    refine ⟨hSum, ?_⟩
    have hBound : eLpNorm (corePlus (G (B n)) q) 2 (coreVolume R) ≤
        eLpNorm (fun x => corePlus (G (B n)) q x - corePlus (F n) q x) 2 (coreVolume R) +
          eLpNorm (corePlus (F n) q) 2 (coreVolume R) := by
      calc
        _ = eLpNorm ((fun x => corePlus (G (B n)) q x - corePlus (F n) q x) +
          corePlus (F n) q) 2 (coreVolume R) := congrArg (fun f => eLpNorm f 2 (coreVolume R)) hEq.symm
        _ ≤ _ := eLpNorm_add_le (p := 2) (μ := coreVolume R) (by norm_num)
    have hFin := ENNReal.add_ne_top.2 ⟨hE.eLpNorm_ne_top, hRawMem.eLpNorm_ne_top⟩
    have hReal := ENNReal.toReal_mono hFin hBound
    rw [ENNReal.toReal_add hE.eLpNorm_ne_top hRawMem.eLpNorm_ne_top] at hReal
    linarith [hT n hnT]
  · let E (n : ℕ) (x : E4) := coordinateTwoSquare (F n x)
    have hEnergy := coreJoinedEnergy_limit fInv R hR c Ntail hc E
      (fun n x => by unfold E coordinateTwoSquare; positivity)
      (fun n hn => (hWeak n hn R hR).2.2.2) hSame
      (fun ε hε => by obtain ⟨N, hN, h⟩ := hSmall ε hε; exact ⟨N, hN, fun n hn => (h n hn).1⟩)
      hInv hInvSmall
    let Enew (n : ℕ) (x : E4) := coordinateTwoSquare (G (B n) x)
    have hDiff : Tendsto (fun n => (∫ x, Enew n x ∂coreVolume R) - ∫ x, E n x ∂coreVolume R)
        atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_ge_atTop S, (tendsto_order.mp coreDyadic_limit).2 ε hε] with n hn hlt
      obtain ⟨_, _, _, _, _, _, _, _, hEn⟩ := hB n hn
      rw [Real.dist_eq, sub_zero]
      exact hEn.trans_lt hlt
    simpa only [sub_add_cancel, zero_add] using hDiff.add hEnergy



set_option maxHeartbeats 16000000

private theorem extend_same_smoothed_parent
    (parent : OriginalObservedCountableAtlasGluesItsSameAxisInfinityFullTrace.ExpectedActualObservedCountableAtlasGluesItsSameAxisInfinityFullTrace) :
    ExpectedActualObservedCountableAtlasSmoothsItsSameFilledAxisInfinityCore := by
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
      hJoinBoundary, hJoinedWeak, hJoinedDeck, hJoinedAsd, hJoinedSmall⟩ := hOutside
    refine ⟨gap, radiusExt, outerField, hOutsideData, hCutTendsto, hCutPos,
      hJoinBoundary, hJoinedWeak, hJoinedDeck, hJoinedAsd, hJoinedSmall, ?_⟩
    intro Rb hRb
    have hOMul (d e : DeckGroup ν) (x : E4) : Oaxis (d * e) x = Oaxis d (Oaxis e x) := by
      have hh := congrArg (fun y : E4 => y + b) (hLimMul d e (x - b))
      change (Oaxis (d * e) (x - b + b) - b) + b =
        (Oaxis d ((Oaxis e (x - b + b) - b) + b) - b) + b at hh
      simpa only [sub_add_cancel] using hh
    have hAd (d e : DeckGroup ν) (v : V) :
        actualAd (actualFiniteDeckLift ν ell (d * e))⁻¹ v =
          actualAd (actualFiniteDeckLift ν ell e)⁻¹ (actualAd (actualFiniteDeckLift ν ell d)⁻¹ v) := by
      have hτ : actualFiniteDeckLift ν ell (d * e) =
          actualFiniteDeckLift ν ell d * actualFiniteDeckLift ν ell e := hLiftMul d e
      rw [hτ, _root_.mul_inv_rev, actualAd_mul]
    let scale (n : ℕ) : ℝ := (3 / 4 : ℝ) * (RPatch / (2 : ℝ) ^ tShell n)
    let cut (n : ℕ) : ℝ := scale n * (cutRadius n : ℝ)
    let CutSphere := Metric.sphere (0 : E4) 1
    let radius (n : ℕ) : ℝ := (cutRadius n : ℝ)
    let coeff (n : ℕ) (i : Fin 4) (θ : CutSphere) : V :=
      (3 / 4 : ℝ) • aAnn n i ((3 / 4 : ℝ) • (radius n • θ.1))
    let normal (n : ℕ) (θ : CutSphere) : V := ∑ i : Fin 4, θ.1 i • coeff n i θ
    let fill (n : ℕ) (i : Fin 4) (x : E4) : V :=
      cutoff (‖x‖ / radius n) •
        ((radius n / ‖x‖) • (coeff n i (unitRead x) - (unitRead x).1 i • normal n (unitRead x)) +
          (unitRead x).1 i • normal n (unitRead x))
    let coord (n : ℕ) (x : E4) : E4 := (scale n)⁻¹ • x
    let joined (n : ℕ) (i : Fin 4) (x : E4) : V :=
      (scale n)⁻¹ • (if ‖x‖ ≤ cut n then fill n i (coord n x) else outerField n i (coord n x))
    let joinedJet (n : ℕ) (j i : Fin 4) (x : E4) : V :=
      ((scale n)⁻¹) ^ 2 • (if ‖x‖ ≤ cut n then derivativeRow (fill n i) j (coord n x)
        else derivativeRow (outerField n i) j (coord n x))
    have hOutside : ∀ n, Ntail ≤ n →
        (∀ i, ContDiffOn ℝ ∞ (joined n i) {x | cut n < ‖x‖}) ∧
          ∀ j i x, cut n < ‖x‖ → derivativeRow (joined n i) j x = joinedJet n j i x := by
      intro n hn
      have hs : scale n ≠ 0 := ne_of_gt (by dsimp only [scale]; positivity)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOuter, _, _, _, _⟩ := hOutsideData n hn
      exact coreExterior (cut n) (scale n) (hCutPos n hn) hs (joined n) (joinedJet n) (outerField n) hOuter
        (fun i x hx => by simp only [joined, ite_eq_right (not_le.mpr hx), coord])
        (fun j i x hx => by simp only [joinedJet, ite_eq_right (not_le.mpr hx), coord])
    exact coreRelativeFamily Oaxis (actualFiniteDeckLift ν ell) hOMul hAd X tr hTrace Rb hRb
      cut Ntail hCutTendsto hCutPos joined joinedJet _ hJoinedWeak hJoinedDeck hOutside
      (fun n hn x hx => (hJoinedAsd n hn x hx).2.2) hJoinedSmall
      (fun Q hQ hQsub => (hInvInt Q hQ hQsub).1) hInvSmall
  · exact Or.inr hFar


theorem the_actual_observed_countable_atlas_smooths_its_same_filled_axis_infinity_core : ExpectedActualObservedCountableAtlasSmoothsItsSameFilledAxisInfinityCore :=
  extend_same_smoothed_parent OriginalObservedCountableAtlasGluesItsSameAxisInfinityFullTrace.the_actual_observed_countable_atlas_glues_its_same_axis_infinity_full_trace

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSmoothsItsSameFilledAxisInfinityCore


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
