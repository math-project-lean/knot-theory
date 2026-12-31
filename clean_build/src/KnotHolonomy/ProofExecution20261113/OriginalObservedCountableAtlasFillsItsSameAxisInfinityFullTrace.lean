import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasFillsItsSameAxisInfinityFullTrace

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

def ExpectedActualObservedCountableAtlasFillsItsSameAxisInfinityFullTrace : Prop :=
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
                                                              (∀ i j, sizeAt n (fun x => fillCurvature n x i j) 2 ε))))))))) ∨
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

private abbrev FillSphere := Metric.sphere (0 : E4) 1

private def fillBasis (i : Fin 4) : E4 := S4StereographicMetric.basis i

private theorem fill_basis_apply (i j : Fin 4) :
    fillBasis j i = if j = i then (1 : ℝ) else 0 := by
  by_cases h : j = i <;> simp [fillBasis, S4StereographicMetric.basis, h]

private theorem fill_basis_sum (y : E4) : (∑ i : Fin 4, y i • fillBasis i) = y := by
  ext j
  simp [fill_basis_apply]

private theorem fill_sphere_norm (θ : FillSphere) : ‖θ.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.property

private theorem fill_sphere_coord (θ : FillSphere) (i : Fin 4) : |θ.1 i| ≤ 1 := by
  simpa only [Real.norm_eq_abs, fill_sphere_norm] using (PiLp.norm_apply_le θ.1 i)

private def fillDirectionValue (x : E4) : E4 :=
  if x = 0 then fillBasis 0 else ‖x‖⁻¹ • x

private def fillDirection (x : E4) : FillSphere :=
  ⟨fillDirectionValue x, by
    by_cases hx : x = 0
    · simp [fillDirectionValue, hx, fillBasis, S4StereographicMetric.basis]
    · rw [mem_sphere_zero_iff_norm, fillDirectionValue, ite_eq_right hx, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

private theorem fill_direction_value {x : E4} (hx : x ≠ 0) :
    (fillDirection x).1 = ‖x‖⁻¹ • x := by
  simp [fillDirection, fillDirectionValue, hx]

private theorem fill_direction_measurable : Measurable fillDirection := by
  have h : Measurable fillDirectionValue := by
    unfold fillDirectionValue
    exact measurable_const.piecewise (measurableSet_singleton (0 : E4))
      (continuous_norm.measurable.inv.smul measurable_id)
  exact h.subtype_mk

private theorem fill_at_radius {s : ℝ} (hs : 0 < s) (θ : FillSphere) :
    ‖s • θ.1‖ = s ∧ fillDirection (s • θ.1) = θ := by
  have hNorm : ‖s • θ.1‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, fill_sphere_norm, mul_one]
  refine ⟨hNorm, Subtype.ext ?_⟩
  have hn : s • θ.1 ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne hs.ne')
  rw [fill_direction_value hn, hNorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private def fillCutoff (t : ℝ) : ℝ := Real.smoothTransition (4 * (t - 1 / 2))

private theorem fill_cutoff_smooth : ContDiff ℝ ∞ fillCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem fill_cutoff_range (t : ℝ) : 0 ≤ fillCutoff t ∧ fillCutoff t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem fill_cutoff_zero {t : ℝ} (ht : t ≤ 1 / 2) : fillCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem fill_cutoff_one {t : ℝ} (ht : 3 / 4 ≤ t) : fillCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem fill_norm_hasFDerivAt {x : E4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E4 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hpos.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hDeriv : (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext y
    simp only [_root_.smul_apply, two_smul, _root_.add_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  rwa [hDeriv] at h

private theorem fill_inner_basis (x : E4) (j : Fin 4) :
    inner ℝ x (fillBasis j) = x j := by
  rw [real_inner_comm]
  simp [fillBasis, S4StereographicMetric.basis, EuclideanSpace.inner_single_left]

private theorem fill_norm_derivative {x : E4} (hx : x ≠ 0) (j : Fin 4) :
    derivativeRow (fun y : E4 => ‖y‖) j x = (fillDirection x).1 j := by
  unfold derivativeRow
  rw [(fill_norm_hasFDerivAt hx).fderiv, fill_direction_value hx]
  change ‖x‖⁻¹ * inner ℝ x (fillBasis j) = ‖x‖⁻¹ * x j
  rw [fill_inner_basis]

private theorem fill_direction_eventually_eq {x : E4} (hx : x ≠ 0) :
    (fun y : E4 => (fillDirection y).1) =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ • y := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({(0 : E4)}ᶜ : Set E4) from hx)]
    with y hy
  exact fill_direction_value hy

private theorem fill_direction_smooth {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E4 => (fillDirection y).1) x := by
  have hNorm : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖) x := contDiffAt_norm ℝ hx
  exact ((hNorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).congr_of_eventuallyEq
    (fill_direction_eventually_eq hx)

private theorem fill_direction_derivative {x : E4} (hx : x ≠ 0) (j : Fin 4) :
    derivativeRow (fun y : E4 => (fillDirection y).1) j x =
      ‖x‖⁻¹ • (fillBasis j - (fillDirection x).1 j • (fillDirection x).1) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hNorm := fill_norm_hasFDerivAt hx
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt x hNorm
  have h := hInv.smul (hasFDerivAt_id x)
  unfold derivativeRow
  rw [(fill_direction_eventually_eq hx).fderiv_eq]
  change (fderiv ℝ (((fun y : ℝ => y⁻¹) ∘ (fun z : E4 => ‖z‖)) • (id : E4 → E4)) x) (fillBasis j) = _
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Function.comp_apply, id_eq]
  change ‖x‖⁻¹ • fillBasis j + (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * inner ℝ x (fillBasis j))) • x = _
  rw [fill_inner_basis, fill_direction_value hx]
  simp only [smul_sub, smul_smul, PiLp.smul_apply, smul_eq_mul]
  have hScalar :
      -(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * x j) = -(‖x‖⁻¹ * (‖x‖⁻¹ * x j * ‖x‖⁻¹)) := by
    field_simp
  rw [hScalar, neg_smul, sub_eq_add_neg]

private def fillBallVolume : Measure E4 := volume.restrict (Metric.ball (0 : E4) 2)

private instance : IsFiniteMeasure fillBallVolume := by
  unfold fillBallVolume
  infer_instance

private theorem fill_direction_measure :
    MeasurePreserving fillDirection fillBallVolume
      ((4 : ℝ≥0∞) • (volume : Measure E4).toSphere) := by
  let P := ({(0 : E4)}ᶜ : Set E4)
  let A := Metric.ball (0 : E4) 2 \ {(0 : E4)}
  let e := homeomorphUnitSphereProd E4
  let r₂ : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let ν := (Measure.volumeIoiPow 3).restrict (Iio r₂)
  let σ : Measure FillSphere := (volume : Measure E4).toSphere
  have hP : MeasurableSet P := (measurableSet_singleton (0 : E4)).compl
  have hA : MeasurableSet A := measurableSet_ball.diff (measurableSet_singleton _)
  have hSub : A ⊆ P := fun _ hx => hx.2
  have hPre : e ⁻¹' (univ ×ˢ Iio r₂) = (Subtype.val : P → E4) ⁻¹' A := by
    ext x
    have hx : x.val ≠ 0 := x.property
    change (e x).1 ∈ univ ∧ (e x).2 ∈ Iio r₂ ↔ x.val ∈ A
    simp only [mem_univ, true_and, mem_Iio]
    change ((e x).2 : ℝ) < 2 ↔ x.val ∈ A
    rw [show ((e x).2 : ℝ) = ‖x.val‖ from homeomorphUnitSphereProd_apply_snd_coe E4 x]
    simp [A, Metric.mem_ball, dist_zero_right, hx]
  have hProd : σ.prod ν = (σ.prod (Measure.volumeIoiPow 3)).restrict (univ ×ˢ Iio r₂) := by
    change σ.prod ((Measure.volumeIoiPow 3).restrict _) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hDim : Module.finrank ℝ E4 = 4 := by
    simp [E4, S4StereographicMetric.E4]
  have hMeasure := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E4)
  rw [hDim] at hMeasure
  have hPolar : MeasurePreserving e
      (((volume : Measure E4).comap (Subtype.val : P → E4)).restrict
        ((Subtype.val : P → E4) ⁻¹' A)) (σ.prod ν) := by
    rw [hProd, ← hPre]
    exact hMeasure.restrict_preimage (MeasurableSet.univ.prod measurableSet_Iio)
  have hInclusion : MeasurePreserving (Subtype.val : P → E4)
      (((volume : Measure E4).comap (Subtype.val : P → E4)).restrict
        ((Subtype.val : P → E4) ⁻¹' A)) ((volume : Measure E4).restrict A) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [← (MeasurableEmbedding.subtype_coe hP).restrict_map,
      map_comap_subtype_coe hP, Measure.restrict_restrict hA, inter_eq_left.mpr hSub]
  have hMass : ν univ = (4 : ℝ≥0∞) := by
    change (Measure.volumeIoiPow 3).restrict (Iio r₂) univ = _
    rw [Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio]
    norm_num [r₂, ENNReal.ofReal_ofNat]
  have hFst : MeasurePreserving (Prod.fst : FillSphere × Set.Ioi (0 : ℝ) → FillSphere)
      (σ.prod ν) ((4 : ℝ≥0∞) • σ) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_fst_prod, hMass]
  have hRead : (Prod.fst : FillSphere × Set.Ioi (0 : ℝ) → FillSphere) ∘ e =
      fillDirection ∘ (Subtype.val : P → E4) := by
    funext x
    apply Subtype.ext
    have hx : x.val ≠ 0 := x.property
    change (e x).1.val = (fillDirection x.val).1
    rw [fill_direction_value hx]
    simp [e, homeomorphUnitSphereProd_apply_fst_coe]
  have hMap := (hFst.comp hPolar).map_eq
  rw [hRead, ← Measure.map_map fill_direction_measurable measurable_subtype_coe,
    hInclusion.map_eq] at hMap
  have hVolume : (volume : Measure E4).restrict A = fillBallVolume := by
    unfold fillBallVolume
    apply Measure.restrict_congr_set
    apply sdiff_ae_eq_self.mpr
    exact measure_mono_null inter_subset_right (measure_singleton _)
  rw [hVolume] at hMap
  exact ⟨fill_direction_measurable, hMap⟩

private theorem fill_angular_lp {f : FillSphere → ℝ}
    (hf : MemLp f 6 ((volume : Measure E4).toSphere)) :
    MemLp (f ∘ fillDirection) 6 fillBallVolume ∧
      lpNorm (f ∘ fillDirection) 6 fillBallVolume =
        (4 : ℝ) ^ (1 / 6 : ℝ) * lpNorm f 6 ((volume : Measure E4).toSphere) := by
  have hScaled : MemLp f 6 ((4 : ℝ≥0∞) • (volume : Measure E4).toSphere) :=
    hf.smul_measure (by norm_num)
  refine ⟨hScaled.comp_measurePreserving fill_direction_measure, ?_⟩
  change (eLpNorm (f ∘ fillDirection) 6 fillBallVolume).toReal =
    (4 : ℝ) ^ (1 / 6 : ℝ) * (eLpNorm f 6 ((volume : Measure E4).toSphere)).toReal
  rw [eLpNorm_comp_measurePreserving hScaled.aestronglyMeasurable fill_direction_measure,
    eLpNorm_smul_measure_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0) f 6 (volume : Measure E4).toSphere]
  change ((4 : ℝ≥0∞) ^ ((1 / 6 : ℝ≥0∞)).toReal *
      eLpNorm f 6 ((volume : Measure E4).toSphere)).toReal = _
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  have hExp : ((1 / 6 : ℝ≥0∞)).toReal = (1 / 6 : ℝ) := by
    rw [ENNReal.toReal_div]
    norm_num
  rw [hExp, ENNReal.toReal_ofNat]
  
private theorem fill_dominated_lp {f : E4 → V} {g : E4 → ℝ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f fillBallVolume) (hg : MemLp g p fillBallVolume)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂fillBallVolume, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f p fillBallVolume ∧ lpNorm f p fillBallVolume ≤ C * lpNorm g p fillBallVolume := by
  have hMem := hg.of_le_mul hf h
  refine ⟨hMem, ?_⟩
  have hNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p
  have hTop : ENNReal.ofReal C * eLpNorm g p fillBallVolume ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  have hReal := ENNReal.toReal_mono hTop hNorm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    toReal_eLpNorm] using hReal

private def traceNormalCoeff (s : ℝ) (a : Fin 4 → E4 → V) (θ : FillSphere) : V :=
  ∑ i : Fin 4, θ.1 i • a i (s • θ.1)

private def traceTangentCoeff (s : ℝ) (a : Fin 4 → E4 → V) (i : Fin 4) (θ : FillSphere) : V :=
  a i (s • θ.1) - θ.1 i • traceNormalCoeff s a θ

private def angularCoord (j i : Fin 4) (θ : FillSphere) : ℝ :=
  (if j = i then 1 else 0) - θ.1 j * θ.1 i

private def traceAngle (s : ℝ) (a : Fin 4 → E4 → V) (j i : Fin 4) (θ : FillSphere) : V :=
  s • (derivativeRow (a i) j (s • θ.1) -
    θ.1 j • ∑ k : Fin 4, θ.1 k • derivativeRow (a i) k (s • θ.1))

private def traceNormalAngle (s : ℝ) (a : Fin 4 → E4 → V) (j : Fin 4) (θ : FillSphere) : V :=
  ∑ i : Fin 4, (angularCoord j i θ • a i (s • θ.1) + θ.1 i • traceAngle s a j i θ)

private def traceTangentAngle (s : ℝ) (a : Fin 4 → E4 → V) (j i : Fin 4) (θ : FillSphere) : V :=
  traceAngle s a j i θ - angularCoord j i θ • traceNormalCoeff s a θ -
    θ.1 i • traceNormalAngle s a j θ

private def filledCoeff (s : ℝ) (a : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  fillCutoff (‖x‖ / s) • ((s / ‖x‖) • traceTangentCoeff s a i (fillDirection x) +
    (fillDirection x).1 i • traceNormalCoeff s a (fillDirection x))

private theorem filledCoeff_zero {s : ℝ} (hs : 0 < s) (a : Fin 4 → E4 → V)
    (i : Fin 4) {x : E4} (hx : ‖x‖ ≤ s / 2) : filledCoeff s a i x = 0 := by
  unfold filledCoeff
  rw [fill_cutoff_zero ((div_le_iff₀ hs).2 (by linarith)), zero_smul]

private theorem fill_eq_zero_near {s : ℝ} (hs : 0 < s) (a : Fin 4 → E4 → V)
    (i : Fin 4) {x : E4} (hx : ‖x‖ < s / 2) :
    filledCoeff s a i =ᶠ[𝓝 x] fun _ => 0 := by
  have hOpen : IsOpen {y : E4 | ‖y‖ < s / 2} :=
    isOpen_lt continuous_norm continuous_const
  filter_upwards [hOpen.mem_nhds hx] with y hy
  exact filledCoeff_zero hs a i (le_of_lt hy)

private theorem fill_trace_smooth {s : ℝ} (a : Fin 4 → E4 → V) (i : Fin 4)
    {x : E4} (hx : x ≠ 0) (ha : ∀ k, ContDiffAt ℝ ∞ (a k) (s • (fillDirection x).1)) :
    ContDiffAt ℝ ∞ (fun y => traceNormalCoeff s a (fillDirection y)) x ∧
      ContDiffAt ℝ ∞ (fun y => traceTangentCoeff s a i (fillDirection y)) x := by
  have hθ := fill_direction_smooth hx
  have hArg : ContDiffAt ℝ ∞ (fun y => s • (fillDirection y).1) x := hθ.const_smul s
  have hCoord (k : Fin 4) : ContDiffAt ℝ ∞ (fun y => (fillDirection y).1 k) x :=
    ((EuclideanSpace.proj k : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hθ)
  have hRead (k : Fin 4) : ContDiffAt ℝ ∞ (fun y => a k (s • (fillDirection y).1)) x :=
    (ha k).comp x hArg
  have hNormal : ContDiffAt ℝ ∞ (fun y => traceNormalCoeff s a (fillDirection y)) x := by
    unfold traceNormalCoeff
    exact ContDiffAt.sum fun k _ => (hCoord k).smul (hRead k)
  refine ⟨hNormal, ?_⟩
  change ContDiffAt ℝ ∞ ((fun y => a i (s • (fillDirection y).1)) -
    ((fun y => (fillDirection y).1 i) • fun y => traceNormalCoeff s a (fillDirection y))) x
  exact (hRead i).sub ((hCoord i).smul hNormal)

private theorem filledCoeff_smooth {s : ℝ} (hs : 0 < s)
    (a : Fin 4 → E4 → V) (i : Fin 4)
    (hSmooth : ∀ (k : Fin 4) (θ : FillSphere), ContDiffAt ℝ ∞ (a k) (s • θ.1)) :
    ContDiff ℝ ∞ (filledCoeff s a i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (fill_eq_zero_near hs a i (by rw [hx, norm_zero]; positivity))
  · obtain ⟨hNormal, hTangent⟩ := fill_trace_smooth a i hx (fun k => hSmooth k (fillDirection x))
    have hϑ : ContDiffAt ℝ ∞ (fun y => (fillDirection y).1 i) x :=
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (fill_direction_smooth hx))
    have hNorm : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖) x := contDiffAt_norm ℝ hx
    have hχ : ContDiffAt ℝ ∞ (fun y : E4 => fillCutoff (‖y‖ / s)) x :=
      fill_cutoff_smooth.contDiffAt.comp x (hNorm.div_const s)
    have hScale : ContDiffAt ℝ ∞ (fun y : E4 => s / ‖y‖) x :=
      contDiffAt_const.div hNorm (norm_ne_zero_iff.mpr hx)
    change ContDiffAt ℝ ∞ ((fun y : E4 => fillCutoff (‖y‖ / s)) •
      (((fun y : E4 => s / ‖y‖) • (fun y => traceTangentCoeff s a i (fillDirection y))) +
        ((fun y => (fillDirection y).1 i) • fun y => traceNormalCoeff s a (fillDirection y)))) x
    exact hχ.smul ((hScale.smul hTangent).add (hϑ.smul hNormal))

private theorem fill_row_smul {f : E4 → ℝ} {g : E4 → V} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 4) :
    derivativeRow (fun y => f y • g y) j x =
      f x • derivativeRow g j x + derivativeRow f j x • g x := by
  change fderiv ℝ (f • g) x (fillBasis j) = _
  rw [(hf.hasFDerivAt.smul hg.hasFDerivAt).fderiv]
  rfl

private theorem fill_row_direction_coord {x : E4} (hx : x ≠ 0) (j i : Fin 4) :
    derivativeRow (fun y => (fillDirection y).1 i) j x =
      ‖x‖⁻¹ * angularCoord j i (fillDirection x) := by
  have hd := (fill_direction_smooth hx).differentiableAt (by norm_num)
  have he := (EuclideanSpace.proj i).hasFDerivAt.comp x hd.hasFDerivAt
  change derivativeRow ((EuclideanSpace.proj i) ∘ fun y => (fillDirection y).1) j x = _
  unfold derivativeRow at *
  rw [he.fderiv]
  change (derivativeRow (fun y => (fillDirection y).1) j x) i = _
  rw [fill_direction_derivative hx]
  simp [angularCoord, fill_basis_apply]

private theorem fill_row_original {s : ℝ} (a : Fin 4 → E4 → V) {x : E4} (hx : x ≠ 0)
    (i j : Fin 4) (ha : DifferentiableAt ℝ (a i) (s • (fillDirection x).1)) :
    derivativeRow (fun y => a i (s • (fillDirection y).1)) j x =
      ‖x‖⁻¹ • traceAngle s a j i (fillDirection x) := by
  have hd := ((fill_direction_smooth hx).differentiableAt (by norm_num)).hasFDerivAt
  have hArg := hd.const_smul s
  have h := ha.hasFDerivAt.comp x hArg
  change derivativeRow ((a i) ∘ (s • fun y => (fillDirection y).1)) j x = _
  unfold derivativeRow
  rw [h.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply]
  change fderiv ℝ (a i) (s • (fillDirection x).1)
    (s • derivativeRow (fun y => (fillDirection y).1) j x) = _
  let θ := fillDirection x
  have hMap : fderiv ℝ (a i) (s • θ.1) θ.1 =
      ∑ k : Fin 4, θ.1 k • derivativeRow (a i) k (s • θ.1) := by
    calc
      _ = fderiv ℝ (a i) (s • θ.1) (∑ k : Fin 4, θ.1 k • fillBasis k) :=
        congrArg (fderiv ℝ (a i) (s • θ.1)) (fill_basis_sum θ.1).symm
      _ = _ := by simp [map_sum, derivativeRow, fillBasis]
  rw [fill_direction_derivative hx]
  simp only [traceAngle, map_smul, map_sub, smul_smul]
  rw [mul_comm s]
  change (‖x‖⁻¹ * s) •
    ((fderiv ℝ (a i) (s • θ.1)) (fillBasis j) - θ.1 j • (fderiv ℝ (a i) (s • θ.1)) θ.1) = _
  rw [hMap]
  rfl

private theorem fill_row_normal_tangent {s : ℝ} (a : Fin 4 → E4 → V)
    {x : E4} (hx : x ≠ 0) (ha : ∀ k, DifferentiableAt ℝ (a k) (s • (fillDirection x).1))
    (j i : Fin 4) :
    derivativeRow (fun y => traceNormalCoeff s a (fillDirection y)) j x =
        ‖x‖⁻¹ • traceNormalAngle s a j (fillDirection x) ∧
    derivativeRow (fun y => traceTangentCoeff s a i (fillDirection y)) j x =
        ‖x‖⁻¹ • traceTangentAngle s a j i (fillDirection x) := by
  have hd := (fill_direction_smooth hx).differentiableAt (by norm_num)
  have hCoord (k : Fin 4) : DifferentiableAt ℝ (fun y => (fillDirection y).1 k) x :=
    (EuclideanSpace.proj k : E4 →L[ℝ] ℝ).differentiableAt.comp x hd
  have hRead (k : Fin 4) : DifferentiableAt ℝ (fun y => a k (s • (fillDirection y).1)) x :=
    (ha k).comp x (hd.const_smul s)
  have hTerm (k : Fin 4) : DifferentiableAt ℝ
      (fun y => (fillDirection y).1 k • a k (s • (fillDirection y).1)) x :=
    ((hCoord k).hasFDerivAt.smul (hRead k).hasFDerivAt).differentiableAt
  have hNormalDiff : DifferentiableAt ℝ (fun y => traceNormalCoeff s a (fillDirection y)) x := by
    unfold traceNormalCoeff
    exact DifferentiableAt.fun_sum (fun k _ => hTerm k)
  have hNormal : derivativeRow (fun y => traceNormalCoeff s a (fillDirection y)) j x =
      ‖x‖⁻¹ • traceNormalAngle s a j (fillDirection x) := by
    unfold traceNormalCoeff traceNormalAngle
    rw [derivativeRow, fderiv_fun_sum (fun k _ => hTerm k), _root_.sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change derivativeRow (fun y => (fillDirection y).1 k • a k (s • (fillDirection y).1)) j x = _
    rw [fill_row_smul (hCoord k) (hRead k), fill_row_direction_coord hx,
      fill_row_original a hx k j (ha k), smul_add, smul_smul, smul_smul, smul_smul,
      mul_comm ((fillDirection x).1 k), add_comm]
  refine ⟨hNormal, ?_⟩
  unfold traceTangentCoeff traceTangentAngle
  change (fderiv ℝ ((fun y => a i (s • (fillDirection y).1)) -
    ((fun y => (fillDirection y).1 i) • fun y => traceNormalCoeff s a (fillDirection y))) x) (fillBasis j) = _
  rw [fderiv_sub (hRead i) ((hCoord i).smul hNormalDiff), _root_.sub_apply]
  change derivativeRow (fun y => a i (s • (fillDirection y).1)) j x -
    derivativeRow (fun y => (fillDirection y).1 i • traceNormalCoeff s a (fillDirection y)) j x = _
  rw [fill_row_original a hx i j (ha i), fill_row_smul (hCoord i) hNormalDiff,
    fill_row_direction_coord hx, hNormal, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
    mul_comm ((fillDirection x).1 i)]
  abel

private theorem fill_cutoff_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Icc (0 : ℝ) 3, |deriv fillCutoff t| ≤ M := by
  have h₁ : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) fillCutoff :=
    fill_cutoff_smooth.of_le (by simp)
  have hc : Continuous (deriv fillCutoff) := h₁.deriv'.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 3) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hM t ht : |deriv fillCutoff t| ≤ M).trans (le_max_left _ _)

private theorem fill_row_cutoff (s : ℝ) {x : E4} (hx : x ≠ 0) (j : Fin 4) :
    derivativeRow (fun y : E4 => fillCutoff (‖y‖ / s)) j x =
      deriv fillCutoff (‖x‖ / s) * ((fillDirection x).1 j / s) := by
  have hNorm := fill_norm_hasFDerivAt hx
  have hScale : HasFDerivAt (fun y : E4 => ‖y‖ / s)
      (s⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    have hEq : (fun y : E4 => ‖y‖ / s) = s⁻¹ • (fun y : E4 => ‖y‖) := by
      funext y
      change ‖y‖ / s = s⁻¹ * ‖y‖
      exact div_eq_inv_mul _ _
    rw [hEq]
    exact hNorm.const_smul s⁻¹
  have h := ((fill_cutoff_smooth.differentiable (by norm_num)).differentiableAt
    (x := ‖x‖ / s)).hasDerivAt.comp_hasFDerivAt x hScale
  change fderiv ℝ (fillCutoff ∘ fun y : E4 => ‖y‖ / s) x (fillBasis j) = _
  rw [h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hRow := fill_norm_derivative hx j
  rw [derivativeRow, hNorm.fderiv, _root_.smul_apply, smul_eq_mul] at hRow
  change ‖x‖⁻¹ * innerSL ℝ x (fillBasis j) = (fillDirection x).1 j at hRow
  rw [hRow]
  simp only [div_eq_inv_mul]

private theorem fill_row_scale (s : ℝ) {x : E4} (hx : x ≠ 0) (j : Fin 4) :
    derivativeRow (fun y : E4 => s / ‖y‖) j x =
      -(s / ‖x‖ ^ 2) * (fillDirection x).1 j := by
  have hNorm := fill_norm_hasFDerivAt hx
  have h := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hNorm).const_smul s
  have hEq : (fun y : E4 => s / ‖y‖) = s • ((fun r : ℝ => r⁻¹) ∘ (fun y : E4 => ‖y‖)) := by
    funext y
    rfl
  rw [hEq]
  unfold derivativeRow
  rw [h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hRow := fill_norm_derivative hx j
  rw [derivativeRow, hNorm.fderiv, _root_.smul_apply, smul_eq_mul] at hRow
  rw [hRow, div_eq_mul_inv]
  ring

private def traceValueMajorant (s : ℝ) (a : Fin 4 → E4 → V) (i : Fin 4) (θ : FillSphere) : ℝ :=
  ‖traceTangentCoeff s a i θ‖ + ‖traceNormalCoeff s a θ‖

private def traceJetMajorant (s : ℝ) (a : Fin 4 → E4 → V) (j i : Fin 4) (θ : FillSphere) : ℝ :=
  traceValueMajorant s a i θ + (‖traceTangentAngle s a j i θ‖ + ‖traceNormalAngle s a j θ‖)

private theorem fill_smul_bound (u : V) {t C : ℝ} (h : |t| ≤ C) : ‖t • u‖ ≤ C * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem fill_add_bound {u v : V} {K L : ℝ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ L) :
    ‖u + v‖ ≤ K + L :=
  (norm_add_le _ _).trans (add_le_add hu hv)

private theorem filledCoeff_pointwise_bounds {s M : ℝ} (hs : (3 / 4 : ℝ) < s)
    (hM : 0 ≤ M)
    (hCut : ∀ t ∈ Icc (0 : ℝ) 3, |deriv fillCutoff t| ≤ M)
    (a : Fin 4 → E4 → V) (i j : Fin 4) {x : E4} (hx : ‖x‖ < 2)
    (hSmooth : ∀ k, ContDiffAt ℝ ∞ (a k) (s • (fillDirection x).1)) :
    ‖filledCoeff s a i x‖ ≤ (20 + 8 * M) * traceValueMajorant s a i (fillDirection x) ∧
    ‖derivativeRow (filledCoeff s a i) j x‖ ≤ (20 + 8 * M) * traceJetMajorant s a j i (fillDirection x) := by
  have hs0 : 0 < s := by linarith
  by_cases hsmall : ‖x‖ < s / 2
  · rw [filledCoeff_zero hs0 a i hsmall.le]
    have hZ : derivativeRow (filledCoeff s a i) j x = 0 := by
      rw [derivativeRow, (fill_eq_zero_near hs0 a i hsmall).fderiv_eq]
      change (fderiv ℝ (Function.const E4 (0 : V)) x) (fillBasis j) = 0
      simp
    rw [hZ, norm_zero]
    constructor
    · unfold traceValueMajorant
      positivity
    · unfold traceJetMajorant traceValueMajorant
      positivity
  · have hLarge : s / 2 ≤ ‖x‖ := le_of_not_gt hsmall
    have hr : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    let θ := fillDirection x
    let G := traceValueMajorant s a i θ
    let J := traceJetMajorant s a j i θ
    have hG : 0 ≤ G := by unfold G traceValueMajorant; positivity
    have hJ : 0 ≤ J := by unfold J traceJetMajorant traceValueMajorant; positivity
    have hGJ : G ≤ J := by
      unfold J traceJetMajorant
      apply le_add_of_nonneg_right
      positivity
    have hAbsχ : |fillCutoff (‖x‖ / s)| ≤ 1 := by
      rw [abs_of_nonneg (fill_cutoff_range _).1]
      exact (fill_cutoff_range _).2
    have hInv : |‖x‖⁻¹| ≤ 3 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hr.le), inv_eq_one_div]
      exact (div_le_iff₀ hr).2 (by linarith)
    have hRatio : |s / ‖x‖| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg hs0.le hr.le)]
      exact (div_le_iff₀ hr).2 (by linarith)
    have hDχ : |derivativeRow (fun y : E4 => fillCutoff (‖y‖ / s)) j x| ≤ 2 * M := by
      rw [fill_row_cutoff s hx0, abs_mul, abs_div, abs_of_pos hs0]
      have ht : ‖x‖ / s ∈ Icc (0 : ℝ) 3 :=
        ⟨div_nonneg hr.le hs0.le, (div_le_iff₀ hs0).2 (by linarith)⟩
      have h' : |θ.1 j| / s ≤ 2 := (div_le_iff₀ hs0).2 ((fill_sphere_coord θ j).trans (by linarith))
      calc
        _ ≤ M * 2 := mul_le_mul (hCut _ ht) h' (by positivity) hM
        _ = _ := by ring
    have hDRatio : |derivativeRow (fun y : E4 => s / ‖y‖) j x| ≤ 8 := by
      have hEq : s / ‖x‖ ^ 2 = (s / ‖x‖) * ‖x‖⁻¹ := by
        field_simp [hr.ne']
      rw [fill_row_scale s hx0, abs_mul, abs_neg, hEq, abs_mul]
      calc
        _ ≤ (2 : ℝ) * 3 * 1 :=
          mul_le_mul (mul_le_mul hRatio hInv (abs_nonneg _) (by norm_num))
            (fill_sphere_coord θ j) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by norm_num
    have hDCoord : |derivativeRow (fun y => (fillDirection y).1 i) j x| ≤ 6 := by
      rw [fill_row_direction_coord hx0, abs_mul]
      have hAng : |angularCoord j i θ| ≤ 2 := by
        unfold angularCoord
        have hProduct : |θ.1 j * θ.1 i| ≤ 1 := by
          rw [abs_mul]
          simpa using mul_le_mul (fill_sphere_coord θ j) (fill_sphere_coord θ i) (by positivity : 0 ≤ |θ.1 i|) zero_le_one
        have hIte : |if j = i then (1 : ℝ) else 0| ≤ 1 := by split <;> norm_num
        have hTriangle : |(if j = i then (1 : ℝ) else 0) - θ.1 j * θ.1 i| ≤
            |if j = i then (1 : ℝ) else 0| + |θ.1 j * θ.1 i| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (if j = i then (1 : ℝ) else 0) 0 (θ.1 j * θ.1 i)
        exact hTriangle.trans ((add_le_add hIte hProduct).trans (by norm_num))
      calc
        _ ≤ (3 : ℝ) * 2 := mul_le_mul hInv hAng (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    let inside : E4 → V := fun y => (s / ‖y‖) • traceTangentCoeff s a i (fillDirection y) +
      (fillDirection y).1 i • traceNormalCoeff s a (fillDirection y)
    have hInside : ‖inside x‖ ≤ 2 * G := by
      have h := fill_add_bound (fill_smul_bound (traceTangentCoeff s a i θ) hRatio)
        (fill_smul_bound (traceNormalCoeff s a θ) (fill_sphere_coord θ i))
      change ‖inside x‖ ≤ 2 * (‖traceTangentCoeff s a i θ‖ + ‖traceNormalCoeff s a θ‖)
      exact h.trans (by linarith only [norm_nonneg (traceNormalCoeff s a θ)])
    have hVal : ‖filledCoeff s a i x‖ ≤ 2 * G := by
      exact (fill_smul_bound (inside x) hAbsχ).trans (by simpa only [one_mul] using hInside)
    have hd := (fill_direction_smooth hx0).differentiableAt (by norm_num)
    have hNorm := (fill_norm_hasFDerivAt hx0).differentiableAt
    have hCoeff (k : Fin 4) : DifferentiableAt ℝ (fun y => (fillDirection y).1 k) x :=
      (EuclideanSpace.proj k : E4 →L[ℝ] ℝ).differentiableAt.comp x hd
    have ha (k : Fin 4) := (hSmooth k).differentiableAt (by norm_num)
    obtain ⟨hNormalSmooth, hTangentSmooth⟩ := fill_trace_smooth a i hx0 hSmooth
    have hNormal := hNormalSmooth.differentiableAt (by norm_num)
    have hTangent := hTangentSmooth.differentiableAt (by norm_num)
    obtain ⟨hNA, hTA⟩ := fill_row_normal_tangent a hx0 ha j i
    have hScale : DifferentiableAt ℝ (fun y : E4 => s / ‖y‖) x := by
      rw [show (fun y : E4 => s / ‖y‖) = s • (fun y : E4 => ‖y‖⁻¹) by rfl]
      exact (hNorm.inv hr.ne').const_smul s
    have hArg : DifferentiableAt ℝ (fun y : E4 => ‖y‖ / s) x := by
      rw [show (fun y : E4 => ‖y‖ / s) = s⁻¹ • (fun y : E4 => ‖y‖) by
        funext y
        change ‖y‖ / s = s⁻¹ * ‖y‖
        exact div_eq_inv_mul _ _]
      exact hNorm.const_smul s⁻¹
    have hχ : DifferentiableAt ℝ (fun y : E4 => fillCutoff (‖y‖ / s)) x :=
      (fill_cutoff_smooth.differentiable (by norm_num)).differentiableAt.comp x hArg
    have hRows : derivativeRow inside j x =
        ((s / ‖x‖) • (‖x‖⁻¹ • traceTangentAngle s a j i θ) +
            derivativeRow (fun y : E4 => s / ‖y‖) j x • traceTangentCoeff s a i θ) +
          (θ.1 i • (‖x‖⁻¹ • traceNormalAngle s a j θ) +
            derivativeRow (fun y => (fillDirection y).1 i) j x • traceNormalCoeff s a θ) := by
      unfold inside derivativeRow
      change fderiv ℝ (((fun y : E4 => s / ‖y‖) • (fun y => traceTangentCoeff s a i (fillDirection y))) +
        ((fun y => (fillDirection y).1 i) • (fun y => traceNormalCoeff s a (fillDirection y)))) x (fillBasis j) = _
      rw [fderiv_add (hScale.smul hTangent) ((hCoeff i).smul hNormal), _root_.add_apply]
      change derivativeRow (fun y : E4 => (s / ‖y‖) • traceTangentCoeff s a i (fillDirection y)) j x +
        derivativeRow (fun y => (fillDirection y).1 i • traceNormalCoeff s a (fillDirection y)) j x = _
      rw [fill_row_smul hScale hTangent, fill_row_smul (hCoeff i) hNormal, hTA, hNA]
      rfl
    have hD1 : ‖(s / ‖x‖) • (‖x‖⁻¹ • traceTangentAngle s a j i θ)‖ ≤
        (2 * 3) * ‖traceTangentAngle s a j i θ‖ := by
      rw [smul_smul]
      apply fill_smul_bound
      rw [abs_mul]
      exact mul_le_mul hRatio hInv (abs_nonneg _) (by norm_num)
    have hD2 : ‖θ.1 i • (‖x‖⁻¹ • traceNormalAngle s a j θ)‖ ≤
        (1 * 3) * ‖traceNormalAngle s a j θ‖ := by
      rw [smul_smul]
      apply fill_smul_bound
      rw [abs_mul]
      exact mul_le_mul (fill_sphere_coord _ _) hInv (abs_nonneg _) (by norm_num)
    have hInnerDeriv : ‖derivativeRow inside j x‖ ≤ 8 * J := by
      rw [hRows]
      have hSum := fill_add_bound
        (fill_add_bound hD1 (fill_smul_bound (traceTangentCoeff s a i θ) hDRatio))
        (fill_add_bound hD2 (fill_smul_bound (traceNormalCoeff s a θ) hDCoord))
      refine hSum.trans ?_
      unfold J traceJetMajorant traceValueMajorant
      linarith only [norm_nonneg (traceTangentAngle s a j i θ),
        norm_nonneg (traceNormalAngle s a j θ), norm_nonneg (traceNormalCoeff s a θ)]
    have hDerivative : derivativeRow (filledCoeff s a i) j x =
        fillCutoff (‖x‖ / s) • derivativeRow inside j x +
          derivativeRow (fun y : E4 => fillCutoff (‖y‖ / s)) j x • inside x :=
      fill_row_smul hχ ((hScale.smul hTangent).add ((hCoeff i).smul hNormal)) j
    refine ⟨hVal.trans (mul_le_mul_of_nonneg_right (by linarith) hG), ?_⟩
    rw [hDerivative]
    have hOuterBound : (2 * M) * ‖inside x‖ ≤ (2 * M) * (2 * J) :=
      mul_le_mul_of_nonneg_left
        (hInside.trans (mul_le_mul_of_nonneg_left hGJ (by norm_num))) (by positivity)
    calc
      _ ≤ 1 * ‖derivativeRow inside j x‖ + (2 * M) * ‖inside x‖ :=
        fill_add_bound (fill_smul_bound _ hAbsχ) (fill_smul_bound _ hDχ)
      _ ≤ 1 * (8 * J) + (2 * M) * (2 * J) :=
        add_le_add (mul_le_mul_of_nonneg_left hInnerDeriv zero_le_one) hOuterBound
      _ = (8 + 4 * M) * J := by ring
      _ ≤ (20 + 8 * M) * J := mul_le_mul_of_nonneg_right (by linarith only [hM]) hJ

private theorem filledCoeff_matches {s : ℝ} (hs : 0 < s) (a : Fin 4 → E4 → V)
    (i : Fin 4) (θ : FillSphere) : filledCoeff s a i (s • θ.1) = a i (s • θ.1) := by
  obtain ⟨hNorm, hDir⟩ := fill_at_radius hs θ
  have hχ := fill_cutoff_one (t := 1) (by norm_num)
  simp [filledCoeff, hNorm, hDir, div_self hs.ne', hχ, traceTangentCoeff]

private theorem filledCoeff_covariant {D : Type*} (O : D → E4 ≃ₗᵢ[ℝ] E4)
    (τ : D → SU2) {s : ℝ} (hs : 0 < s) (a : Fin 4 → E4 → V)
    (h : ∀ d (θ θ' : FillSphere), θ'.1 = O d θ.1 →
      traceNormalCoeff s a θ' = actualAd (τ d) (traceNormalCoeff s a θ) ∧
      ∀ k, (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
        traceTangentCoeff s a l θ') = actualAd (τ d) (traceTangentCoeff s a k θ))
    (d : D) (k : Fin 4) (x : E4) :
    (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
      filledCoeff s a l (O d x)) = actualAd (τ d) (filledCoeff s a k x) := by
  by_cases hx : x = 0
  · subst x
    simp only [map_zero]
    have hZ (i : Fin 4) : filledCoeff s a i 0 = 0 :=
      filledCoeff_zero hs a i (by rw [norm_zero]; positivity)
    simp [hZ]
  · let θ := fillDirection x
    let θ' := fillDirection (O d x)
    have hx' : O d x ≠ 0 := fun heq => hx ((O d).injective (heq.trans (map_zero _).symm))
    have hθ' : θ'.1 = O d θ.1 := by
      change (fillDirection (O d x)).1 = O d (fillDirection x).1
      rw [fill_direction_value hx', fill_direction_value hx, LinearIsometryEquiv.norm_map, map_smul]
    obtain ⟨hNormal, hTangent⟩ := h d θ θ' hθ'
    let row (l : Fin 4) := (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
    have hBasis : EuclideanSpace.basisFun (Fin 4) ℝ k = fillBasis k := by
      rw [EuclideanSpace.basisFun_apply]
      rfl
    have hComponents : (∑ l : Fin 4, row l * θ'.1 l) = θ.1 k := by
      calc
        _ = inner ℝ (O d (fillBasis k)) (O d θ.1) := by
          rw [← hθ', ← hBasis, EuclideanSpace.inner_eq_star_dotProduct]
          simp [row, dotProduct, mul_comm]
        _ = θ.1 k := by rw [(O d).inner_map_map, real_inner_comm, fill_inner_basis]
    let χ := fillCutoff (‖x‖ / s)
    let q := s / ‖x‖
    have hpull (l : Fin 4) : row l • filledCoeff s a l (O d x) =
        χ • (q • (row l • traceTangentCoeff s a l θ') +
          (row l * θ'.1 l) • traceNormalCoeff s a θ') := by
      simp only [filledCoeff, LinearIsometryEquiv.norm_map]
      change row l • (χ • (q • traceTangentCoeff s a l θ' + θ'.1 l • traceNormalCoeff s a θ')) = _
      rw [smul_comm (row l) χ, smul_add, smul_comm (row l) q,
        smul_smul (row l) (θ'.1 l)]
    change (∑ l : Fin 4, row l • filledCoeff s a l (O d x)) = _
    simp_rw [hpull]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      hComponents, hNormal, hTangent]
    simp [filledCoeff, χ, q, θ]

private theorem fill_lp_value_angular (s : ℝ) (a : Fin 4 → E4 → V) (i : Fin 4) {ε : ℝ}
    (hn : MemLp (traceNormalCoeff s a) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceNormalCoeff s a) 6 ((volume : Measure E4).toSphere) ≤ ε)
    (ht : MemLp (traceTangentCoeff s a i) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceTangentCoeff s a i) 6 ((volume : Measure E4).toSphere) ≤ ε) :
    MemLp (traceValueMajorant s a i) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceValueMajorant s a i) 6 ((volume : Measure E4).toSphere) ≤ 2 * ε := by
  refine ⟨ht.1.norm.add hn.1.norm, ?_⟩
  have hb := lpNorm_add_le (g := fun θ => ‖traceNormalCoeff s a θ‖) ht.1.norm (by norm_num)
  exact hb.trans (by
    rw [lpNorm_norm ht.1.aestronglyMeasurable, lpNorm_norm hn.1.aestronglyMeasurable]
    linarith [ht.2, hn.2])


private theorem fill_lp_jet_angular (s : ℝ) (a : Fin 4 → E4 → V) (i j : Fin 4) {ε : ℝ}
    (hv : MemLp (traceValueMajorant s a i) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceValueMajorant s a i) 6 ((volume : Measure E4).toSphere) ≤ 2 * ε)
    (hn : MemLp (traceNormalAngle s a j) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceNormalAngle s a j) 6 ((volume : Measure E4).toSphere) ≤ ε)
    (ht : MemLp (traceTangentAngle s a j i) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceTangentAngle s a j i) 6 ((volume : Measure E4).toSphere) ≤ ε) :
    MemLp (traceJetMajorant s a j i) 6 ((volume : Measure E4).toSphere) ∧
      lpNorm (traceJetMajorant s a j i) 6 ((volume : Measure E4).toSphere) ≤ 4 * ε := by
  let ds := fun θ => ‖traceTangentAngle s a j i θ‖ + ‖traceNormalAngle s a j θ‖
  have hm : MemLp ds 6 ((volume : Measure E4).toSphere) := ht.1.norm.add hn.1.norm
  have hds : lpNorm ds 6 ((volume : Measure E4).toSphere) ≤ 2 * ε := by
    have h := lpNorm_add_le (g := fun θ => ‖traceNormalAngle s a j θ‖) ht.1.norm (by norm_num)
    exact h.trans (by
      rw [lpNorm_norm ht.1.aestronglyMeasurable, lpNorm_norm hn.1.aestronglyMeasurable]
      linarith [ht.2, hn.2])
  refine ⟨hv.1.add hm, ?_⟩
  exact (lpNorm_add_le (g := ds) hv.1 (by norm_num)).trans (by linarith [hv.2])


private theorem fill_norm_lower {p : ℝ≥0∞} (hp : 1 ≤ p) (hp6 : p ≤ 6)
    {f : E4 → V} (hf : MemLp f 6 fillBallVolume) :
    MemLp f p fillBallVolume ∧ lpNorm f p fillBallVolume ≤
      lpNorm f 6 fillBallVolume *
        (fillBallVolume univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)).toReal := by
  refine ⟨hf.mono_exponent hp6, ?_⟩
  have hExp : 0 ≤ 1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal := by
    have hpTop : p ≠ (⊤ : ℝ≥0∞) := ne_of_lt (hp6.trans_lt (by norm_num))
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hpTop
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono (by norm_num) hp6)
  have hFinite :
      eLpNorm f 6 fillBallVolume *
        fillBallVolume univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hExp (measure_ne_top _ _))
  change (eLpNorm f p fillBallVolume).toReal ≤ (eLpNorm f 6 fillBallVolume).toReal *
    (fillBallVolume univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)).toReal
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hFinite
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp6 hf.aestronglyMeasurable)

private theorem fill_inner_restrict {s : ℝ} (hs : s < 2) {p : ℝ≥0∞}
    {f : E4 → V} (hf : MemLp f p fillBallVolume) :
    MemLp f p (volume.restrict (Metric.closedBall (0 : E4) s)) ∧
      lpNorm f p (volume.restrict (Metric.closedBall (0 : E4) s)) ≤ lpNorm f p fillBallVolume := by
  have hLe : (volume : Measure E4).restrict (Metric.closedBall 0 s) ≤ fillBallVolume :=
    Measure.restrict_mono (Metric.closedBall_subset_ball hs) le_rfl
  exact ⟨hf.mono_measure hLe, ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hLe)⟩

local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  change (((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹) = ((2 : NNReal) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0)]
  norm_cast
  norm_num⟩

private theorem fill_quadratic_lp {μ : Measure E4} {f g : E4 → V}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x => OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (f x) (g x)) 2 μ ∧
      lpNorm (fun x => OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (f x) (g x)) 2 μ ≤
        ‖OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket‖ * lpNorm f 4 μ * lpNorm g 4 μ := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let B := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket
  let q := B.holder (2 : ℝ≥0∞) (hf.toLp f) (hg.toLp g)
  have hq : (fun x => q x) =ᵐ[μ] fun x => B (f x) (g x) := by
    refine (B.coeFn_holder (r := 2) (hf.toLp f) (hg.toLp g)).trans ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  refine ⟨(Lp.memLp q).ae_eq hq, ?_⟩
  have hBound := B.norm_holder_apply_apply_le (r := 2) (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp f hf, Lp.norm_toLp g hg] at hBound
  change (eLpNorm (fun x => B (f x) (g x)) 2 μ).toReal ≤ _
  rw [eLpNorm_congr_ae hq.symm]
  exact hBound


private def fillSize (s : ℝ) (f : E4 → V) (p : ℝ≥0∞) (ε : ℝ) : Prop :=
  MemLp f p (volume.restrict (Metric.closedBall (0 : E4) s)) ∧
    lpNorm f p (volume.restrict (Metric.closedBall (0 : E4) s)) ≤ ε

private def sphereSize (f : FillSphere → V) (ε : ℝ) : Prop :=
  MemLp f 6 ((volume : Measure E4).toSphere) ∧ lpNorm f 6 ((volume : Measure E4).toSphere) ≤ ε

private theorem same_full_trace_fill {D : Type*} (O : D → E4 ≃ₗᵢ[ℝ] E4) (τ : D → SU2)
    (N₀ : ℕ) (rad : ℕ → ℝ) (a : ℕ → Fin 4 → E4 → V)
    (hRadius : ∀ n, N₀ ≤ n → (3 / 4 : ℝ) < rad n ∧ rad n < 5 / 4)
    (hSmooth : ∀ n, N₀ ≤ n → ∀ k (θ : FillSphere), ContDiffAt ℝ ∞ (a n k) (rad n • θ.1))
    (hEquiv : ∀ n, N₀ ≤ n → ∀ d (θ θ' : FillSphere), θ'.1 = O d θ.1 →
      traceNormalCoeff (rad n) (a n) θ' = actualAd (τ d) (traceNormalCoeff (rad n) (a n) θ) ∧
      ∀ k, (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
        traceTangentCoeff (rad n) (a n) l θ') = actualAd (τ d) (traceTangentCoeff (rad n) (a n) k θ))
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n →
      sphereSize (traceNormalCoeff (rad n) (a n)) ε ∧
      (∀ i, sphereSize (traceTangentCoeff (rad n) (a n) i) ε) ∧
      (∀ j, sphereSize (traceNormalAngle (rad n) (a n) j) ε) ∧
      (∀ j i, sphereSize (traceTangentAngle (rad n) (a n) j i) ε)) :
    let fill := fun n => filledCoeff (rad n) (a n)
    let jet := fun n j i => derivativeRow (fill n i) j
    (∀ n, N₀ ≤ n →
      (∀ i, ContDiff ℝ ∞ (fill n i) ∧ ∀ x, ‖x‖ ≤ rad n / 2 → fill n i x = 0) ∧
      (∀ i (θ : FillSphere), fill n i (rad n • θ.1) = a n i (rad n • θ.1)) ∧
      ∀ d k x, (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • fill n l (O d x)) =
        actualAd (τ d) (fill n k x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, N₀ ≤ N ∧ ∀ n, N ≤ n →
      (∀ i, fillSize (rad n) (fill n i) 2 ε ∧ fillSize (rad n) (fill n i) 4 ε) ∧
      (∀ j i, fillSize (rad n) (jet n j i) 2 ε) ∧
      (∀ i j, fillSize (rad n) (fun x => curvatureRow (fun k => fill n k x)
        (fun l k => jet n l k x) i j) 2 ε) := by
  dsimp only
  have hPos (n : ℕ) (hn : N₀ ≤ n) : 0 < rad n := by
    have := (hRadius n hn).1
    linarith
  have hsmooth (n : ℕ) (hn : N₀ ≤ n) (i : Fin 4) :=
    filledCoeff_smooth (hPos n hn) (a n) i (hSmooth n hn)
  refine ⟨?_, ?_⟩
  · intro n hn
    exact ⟨fun i => ⟨hsmooth n hn i, fun _ hx => filledCoeff_zero (hPos n hn) (a n) i hx⟩,
      filledCoeff_matches (hPos n hn) (a n), filledCoeff_covariant O τ (hPos n hn) (a n) (hEquiv n hn)⟩
  · obtain ⟨M, hM, hCut⟩ := fill_cutoff_deriv_bound
    let C := (20 + 8 * M) * (4 : ℝ) ^ (1 / 6 : ℝ) * 4
    have hC : 0 ≤ C := by unfold C; positivity
    let Dp (p : ℝ≥0∞) := (fillBallVolume univ ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)).toReal
    let K := 1 + C * (Dp 2 + Dp 4)
    have hK : 0 < K := by unfold K Dp; positivity
    let B := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket
    intro ε hε
    let η := min 1 (ε / (3 + ‖B‖))
    have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hηε : (3 + ‖B‖) * η ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 3 + ‖B‖)).1 (min_le_right _ _)
    have hηLe : η ≤ ε := by nlinarith [norm_nonneg B, mul_nonneg (norm_nonneg B) hη.le]
    let δ := η / K
    have hδ : 0 < δ := div_pos hη hK
    obtain ⟨N, hN, hStage⟩ := hSmall δ hδ
    refine ⟨N, hN, ?_⟩
    intro n hn
    let s := rad n
    let f := filledCoeff s (a n)
    let J := fun j i => derivativeRow (f i) j
    have hAt : N₀ ≤ n := hN.trans hn
    obtain ⟨hRad, hRad'⟩ := hRadius n hAt
    obtain ⟨hN₁, hT₁, hN₂, hT₂⟩ := hStage n hn
    have hValue (i : Fin 4) :
        MemLp (f i) 6 fillBallVolume ∧ lpNorm (f i) 6 fillBallVolume ≤ C * δ := by
      obtain ⟨hv, hvb⟩ := fill_lp_value_angular s (a n) i hN₁ (hT₁ i)
      obtain ⟨hlp, hlpb⟩ := fill_angular_lp hv
      have hMeas : AEStronglyMeasurable (f i) fillBallVolume :=
        (hsmooth n hAt i).continuous.aestronglyMeasurable
      have hBound : ∀ᵐ x ∂fillBallVolume, ‖f i x‖ ≤
          (20 + 8 * M) * ‖(traceValueMajorant s (a n) i ∘ fillDirection) x‖ := by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Metric.ball (0 : E4) 2)
          measurableSet_ball] with x hx
        have hx' : ‖x‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have h := (filledCoeff_pointwise_bounds hRad hM hCut (a n) i 0 hx'
          (fun k => hSmooth n hAt k (fillDirection x))).1
        change ‖f i x‖ ≤ (20 + 8 * M) * |traceValueMajorant s (a n) i (fillDirection x)|
        rw [abs_of_nonneg (show 0 ≤ traceValueMajorant s (a n) i (fillDirection x) from by
          unfold traceValueMajorant
          positivity)]
        exact h
      obtain ⟨hMem, hNorm⟩ := fill_dominated_lp hMeas hlp (by positivity) hBound
      refine ⟨hMem, hNorm.trans ?_⟩
      rw [hlpb]
      calc
        _ ≤ (20 + 8 * M) * ((4 : ℝ) ^ (1 / 6 : ℝ) * (2 * δ)) := by gcongr
        _ ≤ C * δ := by
          unfold C
          nlinarith [mul_nonneg (show 0 ≤ (20 + 8 * M) * (4 : ℝ) ^ (1 / 6 : ℝ) by positivity) hδ.le]
    have hJet (j i : Fin 4) :
        MemLp (J j i) 6 fillBallVolume ∧ lpNorm (J j i) 6 fillBallVolume ≤ C * δ := by
      have hv := fill_lp_value_angular s (a n) i hN₁ (hT₁ i)
      obtain ⟨hAng, hAngB⟩ := fill_lp_jet_angular s (a n) i j hv (hN₂ j) (hT₂ j i)
      obtain ⟨hlp, hlpb⟩ := fill_angular_lp hAng
      have hc : Continuous (J j i) := by
        unfold J derivativeRow
        exact ((hsmooth n hAt i).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
      have hBound : ∀ᵐ x ∂fillBallVolume, ‖J j i x‖ ≤
          (20 + 8 * M) * ‖(traceJetMajorant s (a n) j i ∘ fillDirection) x‖ := by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Metric.ball (0 : E4) 2)
          measurableSet_ball] with x hx
        have hx' : ‖x‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have h := (filledCoeff_pointwise_bounds hRad hM hCut (a n) i j hx'
          (fun k => hSmooth n hAt k (fillDirection x))).2
        change ‖J j i x‖ ≤ (20 + 8 * M) * |traceJetMajorant s (a n) j i (fillDirection x)|
        rw [abs_of_nonneg (show 0 ≤ traceJetMajorant s (a n) j i (fillDirection x) from by
          unfold traceJetMajorant traceValueMajorant
          positivity)]
        exact h
      obtain ⟨hMem, hNorm⟩ := fill_dominated_lp hc.aestronglyMeasurable hlp (by positivity) hBound
      refine ⟨hMem, hNorm.trans ?_⟩
      rw [hlpb]
      calc
        _ ≤ (20 + 8 * M) * ((4 : ℝ) ^ (1 / 6 : ℝ) * (4 * δ)) := by gcongr
        _ = C * δ := by unfold C; ring
    have hLower {g : E4 → V}
        (hg : MemLp g 6 fillBallVolume ∧ lpNorm g 6 fillBallVolume ≤ C * δ)
        {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) : fillSize s g p η := by
      have hpost : 1 ≤ p ∧ p ≤ 6 := by rcases hp with rfl | rfl <;> norm_num
      obtain ⟨hm, hb⟩ := fill_norm_lower hpost.1 hpost.2 hg.1
      obtain ⟨hm', hb'⟩ := fill_inner_restrict (show s < 2 by linarith) hm
      refine ⟨hm', hb'.trans (hb.trans ?_)⟩
      change lpNorm g 6 fillBallVolume * Dp p ≤ η
      have hDp : 0 ≤ Dp p := ENNReal.toReal_nonneg
      have hD : Dp p ≤ Dp 2 + Dp 4 := by
        rcases hp with rfl | rfl <;> exact (by have h₂ : 0 ≤ Dp 2 := ENNReal.toReal_nonneg; have h₄ : 0 ≤ Dp 4 := ENNReal.toReal_nonneg; linarith)
      calc
        _ ≤ (C * δ) * Dp p := mul_le_mul_of_nonneg_right hg.2 hDp
        _ = (C * Dp p) * δ := by ring
        _ ≤ K * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ.le
          unfold K
          linarith [mul_le_mul_of_nonneg_left hD hC]
        _ = η := by dsimp [δ]; field_simp
    have hF₂ (i : Fin 4) := hLower (hValue i) (Or.inl rfl)
    have hF₄ (i : Fin 4) := hLower (hValue i) (Or.inr rfl)
    have hJ₂ (j i : Fin 4) := hLower (hJet j i) (Or.inl rfl)
    refine ⟨fun i => ⟨⟨(hF₂ i).1, (hF₂ i).2.trans hηLe⟩, ⟨(hF₄ i).1, (hF₄ i).2.trans hηLe⟩⟩,
      fun j i => ⟨(hJ₂ j i).1, (hJ₂ j i).2.trans hηLe⟩, ?_⟩
    intro i j
    let Q := fun x => B (f i x) (f j x)
    have hQLp := fill_quadratic_lp (hF₄ i).1 (hF₄ j).1
    change fillSize s (J i j - J j i + Q) 2 ε
    refine ⟨((hJ₂ i j).1.sub (hJ₂ j i).1).add hQLp.1, ?_⟩
    have hQuad : lpNorm Q 2 (volume.restrict (Metric.closedBall 0 s)) ≤ ‖B‖ * η * η := by
      exact hQLp.2.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hF₄ i).2 (norm_nonneg B)) (hF₄ j).2 lpNorm_nonneg (by positivity))
    have hJSum := lpNorm_sub_le (g := J j i) (hJ₂ i j).1 (by norm_num)
    have hTotal := lpNorm_add_le (g := Q) ((hJ₂ i j).1.sub (hJ₂ j i).1) (by norm_num)
    have hQuadLin : ‖B‖ * η * η ≤ ‖B‖ * η := by
      simpa using mul_le_mul_of_nonneg_left hη₁ (show 0 ≤ ‖B‖ * η by positivity)
    calc
      _ ≤ lpNorm (J i j) 2 (volume.restrict (Metric.closedBall 0 s)) +
          lpNorm (J j i) 2 (volume.restrict (Metric.closedBall 0 s)) +
          lpNorm Q 2 (volume.restrict (Metric.closedBall 0 s)) := by linarith only [hTotal, hJSum]
      _ ≤ η + η + ‖B‖ * η := add_le_add
        (add_le_add (hJ₂ i j).2 (hJ₂ j i).2) (hQuad.trans hQuadLin)
      _ ≤ ε := by linarith only [hηε, hη.le]

private theorem extend_same_axis_infinity_fill
    (parent : OriginalObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere.ExpectedActualObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere) :
    ExpectedActualObservedCountableAtlasFillsItsSameAxisInfinityFullTrace := by
  classical
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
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
    intro ρ hρ
    obtain ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
      R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData,
      N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup,
      hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hCharts, hPatchMap, hPatchMove, hPatchOne, hPatchMul, hPatchRows,
      hPatchSmall, hAfterPatch⟩ := hShell ρ hρ
    refine ⟨s, δ, centers, hs, hsUpper, hδ, hδUpper, hCenters, hBand, hOuter,
      R, hR, hRδ, hAnnCover, hAnnPatches, hAnnData,
      N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup,
      hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hCharts, hPatchMap, hPatchMove, hPatchOne, hPatchMul, hPatchRows,
      hPatchSmall, ?_⟩
    obtain ⟨tShell, rowLim, hShellMono, hShellStart, hShellLimit, hLimOne, hLimCocycle,
      hLimAxis, hFrameData⟩ := hAfterPatch
    refine ⟨tShell, rowLim, hShellMono, hShellStart, hShellLimit, hLimOne, hLimCocycle, hLimAxis, ?_⟩
    obtain ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConnected,
      hAnnDeck, hAnnCover, hFrameLocal, hFrameSame, hFrameDeck, hAnnStages⟩ := hFrameData
    refine ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hAnnOpen, hAnnConnected,
      hAnnDeck, hAnnCover, hFrameLocal, hFrameSame, hFrameDeck, ?_⟩
    obtain ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, hCutData⟩ := hAnnStages
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, ?_⟩
    obtain ⟨cutRadius, hCutRows, hCutSmall⟩ := hCutData
    let rad (n : ℕ) : ℝ := cutRadius n
    let cAnn (n : ℕ) (k : Fin 4) (x : E4) : V :=
      (3 / 4 : ℝ) • aAnn n k ((3 / 4 : ℝ) • x)
    have hRadius (n : ℕ) (hn : Ntail ≤ n) :
        (3 / 4 : ℝ) < rad n ∧ rad n < 5 / 4 :=
      ⟨(hCutRows n hn).1, (hCutRows n hn).2.1⟩
    have hSmooth (n : ℕ) (hn : Ntail ≤ n) (k : Fin 4) (θ : FillSphere) :
        ContDiffAt ℝ ∞ (cAnn n k) (rad n • θ.1) := by
      obtain ⟨hlo, hhi⟩ := hRadius n hn
      have hs : 0 < rad n := by linarith
      have hAt : (3 / 4 : ℝ) • (rad n • θ.1) ∈
          {x : E4 | inner < ‖x‖ ∧ ‖x‖ < outer} := by
        have hNorm : ‖(3 / 4 : ℝ) • (rad n • θ.1)‖ = (3 / 4 : ℝ) * rad n := by
          rw [norm_smul, norm_smul, fill_sphere_norm, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hs, abs_of_nonneg (by norm_num : 0 ≤ (3 / 4 : ℝ)), mul_one]
        change inner < ‖(3 / 4 : ℝ) • (rad n • θ.1)‖ ∧ ‖(3 / 4 : ℝ) • (rad n • θ.1)‖ < outer
        rw [hNorm]
        constructor <;> linarith
      have hA := ((hAnnRows n hn).2.1 k).contDiffAt (hAnnOpen.mem_nhds hAt)
      have hScale : ContDiffAt ℝ ∞ (fun y : E4 => (3 / 4 : ℝ) • y) (rad n • θ.1) :=
        (contDiff_const_smul (3 / 4 : ℝ)).contDiffAt
      exact ContDiffAt.const_smul (3 / 4 : ℝ) (hA.comp _ hScale)
    have hCov n hn d (θ θ' : FillSphere) (hθ : θ'.1 = Oaxis d θ.1) :=
      ((hCutRows n hn).2.2.2.2 d θ θ' hθ).2
    have hFill := same_full_trace_fill Oaxis (actualFiniteDeckLift ν ell) Ntail rad cAnn
      hRadius hSmooth hCov hCutSmall
    refine ⟨cutRadius, hCutRows, hCutSmall, fillCutoff, fillDirection, fill_cutoff_smooth,
      fill_cutoff_range, fun _ ht => fill_cutoff_zero ht,
      fun _ ht => fill_cutoff_one ht, fun _ hx => fill_direction_value hx, hFill.1, hFill.2⟩
  · exact Or.inr hFar

theorem the_actual_observed_countable_atlas_fills_its_same_axis_infinity_full_trace : ExpectedActualObservedCountableAtlasFillsItsSameAxisInfinityFullTrace :=
  extend_same_axis_infinity_fill OriginalObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere.the_actual_observed_countable_atlas_selects_its_same_axis_infinity_full_trace_sphere

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasFillsItsSameAxisInfinityFullTrace


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
