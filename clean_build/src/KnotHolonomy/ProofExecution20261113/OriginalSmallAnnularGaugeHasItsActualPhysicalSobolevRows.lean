import Mathlib.Analysis.Normed.Operator.NormedSpace
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian
import KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
import KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesKeepTheirSameSmallNormalizedInfinityPatches
import KnotHolonomy.ProofExecution20261113.OriginalSmoothInfinityPatchGaugesRecoverTheirActualOverlaps
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchGauges
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

import KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeHasItsActualPhysicalSobolevRows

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

def ExpectedActualPhysicalSobolevRowsOfSmallAnnularGauge : Prop :=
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
                                                   (eLpNorm (derivativeRow (aAnn l j) i) 6 bandVolume).toReal ≤ ε'))))))))) ∧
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


open KnotHolonomy.Dots.Development.GaugeGeometry
  (matrix_contDiffAt_mul_coordinates su2Inverse_contDiffAt)
open private matrixEntry from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection


open KnotHolonomy.Dots.Development.GaugeGeometry
  (matrix_differentiableAt_mul matrix_fderiv_mul_apply)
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

/-- Read the same coefficient through a local gauge whose transition to u is q. -/
private theorem annularGaugeConnection_compose {W : Set E4} (hW : IsOpen W)
    (u g : E4 → SU2) (A B : Fin 4 → E4 → V)
    (hu : ContDiffOn ℝ ∞ (fun z => (u z : Matrix2)) W)
    (hg : ContDiffOn ℝ ∞ (fun z => (g z : Matrix2)) W)
    (hB : ∀ x ∈ W, ∀ k, derivativeRow (fun z => (g z : Matrix2)) k x =
      (g x : Matrix2) * matrixRead (A k x) - matrixRead (B k x) * (g x : Matrix2)) :
    let q := fun z => u z * (g z)⁻¹
    ∀ x ∈ W, ∀ k, annularGaugeConnection u A k x = annularGaugeConnection q B k x := by
  intro q x hx k
  let U := fun z => (u z : Matrix2)
  let G := fun z => (g z : Matrix2)
  let Q := fun z => (q z : Matrix2)
  have hU : U = fun z => Q z * G z := by
    funext z
    change (u z : Matrix2) = ((u z * (g z)⁻¹ * g z : SU2) : Matrix2)
    simp [mul_assoc]
  have hq : ContDiffAt ℝ ∞ Q x :=
    matrix_contDiffAt_mul_coordinates (hu.contDiffAt (hW.mem_nhds hx))
      (KnotHolonomy.Dots.Development.GaugeGeometry.su2Inverse_contDiffAt g (hg.contDiffAt (hW.mem_nhds hx)))
  have hDiff := matrix_fderiv_mul_apply
    (hq.differentiableAt (by simp)) ((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    (u := S4StereographicMetric.basis k)
  have hD : derivativeRow U k x = derivativeRow Q k x * G x + Q x * derivativeRow G k x := by
    rw [hU]
    exact hDiff
  have hUG : U x = Q x * G x := congrFun hU x
  have hUGinv : ((u x)⁻¹ : SU2).val = ((g x)⁻¹ : SU2).val * ((q x)⁻¹ : SU2).val := by
    change ((u x)⁻¹ : SU2).val = (((g x)⁻¹ * (q x)⁻¹ : SU2) : Matrix2)
    congr 1
    dsimp only [q]
    simp
  have hCanc : G x * ((g x)⁻¹ : SU2).val = 1 := by
    exact su2_mul_inv_self (g x)
  apply congrArg actualProject
  rw [annularGaugeRow_formula, annularGaugeRow_formula]
  change (U x * matrixRead (A k x) - derivativeRow U k x) * ((u x)⁻¹ : SU2).val =
    (Q x * matrixRead (B k x) - derivativeRow Q k x) * ((q x)⁻¹ : SU2).val
  have hSrc := hB x hx k
  change derivativeRow G k x = G x * matrixRead (A k x) - matrixRead (B k x) * G x at hSrc
  rw [hD, hUGinv, hSrc, hUG]
  change (Q x * G x * matrixRead (A k x) -
    (derivativeRow Q k x * G x + Q x * (G x * matrixRead (A k x) - matrixRead (B k x) * G x))) *
      (((g x)⁻¹ : SU2).val * ((q x)⁻¹ : SU2).val) = _
  calc
    _ = ((Q x * matrixRead (B k x) - derivativeRow Q k x) * G x) *
        (((g x)⁻¹ : SU2).val * ((q x)⁻¹ : SU2).val) := by noncomm_ring
    _ = _ := by rw [mul_assoc, ← mul_assoc (G x), hCanc, one_mul]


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

private theorem annularScaleA_covariance
    (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V)
    (hA : ∀ k x, x ≠ 0 →
      (∑ l : Fin 4, (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • A l (R x)) =
        actualAd τ (A k x)) :
    ∀ k x, x ≠ 0 →
      (∑ l : Fin 4, (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • annularScaleA r A l (R x)) =
        actualAd τ (annularScaleA r A k x) := by
  intro k x hx
  let w : Fin 4 → ℝ := fun l => (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
  have hm := hA k (r • x) (smul_ne_zero hr.ne' hx)
  rw [LinearIsometryEquiv.map_smul] at hm
  change (∑ l : Fin 4, w l • (r • A l (r • R x))) = actualAd τ (r • A k (r • x))
  rw [map_smul, ← hm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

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


open scoped NNReal

private def SmallL6 {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E4) (f : ℕ → E4 → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, MemLp (f n) 6 μ ∧ lpNorm (f n) 6 μ ≤ ε

private theorem smallL6_of_ae_dominated {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure E4} {f : ℕ → E4 → F} {g : ℕ → E4 → G}
    (C : ℝ≥0)
    (hg : SmallL6 μ g)
    (hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ ∧
      ∀ᵐ x ∂μ, ‖f n x‖ ≤ C * ‖g n x‖) : SmallL6 μ f := by
  intro ε hε
  let A : ℝ := (C : ℝ) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hδ : 0 < ε / A := div_pos hε hA
  filter_upwards [hf, hg (ε / A) hδ] with n hn hg'
  have hmem : MemLp (f n) 6 μ := (hg'.1.norm.const_mul (C : ℝ)).mono' hn.1 hn.2
  have hNorm : eLpNorm (f n) 6 μ ≤ (C : ℝ≥0∞) * eLpNorm (g n) 6 μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hn.1 hn.2 6
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm] at hg' ⊢
  calc
    _ ≤ ((C : ℝ≥0∞) * eLpNorm (g n) 6 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg'.1.eLpNorm_ne_top) hNorm
    _ = (C : ℝ) * (eLpNorm (g n) 6 μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    _ ≤ (C : ℝ) * (ε / A) := mul_le_mul_of_nonneg_left hg'.2 C.coe_nonneg
    _ ≤ A * (ε / A) := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    _ = _ := by field_simp

private theorem smallL6_finite_sum {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {μ : Measure E4} {f : ι → ℕ → E4 → F} (hf : ∀ i, SmallL6 μ (f i)) :
    SmallL6 μ (fun n x => ∑ i, f i n x) := by
  classical
  intro ε hε
  let A : ℝ := Fintype.card ι + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hδ : 0 < ε / A := div_pos hε hA
  have hAll : ∀ᶠ n in atTop, ∀ i, MemLp (f i n) 6 μ ∧ lpNorm (f i n) 6 μ ≤ ε / A :=
    Filter.eventually_all.mpr (fun i => hf i _ hδ)
  filter_upwards [hAll] with n hn
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => (hn i).1), ?_⟩
  rw [show (fun x => ∑ i, f i n x) = ∑ i, f i n by funext x; simp]
  calc
    _ ≤ ∑ i, lpNorm (f i n) 6 μ := lpNorm_sum_le
      (fun i _ => (hn i).1) (by norm_num)
    _ ≤ ∑ _i : ι, ε / A := Finset.sum_le_sum fun i _ => (hn i).2
    _ = (Fintype.card ι : ℝ) * (ε / A) := by simp
    _ ≤ A * (ε / A) := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    _ = _ := by field_simp

private theorem constant_smallL6_of_small_uniform {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E4} [IsFiniteMeasure μ] {f : ℕ → E4 → F}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ ∧
      ∀ᵐ x ∂μ, ‖f n x‖ ≤ ε) :
    SmallL6 μ f := by
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ _n : ℕ in atTop,
      MemLp (fun _ : E4 => ε / (lpNorm (fun _ : E4 => (1 : ℝ)) 6 μ + 1)) 6 μ ∧
      lpNorm (fun _ : E4 => ε / (lpNorm (fun _ : E4 => (1 : ℝ)) 6 μ + 1)) 6 μ ≤ ε := by
    let D : ℝ := lpNorm (fun _ : E4 => (1 : ℝ)) 6 μ
    have hD : 0 ≤ D := lpNorm_nonneg
    have hE : 0 < ε / (D+1) := div_pos hε (by linarith)
    refine Eventually.of_forall fun _ => ⟨memLp_const _, ?_⟩
    change lpNorm (fun _ : E4 => ε / (D+1)) 6 μ ≤ ε
    rw [show (fun _ : E4 => ε / (D+1)) =
      (ε / (D+1)) • (fun _ : E4 => (1 : ℝ)) by funext x; simp]
    rw [lpNorm_const_smul]
    change ‖ε / (D+1)‖ * D ≤ ε
    rw [Real.norm_of_nonneg hE.le]
    calc
      _ ≤ (ε / (D+1)) * (D+1) := mul_le_mul_of_nonneg_left (by linarith) hE.le
      _ = _ := div_mul_cancel₀ _ (by linarith)
  intro ε hε
  let t := ε / (lpNorm (fun _ : E4 => (1 : ℝ)) 6 μ + 1)
  have hD : 0 ≤ lpNorm (fun _ : E4 => (1 : ℝ)) 6 μ := lpNorm_nonneg
  have hT : 0 < t := div_pos hε (by linarith)
  filter_upwards [h t hT, hSmall ε hε] with n hn hc
  have hLp : MemLp (f n) 6 μ := hc.1.mono' hn.1 hn.2
  refine ⟨hLp, ?_⟩
  have hI := eLpNorm_le_of_ae_bound (p := (6 : ℝ≥0∞)) hn.1 hn.2
  have hNorm :
      eLpNorm (f n) 6 μ ≤ eLpNorm (fun _ : E4 => t) 6 μ := by
    rw [eLpNorm_const' _ (by norm_num : (6 : ℝ≥0∞) ≠ 0)
      (by simp : (6 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)), ← ofReal_norm, Real.norm_of_nonneg hT.le, mul_comm, one_div]
    exact hI
  rw [← toReal_eLpNorm] at hc ⊢
  exact (ENNReal.toReal_mono hc.1.eLpNorm_ne_top hNorm).trans hc.2


private theorem smallL6_congr {F : Type*} [NormedAddCommGroup F] {μ : Measure E4}
    {f g : ℕ → E4 → F} (h : ∀ᶠ n in atTop, f n =ᵐ[μ] g n) (hf : SmallL6 μ f) :
    SmallL6 μ g := by
  intro ε hε
  filter_upwards [h, hf ε hε] with n hfg hn
  refine ⟨(memLp_congr_ae hfg).mp hn.1, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hfg.symm, toReal_eLpNorm]
  exact hn.2

private theorem smallL6_add {F : Type*} [NormedAddCommGroup F] {μ : Measure E4}
    {f g : ℕ → E4 → F} (hf : SmallL6 μ f) (hg : SmallL6 μ g) :
    SmallL6 μ (fun n x => f n x + g n x) := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hfn hgn
  have hHp : (1 : ℝ≥0∞) ≤ 6 := by norm_num
  refine ⟨hfn.1.add hgn.1, ?_⟩
  calc
    _ ≤ lpNorm (f n) 6 μ + lpNorm (g n) 6 μ := lpNorm_add_le (g := g n) hfn.1 hHp
    _ ≤ ε / 2 + ε / 2 := add_le_add hfn.2 hgn.2
    _ = ε := by ring

private def SmallUniform {F : Type*} [NormedAddCommGroup F]
    (K : Set E4) (f : ℕ → E4 → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ ε

private def BoundedUniform {F : Type*} [NormedAddCommGroup F]
    (K : Set E4) (f : ℕ → E4 → F) : Prop :=
  ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ (C : ℝ)

private theorem SmallUniform.bounded {F : Type*} [NormedAddCommGroup F]
    {K : Set E4} {f : ℕ → E4 → F} (hf : SmallUniform K f) : BoundedUniform K f :=
  ⟨1, by simpa only [NNReal.coe_one] using hf 1 zero_lt_one⟩

private theorem SmallUniform.add {F : Type*} [NormedAddCommGroup F]
    {K : Set E4} {f g : ℕ → E4 → F} (hf : SmallUniform K f) (hg : SmallUniform K g) :
    SmallUniform K (fun n x => f n x + g n x) := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hfn hgn
  intro x hx
  exact (norm_add_le _ _).trans ((add_le_add (hfn x hx) (hgn x hx)).trans_eq (by ring))

private theorem SmallUniform.of_domination {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {K : Set E4} {f : ℕ → E4 → F} {g : ℕ → E4 → G}
    (C : ℝ≥0) (hg : SmallUniform K g)
    (h : ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ (C : ℝ) * ‖g n x‖) :
    SmallUniform K f := by
  intro ε hε
  have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hPos : 0 < ε / ((C : ℝ)+1) := div_pos hε hC
  filter_upwards [hg (ε / ((C : ℝ)+1)) hPos, h] with n hn hBound
  intro x hx
  calc
    _ ≤ (C : ℝ) * ‖g n x‖ := hBound x hx
    _ ≤ (C : ℝ) * (ε / ((C : ℝ)+1)) := mul_le_mul_of_nonneg_left (hn x hx) C.coe_nonneg
    _ ≤ ((C : ℝ)+1) * (ε / ((C : ℝ)+1)) := mul_le_mul_of_nonneg_right (by linarith) hPos.le
    _ = ε := by field_simp

set_option synthInstance.maxHeartbeats 300000 in
private theorem smallL6_bilinear_bounded_right
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E4} (hK : MeasurableSet K) (B : E →L[ℝ] F →L[ℝ] G)
    (a : ℕ → E4 → E) (b : ℕ → E4 → F)
    (ha : SmallL6 (volume.restrict K) a) (hb : BoundedUniform K b)
    (hbMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (b n) (volume.restrict K)) :
    SmallL6 (volume.restrict K) (fun n x => B (a n x) (b n x)) := by
  obtain ⟨C,hC⟩ := hb
  have hA : ∀ᶠ n in atTop, AEStronglyMeasurable (a n) ((volume : Measure E4).restrict K) :=
    (ha 1 zero_lt_one).mono fun _ hn => hn.1.aestronglyMeasurable
  apply smallL6_of_ae_dominated (‖B‖₊ * C) ha
  filter_upwards [hA, hbMeas, hC] with n hn hbn hnC
  refine ⟨?_, ?_⟩
  · apply (B.continuous₂.comp_aestronglyMeasurable (hn.prodMk hbn))
  · filter_upwards [ae_restrict_mem hK] with x hx
    calc
      _ ≤ ‖B‖ * ‖a n x‖ * ‖b n x‖ :=
        ((B (a n x)).le_opNorm (b n x)).trans
          (mul_le_mul_of_nonneg_right (B.le_opNorm (a n x)) (norm_nonneg _))
      _ ≤ ‖B‖ * ‖a n x‖ * (C : ℝ) :=
        mul_le_mul_of_nonneg_left (hnC x hx) (mul_nonneg (NNReal.coe_nonneg ‖B‖₊) (norm_nonneg _))
      _ = _ := by change ‖B‖ * ‖a n x‖ * (C : ℝ) = (‖B‖ * (C : ℝ)) * ‖a n x‖; ring

set_option synthInstance.maxHeartbeats 300000 in
private theorem smallL6_bilinear_bounded_left
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E4} (hK : MeasurableSet K) (B : E →L[ℝ] F →L[ℝ] G)
    (a : ℕ → E4 → E) (b : ℕ → E4 → F)
    (ha : BoundedUniform K a) (hb : SmallL6 (volume.restrict K) b)
    (haMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (a n) (volume.restrict K)) :
    SmallL6 (volume.restrict K) (fun n x => B (a n x) (b n x)) :=
  smallL6_bilinear_bounded_right hK B.flip b a hb ha haMeas

private theorem derivativeRow_bilinear
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (f : E4 → E) (g : E4 → F) (x : E4) (k : Fin 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    derivativeRow (fun y => B (f y) (g y)) k x =
      B (derivativeRow f k x) (g x) + B (f x) (derivativeRow g k x) := by
  have hCLM := B.hasFDerivAt.comp x hf.hasFDerivAt
  have h := (hCLM.clm_apply hg.hasFDerivAt).fderiv
  have he := congrArg (fun L : E4 →L[ℝ] G => L (S4StereographicMetric.basis k)) h
  exact he.trans (add_comm _ _)


private structure AnnularFirstRows {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D K : Set E4) (f : ℕ → E4 → F) : Prop where
  smooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) D
  bounded : BoundedUniform K f
  small_rows : ∀ k, SmallL6 (volume.restrict K) (fun n => derivativeRow (f n) k)

private theorem annular_aemeas_of_smooth {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D K : Set E4} (hK : MeasurableSet K) (hKD : K ⊆ D) {f : ℕ → E4 → F}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) D) :
    ∀ᶠ n in atTop, AEStronglyMeasurable (f n) ((volume : Measure E4).restrict K) :=
  hf.mono fun _ hn => (hn.continuousOn.mono hKD).aestronglyMeasurable hK

private theorem AnnularFirstRows.bilinear
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (B : E →L[ℝ] F →L[ℝ] G) {a : ℕ → E4 → E} {b : ℕ → E4 → F}
    (ha : AnnularFirstRows D K a) (hb : AnnularFirstRows D K b) :
    AnnularFirstRows D K (fun n x => B (a n x) (b n x)) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ha.smooth, hb.smooth] with n hn hn'
    exact (B.contDiff.comp_contDiffOn hn).clm_apply hn'
  · obtain ⟨A,hA⟩ := ha.bounded
    obtain ⟨C,hC⟩ := hb.bounded
    refine ⟨‖B‖₊ * A * C, ?_⟩
    filter_upwards [hA,hC] with n hAn hCn
    intro x hx
    calc
      _ ≤ ‖B‖ * ‖a n x‖ * ‖b n x‖ := ((B (a n x)).le_opNorm (b n x)).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm (a n x)) (norm_nonneg _))
      _ ≤ ‖B‖ * (A : ℝ) * (C : ℝ) := by gcongr; exact hAn x hx; exact hCn x hx
      _ = _ := rfl
  · intro k
    have haMeas := annular_aemeas_of_smooth hK hKD ha.smooth
    have hbMeas := annular_aemeas_of_smooth hK hKD hb.smooth
    have hL := smallL6_bilinear_bounded_right hK B (fun n => derivativeRow (a n) k) b
      (ha.small_rows k) hb.bounded hbMeas
    have hR := smallL6_bilinear_bounded_left hK B a (fun n => derivativeRow (b n) k)
      ha.bounded (hb.small_rows k) haMeas
    apply smallL6_congr _ (smallL6_add hL hR)
    filter_upwards [ha.smooth, hb.smooth] with n hAn hBn
    filter_upwards [ae_restrict_mem hK] with x hx
    have hX := hD.mem_nhds (hKD hx)
    exact (derivativeRow_bilinear B (a n) (b n) x k
      ((hAn.contDiffAt hX).differentiableAt (by simp))
      ((hBn.contDiffAt hX).differentiableAt (by simp))).symm

private theorem AnnularFirstRows.linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (L : E →L[ℝ] F) {f : ℕ → E4 → E} (hf : AnnularFirstRows D K f) :
    AnnularFirstRows D K (fun n x => L (f n x)) := by
  refine ⟨hf.smooth.mono (fun _ hn => L.contDiff.comp_contDiffOn hn), ?_, ?_⟩
  · obtain ⟨C,hC⟩ := hf.bounded
    refine ⟨‖L‖₊ * C, hC.mono fun n hn x hx => (L.le_opNorm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _)
  · intro k
    apply smallL6_of_ae_dominated ‖L‖₊ (hf.small_rows k)
    filter_upwards [hf.smooth] with n hn
    have h := directionalRow_smooth hD (L.contDiff.comp_contDiffOn hn) (S4StereographicMetric.basis k)
    refine ⟨(h.continuousOn.mono hKD).aestronglyMeasurable hK, ?_⟩
    filter_upwards [ae_restrict_mem hK] with x hx
    have hF := ((hn.contDiffAt (hD.mem_nhds (hKD hx))).differentiableAt (by simp)).hasFDerivAt
    have he : derivativeRow (fun y => L (f n y)) k x = L (derivativeRow (f n) k x) :=
      congrArg (fun T : E4 →L[ℝ] F => T (S4StereographicMetric.basis k)) (L.hasFDerivAt.comp x hF).fderiv
    rw [he]
    exact L.le_opNorm _

private theorem AnnularFirstRows.inv_scalar {D K : Set E4} (hD : IsOpen D)
    (hK : MeasurableSet K) (hKD : K ⊆ D) {f : ℕ → E4 → ℝ}
    (hf : AnnularFirstRows D K f)
    (hNz : ∀ᶠ n in atTop, ∀ x ∈ D, f n x ≠ 0)
    (c : ℝ) (hc : 0 < c) (hLower : ∀ᶠ n in atTop, ∀ x ∈ K, c ≤ |f n x|) :
    AnnularFirstRows D K (fun n x => (f n x)⁻¹) := by
  have hS : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun x => (f n x)⁻¹) D := by
    filter_upwards [hf.smooth,hNz] with n hn hnn
    exact hn.inv hnn
  refine ⟨hS, ?_, ?_⟩
  · refine ⟨⟨c⁻¹, inv_nonneg.2 hc.le⟩, hLower.mono fun n hn x hx => ?_⟩
    change ‖(f n x)⁻¹‖ ≤ c⁻¹
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hc (hn x hx)
  · intro k
    apply smallL6_of_ae_dominated ⟨(c⁻¹)^2, sq_nonneg _⟩ (hf.small_rows k)
    filter_upwards [hf.smooth, hS, hNz, hLower] with n hn hns hnn hl
    have h := directionalRow_smooth hD hns (S4StereographicMetric.basis k)
    refine ⟨(h.continuousOn.mono hKD).aestronglyMeasurable hK, ?_⟩
    filter_upwards [ae_restrict_mem hK] with x hx
    have hDx := (hn.contDiffAt (hD.mem_nhds (hKD hx))).differentiableAt (by simp)
    have hInv := ((hasFDerivAt_inv (hnn x (hKD hx))).comp x hDx.hasFDerivAt).fderiv
    have he : derivativeRow (fun y => (f n y)⁻¹) k x =
        -(f n x ^ 2)⁻¹ * derivativeRow (f n) k x :=
      by
        change derivativeRow ((fun z : ℝ => z⁻¹) ∘ f n) k x = _
        simpa only [derivativeRow, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, mul_comm] using
          congrArg (fun D : E4 →L[ℝ] ℝ => D (S4StereographicMetric.basis k)) hInv
    rw [he, norm_mul, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow, ← inv_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hl x hx)) 2


private theorem derivativeRow_eventuallyEq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] g) (k : Fin 4) :
    derivativeRow f k x = derivativeRow g k x :=
  congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k))
    (h.fderiv_eq (𝕜 := ℝ))

private theorem derivativeRow_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {x : E4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    derivativeRow (fun z => f z + g z) k x = derivativeRow f k x + derivativeRow g k x :=
  congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) (fderiv_fun_add hf hg)

private theorem derivativeRow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → ℝ} {g : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    derivativeRow (fun z => f z • g z) k x =
      f x • derivativeRow g k x + derivativeRow f k x • g x :=
  congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) (fderiv_fun_smul hf hg)

private theorem derivativeRow_second_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {f : E4 → ℝ} {g : E4 → F}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W)
    (j k : Fin 4) (x : E4) (hx : x ∈ W) :
    derivativeRow (derivativeRow (fun z => f z • g z) k) j x =
      f x • derivativeRow (derivativeRow g k) j x + derivativeRow f j x • derivativeRow g k x +
        (derivativeRow f k x • derivativeRow g j x + derivativeRow (derivativeRow f k) j x • g x) := by
  have hDiffF (z : E4) (hz : z ∈ W) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hDiffG (z : E4) (hz : z ∈ W) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hdf := directionalRow_smooth hW hf (S4StereographicMetric.basis k)
  have hdg := directionalRow_smooth hW hg (S4StereographicMetric.basis k)
  have hDf : DifferentiableAt ℝ (derivativeRow f k) x :=
    (hdf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hDg : DifferentiableAt ℝ (derivativeRow g k) x :=
    (hdg.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hN : ∀ᶠ z in 𝓝 x, z ∈ W := hW.mem_nhds hx
  have hEq : derivativeRow (fun z => f z • g z) k =ᶠ[𝓝 x] fun z =>
      f z • derivativeRow g k z + derivativeRow f k z • g z :=
    hN.mono fun z hz => derivativeRow_smul (hDiffF z hz) (hDiffG z hz) k
  exact (derivativeRow_eventuallyEq hEq j).trans
    ((derivativeRow_add ((hDiffF x hx).smul hDg) (hDf.smul (hDiffG x hx)) j).trans
      (congrArg₂ (· + ·) (derivativeRow_smul (hDiffF x hx) hDg j)
        (derivativeRow_smul hDf (hDiffG x hx) j)))

private theorem derivativeRow_finset_sum {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E4 → F) (x : E4) (k : Fin 4)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    derivativeRow (fun z => ∑ i ∈ s, f i z) k x = ∑ i ∈ s, derivativeRow (f i) k x := by
  have h := congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) (fderiv_fun_sum hf)
  exact h.trans (by simp only [_root_.sum_apply, derivativeRow])



private def annularChartPoint (s : ℝ) (c y : E4) : E4 := s⁻¹ • (y - c)

private theorem annularChartPoint_left {s : ℝ} (hs : 0 < s) (c x : E4) :
    annularChartPoint s c (c + s • x) = x := by
  rw [annularChartPoint, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private theorem annularChartPoint_right {s : ℝ} (hs : 0 < s) (c y : E4) :
    c + s • annularChartPoint s c y = y := by
  rw [annularChartPoint, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  abel

private theorem annularChartPoint_smooth (s : ℝ) (c : E4) :
    ContDiff ℝ ∞ (annularChartPoint s c) := by
  exact (contDiff_id.sub contDiff_const).const_smul _

private theorem annularChartPoint_inside {s : ℝ} (hs : 0 < s) (c y : E4) (W : Set E4)
    (hy : y ∈ (fun x : E4 => c + s • x) '' W) : annularChartPoint s c y ∈ W := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [annularChartPoint_left hs]

private theorem annularCharts_open {s : ℝ} (hs : 0 < s) (c : E4) {W A : Set E4}
    (hW : IsOpen W) (hA : IsOpen A) : IsOpen (A ∩ (fun x : E4 => c + s • x) '' W) := by
  have hEq : (fun x : E4 => c + s • x) '' W = annularChartPoint s c ⁻¹' W := by
    ext y
    exact ⟨fun h => annularChartPoint_inside hs c y W h,
      fun hy => ⟨annularChartPoint s c y, hy, annularChartPoint_right hs c y⟩⟩
  rw [hEq]
  exact hA.inter (hW.preimage (annularChartPoint_smooth s c).continuous)

private theorem annularLift_inverse {Γ : Type} [Group Γ] (τ : Γ → SU2)
    (hτOne : τ 1 = 1) (hτMul : ∀ d e, τ (d * e) = τ d * τ e) (d : Γ) :
    τ d⁻¹ = (τ d)⁻¹ := by
  have h : τ d⁻¹ * τ d = 1 := by rw [← hτMul, inv_mul_cancel, hτOne]
  exact eq_inv_of_mul_eq_one_left h

/-- The single shell stage and the parent locally constant frames give a smooth
equivariant gauge on an inner buffer. Its local relative factor is literally the
normalized, weighted average of corrected transitions. -/
private theorem annularChartPoint_hasFDerivAt (s : ℝ) (c y : E4) :
    HasFDerivAt (annularChartPoint s c) (s⁻¹ • ContinuousLinearMap.id ℝ E4) y :=
  show HasFDerivAt (s⁻¹ • fun x : E4 => x - c) _ y by
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).const_smul (s⁻¹)

private theorem annularChartPoint_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (s : ℝ) (c y : E4) (k : Fin 4)
    (hf : DifferentiableAt ℝ f (annularChartPoint s c y)) :
    derivativeRow (f ∘ annularChartPoint s c) k y =
      s⁻¹ • derivativeRow f k (annularChartPoint s c y) := by
  have h := (hf.hasFDerivAt.comp y (annularChartPoint_hasFDerivAt s c y)).fderiv
  unfold derivativeRow
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]

open scoped NNReal
open private affineHomeomorphism from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges

private theorem annularChart_measure (s : ℝ) (hs : 0 < s) (c : E4) :
    ∃ q : ℝ≥0, q ≠ 0 ∧
      Measure.map (annularChartPoint s c) (volume : Measure E4) = q • (volume : Measure E4) := by
  let t := s⁻¹
  have ht : 0 < t := inv_pos.2 hs
  have hDim : Module.finrank ℝ E4 = 4 := by simp [E4, S4StereographicMetric.E4]
  let q := (t ^ 4)⁻¹.toNNReal
  have hq : 0 < (t ^ 4)⁻¹ := inv_pos.2 (pow_pos ht _)
  refine ⟨q, by simpa only [q, ne_eq, Real.toNNReal_eq_zero, not_le] using hq, ?_⟩
  let f : E4 → E4 := fun y => t • y
  let g : E4 → E4 := fun y => y + -c
  have hf : Measurable f := (continuous_const_smul t).measurable
  have hg : Measurable g := (continuous_id.add continuous_const).measurable
  have hp : annularChartPoint s c = f ∘ g := by
    funext x
    simp only [annularChartPoint, f, g, Function.comp_apply, sub_eq_add_neg, t]
  rw [hp, ← Measure.map_map hf hg]
  change Measure.map f (Measure.map (fun y : E4 => y + -c) volume) = _
  rw [map_add_right_eq_self]
  have h := Measure.map_addHaar_smul (volume : Measure E4) ht.ne'
  rw [hDim, abs_of_pos hq] at h
  change Measure.map f (volume : Measure E4) = ENNReal.ofReal (t ^ 4)⁻¹ • (volume : Measure E4)
  exact h

private theorem annularChart_measurableEmbedding (s : ℝ) (hs : 0 < s) (c : E4) :
    MeasurableEmbedding (annularChartPoint s c) := by
  let e := affineHomeomorphism c s hs.ne'
  have he : annularChartPoint s c = e.symm := by
    funext x
    apply e.injective
    change c + s • annularChartPoint s c x = e (e.symm x)
    rw [Homeomorph.apply_symm_apply, annularChartPoint_right hs]
  rw [he]
  exact e.symm.measurableEmbedding

private theorem smallL6_affine_chart {F : Type*} [NormedAddCommGroup F]
    (s : ℝ) (hs : 0 < s) (c : E4) (S T : Set E4) (hT : MeasurableSet T)
    (hMaps : MapsTo (annularChartPoint s c) S T)
    (f : ℕ → E4 → F) (hf : SmallL6 (volume.restrict T) f) :
    SmallL6 (volume.restrict S) (fun n => f n ∘ annularChartPoint s c) := by
  let P := annularChartPoint s c
  have hEmb : MeasurableEmbedding P := annularChart_measurableEmbedding s hs c
  obtain ⟨q, hq, hMap⟩ := annularChart_measure s hs c
  have hPush : Measure.map P (volume.restrict S) ≤ q • (volume : Measure E4).restrict T := by
    calc
      _ ≤ Measure.map P ((volume : Measure E4).restrict (P ⁻¹' T)) :=
        Measure.map_mono (Measure.restrict_mono hMaps le_rfl) hEmb.measurable
      _ = (Measure.map P (volume : Measure E4)).restrict T :=
        (Measure.restrict_map hEmb.measurable hT).symm
      _ = _ := by rw [show Measure.map P (volume : Measure E4) = _ from hMap, Measure.restrict_smul]
  let C : ℝ := (q ^ (6 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  intro ε hε
  have hPos : 0 < ε / (C+1) := div_pos hε (by linarith)
  filter_upwards [hf (ε / (C+1)) hPos] with n hn
  have hScaled : MemLp (f n) 6 (q • (volume : Measure E4).restrict T) :=
    hn.1.smul_measure ENNReal.coe_ne_top
  have hMapMem := hScaled.mono_measure hPush
  refine ⟨hEmb.memLp_map_measure_iff.mp hMapMem, ?_⟩
  calc
    _ = lpNorm (f n) 6 (Measure.map P (volume.restrict S)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, hEmb.eLpNorm_map_measure]
    _ ≤ lpNorm (f n) 6 (q • (volume : Measure E4).restrict T) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hScaled.eLpNorm_ne_top (eLpNorm_mono_measure _ hPush)
    _ = C * lpNorm (f n) 6 (volume.restrict T) := by
      rw [lpNorm_smul_measure_of_ne_zero hq]
      rfl
    _ ≤ C * (ε / (C+1)) := mul_le_mul_of_nonneg_left hn.2 hC
    _ ≤ (C+1) * (ε / (C+1)) := mul_le_mul_of_nonneg_right (by linarith) hPos.le
    _ = _ := by field_simp


private def ordinaryPatchChart (s factor : ℝ) (c : E4) : E4 → E4 :=
  annularChartPoint (s / factor) (factor⁻¹ • c)

private theorem ordinary_patch_chart_formula (s factor : ℝ) (ht : 0 < factor)
    (c z : E4) : ordinaryPatchChart s factor c z = s⁻¹ • (factor • z - c) := by
  unfold ordinaryPatchChart annularChartPoint
  rw [inv_div, div_eq_mul_inv, mul_comm factor s⁻¹, ← smul_smul, smul_sub,
    smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem ordinary_patch_chart_read (s factor : ℝ) (hs : 0 < s) (ht : 0 < factor)
    (c z : E4) : c + s • ordinaryPatchChart s factor c z = factor • z := by
  rw [ordinary_patch_chart_formula s factor ht]
  exact annularChartPoint_right hs c (factor • z)

private theorem ordinary_patch_chart_maps (s factor : ℝ) (hs : 0 < s) (ht : 0 < factor)
    (c : E4) (W : Set E4) :
    MapsTo (ordinaryPatchChart s factor c)
      ((fun z : E4 => factor • z) ⁻¹' ((fun x : E4 => c + s • x) '' W)) W := by
  intro z hz
  obtain ⟨y, hy, he⟩ := hz
  have h := ordinary_patch_chart_read s factor hs ht c z
  have heq : ordinaryPatchChart s factor c z = y :=
    (smul_right_injective E4 hs.ne') (add_left_cancel (h.trans he.symm))
  rwa [heq]

/-- Use the same annular coefficients and their original Jann read in the common
window. The finite-branch scale is fixed for this chart. -/
private theorem ordinary_framed_patch_rows
    {D K W : Set E4} (hD : IsOpen D) (hW : IsOpen W) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (s factor : ℝ) (hs : 0 < s) (ht : 0 < factor) (c : E4)
    (hMap : MapsTo (ordinaryPatchChart s factor c) D W)
    (frame : E4 → SU2) (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (hFrame : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, frame y = frame z)
    (hSmooth : ∀ n k, ContDiffOn ℝ ∞ (A n k) ((fun x : E4 => c + s • x) '' W))
    (hRead : ∀ n j k x, x ∈ W → J n j k x = derivativeRow (A n k) j (c + s • x))
    (hVal : ∀ k, SmallUniform W (fun n x => A n k (c + s • x)))
    (hJ : ∀ j k, SmallL6 (volume.restrict W) (fun n => J n j k)) :
    let L := fun n k z => factor • actualAd (frame z)⁻¹ (A n k (factor • z))
    (∀ k, AnnularFirstRows D K (fun n => L n k)) ∧
    (∀ k, SmallUniform K (fun n => L n k)) := by
  intro L
  let ψ := ordinaryPatchChart s factor c
  let S := (fun x : E4 => c + s • x) '' W
  have hInto (z : E4) (hz : z ∈ D) : factor • z ∈ S :=
    ⟨ψ z, hMap hz, ordinary_patch_chart_read s factor hs ht c z⟩
  have hS : IsOpen S := by
    simpa only [S, univ_inter] using annularCharts_open hs c hW isOpen_univ
  let T := factor • ContinuousLinearMap.id ℝ E4
  have hT (z : E4) : HasFDerivAt (fun y : E4 => factor • y) T z := T.hasFDerivAt
  have hLocal (n : ℕ) (k : Fin 4) : ContDiffOn ℝ ∞ (L n k) D := by
    intro z hz
    let C := factor • (actualAd (frame z)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
    have hC : ContDiffAt ℝ ∞ (fun y => C (A n k (factor • y))) z :=
      C.contDiff.contDiffAt.comp z (((hSmooth n k).contDiffAt (hS.mem_nhds (hInto z hz))).comp z
        T.contDiff.contDiffAt)
    have he : L n k =ᶠ[𝓝 z] fun y => C (A n k (factor • y)) :=
      (hFrame z hz).mono fun y hy => by
        change factor • actualAd (frame y)⁻¹ (A n k (factor • y)) =
          factor • actualAd (frame z)⁻¹ (A n k (factor • y))
        rw [hy]
    exact (hC.congr_of_eventuallyEq he).contDiffWithinAt
  have hJet (n : ℕ) (j k : Fin 4) (z : E4) (hz : z ∈ D) :
      derivativeRow (L n k) j z = factor^2 • actualAd (frame z)⁻¹ (J n j k (ψ z)) := by
    let C := factor • (actualAd (frame z)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
    have hA := ((hSmooth n k).contDiffAt (hS.mem_nhds (hInto z hz))).differentiableAt (by simp)
    have he : L n k =ᶠ[𝓝 z] fun y => C (A n k (factor • y)) :=
      (hFrame z hz).mono fun y hy => by
        change factor • actualAd (frame y)⁻¹ (A n k (factor • y)) =
          factor • actualAd (frame z)⁻¹ (A n k (factor • y))
        rw [hy]
    have hd := (C.hasFDerivAt.comp z (hA.hasFDerivAt.comp z (hT z))).fderiv
    rw [derivativeRow_eventuallyEq he j]
    change fderiv ℝ (fun y => C (A n k (factor • y))) z (S4StereographicMetric.basis j) = _
    have hAt := hRead n j k (ψ z) (hMap hz)
    rw [ordinary_patch_chart_read s factor hs ht c z] at hAt
    calc
      _ = (C.comp ((fderiv ℝ (A n k) (factor • z)).comp T)) (S4StereographicMetric.basis j) :=
        congrArg (fun L : E4 →L[ℝ] V => L (S4StereographicMetric.basis j)) hd
      _ = _ := by
        simp only [ContinuousLinearMap.comp_apply, T, _root_.smul_apply,
          ContinuousLinearMap.id_apply, map_smul]
        change factor • C (derivativeRow (A n k) j (factor • z)) = _
        rw [← hAt]
        change factor • (factor • actualAd (frame z)⁻¹ (J n j k (ψ z))) = _
        rw [smul_smul, pow_two]
  have hv (k : Fin 4) : SmallUniform K (fun n => L n k) := by
    have hIn : SmallUniform K (fun n z => A n k (c + s • ψ z)) :=
      fun ε hε => ((hVal k) ε hε).mono fun n hn z hz => hn _ (hMap (hKD hz))
    apply SmallUniform.of_domination ⟨factor, ht.le⟩ hIn
    exact Eventually.of_forall fun n z _ => by
      change ‖factor • actualAd (frame z)⁻¹ (A n k (factor • z))‖ ≤
        factor * ‖A n k (c + s • ψ z)‖
      rw [show c + s • ψ z = factor • z from ordinary_patch_chart_read s factor hs ht c z,
        norm_smul, Real.norm_of_nonneg ht.le, LinearIsometryEquiv.norm_map]
  refine ⟨?_, hv⟩
  intro k
  refine ⟨Eventually.of_forall (fun n => hLocal n k), (hv k).bounded, ?_⟩
  intro j
  have hpull := smallL6_affine_chart (s / factor) (div_pos hs ht) (factor⁻¹ • c) K W hW.measurableSet
    (fun z hz => hMap (hKD hz)) _ (hJ j k)
  apply smallL6_of_ae_dominated ⟨factor^2, sq_nonneg _⟩ hpull
  refine Eventually.of_forall fun n => ⟨?_, ?_⟩
  · exact (((directionalRow_smooth hD (hLocal n k) (S4StereographicMetric.basis j)).continuousOn).mono hKD).aestronglyMeasurable hK
  · filter_upwards [ae_restrict_mem hK] with z hz
    rw [hJet n j k z (hKD hz), norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      LinearIsometryEquiv.norm_map]
    exact le_rfl


open private su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
private def normalizeQuaternionic (M : Matrix2) : Matrix2 :=
  (Real.sqrt M.det.re)⁻¹ • M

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


private theorem SmallUniform.linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E4} (L : E →L[ℝ] F) {f : ℕ → E4 → E} (hf : SmallUniform K f) :
    SmallUniform K (fun n x => L (f n x)) :=
  SmallUniform.of_domination ‖L‖₊ hf (Eventually.of_forall fun _ _ _ => L.le_opNorm _)

set_option synthInstance.maxHeartbeats 300000 in
private theorem SmallUniform.bilinear_right_bound
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E4} (B : E →L[ℝ] F →L[ℝ] G) {a : ℕ → E4 → E} {b : ℕ → E4 → F}
    (ha : SmallUniform K a) (hb : BoundedUniform K b) :
    SmallUniform K (fun n x => B (a n x) (b n x)) := by
  obtain ⟨C,hC⟩ := hb
  apply SmallUniform.of_domination (‖B‖₊ * C) ha
  filter_upwards [hC] with n hn
  intro x hx
  calc
    _ ≤ ‖B‖ * ‖a n x‖ * ‖b n x‖ :=
      ((B (a n x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
    _ ≤ ‖B‖ * ‖a n x‖ * (C : ℝ) :=
      mul_le_mul_of_nonneg_left (hn x hx) (mul_nonneg (NNReal.coe_nonneg ‖B‖₊) (norm_nonneg _))
    _ = _ := by change _ = (‖B‖ * (C : ℝ)) * ‖a n x‖; ring

set_option synthInstance.maxHeartbeats 300000 in
private theorem SmallUniform.bilinear_left_bound
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E4} (B : E →L[ℝ] F →L[ℝ] G) {a : ℕ → E4 → E} {b : ℕ → E4 → F}
    (ha : BoundedUniform K a) (hb : SmallUniform K b) :
    SmallUniform K (fun n x => B (a n x) (b n x)) :=
  SmallUniform.bilinear_right_bound B.flip hb ha

private theorem SmallUniform.sub
    {F : Type*} [NormedAddCommGroup F] {K : Set E4} {a b : ℕ → E4 → F}
    (ha : SmallUniform K a) (hb : SmallUniform K b) :
    SmallUniform K (fun n x => a n x - b n x) := by
  intro ε hε
  filter_upwards [ha (ε/2) (half_pos hε), hb (ε/2) (half_pos hε)] with n hn hn'
  intro x hx
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn' x hx)).trans_eq (by ring))

private theorem AnnularFirstRows.sub {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set E4}
    (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D) {a b : ℕ → E4 → F}
    (ha : AnnularFirstRows D K a) (hb : AnnularFirstRows D K b) :
    AnnularFirstRows D K (fun n x => a n x - b n x) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ha.smooth,hb.smooth] with n hn hn'
    exact hn.sub hn'
  · obtain ⟨A,hA⟩ := ha.bounded
    obtain ⟨C,hC⟩ := hb.bounded
    refine ⟨A+C, ?_⟩
    filter_upwards [hA,hC] with n hn hn'
    exact fun x hx => (norm_sub_le _ _).trans (add_le_add (hn x hx) (hn' x hx))
  · intro k
    have hNeg : SmallL6 (volume.restrict K) (fun n x => -derivativeRow (b n) k x) := by
      intro ε hε
      filter_upwards [hb.small_rows k ε hε] with n hn
      exact ⟨hn.1.neg, by simpa only [lpNorm_fun_neg] using hn.2⟩
    apply smallL6_congr _ (smallL6_add (ha.small_rows k) hNeg)
    filter_upwards [ha.smooth,hb.smooth] with n hn hn'
    filter_upwards [ae_restrict_mem hK] with x hx
    have hx' := hD.mem_nhds (hKD hx)
    have he := fderiv_fun_sub ((hn.contDiffAt hx').differentiableAt (by simp))
      ((hn'.contDiffAt hx').differentiableAt (by simp))
    exact ((congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis k)) he).trans
      (sub_eq_add_neg _ _)).symm

open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)

private def annularMatrixMul : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  the_actual_su2_matrix_algebra_has_its_real_continuous_maps.choose

private theorem annularMatrixMul_apply (a b : Matrix2) :
    annularMatrixMul a b = a * b :=
  the_actual_su2_matrix_algebra_has_its_real_continuous_maps.choose_spec.choose_spec.choose_spec.1 a b



open KnotHolonomy.Dots.Development.GaugeGeometry
  (matrix_contDiffAt_mul_coordinates matrix_fderiv_mul_apply su2Inverse_contDiffAt)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)

private theorem read_real_scale (r : ℝ) (v : V) :
    matrixRead (r • v) = r • matrixRead v := by
  ext i j
  rfl

private theorem coe_mul_inverse (u : SU2) :
    (u : Matrix2) * ((u⁻¹ : SU2) : Matrix2) = 1 := by
  change ((u * u⁻¹ : SU2) : Matrix2) = 1
  simp

private theorem actualAd_product (u v : SU2) (X : V) :
    actualAd (u * v) X = actualAd u (actualAd v X) := by
  obtain ⟨hinj, _, _, _, hread⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hinj
  rw [hread, hread, hread, _root_.mul_inv_rev]
  change ((u : Matrix2) * (v : Matrix2)) * matrixRead X *
        (((v⁻¹ : SU2) : Matrix2) * ((u⁻¹ : SU2) : Matrix2)) =
    (u : Matrix2) * ((v : Matrix2) * matrixRead X * ((v⁻¹ : SU2) : Matrix2)) *
      ((u⁻¹ : SU2) : Matrix2)
  simp only [mul_assoc]

/-- The common source row cancels in the product rule for the original overlap. -/
private theorem cancel_common_connection (u v : SU2) (g dg du dv B Aj Ai : Matrix2)
    (hValue : g * (u : Matrix2) = (v : Matrix2))
    (hSource : du = (u : Matrix2) * B - Aj * (u : Matrix2))
    (hTarget : dv = (v : Matrix2) * B - Ai * (v : Matrix2))
    (hProduct : dg * (u : Matrix2) + g * du = dv) :
    dg = g * Aj - Ai * g := by
  have hc : dg * (u : Matrix2) = (g * Aj - Ai * g) * (u : Matrix2) := by
    calc
      _ = dv - g * du := by rw [← hProduct]; abel
      _ = _ := by rw [hTarget, ← hValue, hSource]; noncomm_ring
  have hc' := congrArg (fun X : Matrix2 => X * ((u⁻¹ : SU2) : Matrix2)) hc
  simpa only [mul_assoc, coe_mul_inverse, mul_one] using hc'



/-- These are the actual two normalized gauges at the same physical point. -/
private theorem ordinary_relative_rows
    {D : Set E4} (hD : IsOpen D)
    (gi gj h : E4 → SU2) (A Bi Bj : Fin 4 → E4 → V)
    (hi : ContDiffOn ℝ ∞ (fun z => (gi z : Matrix2)) D)
    (hj : ContDiffOn ℝ ∞ (fun z => (gj z : Matrix2)) D)
    (hEq : ∀ z ∈ D, h z = gi z * (gj z)⁻¹)
    (hRowi : ∀ z ∈ D, ∀ a, derivativeRow (fun y => (gi y : Matrix2)) a z =
      overlapRelativeRow (fun y => (gi y : Matrix2)) Bi A a z)
    (hRowj : ∀ z ∈ D, ∀ a, derivativeRow (fun y => (gj y : Matrix2)) a z =
      overlapRelativeRow (fun y => (gj y : Matrix2)) Bj A a z) :
    ContDiffOn ℝ ∞ (fun z => (h z : Matrix2)) D ∧
      ∀ z ∈ D, ∀ a, derivativeRow (fun y => (h y : Matrix2)) a z =
        overlapRelativeRow (fun y => (h y : Matrix2)) Bi Bj a z := by
  have hValue (z : E4) (hz : z ∈ D) :
      (h z : Matrix2) * (gj z : Matrix2) = (gi z : Matrix2) := by
    change ((h z * gj z : SU2) : Matrix2) = (gi z : Matrix2)
    rw [hEq z hz, mul_assoc, inv_mul_cancel, mul_one]
  have hs : ContDiffOn ℝ ∞ (fun z => (h z : Matrix2)) D := by
    intro z hz
    have hr := matrix_contDiffAt_mul_coordinates (hi.contDiffAt (hD.mem_nhds hz))
      (su2Inverse_contDiffAt gj (hj.contDiffAt (hD.mem_nhds hz)))
    have he : (fun y => (h y : Matrix2)) =ᶠ[𝓝 z]
        fun y => (gi y : Matrix2) * ((gj y)⁻¹ : SU2).val :=
      (show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds hz).mono fun y hy => congrArg (fun a : SU2 => (a : Matrix2)) (hEq y hy)
    exact (hr.congr_of_eventuallyEq he).contDiffWithinAt
  refine ⟨hs, ?_⟩
  intro z hz a
  have hProd : (fun y => (h y : Matrix2) * (gj y : Matrix2)) =ᶠ[𝓝 z]
      fun y => (gi y : Matrix2) := (show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds hz).mono fun y hy => hValue y hy
  have hJet := derivativeRow_eventuallyEq hProd a
  change (fderiv ℝ (fun y => (h y : Matrix2) * (gj y : Matrix2)) z)
    (S4StereographicMetric.basis a) = _ at hJet
  erw [matrix_fderiv_mul_apply ((hs.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
    ((hj.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))] at hJet
  exact cancel_common_connection (gj z) (gi z) (h z : Matrix2) _ _ _
    (matrixRead (A a z)) (matrixRead (Bj a z)) (matrixRead (Bi a z))
    (hValue z hz) (hRowj z hz a) (hRowi z hz a) hJet

/-- Differentiate the true overlap equation. The four product-rule terms
are controlled by first rows of both coframed connections and of the overlap. -/
private theorem ordinary_relative_hessian_small
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    [IsFiniteMeasure ((volume : Measure E4).restrict K)]
    (H : ℕ → E4 → SU2) (Bi Bj : ℕ → Fin 4 → E4 → V)
    (hBi : ∀ a, AnnularFirstRows D K (fun n => Bi n a))
    (hBj : ∀ a, AnnularFirstRows D K (fun n => Bj n a))
    (hBiSmall : ∀ a, SmallUniform K (fun n => Bi n a))
    (hBjSmall : ∀ a, SmallUniform K (fun n => Bj n a))
    (hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun z => (H n z : Matrix2)) D)
    (hRow : ∀ᶠ n in atTop, ∀ z ∈ D, ∀ a,
      derivativeRow (fun y => (H n y : Matrix2)) a z =
        overlapRelativeRow (fun y => (H n y : Matrix2)) (Bi n) (Bj n) a z) :
    (∀ a, SmallUniform K (fun n z => derivativeRow (fun y => (H n y : Matrix2)) a z)) ∧
    ∀ j a, SmallL6 (volume.restrict K) (fun n =>
      derivativeRow (derivativeRow (fun y => (H n y : Matrix2)) a) j) := by
  let M := fun n z => (H n z : Matrix2)
  let Ai := fun a n z => actualRead (Bi n a z)
  let Aj := fun a n z => actualRead (Bj n a z)
  let P := fun a n z => M n z * Aj a n z
  let Q := fun a n z => Ai a n z * M n z
  have hAi (a : Fin 4) : AnnularFirstRows D K (Ai a) := (hBi a).linear hD hK hKD actualRead
  have hAj (a : Fin 4) : AnnularFirstRows D K (Aj a) := (hBj a).linear hD hK hKD actualRead
  have hi (a : Fin 4) : SmallUniform K (Ai a) := (hBiSmall a).linear actualRead
  have hj (a : Fin 4) : SmallUniform K (Aj a) := (hBjSmall a).linear actualRead
  have hb : BoundedUniform K M :=
    ⟨1, Eventually.of_forall fun n z _ => su2_norm_le_one (H n z)⟩
  have hp (a : Fin 4) : SmallUniform K (P a) := by
    have he : (fun n z => annularMatrixMul (M n z) (Aj a n z)) = P a :=
      funext fun n => funext fun z => annularMatrixMul_apply _ _
    exact he ▸ SmallUniform.bilinear_left_bound annularMatrixMul hb (hj a)
  have hq (a : Fin 4) : SmallUniform K (Q a) := by
    have he : (fun n z => annularMatrixMul (Ai a n z) (M n z)) = Q a :=
      funext fun n => funext fun z => annularMatrixMul_apply _ _
    exact he ▸ SmallUniform.bilinear_right_bound annularMatrixMul (hi a) hb
  have heq (a : Fin 4) : ∀ᶠ n in atTop,
      EqOn (derivativeRow (M n) a) (fun z => P a n z - Q a n z) D := by
    filter_upwards [hRow] with n hn
    intro z hz
    simpa only [M, P, Q, Ai, Aj, actualRead_eq, overlapRelativeRow] using hn z hz a
  have hFirst (a : Fin 4) : SmallUniform K (fun n => derivativeRow (M n) a) := by
    intro ε hε
    filter_upwards [heq a, (hp a).sub (hq a) ε hε] with n hn he
    exact fun z hz => (congrArg norm (hn (hKD hz))).trans_le (he z hz)
  have hM : AnnularFirstRows D K M := by
    refine ⟨hSmooth, hb, fun a => ?_⟩
    apply constant_smallL6_of_small_uniform
    intro ε hε
    filter_upwards [hSmooth, hFirst a ε hε] with n hn he
    have hs := directionalRow_smooth hD hn (S4StereographicMetric.basis a)
    exact ⟨(hs.continuousOn.mono hKD).aestronglyMeasurable hK,
      (ae_restrict_mem hK).mono he⟩
  refine ⟨hFirst, ?_⟩
  intro j a
  have hP : AnnularFirstRows D K (P a) := by
    have he : (fun n z => annularMatrixMul (M n z) (Aj a n z)) = P a :=
      funext fun n => funext fun z => annularMatrixMul_apply _ _
    exact he ▸ hM.bilinear hD hK hKD annularMatrixMul (hAj a)
  have hQ : AnnularFirstRows D K (Q a) := by
    have he : (fun n z => annularMatrixMul (Ai a n z) (M n z)) = Q a :=
      funext fun n => funext fun z => annularMatrixMul_apply _ _
    exact he ▸ (hAi a).bilinear hD hK hKD annularMatrixMul hM
  apply smallL6_congr _ ((hP.sub hD hK hKD hQ).small_rows j)
  filter_upwards [heq a] with n hn
  filter_upwards [ae_restrict_mem hK] with z hz
  exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds (hKD hz)).mono fun y hy => hn hy) j).symm


private theorem ordinary_rows_congr
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    {f g : ℕ → E4 → F} (hf : AnnularFirstRows D K f)
    (he : ∀ᶠ n in atTop, EqOn (g n) (f n) D) : AnnularFirstRows D K g := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hf.smooth, he] with n hn h
    exact hn.congr h
  · obtain ⟨C, hC⟩ := hf.bounded
    refine ⟨C, ?_⟩
    filter_upwards [hC, he] with n hn h
    exact fun z hz => (congrArg norm (h (hKD hz))).trans_le (hn z hz)
  · intro j
    apply smallL6_congr _ (hf.small_rows j)
    filter_upwards [he] with n hn
    filter_upwards [ae_restrict_mem hK] with z hz
    exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds (hKD hz)).mono fun y hy => hn hy) j).symm

private theorem ordinary_compose_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : E4 → E) (f : E → F)
    (z : E4) (j : Fin 4) (hR : DifferentiableAt ℝ R z) (hf : DifferentiableAt ℝ f (R z)) :
    derivativeRow (f ∘ R) j z = fderiv ℝ f (R z) (derivativeRow R j z) := by
  change (fderiv ℝ (f ∘ R) z) (S4StereographicMetric.basis j) = _
  rw [(hf.hasFDerivAt.comp z hR.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem ordinary_compact_rows_postcompose
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    {U C : Set E} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (R : ℕ → E4 → E) (hR : AnnularFirstRows D K R)
    (hRU : ∀ᶠ n in atTop, MapsTo (R n) D U) (hRC : ∀ᶠ n in atTop, MapsTo (R n) K C) :
    AnnularFirstRows D K (fun n => f ∘ R n) := by
  have hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f ∘ R n) D := by
    filter_upwards [hR.smooth, hRU] with n hn hm
    exact hf.comp hn hm
  obtain ⟨b, hb⟩ := hC.bddAbove_image (hf.continuousOn.mono hCU).norm
  refine ⟨hSmooth, ⟨⟨max b 0, le_max_right _ _⟩, ?_⟩, ?_⟩
  · filter_upwards [hRC] with n hn
    exact fun z hz => (hb (Set.mem_image_of_mem _ (hn hz))).trans (le_max_left _ _)
  · intro j
    have hf' := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2
    obtain ⟨b', hb'⟩ := hC.bddAbove_image (hf'.continuousOn.mono hCU).norm
    apply smallL6_of_ae_dominated ⟨max b' 0, le_max_right _ _⟩ (hR.small_rows j)
    filter_upwards [hSmooth, hR.smooth, hRU, hRC] with n hn hRn hm hc
    have hDiff := directionalRow_smooth hD hn (S4StereographicMetric.basis j)
    refine ⟨(hDiff.continuousOn.mono hKD).aestronglyMeasurable hK, ?_⟩
    filter_upwards [ae_restrict_mem hK] with z hz
    rw [ordinary_compose_derivative _ _ _ _
      ((hRn.contDiffAt (hD.mem_nhds (hKD hz))).differentiableAt (by simp))
      ((hf.contDiffAt (hU.mem_nhds (hm (hKD hz)))).differentiableAt (by simp))]
    exact ((fderiv ℝ f (R n z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        ((hb' (Set.mem_image_of_mem _ (hc hz))).trans (le_max_left _ _)) (norm_nonneg _))

set_option synthInstance.maxHeartbeats 300000 in
/-- The same normalized matrices have the genuine iterated derivative rows.
The first derivative of the normalizing map is controlled on a compact ball
in its positive determinant locus, and the second row is its product rule. -/
private theorem ordinary_correction_second_rows
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (R : ℕ → E4 → Matrix2) (corr : ℕ → E4 → SU2)
    (hR : AnnularFirstRows D K R)
    (hRows : ∀ j, AnnularFirstRows D K (fun n => derivativeRow (R n) j))
    (hClose : SmallUniform K (fun n z => R n z - 1))
    (hData : ∀ᶠ n in atTop, ∀ z ∈ D,
      0 < (R n z).det.re ∧ (corr n z : Matrix2) = normalizeQuaternionic (R n z)) :
    AnnularFirstRows D K (fun n z => (corr n z : Matrix2)) ∧
      ∀ j, AnnularFirstRows D K
        (fun n => derivativeRow (fun z => (corr n z : Matrix2)) j) := by
  let U : Set Matrix2 := {M | 0 < M.det.re}
  have hU : IsOpen U := isOpen_lt continuous_const real_det_smooth.continuous
  have hF : ContDiffOn ℝ ∞ normalizeQuaternionic U :=
    fun M hM => (normalizeQuaternionic_smooth_at M hM).contDiffWithinAt
  obtain ⟨δ, hδ, hNear⟩ := determinant_positive_near_unit
  let C : Set Matrix2 := Metric.closedBall 1 (δ / 2)
  have hComp : IsCompact C := isCompact_closedBall _ _
  have hCU : C ⊆ U := by
    intro M hM
    have he := Metric.mem_closedBall.mp hM
    rw [dist_eq_norm] at he
    exact hNear M (he.trans_lt (half_lt_self hδ))
  have hRU : ∀ᶠ n in atTop, MapsTo (R n) D U :=
    hData.mono fun n hn z hz => (hn z hz).1
  have hRC : ∀ᶠ n in atTop, MapsTo (R n) K C := by
    filter_upwards [hClose (δ / 2) (half_pos hδ)] with n hn
    exact fun z hz => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hn z hz)
  let : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Matrix2 →L[ℝ] Matrix2) := ContinuousLinearMap.toNormedSpace
  let f := normalizeQuaternionic
  let dF := fderiv ℝ f
  let Out := fun n => f ∘ R n
  let G := fun n z => (corr n z : Matrix2)
  have heq : ∀ᶠ n in atTop, EqOn (G n) (Out n) D :=
    hData.mono fun n hn z hz => (hn z hz).2
  have hNF : AnnularFirstRows D K Out :=
    ordinary_compact_rows_postcompose hD hK hKD hU hComp hCU f hF R hR hRU hRC
  have hdF : ContDiffOn ℝ ∞ dF U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hF).2
  have hND : AnnularFirstRows D K (fun n => dF ∘ R n) :=
    ordinary_compact_rows_postcompose hD hK hKD hU hComp hCU dF hdF R hR hRU hRC
  refine ⟨ordinary_rows_congr hD hK hKD hNF heq, ?_⟩
  intro j
  let ev : (Matrix2 →L[ℝ] Matrix2) →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
    (ContinuousLinearMap.apply ℝ Matrix2).flip
  have hv := hND.bilinear hD hK hKD ev (hRows j)
  apply ordinary_rows_congr hD hK hKD hv
  filter_upwards [heq, hR.smooth, hRU] with n hn hRn hu
  intro z hz
  exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds hz).mono fun y hy => hn hy) j).trans
    (ordinary_compose_derivative _ _ _ _
      ((hRn.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
      ((hF.contDiffAt (hU.mem_nhds (hu hz))).differentiableAt (by simp)))


/-- A weight with support in one physical chart can be differentiated through
order two while retaining that chart's relative function on its own domain. -/
private theorem supported_relative_weight_rows
    (D W : Set E4) (hD : IsOpen D) (hW : IsOpen W) (p : E4 → ℝ) (H : E4 → Matrix2)
    (hp : ContDiff ℝ ∞ p) (hH : ContDiffOn ℝ ∞ H (D ∩ W))
    (hSupp : tsupport p ⊆ W) :
    let f := fun x => p x • H x
    ContDiffOn ℝ ∞ f D ∧
    (∀ x ∈ D, ∀ k, derivativeRow f k x =
      p x • derivativeRow H k x + derivativeRow p k x • H x) ∧
    ∀ x ∈ D, ∀ j k, derivativeRow (derivativeRow f k) j x =
      p x • derivativeRow (derivativeRow H k) j x + derivativeRow p j x • derivativeRow H k x +
      (derivativeRow p k x • derivativeRow H j x + derivativeRow (derivativeRow p k) j x • H x) := by
  intro f
  have hNearZero (x : E4) (hx : x ∉ tsupport p) : p =ᶠ[𝓝 x] (fun _ => 0) := by
    have hNear : ∀ᶠ z in 𝓝 x, z ∉ tsupport p := isClosed_closure.isOpen_compl.mem_nhds hx
    exact hNear.mono fun z hz => by
      by_contra h
      exact hz (subset_tsupport p h)
  have hNearF (x : E4) (hx : x ∉ tsupport p) : f =ᶠ[𝓝 x] (fun _ => 0) :=
    (hNearZero x hx).mono fun z hz => by simp [f, hz]
  have hDzero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : E4 → F} {x : E4} (hg : g =ᶠ[𝓝 x] fun _ => 0) (k : Fin 4) :
      derivativeRow g k x = 0 := by
    rw [derivativeRow_eventuallyEq hg]
    simp [derivativeRow]
  have hD₂zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : E4 → F} {x : E4} (hg : g =ᶠ[𝓝 x] fun _ => 0) (j k : Fin 4) :
      derivativeRow (derivativeRow g k) j x = 0 := by
    have hEq : derivativeRow g k =ᶠ[𝓝 x] fun _ => 0 :=
      hg.eventuallyEq_nhds.mono fun y hy => hDzero (g := g) (x := y) hy k
    exact hDzero hEq j
  constructor
  · intro x hx
    by_cases hs : x ∈ tsupport p
    · exact (hp.contDiffAt.smul (hH.contDiffAt ((hD.inter hW).mem_nhds ⟨hx, hSupp hs⟩))).contDiffWithinAt
    · have h0 : ContDiffAt ℝ ∞ (fun _ : E4 => (0 : Matrix2)) x := contDiffAt_const
      exact (h0.congr_of_eventuallyEq (hNearF x hs)).contDiffWithinAt
  constructor
  · intro x hx k
    by_cases hs : x ∈ tsupport p
    · exact derivativeRow_smul (hp.contDiffAt.differentiableAt (by simp))
        ((hH.contDiffAt ((hD.inter hW).mem_nhds ⟨hx, hSupp hs⟩)).differentiableAt (by simp)) k
    · rw [hDzero (hNearF x hs), (hNearZero x hs).eq_of_nhds, hDzero (hNearZero x hs), zero_smul, zero_smul, add_zero]
  · intro x hx j k
    by_cases hs : x ∈ tsupport p
    · exact derivativeRow_second_smul (hD.inter hW) hp.contDiffOn hH j k x ⟨hx, hSupp hs⟩
    · rw [hD₂zero (hNearF x hs), (hNearZero x hs).eq_of_nhds, hDzero (hNearZero x hs) j,
        hDzero (hNearZero x hs) k, hD₂zero (hNearZero x hs) j k]
      simp


private theorem smallL6_indicator_on_inter {F : Type*} [NormedAddCommGroup F]
    {K W : Set E4} (hW : MeasurableSet W) (f : ℕ → E4 → F)
    (hf : SmallL6 (volume.restrict (K ∩ W)) f) :
    SmallL6 (volume.restrict K) (fun n => W.indicator (f n)) := by
  intro ε hε
  filter_upwards [hf ε hε] with n hn
  have hm := (memLp_indicator_iff_restrict hW (μ := (volume : Measure E4).restrict K)
    (f := f n) (p := 6))
  rw [Measure.restrict_restrict hW, Set.inter_comm W K] at hm
  refine ⟨hm.2 hn.1, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hW,
    Measure.restrict_restrict hW, Set.inter_comm W K, toReal_eLpNorm]
  exact hn.2

private theorem bounded_on_annular_compact {F : Type*} [NormedAddCommGroup F]
    {K : Set E4} (hK : IsCompact K) {f : E4 → F} (hf : ContinuousOn f K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image hf.norm
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x hx => ?_⟩
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

private theorem weight_or_its_rows_zero {p : E4 → ℝ} {x : E4} (hx : x ∉ tsupport p)
    (j k : Fin 4) : p x = 0 ∧ derivativeRow p k x = 0 ∧
        derivativeRow (derivativeRow p k) j x = 0 := by
  have hN : ∀ᶠ y in 𝓝 x, y ∉ tsupport p := isClosed_closure.isOpen_compl.mem_nhds hx
  have hp : p =ᶠ[𝓝 x] fun _ => 0 := hN.mono fun y hy => by
    by_contra hn
    exact hy (subset_tsupport p hn)
  have hD {y : E4} (h : p =ᶠ[𝓝 y] fun _ => 0) : derivativeRow p k y = 0 := by
    rw [derivativeRow_eventuallyEq h]
    simp [derivativeRow]
  refine ⟨hp.eq_of_nhds, hD hp, ?_⟩
  rw [derivativeRow_eventuallyEq (hp.eventuallyEq_nhds.mono fun _ hy => hD hy) j]
  simp [derivativeRow]

private theorem weighted_overlap_small_rows
    {D W K C : Set E4} (hD : IsOpen D) (hW : IsOpen W) (hK : MeasurableSet K)
    (hKD : K ⊆ D) (hKC : K ⊆ C) (hC : IsCompact C)
    [IsFiniteMeasure ((volume : Measure E4).restrict K)]
    (p : E4 → ℝ) (hp : ContDiff ℝ ∞ p) (hSupp : tsupport p ⊆ W)
    (H : ℕ → E4 → Matrix2) (hH : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H n) (D ∩ W))
    (hV : SmallUniform (K ∩ W) H)
    (hD₁ : ∀ k, SmallUniform (K ∩ W) (fun n => derivativeRow (H n) k))
    (hD₂ : ∀ j k, SmallL6 (volume.restrict (K ∩ W))
      (fun n => derivativeRow (derivativeRow (H n) k) j)) :
    let a := fun n x => p x • H n x
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) D) ∧ SmallUniform K a ∧
    (∀ k, SmallUniform K (fun n => derivativeRow (a n) k)) ∧
    ∀ j k, SmallL6 (volume.restrict K) (fun n => derivativeRow (derivativeRow (a n) k) j) := by
  intro a
  have : TopologicalSpace.PseudoMetrizableSpace Matrix2 := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  have hp' (k : Fin 4) : ContDiff ℝ ∞ (derivativeRow p k) := by
    rw [← contDiffOn_univ]
    exact directionalRow_smooth isOpen_univ hp.contDiffOn (S4StereographicMetric.basis k)
  have hp'' (j k : Fin 4) : ContDiff ℝ ∞ (derivativeRow (derivativeRow p k) j) := by
    rw [← contDiffOn_univ]
    exact directionalRow_smooth isOpen_univ (hp' k).contDiffOn (S4StereographicMetric.basis j)
  obtain ⟨P,hP⟩ := bounded_on_annular_compact hC hp.continuous.continuousOn
  have hD1 (k : Fin 4) := bounded_on_annular_compact hC (hp' k).continuous.continuousOn
  have hD2 (j k : Fin 4) := bounded_on_annular_compact hC (hp'' j k).continuous.continuousOn
  have hg : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) D ∧
      (∀ x ∈ D, ∀ k, derivativeRow (a n) k x =
        p x • derivativeRow (H n) k x + derivativeRow p k x • H n x) ∧
      ∀ x ∈ D, ∀ j k, derivativeRow (derivativeRow (a n) k) j x =
        p x • derivativeRow (derivativeRow (H n) k) j x +
          derivativeRow p j x • derivativeRow (H n) k x +
          (derivativeRow p k x • derivativeRow (H n) j x +
            derivativeRow (derivativeRow p k) j x • H n x) :=
    hH.mono fun n hn => supported_relative_weight_rows D W hD hW p (H n) hp hn hSupp
  have hCtrl {p₀ : E4 → ℝ} {f : ℕ → E4 → Matrix2}
      (M : ℝ≥0) (hM : ∀ x ∈ C, ‖p₀ x‖ ≤ M) (hZero : ∀ x ∉ W, p₀ x = 0)
      (hSmall : SmallUniform (K ∩ W) f) : SmallUniform K (fun n x => p₀ x • f n x) := by
    apply SmallUniform.of_domination M (f := fun n x => p₀ x • f n x)
      (g := fun n => W.indicator (f n))
    · intro ε hε
      filter_upwards [hSmall ε hε] with n hn
      intro x hx
      by_cases hw : x ∈ W
      · simpa only [Set.indicator_of_mem hw] using hn x ⟨hx,hw⟩
      · simp [Set.indicator_of_notMem hw, hε.le]
    · exact Eventually.of_forall fun n x hx => by
        by_cases hw : x ∈ W
        · rw [Set.indicator_of_mem hw, norm_smul]
          exact mul_le_mul_of_nonneg_right (hM x (hKC hx)) (norm_nonneg _)
        · simp [hZero x hw, Set.indicator_of_notMem hw]
  have hz (x : E4) (hx : x ∉ W) : x ∉ tsupport p := fun hn => hx (hSupp hn)
  have hZ (x : E4) (hx : x ∉ W) : p x = 0 := (weight_or_its_rows_zero (hz x hx) 0 0).1
  have hZ' (k : Fin 4) (x : E4) (hx : x ∉ W) : derivativeRow p k x = 0 :=
    (weight_or_its_rows_zero (hz x hx) 0 k).2.1
  have hZ'' (j k : Fin 4) (x : E4) (hx : x ∉ W) :
      derivativeRow (derivativeRow p k) j x = 0 :=
    (weight_or_its_rows_zero (hz x hx) j k).2.2
  refine ⟨hg.mono fun _ h => h.1, hCtrl P hP hZ hV, ?_, ?_⟩
  · intro k ε hε
    obtain ⟨M,hM⟩ := hD1 k
    have hu := (hCtrl P hP hZ (hD₁ k)).add (hCtrl M hM (hZ' k) hV)
    filter_upwards [hg,hu ε hε] with n hn hu'
    exact fun x hx => by rw [hn.2.1 x (hKD hx) k]; exact hu' x hx
  · intro j k
    obtain ⟨Mj,hMj⟩ := hD1 j
    obtain ⟨Mk,hMk⟩ := hD1 k
    obtain ⟨Mjk,hMjk⟩ := hD2 j k
    let main := fun n x => p x • derivativeRow (derivativeRow (H n) k) j x
    let left := fun n x => derivativeRow p j x • derivativeRow (H n) k x
    let right := fun n x => derivativeRow p k x • derivativeRow (H n) j x
    let last := fun n x => derivativeRow (derivativeRow p k) j x • H n x
    have hMain : SmallL6 (volume.restrict K) main := by
      have hi := smallL6_indicator_on_inter hW.measurableSet _ (hD₂ j k)
      apply smallL6_of_ae_dominated P hi
      filter_upwards [hi 1 zero_lt_one] with n hn
      have he : main n = fun x => p x • W.indicator (derivativeRow (derivativeRow (H n) k) j) x := by
        funext x
        by_cases hw : x ∈ W
        · simp [main, Set.indicator_of_mem hw]
        · simp [main, hZ x hw]
      rw [he]
      refine ⟨hp.continuous.aestronglyMeasurable.smul hn.1.aestronglyMeasurable, ?_⟩
      filter_upwards [ae_restrict_mem hK] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hP x (hKC hx)) (norm_nonneg _)
    have hSide {p₀ : E4 → ℝ} {f : ℕ → E4 → Matrix2} (a₀ : ℕ → E4 → Matrix2)
        (h₀ : a₀ = fun n x => p₀ x • f n x)
        (hp₀ : Continuous p₀) (hZero : ∀ x ∉ W, p₀ x = 0)
        (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (D ∩ W))
        (hs : SmallUniform K a₀) : SmallL6 (volume.restrict K) a₀ := by
      apply constant_smallL6_of_small_uniform
      intro ε hε
      filter_upwards [hf,hs ε hε] with n hn hSmall
      refine ⟨?_, (ae_restrict_mem hK).mono hSmall⟩
      have hMeas : AEStronglyMeasurable (f n)
          (((volume : Measure E4).restrict K).restrict W) := by
        rw [Measure.restrict_restrict hW.measurableSet, Set.inter_comm W K]
        exact (hn.mono fun x hx => ⟨hKD hx.1,hx.2⟩).aestronglyMeasurable
          (hK.inter hW.measurableSet)
      have hi := (aestronglyMeasurable_indicator_iff hW.measurableSet).mpr hMeas
      have he : a₀ n = fun x => p₀ x • W.indicator (f n) x := by
        rw [h₀]
        funext x
        by_cases hw : x ∈ W
        · simp [Set.indicator_of_mem hw]
        · simp [hZero x hw]
      rw [he]
      exact hp₀.aestronglyMeasurable.smul hi
    have hs₁ (k : Fin 4) : ∀ᶠ n in atTop, ContinuousOn (derivativeRow (H n) k) (D ∩ W) :=
      hH.mono fun _ hn => (directionalRow_smooth (hD.inter hW) hn
        (S4StereographicMetric.basis k)).continuousOn
    have hl := hSide left rfl (hp' j).continuous (hZ' j) (hs₁ k)
      (hCtrl Mj hMj (hZ' j) (hD₁ k))
    have hr := hSide right rfl (hp' k).continuous (hZ' k) (hs₁ j)
      (hCtrl Mk hMk (hZ' k) (hD₁ j))
    have ht := hSide last rfl (hp'' j k).continuous (hZ'' j k)
      (hH.mono fun _ h => h.continuousOn) (hCtrl Mjk hMjk (hZ'' j k) hV)
    apply smallL6_congr _ (smallL6_add (smallL6_add hMain hl) (smallL6_add hr ht))
    filter_upwards [hg] with n hn
    filter_upwards [ae_restrict_mem hK] with x hx
    exact (hn.2.2 x (hKD hx) j k).symm


private theorem smallUniform_finite_sum {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {K : Set E4} {f : ι → ℕ → E4 → F} (hf : ∀ i, SmallUniform K (f i)) :
    SmallUniform K (fun n x => ∑ i, f i n x) := by
  classical
  intro ε hε
  let C : ℝ := Fintype.card ι + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ := div_pos hε hC
  filter_upwards [Filter.eventually_all.mpr (fun i => hf i (ε/C) hδ)] with n hn
  intro x hx
  calc
    _ ≤ ∑ i, ‖f i n x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ε/C := Finset.sum_le_sum fun i _ => hn i x hx
    _ = (Fintype.card ι : ℝ) * (ε/C) := by simp
    _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ.le
    _ = ε := by field_simp

private theorem smallUniform_all_of_cover {ι F : Type*}
    [Fintype ι] [NormedAddCommGroup F] {K : Set E4} (D : ι → Set E4)
    (hCover : ∀ x ∈ K, ∃ i, x ∈ D i) (f : ℕ → E4 → F)
    (h : ∀ i, SmallUniform (K ∩ D i) f) : SmallUniform K f := by
  intro ε hε
  filter_upwards [Filter.eventually_all.mpr fun i => h i ε hε] with n hn
  intro x hx
  obtain ⟨i, hi⟩ := hCover x hx
  exact hn i x ⟨hx, hi⟩

private theorem smallL6_all_of_cover {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {K : Set E4} (hK : MeasurableSet K) (D : ι → Set E4) (hD : ∀ i, MeasurableSet (D i))
    (hCover : ∀ x ∈ K, ∃ i, x ∈ D i) (f : ℕ → E4 → F)
    (hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict K))
    (h : ∀ i, SmallL6 (volume.restrict (K ∩ D i)) f) :
    SmallL6 (volume.restrict K) f := by
  classical
  let S := fun n x => ∑ i, ‖(D i).indicator (f n) x‖
  have hNorms (i : ι) : SmallL6 (volume.restrict K) (fun n x => ‖(D i).indicator (f n) x‖) := by
    intro ε hε
    filter_upwards [smallL6_indicator_on_inter (hD i) f (h i) ε hε] with n hn
    refine ⟨hn.1.norm, ?_⟩
    rw [← toReal_eLpNorm, eLpNorm_norm _ hn.1.aestronglyMeasurable, toReal_eLpNorm]
    exact hn.2
  have hS : SmallL6 (volume.restrict K) S := smallL6_finite_sum hNorms
  apply smallL6_of_ae_dominated 1 hS
  filter_upwards [hMeas] with n hn
  refine ⟨hn, ?_⟩
  filter_upwards [ae_restrict_mem hK] with x hx
  obtain ⟨i, hi⟩ := hCover x hx
  change ‖f n x‖ ≤ (↑(1 : ℝ≥0) : ℝ) * ‖S n x‖
  rw [Real.norm_eq_abs, NNReal.coe_one, one_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [← Set.indicator_of_mem hi (f n)]
  exact Finset.single_le_sum (fun a _ => norm_nonneg ((D a).indicator (f n) x)) (Finset.mem_univ i)

private theorem patchwise_weighted_average_first_rows
    {ι : Type*} [Fintype ι] {D K C : Set E4}
    (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (hKC : K ⊆ C) (hC : IsCompact C)
    [IsFiniteMeasure ((volume : Measure E4).restrict K)]
    (p : ι → E4 → ℝ) (W : ι → Set E4) (H : ι → ℕ → E4 → Matrix2)
    (hp : ∀ i, ContDiff ℝ ∞ (p i)) (hW : ∀ i, IsOpen (W i))
    (hSupp : ∀ i, tsupport (p i) ⊆ W i)
    (hH : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H i n) (D ∩ W i))
    (hV : ∀ i, SmallUniform (K ∩ W i) (H i))
    (hD₁ : ∀ i k, SmallUniform (K ∩ W i) (fun n => derivativeRow (H i n) k))
    (hD₂ : ∀ i j k, SmallL6 (volume.restrict (K ∩ W i))
      (fun n => derivativeRow (derivativeRow (H i n) k) j))
    (R : ℕ → E4 → Matrix2)
    (hR : ∀ᶠ n in atTop, ∀ x ∈ D, R n x = 1 + ∑ i, p i x • H i n x) :
    AnnularFirstRows D K R ∧
    (∀ k, AnnularFirstRows D K (fun n => derivativeRow (R n) k)) ∧
    (∀ k, SmallUniform K (fun n => derivativeRow (R n) k)) ∧
    SmallUniform K (fun n x => R n x - 1) := by
  classical
  let term := fun i n x => p i x • H i n x
  have hg (i : ι) := weighted_overlap_small_rows hD (hW i) hK hKD hKC hC
    (p i) (hp i) (hSupp i) (H i) (hH i) (hV i) (hD₁ i) (hD₂ i)
  have hSmoothAll : ∀ᶠ n in atTop, ∀ i, ContDiffOn ℝ ∞ (term i n) D :=
    Filter.eventually_all.mpr fun i => (hg i).1
  have hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (R n) D := by
    filter_upwards [hSmoothAll,hR] with n hn he
    have hs : ContDiffOn ℝ ∞ (fun x => 1 + ∑ i, term i n x) D :=
      contDiffOn_const.add (ContDiffOn.sum fun i _ => hn i)
    exact hs.congr he
  have hSmooth' (k : Fin 4) : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (derivativeRow (R n) k) D :=
    hSmooth.mono fun _ hn => directionalRow_smooth hD hn (S4StereographicMetric.basis k)
  have hSum₁ (k : Fin 4) : ∀ᶠ n in atTop, ∀ x ∈ D,
      derivativeRow (R n) k x = ∑ i, derivativeRow (term i n) k x := by
    filter_upwards [hSmoothAll,hR] with n hn he
    intro x hx
    have hNx : ∀ᶠ y in 𝓝 x, y ∈ D := hD.mem_nhds hx
    have he' : R n =ᶠ[𝓝 x] fun y => 1 + ∑ i, term i n y := hNx.mono he
    have hNum (i : ι) : DifferentiableAt ℝ (term i n) x :=
      ((hn i).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
    have hSum : DifferentiableAt ℝ (fun y => ∑ i, term i n y) x :=
      (DifferentiableAt.fun_sum fun i _ => hNum i)
    rw [derivativeRow_eventuallyEq he' k, derivativeRow_add (differentiableAt_const _) hSum,
      derivativeRow_finset_sum _ _ _ _ (fun i _ => hNum i)]
    simp only [derivativeRow, fderiv_const_apply, _root_.zero_apply, zero_add]
  have hSum₂ (j k : Fin 4) : ∀ᶠ n in atTop, ∀ x ∈ D,
      derivativeRow (derivativeRow (R n) k) j x =
        ∑ i, derivativeRow (derivativeRow (term i n) k) j x := by
    filter_upwards [hSmoothAll,hSum₁ k] with n hn he
    intro x hx
    have hNx : ∀ᶠ y in 𝓝 x, y ∈ D := hD.mem_nhds hx
    have he' : derivativeRow (R n) k =ᶠ[𝓝 x] fun y => ∑ i, derivativeRow (term i n) k y :=
      hNx.mono he
    rw [derivativeRow_eventuallyEq he' j]
    exact derivativeRow_finset_sum _ _ _ _ (fun i _ =>
      (((directionalRow_smooth hD (hn i) (S4StereographicMetric.basis k)).contDiffAt
        (hD.mem_nhds hx)).differentiableAt (by simp)))
  have hClose : SmallUniform K (fun n x => R n x - 1) := by
    intro ε hε
    filter_upwards [hR,smallUniform_finite_sum (fun i => (hg i).2.1) ε hε] with n hn he
    intro x hx
    rw [hn x (hKD hx), add_sub_cancel_left]
    exact he x hx
  have hSmall₁ (k : Fin 4) : SmallUniform K (fun n => derivativeRow (R n) k) := by
    intro ε hε
    filter_upwards [hSum₁ k,smallUniform_finite_sum (fun i => (hg i).2.2.1 k) ε hε] with n hn he
    exact fun x hx => by rw [hn x (hKD hx)]; exact he x hx
  have hSmall₂ (j k : Fin 4) : SmallL6 (volume.restrict K)
        (fun n => derivativeRow (derivativeRow (R n) k) j) := by
    apply smallL6_congr _ (smallL6_finite_sum fun i => (hg i).2.2.2 j k)
    filter_upwards [hSum₂ j k] with n hn
    exact (ae_restrict_mem hK).mono fun x hx => (hn x (hKD hx)).symm
  refine ⟨⟨hSmooth, ?_, ?_⟩,
    fun k => ⟨hSmooth' k, (hSmall₁ k).bounded, fun j => hSmall₂ j k⟩, hSmall₁,hClose⟩
  · obtain ⟨C,hC'⟩ := hClose.bounded
    refine ⟨C + ‖(1 : Matrix2)‖₊, hC'.mono fun n hn x hx => ?_⟩
    calc
      ‖R n x‖ = ‖(R n x - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R n x - 1‖ + ‖(1 : Matrix2)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left (hn x hx) _
  · intro k
    apply constant_smallL6_of_small_uniform
    intro ε hε
    filter_upwards [hSmooth' k,hSmall₁ k ε hε] with n hn he
    exact ⟨(hn.continuousOn.mono hKD).aestronglyMeasurable hK, (ae_restrict_mem hK).mono he⟩


private theorem ordinary_rows_restrict
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D D' K K' : Set E4} (hD : D' ⊆ D) (hK : K' ⊆ K)
    {f : ℕ → E4 → F} (hf : AnnularFirstRows D K f) : AnnularFirstRows D' K' f := by
  refine ⟨hf.smooth.mono (fun n hn => hn.mono hD), ?_, ?_⟩
  · obtain ⟨C, h⟩ := hf.bounded
    exact ⟨C, h.mono fun n hn x hx => hn x (hK hx)⟩
  · intro j ε hε
    have hm := Measure.restrict_mono_set (volume : Measure E4) hK
    filter_upwards [hf.small_rows j ε hε] with n hn
    refine ⟨hn.1.mono_measure hm, ?_⟩
    simp only [← toReal_eLpNorm] at hn ⊢
    exact (ENNReal.toReal_mono hn.1.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)).trans hn.2

private theorem ordinary_weighted_identity
    {I : Type*} [Fintype I] (p : I → ℝ) (H : I → Matrix2) (hp : ∑ i, p i = 1) :
    (∑ i, p i • H i) = 1 + ∑ i, p i • (H i - 1) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]
  abel

private theorem ordinary_matrix_uniform_small {D : Set E4} {F : ℕ → E4 → Matrix2} {c : Matrix2}
    (hF : TendstoUniformlyOn F (fun _ : E4 => c) atTop D) :
    SmallUniform D (fun n z => F n z - c) := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF ε hε] with n hn
  intro z hz
  have h := hn z hz
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

private theorem ordinary_overlap_sub_one
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (H : ℕ → E4 → Matrix2)
    (hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H n) D)
    (hFirst : ∀ j, SmallUniform K (fun n => derivativeRow (H n) j))
    (hSecond : ∀ i j, SmallL6 (volume.restrict K)
      (fun n => derivativeRow (derivativeRow (H n) j) i)) :
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun z => H n z - 1) D) ∧
    (∀ j, SmallUniform K (fun n => derivativeRow (fun z => H n z - 1) j)) ∧
    ∀ i j, SmallL6 (volume.restrict K)
      (fun n => derivativeRow (derivativeRow (fun z => H n z - 1) j) i) := by
  have he (j : Fin 4) : ∀ᶠ n in atTop,
      EqOn (derivativeRow (fun z => H n z - 1) j) (derivativeRow (H n) j) D := by
    filter_upwards [hSmooth] with n hn
    intro z hz
    unfold derivativeRow
    rw [fderiv_fun_sub ((hn.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
      (differentiableAt_const (1 : Matrix2))]
    simp only [fderiv_const_apply, sub_zero]
  refine ⟨hSmooth.mono (fun n hn => hn.sub contDiffOn_const), ?_, ?_⟩
  · intro j ε hε
    filter_upwards [he j, hFirst j ε hε] with n hn hj
    exact fun z hz => (congrArg norm (hn (hKD hz))).trans_le (hj z hz)
  · intro i j
    apply smallL6_congr _ (hSecond i j)
    filter_upwards [he j] with n hn
    filter_upwards [ae_restrict_mem hK] with z hz
    exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds (hKD hz)).mono fun y hy => hn hy) i).symm

/-- Take the actual inverse correction. Its rows are the adjoints of the original
correction rows, so the same Hessian controls the resulting connection. -/
private theorem ordinary_local_corrected_connection_small
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (corr : ℕ → E4 → SU2) (B : ℕ → Fin 4 → E4 → V)
    (hC : AnnularFirstRows D K (fun n z => (corr n z : Matrix2)))
    (hCd : ∀ j, AnnularFirstRows D K (fun n => derivativeRow (fun z => (corr n z : Matrix2)) j))
    (hCdSmall : ∀ j, SmallUniform K (fun n => derivativeRow (fun z => (corr n z : Matrix2)) j))
    (hB : ∀ k, AnnularFirstRows D K (fun n => B n k))
    (hBsmall : ∀ k, SmallUniform K (fun n => B n k)) :
    let q := fun n z => (corr n z)⁻¹
    let a := fun n => annularGaugeConnection (q n) (B n)
    (∀ k, SmallUniform K (fun n => a n k)) ∧
    ∀ j k, SmallL6 (volume.restrict K) (fun n => derivativeRow (a n k) j) := by
  intro q a
  let W := fun n z => (corr n z : Matrix2)
  let Q := fun n z => (q n z : Matrix2)
  let Qd := fun j n z => realStar (derivativeRow (W n) j z)
  let Vals := fun k n z => actualRead (B n k z)
  let Prod := fun k n z => annularMatrixMul (Q n z) (Vals k n z)
  let Err := fun k n z => Prod k n z - Qd k n z
  let Out := fun k n z => actualProject (annularMatrixMul (Err k n z) (W n z))
  have hQeq : ∀ᶠ n in atTop, EqOn (Q n) (fun z => realStar (W n z)) D :=
    Eventually.of_forall fun n z _ => su2_inv_eq_star (corr n z)
  have hQ : AnnularFirstRows D K Q :=
    ordinary_rows_congr hD hK hKD (hC.linear hD hK hKD realStar) hQeq
  have hDer (j : Fin 4) : ∀ᶠ n in atTop, EqOn (derivativeRow (Q n) j) (Qd j n) D := by
    filter_upwards [hQeq, hC.smooth] with n he hn
    intro z hz
    have hr := (realStar.hasFDerivAt.comp z
      ((hn.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hd := congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j)) hr
    exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D from hD.mem_nhds hz).mono fun y hy => he hy) j).trans hd
  have hVal (k : Fin 4) : AnnularFirstRows D K (Vals k) := (hB k).linear hD hK hKD actualRead
  have hOut (k : Fin 4) : AnnularFirstRows D K (Out k) := by
    have hE := (hQ.bilinear hD hK hKD annularMatrixMul (hVal k)).sub hD hK hKD
      ((hCd k).linear hD hK hKD realStar)
    exact (hE.bilinear hD hK hKD annularMatrixMul hC).linear hD hK hKD actualProject
  have hOutSmall (k : Fin 4) : SmallUniform K (Out k) := by
    have hP := SmallUniform.bilinear_left_bound annularMatrixMul hQ.bounded
      ((hBsmall k).linear actualRead)
    have hErr := hP.sub ((hCdSmall k).linear realStar)
    exact (SmallUniform.bilinear_right_bound annularMatrixMul hErr hC.bounded).linear actualProject
  have he (k : Fin 4) : ∀ᶠ n in atTop, EqOn (a n k) (Out k n) D := by
    filter_upwards [hDer k] with n hn
    intro z hz
    change actualProject (annularGaugeRow (q n) (B n) k z) = Out k n z
    rw [annularGaugeRow_formula]
    dsimp only [Out, Err, Prod, Vals, W, Q, q]
    rw [annularMatrixMul_apply, annularMatrixMul_apply, actualRead_eq, inv_inv]
    have hd := hn hz
    change derivativeRow (fun y => ((corr n y)⁻¹ : SU2).val) k z = _ at hd
    rw [hd]
  have ha (k : Fin 4) : AnnularFirstRows D K (fun n => a n k) :=
    ordinary_rows_congr hD hK hKD (hOut k) (he k)
  refine ⟨?_, fun j k => (ha k).small_rows j⟩
  intro k ε hε
  filter_upwards [he k, hOutSmall k ε hε] with n hn hs
  exact fun z hz => (congrArg norm (hn (hKD hz))).trans_le (hs z hz)


/-- The supplied locally constant frame changes the color coordinates of the
same physical Coulomb patch after the common dilation. -/
private theorem ordinary_scaled_framed_gauge_rows
    {D W : Set E4} (_hD : IsOpen D) (hW : IsOpen W) (r : ℝ)
    (hMap : MapsTo (fun z : E4 => r • z) D W)
    (frame U : E4 → SU2) (B A : Fin 4 → E4 → V)
    (hFrame : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, frame y = frame z)
    (hU : ContDiffOn ℝ ∞ (fun z => (U z : Matrix2)) W)
    (hRow : ∀ z ∈ W, ∀ j, derivativeRow (fun y => (U y : Matrix2)) j z =
      overlapRelativeRow (fun y => (U y : Matrix2)) A B j z) :
    let g0 := fun z => (frame z)⁻¹ * U (r • z)
    let T := fun k z => r • actualAd (frame z)⁻¹ (A k (r • z))
    ContDiffOn ℝ ∞ (fun z => (g0 z : Matrix2)) D ∧
      ∀ z ∈ D, ∀ j, derivativeRow (fun y => (g0 y : Matrix2)) j z =
        overlapRelativeRow (fun y => (g0 y : Matrix2)) T (annularScaleA r B) j z := by
  intro g0 T
  let R := r • ContinuousLinearMap.id ℝ E4
  let M := fun z => (U (r • z) : Matrix2)
  have hSmooth : ∀ z ∈ D, ContDiffAt ℝ ∞ M z := fun z hz =>
    (hU.contDiffAt (hW.mem_nhds (hMap hz))).comp z R.contDiff.contDiffAt
  have hG (z : E4) (hz : z ∈ D) : (fun y => (g0 y : Matrix2)) =ᶠ[𝓝 z]
      fun y => ((frame z)⁻¹ : SU2).val * M y :=
    (hFrame z hz).mono fun y hy => by
      change ((frame y)⁻¹ : SU2).val * M y = ((frame z)⁻¹ : SU2).val * M y
      rw [hy]
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := matrix_contDiffAt_mul_coordinates (contDiffAt_const
      (c := ((frame z)⁻¹ : SU2).val)) (hSmooth z hz)
    exact (h.congr_of_eventuallyEq (hG z hz)).contDiffWithinAt
  · intro z hz j
    let L := ((frame z)⁻¹ : SU2).val
    let P := (frame z : Matrix2)
    have hPull : derivativeRow M j z = r • derivativeRow (fun y => (U y : Matrix2)) j (r • z) := by
      have hU' := ((hU.contDiffAt (hW.mem_nhds (hMap hz))).differentiableAt (by simp)).hasFDerivAt
      have hR : HasFDerivAt (fun y : E4 => r • y) R z := R.hasFDerivAt
      have h := (hU'.comp z hR).fderiv
      change fderiv ℝ ((fun y => (U y : Matrix2)) ∘ (fun y : E4 => r • y)) z
        (S4StereographicMetric.basis j) = _
      calc
        _ = ((fderiv ℝ (fun y => (U y : Matrix2)) (r • z)).comp R) (S4StereographicMetric.basis j) :=
          congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j)) h
        _ = _ := by
          simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
            map_smul, derivativeRow, R]
          rfl
    have hFirst : derivativeRow (fun y => (g0 y : Matrix2)) j z = L * derivativeRow M j z := by
      refine (derivativeRow_eventuallyEq (hG z hz) j).trans ?_
      simpa only [derivativeRow, fderiv_const_apply, _root_.zero_apply, zero_mul, zero_add] using
        (matrix_fderiv_mul_apply (differentiableAt_const L)
          ((hSmooth z hz).differentiableAt (by simp)) (u := S4StereographicMetric.basis j))
    have hAT : matrixRead (T j z) = r • (L * matrixRead (A j (r • z)) * P) := by
      dsimp only [T]
      rw [read_real_scale, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2, inv_inv]
    have hFrameInv : P * L = 1 := su2_mul_inv_self (frame z)
    rw [hFirst, hPull, hRow (r • z) (hMap hz) j, overlapRelativeRow, overlapRelativeRow, hAT]
    change L * (r • (M z * matrixRead (B j (r • z)) - matrixRead (A j (r • z)) * M z)) =
      L * M z * matrixRead (r • B j (r • z)) -
        (r • (L * matrixRead (A j (r • z)) * P)) * (L * M z)
    rw [read_real_scale]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, mul_sub]
    have hCanc : (L * matrixRead (A j (r • z)) * P) * (L * M z) =
        L * (matrixRead (A j (r • z)) * M z) := by
      calc
        _ = L * matrixRead (A j (r • z)) * (P * L) * M z := by noncomm_ring
        _ = _ := by rw [hFrameInv, mul_one, mul_assoc]
    rw [hCanc, mul_assoc]

private theorem ordinary_same_relative_gauge_value
    (fi fj gi gj : SU2) : fi⁻¹ * (gi * gj⁻¹) * fj = (fi⁻¹ * gi) * (fj⁻¹ * gj)⁻¹ := by
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]


/-- Glue the exact local small estimates over the finite cover of the original
closed band. All gauges and the weighted average are given by the parent. -/
private theorem ordinary_same_coalesced_rows_small
    {I : Type} [Fintype I] {Ω Ωg K : Set E4}
    (hΩ : IsOpen Ω) (hΩg : IsOpen Ωg) (hΩgΩ : Ωg ⊆ Ω)
    (hK : IsCompact K) (hKΩg : K ⊆ Ωg)
    (Bfix : I → Set E4) (hOpen : ∀ i, IsOpen (Bfix i)) (hCover : Ω ⊆ ⋃ i, Bfix i)
    (weight : I → E4 → ℝ) (g0 corr : ℕ → I → E4 → SU2) (h0 : ℕ → I → I → E4 → SU2)
    (avg : ℕ → I → E4 → Matrix2) (gauge : ℕ → E4 → SU2)
    (nativeA : ℕ → Fin 4 → E4 → V) (Apatch : I → ℕ → Fin 4 → E4 → V)
    (hp : ∀ i, ContDiff ℝ ∞ (weight i) ∧ tsupport (weight i) ⊆ Ω ∩ Bfix i)
    (hSum : ∀ z ∈ Ωg, ∑ i, weight i z = 1)
    (hAvg : ∀ n i z, avg n i z = ∑ j, weight j z • (h0 n i j z : Matrix2))
    (hH0 : ∀ n i j z, h0 n i j z = g0 n i z * (g0 n j z)⁻¹)
    (hClose : ∀ i j, SmallUniform (Ω ∩ (Bfix i ∩ Bfix j))
      (fun n z => (h0 n i j z : Matrix2) - 1))
    (hNative : ∀ n k, ContDiffOn ℝ ∞ (nativeA n k) Ωg)
    (hGauge : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun z => (gauge n z : Matrix2)) Ωg)
    (hData : ∀ i, ∀ᶠ n in atTop, ∀ z ∈ Ωg ∩ Bfix i,
      0 < (avg n i z).det.re ∧
        (corr n i z : Matrix2) = normalizeQuaternionic (avg n i z) ∧
        gauge n z = (corr n i z)⁻¹ * g0 n i z)
    (hCorrDer : ∀ i a, SmallUniform (Ωg ∩ Bfix i)
      (fun n => derivativeRow (fun z => (corr n i z : Matrix2)) a)) :
    let D := fun i => Ωg ∩ Bfix i
    let Ki := fun i => K ∩ D i
    (∀ i a, AnnularFirstRows (D i) (Ki i) (fun n => Apatch i n a)) →
    (∀ i a, SmallUniform (Ki i) (fun n => Apatch i n a)) →
    (∀ i, ∀ᶠ n in atTop,
       ContDiffOn ℝ ∞ (fun z => (g0 n i z : Matrix2)) (D i) ∧
       ∀ z ∈ D i, ∀ a, derivativeRow (fun y => (g0 n i y : Matrix2)) a z =
         overlapRelativeRow (fun y => (g0 n i y : Matrix2)) (Apatch i n) (nativeA n) a z) →
    let a := fun n => annularGaugeConnection (gauge n) (nativeA n)
    (∀ k, SmallUniform K (fun n => a n k)) ∧
    ∀ j k, SmallL6 (volume.restrict K) (fun n => derivativeRow (a n k) j) := by
  classical
  intro D Ki hPatchRows hPatchSmall hLocal a
  have hD (i : I) : IsOpen (D i) := hΩg.inter (hOpen i)
  let W := fun j => Ω ∩ Bfix j
  have hW (j : I) : IsOpen (W j) := hΩ.inter (hOpen j)
  have hKi (i : I) : MeasurableSet (Ki i) := hK.measurableSet.inter (hD i).measurableSet
  have hKiD (i : I) : Ki i ⊆ D i := Set.inter_subset_right
  have hKiK (i : I) : Ki i ⊆ K := Set.inter_subset_left
  have hCov (z : E4) (hz : z ∈ K) : ∃ i, z ∈ D i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover (hΩgΩ (hKΩg hz)))
    exact ⟨i, hKΩg hz, hi⟩
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hAll (i : I) : (∀ k, SmallUniform (Ki i) (fun n => a n k)) ∧
      ∀ j k, SmallL6 (volume.restrict (Ki i)) (fun n => derivativeRow (a n k) j) := by
    let : IsFiniteMeasure ((volume : Measure E4).restrict (Ki i)) :=
      isFiniteMeasure_of_le ((volume : Measure E4).restrict K)
        (Measure.restrict_mono_set _ (hKiK i))
    let H := fun j n z => (h0 n i j z : Matrix2) - 1
    have hOverlap (j : I) :
        (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H j n) (D i ∩ W j)) ∧
        SmallUniform (Ki i ∩ W j) (H j) ∧
        (∀ k, SmallUniform (Ki i ∩ W j) (fun n => derivativeRow (H j n) k)) ∧
        ∀ k l, SmallL6 (volume.restrict (Ki i ∩ W j))
          (fun n => derivativeRow (derivativeRow (H j n) l) k) := by
      let E := D i ∩ W j
      let L := Ki i ∩ W j
      have hE : IsOpen E := (hD i).inter (hW j)
      have hL : MeasurableSet L := (hKi i).inter (hW j).measurableSet
      have hLi : L ⊆ Ki i := Set.inter_subset_left
      have hLj : L ⊆ Ki j := fun z hz => ⟨hz.1.1, hz.1.2.1, hz.2.2⟩
      have hLE : L ⊆ E := fun z hz => ⟨hz.1.2, hz.2⟩
      have hEi : E ⊆ D i := Set.inter_subset_left
      have hEj : E ⊆ D j := fun z hz => ⟨hz.1.1, hz.2.2⟩
      let : IsFiniteMeasure ((volume : Measure E4).restrict L) :=
        isFiniteMeasure_of_le ((volume : Measure E4).restrict (Ki i))
          (Measure.restrict_mono_set _ hLi)
      have hRel : ∀ᶠ n in atTop,
          ContDiffOn ℝ ∞ (fun z => (h0 n i j z : Matrix2)) E ∧
          ∀ z ∈ E, ∀ a, derivativeRow (fun y => (h0 n i j y : Matrix2)) a z =
            overlapRelativeRow (fun y => (h0 n i j y : Matrix2)) (Apatch i n) (Apatch j n) a z := by
        filter_upwards [hLocal i, hLocal j] with n hi hj
        exact ordinary_relative_rows hE (g0 n i) (g0 n j) (h0 n i j)
          (nativeA n) (Apatch i n) (Apatch j n) (hi.1.mono hEi) (hj.1.mono hEj)
          (fun z _ => hH0 n i j z)
          (fun z hz => hi.2 z (hEi hz)) (fun z hz => hj.2 z (hEj hz))
      obtain ⟨h₁, h₂⟩ := ordinary_relative_hessian_small hE hL hLE
        (fun n => h0 n i j) (Apatch i) (Apatch j)
        (fun a => ordinary_rows_restrict hEi hLi (hPatchRows i a))
        (fun a => ordinary_rows_restrict hEj hLj (hPatchRows j a))
        (fun a ε hε => ((hPatchSmall i a) ε hε).mono fun _ hn z hz => hn z (hLi hz))
        (fun a ε hε => ((hPatchSmall j a) ε hε).mono fun _ hn z hz => hn z (hLj hz))
        (hRel.mono fun _ hn => hn.1) (hRel.mono fun _ hn => hn.2)
      obtain ⟨hSmooth, hFirst, hSecond⟩ := ordinary_overlap_sub_one hE hL hLE
        (fun n z => (h0 n i j z : Matrix2)) (hRel.mono fun _ hn => hn.1) h₁ h₂
      refine ⟨hSmooth, ?_, hFirst, hSecond⟩
      intro ε hε
      exact ((hClose i j) ε hε).mono fun n hn z hz =>
        hn z ⟨hΩgΩ hz.1.2.1, hz.1.2.2, hz.2.2⟩
    have hR : ∀ᶠ n in atTop, ∀ z ∈ D i, avg n i z = 1 + ∑ j, weight j z • H j n z :=
      Eventually.of_forall fun n z hz => (hAvg n i z).trans
        (ordinary_weighted_identity (fun j => weight j z) (fun j => (h0 n i j z : Matrix2))
          (hSum z hz.1))
    obtain ⟨hAvgRows, hAvgSecond, _, hAvgClose⟩ := patchwise_weighted_average_first_rows
      (hD i) (hKi i) (hKiD i) (hKiK i) hK weight W H (fun j => (hp j).1)
      hW (fun j => (hp j).2) (fun j => (hOverlap j).1) (fun j => (hOverlap j).2.1)
      (fun j => (hOverlap j).2.2.1) (fun j => (hOverlap j).2.2.2) (fun n => avg n i) hR
    obtain ⟨hCorr, hCorrSecond⟩ := ordinary_correction_second_rows (hD i) (hKi i) (hKiD i)
      (fun n => avg n i) (fun n => corr n i) hAvgRows hAvgSecond hAvgClose
      ((hData i).mono fun n hn z hz => ⟨(hn z hz).1, (hn z hz).2.1⟩)
    obtain ⟨hSmall, hGrad⟩ := ordinary_local_corrected_connection_small
      (hD i) (hKi i) (hKiD i) (fun n => corr n i) (Apatch i) hCorr hCorrSecond
      (fun j ε hε => ((hCorrDer i j) ε hε).mono fun n hn z hz => hn z (hKiD i hz))
      (hPatchRows i) (hPatchSmall i)
    have hEqual (k : Fin 4) : ∀ᶠ n in atTop, EqOn (a n k)
        (annularGaugeConnection (fun z => (corr n i z)⁻¹) (Apatch i n) k) (D i) := by
      filter_upwards [hGauge, hLocal i, hData i] with n hu hi hd
      intro z hz
      have hEffect := annularGaugeConnection_compose (hD i) (gauge n) (g0 n i)
        (nativeA n) (Apatch i n) (hu.mono Set.inter_subset_left) hi.1
        (fun y hy j => hi.2 y hy j) z hz k
      have hQ : ∀ y ∈ D i, gauge n y * (g0 n i y)⁻¹ = (corr n i y)⁻¹ := by
        intro y hy
        rw [(hd y hy).2.2, mul_assoc, mul_inv_cancel, mul_one]
      have hEq : (fun y => (gauge n y * (g0 n i y)⁻¹ : SU2).val) =ᶠ[𝓝 z]
          (fun y => ((corr n i y)⁻¹ : SU2).val) :=
        (show ∀ᶠ y in 𝓝 z, y ∈ D i from (hD i).mem_nhds hz).mono fun y hy => congrArg Subtype.val (hQ y hy)
      refine hEffect.trans (congrArg actualProject ?_)
      rw [annularGaugeRow_formula, annularGaugeRow_formula, hQ z hz,
        derivativeRow_eventuallyEq hEq k]
    constructor
    · intro k ε hε
      filter_upwards [hEqual k, hSmall k ε hε] with n hn hs
      exact fun z hz => (congrArg norm (hn (hKiD i hz))).trans_le (hs z hz)
    · intro j k
      apply smallL6_congr _ (hGrad j k)
      filter_upwards [hEqual k] with n hn
      filter_upwards [ae_restrict_mem (hKi i)] with z hz
      exact (derivativeRow_eventuallyEq ((show ∀ᶠ y in 𝓝 z, y ∈ D i from (hD i).mem_nhds (hKiD i hz)).mono fun y hy => hn hy) j).symm
  constructor
  · intro k
    exact smallUniform_all_of_cover D hCov (fun n => a n k) (fun i => (hAll i).1 k)
  · intro j k
    apply smallL6_all_of_cover hK.measurableSet D (fun i => (hD i).measurableSet) hCov _ _ (fun i => (hAll i).2 j k)
    filter_upwards [hGauge] with n hn
    have hS := annularGaugeConnection_smooth hΩg (gauge n) (nativeA n) hn (hNative n) k
    exact (((directionalRow_smooth hΩg hS (S4StereographicMetric.basis j)).continuousOn).mono
      hKΩg).aestronglyMeasurable hK.measurableSet


private theorem finite_flat_rad_factor (R : ℝ) (n : ℕ) (i : Fin 5) :
    (R / (2 : ℝ) ^ (n + i.val)) * (((2 : ℝ) ^ i.val) / 4) = R / (2 : ℝ) ^ (n + 2) := by
  rw [pow_add, pow_add]
  have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi : (2 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
  norm_num
  field_simp [hn, hi]



open Lean Meta Elab Tactic in
private def isOrdinarySobolevLet (anchor : Name) : Expr → Bool
  | .letE name _ _ _ _ => name.eraseMacroScopes == anchor
  | _ => false

open Lean Meta Elab Tactic in
private def isOrdinarySobolevAttachment (anchor : Name) (target : Expr) : Bool :=
  isOrdinarySobolevLet anchor target &&
    (target.find? (isOrdinarySobolevLet `Bfix)).isSome

open Lean Meta Elab Tactic in
private def containsOrdinarySobolevAttachment (anchor : Name) (target : Expr) : Bool :=
  (target.find? (isOrdinarySobolevAttachment anchor)).isSome

open Lean Meta Elab Tactic in
private def carryOrdinarySobolevSpine (anchor : Name) (limit : Nat) (initial : MVarId)
    (source : Expr) : MetaM (List MVarId) :=
  Nat.rec (motive := fun _ => MVarId → Expr → MetaM (List MVarId))
    (fun _ _ => throwError "The fixed contract's witness path exceeded its depth")
    (fun remaining visit goal prior => goal.withContext do
      let priorType ← inferType prior
      let target := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
      if isOrdinarySobolevAttachment anchor target then
        let (_, next) ← goal.note `hPreviousTail prior (some priorType)
        return [next]
      if !containsOrdinarySobolevAttachment anchor target then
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
          let leftUnchanged := !containsOrdinarySobolevAttachment anchor args[0]!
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
elab "carry_prior_to_ordinary_sobolev" h:ident "at" endpoint:ident : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let prior ← elabTerm h none
    let some target ← unfoldDefinition? (← goal.getType) true
      | throwError "The complete target contract is missing"
    let todo ← carryOrdinarySobolevSpine endpoint.getId.eraseMacroScopes 2048 (← goal.change target) prior
    unless todo.length == 1 do
      throwError "Expected exactly one attachment, found {todo.length}"
    replaceMainGoal todo



private theorem attach_same_ordinary_physical_sobolev_rows
    (h : OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge.ExpectedActualSmallAnnularGaugeFromNormalizedInfinityTransitions) :
    ExpectedActualPhysicalSobolevRowsOfSmallAnnularGauge := by
  classical
  carry_prior_to_ordinary_sobolev h at Am
  intro Am Fm Fglobal
  obtain ⟨hBase, hGu, hClutch, hAv, hAvRead, hFglobal, hFactual, hFEnergy, hFInt, hFtail⟩ :=
    hPreviousTail
  refine ⟨hBase, hGu, hClutch, hAv, hAvRead, hFglobal, hFactual, hFEnergy, hFInt, ?_⟩
  intro Fnormal
  obtain ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hAnnuli⟩ := hFtail
  refine ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
  intro ρ hρ a a' b' b band outer B Gv Br Gr g d
  obtain ⟨s, δ, centers, hs, hsOne, hδ, hδb, hCenters, hBandCover, hPatchOuter, hLarge⟩ :=
    hAnnuli ρ hρ
  refine ⟨s, δ, centers, hs, hsOne, hδ, hδb, hCenters, hBandCover, hPatchOuter, ?_⟩
  obtain ⟨R, hR, hRδ, hCoverEquality, hCoverStages, hShell, hLate⟩ := hLarge
  refine ⟨R, hR, hRδ, hCoverEquality, hCoverStages, hShell, ?_⟩
  obtain ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup, hLateRows⟩ := hLate
  refine ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup, ?_⟩
  intro Late
  obtain ⟨Ulate, Alate, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup, hStages, hPhysical⟩ :=
    hLateRows
  refine ⟨Ulate, Alate, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup, hStages, ?_⟩
  intro rad patch punctured scale center W P Q Wphys Flate physicalGauge physicalA physicalF
    hlate Jphys actualFphys originalDensity Eann αbound qbound μW Pann Aann Jann
  obtain ⟨hE₀, hE, hQ, hSize, hJets, hP, hQP, hPQ, hOpen, hCover, hExterior,
    hPhysGauge, hPhysRow, hPhysCurv, hBall, hPhysA, hClassical, hIntegrable,
    hHLate, hUnit, hComp, hRow, hCurvature, hNorm⟩ := hPhysical
  refine ⟨hE₀, hE, hQ, hSize, hJets, hP, hQP, hPQ, hOpen, hCover, hExterior,
    hPhysGauge, hPhysRow, hPhysCurv, hBall, hPhysA, hClassical, hIntegrable,
    hHLate, hUnit, hComp, hRow, hCurvature, ?_⟩
  intro D hAnn Aref
  obtain ⟨Ktrans, hKtrans, hGeom, hGap, hNormRow, hNormFirst, hOsc, hDecay,
    hAnnId, hAnnMul, hAnnInv, hFinite⟩ := hNorm
  refine ⟨Ktrans, hKtrans, hGeom, hGap, hNormRow, hNormFirst, hOsc, hDecay,
    hAnnId, hAnnMul, hAnnInv, ?_⟩
  intro Iflat Ω baseRad LateAt Bfix gRel
  obtain ⟨hBfix, hBopen, hCov, k, gLim, hk, hUniform, hOne, hInv, hTriple, frame, anchor, i₀,
    hConnected, hAnchor, hAnchorOne, hFrameLocal, hFrameGlue, hCorrect, hJoined⟩ := hFinite
  refine ⟨hBfix, hBopen, hCov, k, gLim, hk, hUniform, hOne, hInv, hTriple, frame, anchor, i₀,
    hConnected, hAnchor, hAnchorOne, hFrameLocal, hFrameGlue, hCorrect, ?_⟩
  obtain ⟨NGlue, weight, corr, gauge, hGaugeTail⟩ := hJoined
  refine ⟨NGlue, weight, corr, gauge, ?_⟩
  intro Ωg g0 h0 avg
  obtain ⟨hWeight, hSum, hData, hGauge, hCorr, hCorrD⟩ := hGaugeTail
  refine ⟨hWeight, hSum, hData, hGauge, hCorr, hCorrD, ?_⟩
  let r := fun l => baseRad (k l)
  let aNew := fun l => annularGaugeConnection (gauge l) (annularScaleA (r l) B)
  refine ⟨aNew, ?_⟩
  intro closedBand bandVolume nativeA nativeF Fgauge
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hΩg : IsOpen Ωg := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSub : Ωg ⊆ Ω := fun z hz =>
    ⟨(by norm_num : (1 / 2 : ℝ) < 9 / 16).trans hz.1, hz.2.trans (by norm_num)⟩
  have hKΩg : closedBand ⊆ Ωg := fun z hz =>
    ⟨(by norm_num : (9 / 16 : ℝ) < 5 / 8).trans_le hz.1,
      hz.2.trans_lt (by norm_num)⟩
  have hK : IsCompact closedBand := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    exact ⟨(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const),
      (Metric.isBounded_closedBall (x := (0 : E4)) (r := (7 / 8 : ℝ))).subset
        (fun z hz => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz.2))⟩
  have hNZ (z : E4) (hz : z ∈ Ωg) : z ≠ 0 := by
    intro he
    have hh := hz.1
    rw [he, norm_zero] at hh
    norm_num at hh
  have hr (l : ℕ) : 0 < r l := by
    change 0 < R / (2 : ℝ) ^ (N₀ + k l + 2)
    positivity
  have hOriginal := ordinary_same_native_inversion Av Fglobal hAv
    (fun x p q => ((hFactual x).1 p q).1) (fun x p q => ((hFactual x).1 p q).2)
    (fun x => (hFactual x).2)
  have hB : ∀ j, ContDiffOn ℝ ∞ (B j) {x : E4 | x ≠ 0} := hOriginal.1
  have hG : ∀ x, x ≠ 0 → ∀ p q, matrixRead (Gv p q x) =
    nativeMatrixCurvature (fun j z => matrixRead (B j z))
      (fun i j => derivativeRow (fun z => matrixRead (B j z)) i) p q x := hOriginal.2.1
  have hASD : ∀ x, x ≠ 0 → ∀ i : Fin 6, Gv (pairFirst i) (pairSecond i) x +
    Gv (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) x = 0 :=
    hOriginal.2.2
  refine ⟨hKΩg, ordinary_same_gauge_physical_rows Ωg hΩg hNZ B
    (fun x p q => Gv p q x) r NGlue gauge hr hB hG hASD hGauge, ?_⟩
  let Fct : Iflat → ℝ := fun i => (2 : ℝ) ^ i.1.val / 4
  let t : ℕ → Iflat → Late := fun l i => LateAt (k l) i
  let Stage : Iflat → Set E4 := fun i => Ωg ∩ Bfix i
  let Ki := fun i => closedBand ∩ Stage i
  let Apatch := fun i l j z => Fct i • actualAd (frame i z)⁻¹
    (Aann (t l i) j (Fct i • z))
  have hFct (i : Iflat) : 0 < Fct i := by dsimp only [Fct]; positivity
  have hScale (l : ℕ) (i : Iflat) : rad (t l i).1.1 * Fct i = r l :=
    finite_flat_rad_factor R (N₀ + k l) i.1
  have hIdx (i : Iflat) : Tendsto (fun l => (t l i).1.1) atTop atTop := by
    have hIndexBound (l : ℕ) : k l ≤ (t l i).1.1 := by
      change k l ≤ N₀ + k l + i.1.val
      exact (Nat.le_add_left (k l) N₀).trans
        (Nat.le_add_right (N₀ + k l) i.1.val)
    exact tendsto_atTop_mono hIndexBound hk.tendsto_atTop
  have hStage (i : Iflat) : IsOpen (Stage i) := hΩg.inter (hBopen i).1
  have hMaps (i : Iflat) : MapsTo (ordinaryPatchChart s (Fct i) i.2.1) (Stage i) W := by
    intro z hz
    exact ordinary_patch_chart_maps s (Fct i) hs (hFct i) i.2.1 W hz.2
  have hFrame (i : Iflat) : ∀ z ∈ Stage i, ∀ᶠ y in 𝓝 z, frame i y = frame i z :=
    fun z hz => hFrameLocal i z ⟨hSub hz.1, hz.2⟩
  have hSmallQ (i : Iflat) (e : ℝ) (he : 0 < e) :
      ∀ᶠ l in atTop, qbound (t l i).1.1 ≤ e :=
    (((tendsto_order.mp (hQ.comp (hIdx i))).2 e he).mono fun l hl => hl.le)
  have hPatch (i : Iflat) :
      (∀ j, AnnularFirstRows (Stage i) (Ki i) (fun l => Apatch i l j)) ∧
      ∀ j, SmallUniform (Ki i) (fun l => Apatch i l j) := by
    apply ordinary_framed_patch_rows (hStage i) Metric.isOpen_ball
      (hK.measurableSet.inter (hStage i).measurableSet) Set.inter_subset_right
      s (Fct i) hs (hFct i) i.2.1 (hMaps i) (frame i)
      (fun l => Aann (t l i)) (fun l => Jann (t l i)) (hFrame i)
    · intro l j
      have hsMap : MapsTo (fun z : E4 => rad (t l i).1.1 • z)
          ((fun x : E4 => i.2.1 + s • x) '' W) (Wphys (t l i)) := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        change rad (t l i).1.1 • i.2.1 + (rad (t l i).1.1 * s) • x =
          rad (t l i).1.1 • (i.2.1 + s • x)
        rw [smul_add, smul_smul]
      exact (((hPhysA (t l i) j).comp
        ((contDiff_id : ContDiff ℝ ∞ (id : E4 → E4)).const_smul (rad (t l i).1.1)).contDiffOn
        hsMap).const_smul (rad (t l i).1.1))
    · intro l j a x hx
      rfl
    · intro j e he
      filter_upwards [hSmallQ i (e * s) (mul_pos he hs)] with l hl
      intro x hx
      exact ((hSize (t l i) j x hx).2.2.trans
        (mul_le_mul_of_nonneg_left hl (inv_nonneg.2 hs.le))).trans_eq (by field_simp)
    · intro j a e he
      filter_upwards [hSmallQ i (e * s^2) (mul_pos he (sq_pos_of_pos hs))] with l hl
      have hJ := (hJets (t l i) j a).2.2.2
      refine ⟨hJ.1, ?_⟩
      rw [← toReal_eLpNorm]
      exact (hJ.2.trans (mul_le_mul_of_nonneg_left hl (inv_nonneg.2 (sq_nonneg s)))).trans_eq
        (by field_simp)
  have hLocal (i : Iflat) : ∀ᶠ l in atTop,
      ContDiffOn ℝ ∞ (fun z => (g0 l i z : Matrix2)) (Stage i) ∧
      ∀ z ∈ Stage i, ∀ j, derivativeRow (fun y => (g0 l i y : Matrix2)) j z =
        overlapRelativeRow (fun y => (g0 l i y : Matrix2)) (Apatch i l) (nativeA l) j z := by
    refine Eventually.of_forall fun l => ?_
    have hrMap : MapsTo (fun z : E4 => r l • z) (Stage i) (Wphys (t l i)) := by
      intro z hz
      have hi : z ∈ Bfix i := hz.2
      have hSet : Bfix i = (fun y : E4 => r l • y) ⁻¹' Wphys (t l i) :=
        hBfix (k l) i
      change z ∈ (fun y : E4 => r l • y) ⁻¹' Wphys (t l i)
      exact (le_of_eq hSet) hi
    have hh := ordinary_scaled_framed_gauge_rows (hStage i) (hOpen (t l i)) (r l) hrMap
      (frame i) (physicalGauge (t l i)) B (physicalA (t l i)) (hFrame i)
      (hPhysGauge (t l i)) (hPhysRow (t l i))
    have hCoeff : Apatch i l = fun j z => r l • actualAd (frame i z)⁻¹
        (physicalA (t l i) j (r l • z)) := by
      funext j z
      let ρi := rad (t l i).1.1
      have hProduct : ρi * Fct i = r l := hScale l i
      have hPoint : ρi • (Fct i • z) = r l • z := by
        rw [smul_smul, hProduct]
      change Fct i • actualAd (frame i z)⁻¹
        (ρi • physicalA (t l i) j (ρi • (Fct i • z))) = _
      calc
        _ = Fct i • actualAd (frame i z)⁻¹ (ρi • physicalA (t l i) j (r l • z)) :=
          congrArg (fun y : E4 => Fct i • actualAd (frame i z)⁻¹
            (ρi • physicalA (t l i) j y)) hPoint
        _ = r l • actualAd (frame i z)⁻¹ (physicalA (t l i) j (r l • z)) := by
          let q : V := physicalA (t l i) j (r l • z)
          change Fct i • actualAd (frame i z)⁻¹ (ρi • q) =
            r l • actualAd (frame i z)⁻¹ q
          rw [map_smul, smul_smul, mul_comm (Fct i) ρi, hProduct]
    rw [hCoeff]
    exact hh
  have hRel : ∀ l i j z, h0 l i j z = g0 l i z * (g0 l j z)⁻¹ := by
    intro l i j z
    exact ordinary_same_relative_gauge_value (frame i z) (frame j z)
      (physicalGauge (t l i) (r l • z)) (physicalGauge (t l j) (r l • z))
  have hClose (i j : Iflat) : SmallUniform (Ω ∩ (Bfix i ∩ Bfix j))
      (fun l z => (h0 l i j z : Matrix2) - 1) := by
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hCorrect i j) e he] with l hl
    intro z hz
    have hh := hl z hz
    change dist (1 : Matrix2) (h0 l i j z : Matrix2) < e at hh
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le
  have hu := (eventually_ge_atTop NGlue).mono fun l hl => hGauge l hl
  obtain ⟨hVal, hDer⟩ := ordinary_same_coalesced_rows_small hΩ hΩg hSub hK hKΩg
    Bfix (fun i => (hBopen i).1) hCov weight g0 corr h0 avg gauge nativeA Apatch
    (fun i => ⟨(hWeight i).1, (hWeight i).2.2⟩) hSum (fun _ _ _ => rfl) hRel hClose
    (fun l => annularScaleA_smooth (r l) (hr l) B Ωg hNZ hB) hu
    (fun i => (eventually_ge_atTop NGlue).mono fun l hl z hz => hData l i z hl hz)
    (fun i a => by simpa only [sub_zero] using ordinary_matrix_uniform_small (hCorrD i a))
    (fun i => (hPatch i).1) (fun i => (hPatch i).2) hLocal
  let : IsFiniteMeasure bandVolume := ⟨by
    change ((volume : Measure E4).restrict closedBand) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hMem (j : Fin 4) : SmallL6 bandVolume (fun n => aNew n j) := by
    apply constant_smallL6_of_small_uniform
    intro e he
    filter_upwards [hu, hVal j e he] with l hl hs'
    have hSmooth := annularGaugeConnection_smooth hΩg (gauge l) (nativeA l) hl
      (annularScaleA_smooth (r l) (hr l) B Ωg hNZ hB) j
    exact ⟨(hSmooth.continuousOn.mono hKΩg).aestronglyMeasurable hK.measurableSet,
      (ae_restrict_mem hK.measurableSet).mono hs'⟩
  intro e he
  have hAll₁ : ∀ᶠ l in atTop, ∀ j z, z ∈ closedBand → ‖aNew l j z‖ ≤ e :=
    Filter.eventually_all.mpr (fun j => hVal j e he)
  have hAll₂ : ∀ᶠ l in atTop, ∀ j, MemLp (aNew l j) 6 bandVolume ∧
      (eLpNorm (aNew l j) 6 bandVolume).toReal ≤ e := by
    apply Filter.eventually_all.mpr
    intro j
    simpa only [toReal_eLpNorm] using hMem j e he
  have hAll₃ : ∀ᶠ l in atTop, ∀ i j, MemLp (derivativeRow (aNew l j) i) 6 bandVolume ∧
      (eLpNorm (derivativeRow (aNew l j) i) 6 bandVolume).toReal ≤ e := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [hDer i j e he] with l hl
    have hConnection : aNew l j = annularGaugeConnection (gauge l) (nativeA l) j := rfl
    have hMeasure : bandVolume = (volume : Measure E4).restrict closedBand := rfl
    rw [hConnection, hMeasure]
    simpa only [toReal_eLpNorm] using hl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAll₁.and (hAll₂.and hAll₃))
  exact ⟨max NGlue N, le_max_left _ _, fun l hl => hN l ((le_max_right _ _).trans hl)⟩


theorem the_actual_small_annular_gauge_has_its_actual_physical_sobolev_rows : ExpectedActualPhysicalSobolevRowsOfSmallAnnularGauge :=
  attach_same_ordinary_physical_sobolev_rows OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge.the_actual_normalized_infinity_transitions_glue_their_small_annular_gauge

end KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeHasItsActualPhysicalSobolevRows

-- Keep the registered whole-type check's existing limits for the appended audit.
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
