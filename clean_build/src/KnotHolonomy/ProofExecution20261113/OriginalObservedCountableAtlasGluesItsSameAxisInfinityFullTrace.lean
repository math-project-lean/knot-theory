import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasExtendsItsSameAxisInfinityClutch

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGluesItsSameAxisInfinityFullTrace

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

def ExpectedActualObservedCountableAtlasGluesItsSameAxisInfinityFullTrace : Prop :=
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
                                                                     (eLpNorm (joinedPlus n q) 2 (volume : Measure E4)).toReal ≤ ε))))))))) ∨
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

private theorem seam_physical_cut_limit (R : ℝ) (tShell : ℕ → ℕ) (ht : StrictMono tShell)
    (rcut : ℕ → ℝ) (N : ℕ) (hR : 0 < R)
    (hr : ∀ n, N ≤ n → 0 < rcut n ∧ rcut n ≤ 5 / 4) :
    Tendsto (fun n => ((3 / 4 : ℝ) * (R / (2 : ℝ) ^ tShell n)) * rcut n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n => ((2 : ℝ)⁻¹) ^ tShell n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).comp
      ht.tendsto_atTop
  have hscale : Tendsto (fun n => (3 / 4 : ℝ) * (R / (2 : ℝ) ^ tShell n)) atTop (𝓝 0) := by
    simpa only [inv_pow, div_eq_mul_inv, ← mul_assoc, mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow :
        Tendsto (fun n => R * ((2 : ℝ)⁻¹) ^ tShell n) atTop (𝓝 (R * 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hscale.mul_const (5 / 4 : ℝ))
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact mul_nonneg (by positivity) (hr n hn).1.le
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact mul_le_mul_of_nonneg_left (hr n hn).2 (by positivity)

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

private theorem seam_physical_deck
    {D : Type} (Odeck : D → E4 ≃ₗᵢ[ℝ] E4) (τdeck : D → SU2)
    (rows : D → Fin 4 → Fin 4 → ℝ)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (fill outer : Fin 4 → E4 → V)
    (hFillDeck : ∀ d k x, (∑ l : Fin 4, rows d l k • fill l (Odeck d x)) =
      actualAd (τdeck d) (fill k x))
    (hOuterDeck : ∀ d k x, x ≠ 0 →
      (∑ l : Fin 4, rows d l k • outer l (Odeck d x)) = actualAd (τdeck d) (outer k x)) :
    ∀ d k x, (∑ l : Fin 4, rows d l k • seamPhysicalValue s r fill outer l (Odeck d x)) =
      actualAd (τdeck d) (seamPhysicalValue s r fill outer k x) := by
  intro d k x
  have hComm : s⁻¹ • Odeck d x = Odeck d (s⁻¹ • x) := (map_smul (Odeck d) s⁻¹ x).symm
  have hn : ‖Odeck d x‖ = ‖x‖ := (Odeck d).norm_map x
  have hScaled (field : Fin 4 → E4 → V)
      (hField : (∑ l : Fin 4, rows d l k • field l (Odeck d (s⁻¹ • x))) =
        actualAd (τdeck d) (field k (s⁻¹ • x))) :
      (∑ l : Fin 4, rows d l k • (s⁻¹ • field l (s⁻¹ • Odeck d x))) =
        actualAd (τdeck d) (s⁻¹ • field k (s⁻¹ • x)) := by
    have hSum : (∑ l : Fin 4, rows d l k • (s⁻¹ • field l (s⁻¹ • Odeck d x))) =
        s⁻¹ • ∑ l : Fin 4, rows d l k • field l (Odeck d (s⁻¹ • x)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun l _ => by rw [hComm, smul_comm (rows d l k) s⁻¹])
    rw [hSum, hField, map_smul]
  unfold seamPhysicalValue
  by_cases hcut : ‖x‖ ≤ s * r
  · simp only [hn, ite_eq_left hcut]
    exact hScaled fill (hFillDeck d k (s⁻¹ • x))
  · have hx : x ≠ 0 := by
      intro h0
      exact hcut (by simp [h0, mul_nonneg hs.le hr.le])
    simp only [hn, ite_eq_right hcut]
    exact hScaled outer (hOuterDeck d k (s⁻¹ • x) (smul_ne_zero (inv_ne_zero hs.ne') hx))

private theorem seam_physical_exterior
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (fill outer : Fin 4 → E4 → V)
    (outside : E4 → SU2) (Finv : E4 → Fin 4 → Fin 4 → V) (fInv : E4 → ℝ)
    (hCurv : ∀ x, x ≠ 0 → ∀ i j,
      curvatureRow (fun k => outer k x) (fun l k => derivativeRow (outer k) l x) i j =
        actualAd (outside x) (s ^ 2 • Finv (s • x) i j))
    (hInv : ∀ x, x ≠ 0 →
      (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
        Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (Finv x) = fInv x) :
    ∀ x, s * r < ‖x‖ →
      let F := seamPhysicalCurvature s r fill outer
      (∀ i j, F x i j = actualAd (outside (s⁻¹ • x)) (Finv x i j)) ∧
      (∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
        F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (F x) = fInv x := by
  intro x hx F
  have hx0 : x ≠ 0 := by
    intro he
    exact ((mul_pos hs hr).trans hx).ne' (by simp [he])
  have hScale : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hOut (i j : Fin 4) : F x i j = actualAd (outside (s⁻¹ • x)) (Finv x i j) := by
    change seamPhysicalCurvature s r fill outer x i j = _
    rw [seam_curvature_outside s r fill outer x hx, hCurv _ (smul_ne_zero (inv_ne_zero hs.ne') hx0),
      hScale, map_smul, smul_smul, show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp, one_smul]
  refine ⟨hOut, ?_, ?_⟩
  · intro q
    rw [hOut, hOut, ← map_add, (hInv x hx0).1 q, map_zero]
  · rw [show F x = fun i j => actualAd (outside (s⁻¹ • x)) (Finv x i j) from funext fun i => funext (hOut i)]
    simpa only [coordinateTwoSquare, (actualAd (outside (s⁻¹ • x))).norm_map] using (hInv x hx0).2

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

private theorem seam_joined_stage
    {D : Type} (Odeck : D → E4 ≃ₗᵢ[ℝ] E4) (τdeck : D → SU2)
    (rows : D → Fin 4 → Fin 4 → ℝ)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (fill outer : Fin 4 → E4 → V) (outside : E4 → SU2)
    (Finv : E4 → Fin 4 → Fin 4 → V) (fInv : E4 → ℝ)
    (hFill : ∀ i, ContDiff ℝ ∞ (fill i))
    (hOuter : ∀ i, ContDiffOn ℝ ∞ (outer i) {x : E4 | x ≠ 0})
    (hTrace : ∀ k x, ‖x‖ = s * r → fill k (s⁻¹ • x) = outer k (s⁻¹ • x))
    (hFillDeck : ∀ d k x, (∑ l : Fin 4, rows d l k • fill l (Odeck d x)) = actualAd (τdeck d) (fill k x))
    (hOuterDeck : ∀ d k x, x ≠ 0 →
      (∑ l : Fin 4, rows d l k • outer l (Odeck d x)) = actualAd (τdeck d) (outer k x))
    (hCurv : ∀ x, x ≠ 0 → ∀ i j,
      curvatureRow (fun k => outer k x) (fun l k => derivativeRow (outer k) l x) i j =
        actualAd (outside x) (s ^ 2 • Finv (s • x) i j))
    (hInv : ∀ x, x ≠ 0 →
      (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
        Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (Finv x) = fInv x) :
    let B := seamPhysicalValue s r fill outer
    let J := seamPhysicalJet s r fill outer
    let F := seamPhysicalCurvature s r fill outer
    (∀ Rb : ℝ, 0 < Rb →
      let Kb := Metric.closedBall (0 : E4) Rb
      let Ob := Metric.ball (0 : E4) Rb
      let μb := (volume : Measure E4).restrict Kb
      OriginalNativeAffineWeakRows Kb Ob B J ∧ (∀ i, MemLp (B i) 4 μb) ∧
        (∀ i j, MemLp (fun x => F x i j) 2 μb) ∧ Integrable (fun x => coordinateTwoSquare (F x)) μb) ∧
    (∀ d k x, (∑ l : Fin 4, rows d l k • B l (Odeck d x)) = actualAd (τdeck d) (B k x)) ∧
    (∀ x, s * r < ‖x‖ → (∀ i j, F x i j = actualAd (outside (s⁻¹ • x)) (Finv x i j)) ∧
      (∀ q : Fin 6, F x (pairFirst q) (pairSecond q) +
        F x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
      coordinateTwoSquare (F x) = fInv x) ∧
    ∀ i j,
      let FillF := fun x => curvatureRow (fun k => fill k x) (fun l k => derivativeRow (fill k) l x) i j
      let μr := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) r)
      let μs := (volume : Measure E4).restrict (Metric.closedBall (0 : E4) (s * r))
      MemLp FillF 2 μr →
      MemLp (fun x => F x i j) 2 μs ∧ eLpNorm (fun x => F x i j) 2 μs = eLpNorm FillF 2 μr := by
  intro B J F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Rb _ K O ν
    have hW := seam_physical_weak_rows s r Rb hs hr fill outer hFill hOuter hTrace
    have hF := seam_physical_curvature_L2 s r Rb hs hr fill outer hFill hOuter
    exact ⟨hW.1, hW.2, hF.1, hF.2⟩
  · exact seam_physical_deck Odeck τdeck rows s r hs hr fill outer hFillDeck hOuterDeck
  · exact seam_physical_exterior s r hs hr fill outer outside Finv fInv hCurv hInv
  · exact seam_physical_inside s r hs fill outer

private theorem extend_same_axis_infinity_full_trace
    (parent : OriginalObservedCountableAtlasExtendsItsSameAxisInfinityClutch.ExpectedActualObservedCountableAtlasExtendsItsSameAxisInfinityClutch) :
    ExpectedActualObservedCountableAtlasGluesItsSameAxisInfinityFullTrace := by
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
    intro Pstar Ainv Finv AinvRead fInv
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
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnSmall, cutRadius, ?_⟩
    intro S surf cAnn cJet rcut cutPoint coeffTrace dTrace normalTrace tangentialTrace
      projection dNormal dTangential clutchRead size₆
    refine ⟨hCutTrace, hCutSmall, ?_⟩
    obtain ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillData, hFillSmall, hOutside⟩ := hFill
    refine ⟨cutoff, unitRead, ?_⟩
    intro fill fillJet fillCurvature innerVolume sizeAt
    refine ⟨hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne, hUnitRead, hFillData,
      hFillSmall, ?_⟩
    obtain ⟨gap, radiusExt, outerField, hOutsideData⟩ := hOutside
    refine ⟨gap, radiusExt, outerField, ?_⟩
    intro Pout physicalScale puncturedRaw puncturedRawF outsideGauge outsideMatrix outsideJet outsideF
    refine ⟨hOutsideData, ?_⟩
    intro physicalCut coordinate joined joinedJet joinedF joinedPlus
    let deckRows := fun (d : DeckGroup ν) (l k : Fin 4) =>
      (Oaxis d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
    have hScale (n : ℕ) : 0 < physicalScale n := by
      dsimp only [physicalScale]
      positivity
    have hRcut (n : ℕ) : 0 < rcut n := (cutRadius n).property
    have hCutLim : Tendsto physicalCut atTop (𝓝 0) :=
      seam_physical_cut_limit RPatch tShell htShell rcut Ntail hRPatch
        (fun n hn => ⟨hRcut n, (hCutTrace n hn).2.1.le⟩)
    have hTrace (n : ℕ) (hn : Ntail ≤ n) :
        ∀ k x, ‖x‖ = physicalCut n → fill n k (coordinate n x) =
          outerField n k (coordinate n x) := by
      obtain ⟨hGap, _, _, _, _, _, _, _, _, _, _, _, hOuterMatch, _, _, _⟩ := hOutsideData n hn
      refine seam_physical_trace (physicalScale n) (rcut n) (hScale n) (hRcut n)
        (fill n) (outerField n) (cAnn n) (hFillData n hn).2.1 ?_
      intro k y hy
      have hz : y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hy
        exact (hRcut n).ne' hy.symm
      exact hOuterMatch k y hz (by
        change |‖y‖ - rcut n| < gap n
        simpa only [hy, sub_self, abs_zero] using hGap)
    have hInvData (x : E4) (hx : x ≠ 0) :
        (∀ q : Fin 6, Finv x (pairFirst q) (pairSecond q) +
          Finv x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
        coordinateTwoSquare (Finv x) = fInv x := (hInvCurv x hx).2
    let stage (n : ℕ) (hn : Ntail ≤ n) :=
      seam_joined_stage Oaxis (actualFiniteDeckLift ν ell) deckRows
        (physicalScale n) (rcut n) (hScale n) (hRcut n) (fill n) (outerField n) (outsideGauge n)
        Finv fInv (fun i => ((hFillData n hn).1 i).1)
        (by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSmooth, _, _, _, _⟩ := hOutsideData n hn
          exact hSmooth)
        (hTrace n hn) (hFillData n hn).2.2
        (by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDeck, _, _⟩ := hOutsideData n hn
          exact hDeck)
        (by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCurv⟩ := hOutsideData n hn
          exact fun x hx => (hCurv x hx).1)
        hInvData
    refine ⟨hCutLim, fun n _ => mul_pos (hScale n) (hRcut n), hTrace,
      (fun n hn => (stage n hn).1), (fun n hn => (stage n hn).2.1),
      (fun n hn => (stage n hn).2.2.1), ?_⟩
    apply seam_tail_from_inside Ntail physicalCut joinedF
    · intro η hη
      obtain ⟨N, hN, hSmall⟩ := hFillSmall η hη
      refine ⟨N, hN, fun n hn i j => ?_⟩
      have hRaw := (hSmall n hn).2.2 i j
      have hSlot := (stage n (hN.trans hn)).2.2.2 i j hRaw.1
      refine ⟨hSlot.1, ?_⟩
      change (eLpNorm
        (fun x => seamPhysicalCurvature (physicalScale n) (rcut n) (fill n) (outerField n) x i j) 2
        (volume.restrict (Metric.closedBall 0 (physicalScale n * rcut n)))).toReal ≤ η
      rw [hSlot.2]
      exact hRaw.2
    · exact fun n hn x hx => ((stage n hn).2.2.1 x hx).2.1
  · exact Or.inr hFar



theorem the_actual_observed_countable_atlas_glues_its_same_axis_infinity_full_trace : ExpectedActualObservedCountableAtlasGluesItsSameAxisInfinityFullTrace :=
  extend_same_axis_infinity_full_trace OriginalObservedCountableAtlasExtendsItsSameAxisInfinityClutch.the_actual_observed_countable_atlas_extends_its_same_axis_infinity_clutch

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGluesItsSameAxisInfinityFullTrace


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
