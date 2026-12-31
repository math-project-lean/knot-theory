import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInfinityInteriorW16
import KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows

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
                                                  (pairSecond (complementaryPair p)) = 0)))))) ∧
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
open OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow
  (the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead fieldColor derivativeColor)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta normalFromGram)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (metricTwoSquare the_actual_inverse_gram_perturbs_its_original_form_fiber_norms)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (WeakFirstJet StrongSixOn the_actual_smooth_approximants_keep_their_same_first_weak_jet)
open private restrict_supported_native_test from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows

private theorem same_local_trace_test {K O : Set E4} {X : Submodule ℝ (Jet 2)}
    {tr : BoundaryTrace 2 X} (ht : actualTraceGraph X tr) (a : Fin 4 → X)
    (hK : K ⊆ Ball) (hO : O ⊆ K) :
    OriginalNativeAffineWeakRows K O (fun i x => (a i).val.1 x)
      (fun j i x => (a i).val.2 j x) := by
  let hμ : (volume : Measure E4).restrict K ≤ μ := Measure.restrict_mono hK le_rfl
  refine ⟨fun i => (Lp.memLp (a i).val.1).mono_measure hμ,
    fun j i => (Lp.memLp ((a i).val.2 j)).mono_measure hμ, ?_⟩
  intro φ hφ hc hs j i
  have hw : weakJet (a i).val := by
    have hx := (a i).property
    change (a i).val ∈ (X : Set (Jet 2)) at hx
    rw [ht.1] at hx
    exact hx
  let dφ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hd : tsupport dφ ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis j)).trans (hs.trans hO)
  change (∫ x in K, φ x • (a i).val.2 j x) = -(∫ x in K, dφ x • (a i).val.1 x)
  rw [← restrict_supported_native_test Metric.isOpen_ball.measurableSet hK (hs.trans hO),
    ← restrict_supported_native_test Metric.isOpen_ball.measurableSet hK hd]
  exact hw φ hφ hc ((hs.trans hO).trans hK) j

private theorem same_flat_coulomb_trace {X : Submodule ℝ (Jet 2)}
    (a : Fin 4 → X)
    (hd : metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V)) :
    ∀ᵐ x ∂μ, (∑ i : Fin 4, (a i).val.2 i x) = 0 := by
  classical
  filter_upwards [hd] with x hx
  have hh : metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) x =
      -(∑ i : Fin 4, (a i).val.2 i x) := by
    simp [metricDelta, physicalDelta, Matrix.one_apply]
  rw [hh] at hx
  have hzero : -(∑ i : Fin 4, (a i).val.2 i x) = 0 := hx
  exact neg_eq_zero.mp hzero

private theorem same_flat_stage_density (F : Fin 4 → Fin 4 → V) (x : E4) :
    protectedCurvatureDensity 1 (fun _ => 1) x F = coordinateTwoSquare F := by
  have h := (the_actual_inverse_gram_perturbs_its_original_form_fiber_norms
    1 0 le_rfl (by simp)).2 F
  have he : metricTwoSquare 1 F = coordinateTwoSquare F := by
    simpa only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] using h
  rw [protectedCurvatureDensity, inv_one, one_mul, he, Real.sq_sqrt]
  unfold coordinateTwoSquare
  positivity

private theorem smooth_native_rows_are_the_same_weak_rows {O K W : Set E4}
    (hO : IsOpen O) (hW : IsOpen W) (hK : IsCompact K) (hWK : W ⊆ K) (hKO : K ⊆ O)
    (f : E4 → V) (J : Fin 4 → E4 → V) (hf : ContDiffOn ℝ ∞ f O)
    (hMem : MemLp f 6 ((volume : Measure E4).restrict W))
    (hJ : ∀ j, MemLp (J j) 6 ((volume : Measure E4).restrict W))
    (hTest : ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∀ j, (∫ x in W, φ x • J j x) = -(∫ x in W, derivativeRow φ j x • f x)) :
    ∀ j, derivativeRow f j =ᵐ[(volume : Measure E4).restrict W] J j := by
  let ν := (volume : Measure E4).restrict W
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWK).trans_lt hK.measure_lt_top⟩
  have hDeriv (j : Fin 4) : ContDiffOn ℝ ∞ (derivativeRow f j) O :=
    (hf.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const
  have hDerivMem (j : Fin 4) : MemLp (derivativeRow f j) 6 ν := by
    have hCont := (hDeriv j).continuousOn.mono hKO
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hCont.norm).bddAbove
    refine MemLp.of_bound ((hCont.mono hWK).aestronglyMeasurable hW.measurableSet) M ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
    exact hM ⟨x, hWK hx, rfl⟩
  have hStrong {g : E4 → V} (hg : MemLp g 6 ν) :
      StrongSixOn W (fun _ => g) g := by
    refine ⟨fun _ => hg, hg, ?_⟩
    simp only [sub_self]
    change Tendsto (fun _ : ℕ => eLpNorm (0 : E4 → V) 6 ν) atTop (𝓝 0)
    have hz : eLpNorm (0 : E4 → V) 6 ν = 0 := eLpNorm_zero
    rw [hz]
    exact tendsto_const_nhds
  have hClass := the_actual_smooth_approximants_keep_their_same_first_weak_jet
    V W (fun _ => f) f (derivativeRow f) hW
    ⟨fun _ => hf.mono (hWK.trans hKO), Metric.tendstoUniformlyOn_iff.mpr
      (fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε),
      hStrong hMem, fun j => hStrong (hDerivMem j)⟩
  intro j
  have hInt : Integrable (fun x => derivativeRow f j x - J j x) ν :=
    ((hDerivMem j).integrable (by norm_num)).sub ((hJ j).integrable (by norm_num))
  have hZero : ∀ᵐ x ∂ν, x ∈ W → derivativeRow f j x - J j x = 0 := by
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hInt.locallyIntegrable.locallyIntegrableOn W)
    intro φ hφ hc hs
    obtain ⟨hLeft, _, hClassical⟩ := (hClass.2 j).2 φ hφ hc hs
    have hRight : Integrable (fun x => φ x • J j x) ν :=
      ((hJ j).integrable (by norm_num)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp_rw [smul_sub]
    change (∫ x in W, φ x • derivativeRow f j x) =
      -(∫ x in W, derivativeRow φ j x • f x) at hClassical
    rw [integral_sub hLeft hRight, hClassical, hTest φ hφ hc hs j, sub_self]
  filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx hxW
  exact sub_eq_zero.mp (hx hxW)


private theorem same_flat_patch_has_smooth_rows {m : ℕ}
    (basis : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (tr : BoundaryTrace 2 X) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (U : E4 → SU2) (H : Fin 4 → Fin 4 → E4 → V) (Fchart : Curvature 2)
    (scale E Z Q C₃ C₆ Csec : ℝ)
    (hTrace : actualTraceGraph X tr)
    (hDelta : metricDelta (fun _ => 1) (fun _ => 1) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V))
    (hChart : ∀ i j, (fun x => Fchart i j x) =ᵐ[μ] H i j)
    (hGaugeCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (a k).val.1 x) (fun j k => (a k).val.2 j x) i j =
        actualAd (U x) (H i j x))
    (hASD : ∀ᵐ x ∂μ, ∀ p : Fin 6, H (pairFirst p) (pairSecond p) x +
      H (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0)
    (hW16 : SamePhysicalLocalW16 basis a a₄ (fun _ => 1) E Z Q C₃ C₆ Csec 0) :
    ∃ Asmooth : Fin 4 → E4 → V,
      let O := Metric.ball (0 : E4) (3 / 16)
      let W := Metric.ball (0 : E4) (1 / 8)
      let μW := (volume : Measure E4).restrict W
      let J := fun j k => derivativeRow (Asmooth k) j
      let F := fun x => curvatureRow (fun k => Asmooth k x) (fun j k => J j k x)
      (∀ k, ContDiffOn ℝ ∞ (Asmooth k) O) ∧
      (∀ᵐ x ∂μW, (∀ k, Asmooth k x = (a k).val.1 x) ∧
        (∀ j k, J j k x = (a k).val.2 j x) ∧
        ∀ i j, F x i j = actualAd (U x) (H i j x)) ∧
      (∀ x ∈ W, (∑ i : Fin 4, J i i x) = 0 ∧ ∀ p : Fin 6,
        F x (pairFirst p) (pairSecond p) +
          F x (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) := by
  classical
  let K := Metric.closedBall (0 : E4) (3 / 16)
  let O := Metric.ball (0 : E4) (3 / 16)
  let W := Metric.ball (0 : E4) (1 / 8)
  let μK := (volume : Measure E4).restrict K
  let μO := (volume : Measure E4).restrict O
  let μI := (volume : Measure E4).restrict innerBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKI : K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  have hIB : innerBall ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hKB := hKI.trans hIB
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hWO : W ⊆ O := Metric.ball_subset_ball (by norm_num)
  have hμK : μK ≤ μ := Measure.restrict_mono hKB le_rfl
  have hμKI : μK ≤ μI := Measure.restrict_mono hKI le_rfl
  have hμOK : μO ≤ μK := Measure.restrict_mono hOK le_rfl
  let v := fieldColor basis a
  let d := derivativeColor basis a
  obtain ⟨_, _, hv, hd, _, _, _, _, _, _, _, _, v₃, v₆, _, _, _, hv₆, hd₆⟩ := hW16
  obtain ⟨C, _, hHolder⟩ := the_same_actual_color_rows_have_one_holder_subsequence K hK hKI
  let M₀ := ∑ c : Fin m, ∑ i : Fin 4, (eLpNorm (v c i) 6 μI).toReal
  let M₁ := ∑ c : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, (eLpNorm (d c j i) 6 μI).toReal
  obtain ⟨w, _, _, _, hReps, _⟩ := hHolder m (fun _ => v) (fun _ => d) M₀ M₁
    (by positivity) (by positivity) (fun _ c => ⟨v₆ c, hv₆ c, hd₆ c⟩)
    (fun _ c i => by
      apply le_trans (Finset.single_le_sum (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
      exact Finset.single_le_sum
        (f := fun k : Fin m => ∑ j : Fin 4, (eLpNorm (v k j) 6 μI).toReal)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Finset.mem_univ c))
    (fun _ c j i => by
      calc
        _ ≤ ∑ i : Fin 4, (eLpNorm (d c j i) 6 μI).toReal :=
          Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
        _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, (eLpNorm (d c j i) 6 μI).toReal :=
          Finset.single_le_sum
            (f := fun l : Fin 4 => ∑ i : Fin 4, (eLpNorm (d c l i) 6 μI).toReal)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Finset.mem_univ j)
        _ ≤ M₁ := Finset.single_le_sum
          (f := fun k : Fin m => ∑ j : Fin 4, ∑ i : Fin 4, (eLpNorm (d k j i) 6 μI).toReal)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)))
          (Finset.mem_univ c))
  let AA := fun i (x : E4) => (a i).val.1 x
  let JJ := fun j i (x : E4) => (a i).val.2 j x
  let Fweak := fun x => curvatureRow (fun k => AA k x) (fun j k => JJ j k x)
  have hTraceRows := same_local_trace_test hTrace a hKB hOK
  have hd₂ (c : Fin m) (j i : Fin 4) : MemLp (d c j i) 2 μK :=
    (colorRead basis c).comp_memLp' (hTraceRows.2.1 j i)
  let S : NativeCoulombStage X := {
    a := a
    a₄ := a₄
    aGauge := U
    rawCurvature := H
    ξ := fun _ _ => 0
    q := fun _ => 1
    G := fun _ => 1
    gm := fun _ => 1
    d := fun _ => 1
    normal := normalFromGram (fun _ => 1)
    scale := scale
    Γ := fun _ _ _ _ => 0
    e := fun x => coordinateTwoSquare (fun i j => H i j x) }
  let L : NativeCoulombLimit K m := ⟨fun _ => w 0, w 0,
    fun c j i => (hd₂ c j i).toLp (d c j i)⟩
  let A := nativeLimitValue basis L
  let J := nativeLimitOrderedJet basis L
  let F := fun x => curvatureRow (fun k => A k x) (fun j k => J j k x)
  have hAJ : ∀ᵐ x ∂μK, (∀ i, A i x = AA i x) ∧ (∀ j i, J j i x = JJ j i x) := by
    have hReadA : ∀ᵐ x ∂μK, ∀ c i, ∀ hx : x ∈ K, w 0 c i ⟨x,hx⟩ = v c i x :=
      eventually_all.2 fun c => eventually_all.2 (hReps 0 c)
    have hReadJ : ∀ᵐ x ∂μK, ∀ c j i, L.jet c j i x = d c j i x :=
      eventually_all.2 fun c => eventually_all.2 fun j => eventually_all.2 fun i =>
        (hd₂ c j i).coeFn_toLp
    filter_upwards [hReadA, hReadJ, ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet]
      with x hA hJ hx
    constructor
    · intro i
      simp only [A, nativeLimitValue, recoverNativeColorValue, L, dite_eq_left hx, hA]
      exact basis.sum_repr (AA i x)
    · intro j i
      simp only [J, nativeLimitOrderedJet, recoverNativeColorValue, hJ]
      exact basis.sum_repr (JJ j i x)
  have hF : ∀ᵐ x ∂μK, ∀ i j, F x i j = Fweak x i j := by
    filter_upwards [hAJ] with x hx i j
    simp only [F, Fweak, curvatureRow, hx.1, hx.2]
  have hWeak : OriginalNativeAffineWeakRows K O A J := by
    refine ⟨fun i => MemLp.ae_eq (hAJ.mono fun _ hx => (hx.1 i).symm) (hTraceRows.1 i),
      fun j i => MemLp.ae_eq (hAJ.mono fun _ hx => (hx.2 j i).symm) (hTraceRows.2.1 j i), ?_⟩
    intro φ hφ hc hs j i
    have hL : (fun x => φ x • J j i x) =ᵐ[μK] fun x => φ x • JJ j i x :=
      hAJ.mono fun x hx => congrArg (φ x • ·) (hx.2 j i)
    have hR : (fun x => derivativeRow φ j x • A i x) =ᵐ[μK] fun x => derivativeRow φ j x • AA i x :=
      hAJ.mono fun x hx => congrArg (derivativeRow φ j x • ·) (hx.1 i)
    change (∫ x, φ x • J j i x ∂μK) = -(∫ x, derivativeRow φ j x • A i x ∂μK)
    rw [integral_congr_ae hL, integral_congr_ae hR]
    exact hTraceRows.2.2 φ hφ hc hs j i
  have hAJGauge : ∀ᵐ x ∂μK, ∀ i j, Fweak x i j = actualAd (U x) (H i j x) :=
    ae_mono hμK hGaugeCurv
  have hJCoulomb : ∀ᵐ x ∂μO, (∑ i : Fin 4, J i i x) = 0 := by
    filter_upwards [ae_mono hμOK hAJ, ae_mono (hμOK.trans hμK) (same_flat_coulomb_trace a hDelta)]
      with x hx hc
    simp only [hx.2]
    exact hc
  have hFASD : ∀ᵐ x ∂μK, ∀ p : Fin 6,
      nativePairRead (F x) p + nativePairRead (F x) (complementaryPair p) = 0 := by
    filter_upwards [hF, hAJGauge, ae_mono hμK hASD] with x hx hg hs p
    simp only [nativePairRead, hx, hg, ← map_add, hs, map_zero]
  have hCurv (i j : Fin 4) : MemLp (fun x => Fweak x i j) 2 μK := by
    have hA (k : Fin 4) := (hTraceRows.1 k).aestronglyMeasurable
    have hJ (d k : Fin 4) := (hTraceRows.2.1 d k).aestronglyMeasurable
    have hBracket : AEStronglyMeasurable (fun x => bracket (AA i x) (AA j x)) μK :=
      bracket.aestronglyMeasurable_comp₂ (hA i) (hA j)
    refine MemLp.congr_norm ((Lp.memLp (Fchart i j)).mono_measure hμK)
      (((hJ i j).sub (hJ j i)).add hBracket) ?_
    filter_upwards [ae_mono hμK (hChart i j), hAJGauge] with x hc hg
    rw [hc, hg i j, LinearIsometryEquiv.norm_map]
  have hJV (c : Fin m) (j i : Fin 4) : MemLp (fun x => L.jet c j i x) 6 μK :=
    MemLp.ae_eq (hd₂ c j i).coeFn_toLp.symm ((hd c j i).mono_measure hμKI)
  have hLimCurv (i j : Fin 4) : MemLp (fun x => F x i j) 2 μK :=
    MemLp.ae_eq (hF.mono fun _ hx => (hx i j).symm) (hCurv i j)
  have hStageEnergy : stageEnergy S =ᵐ[μK] (fun x => coordinateTwoSquare (F x)) := by
    filter_upwards [hF] with x hx
    have he : F x = Fweak x := funext fun i => funext (hx i)
    change protectedCurvatureDensity 1 (fun _ => 1) x (Fweak x) = coordinateTwoSquare (F x)
    rw [he, same_flat_stage_density]
  have hRawEnergy : S.e =ᵐ[μK] (fun x => coordinateTwoSquare (F x)) := by
    filter_upwards [hF, hAJGauge] with x hx hg
    have he : F x = fun i j => actualAd (U x) (H i j x) :=
      funext fun i => funext fun j => (hx i j).trans (hg i j)
    change coordinateTwoSquare (fun i j => H i j x) = coordinateTwoSquare (F x)
    simp only [he, coordinateTwoSquare, LinearIsometryEquiv.norm_map]
  have hLimit : NativeCoulombLimitOf O K basis (fun _ => S) L := by
    change (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, w 0 c i ⟨x,hx⟩ = v c i x) ∧ _
    refine ⟨fun _ c i => hReps 0 c i, fun _ _ => tendsto_const_nhds, hJV, hWeak, hJCoulomb,
      hFASD, fun _ i j => hCurv i j, hLimCurv, ?_, ?_, ?_⟩
    · intro i j
      have hh : (fun x => stageCurvature S x i j - F x i j) =ᵐ[μK] (0 : E4 → V) :=
        hF.mono fun x hx => sub_eq_zero.mpr (hx i j).symm
      change Tendsto (fun _ : ℕ => eLpNorm (fun x => stageCurvature S x i j - F x i j) 2 μK)
        atTop (𝓝 0)
      have hz : eLpNorm (0 : E4 → V) 2 μK = 0 := eLpNorm_zero
      rw [eLpNorm_congr_ae hh, hz]
      exact tendsto_const_nhds
    · have hh : (fun x => ‖stageEnergy S x - coordinateTwoSquare (F x)‖) =ᵐ[μK] fun _ => 0 :=
        hStageEnergy.mono fun x hx => by
          change ‖stageEnergy S x - coordinateTwoSquare (F x)‖ = 0
          rw [hx, sub_self, norm_zero]
      change Tendsto (fun _ : ℕ => ∫ x, ‖stageEnergy S x - coordinateTwoSquare (F x)‖ ∂μK)
        atTop (𝓝 0)
      rw [integral_congr_ae hh, integral_zero]
      exact tendsto_const_nhds
    · have hh : (fun x => ‖S.e x - coordinateTwoSquare (F x)‖) =ᵐ[μK] fun _ => 0 :=
        hRawEnergy.mono fun x hx => by
          change ‖S.e x - coordinateTwoSquare (F x)‖ = 0
          rw [hx, sub_self, norm_zero]
      change Tendsto (fun _ : ℕ => ∫ x, ‖S.e x - coordinateTwoSquare (F x)‖ ∂μK) atTop (𝓝 0)
      rw [integral_congr_ae hh, integral_zero]
      exact tendsto_const_nhds
  have hSmooth := the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window
    basis (fun _ => S) L hK Metric.isOpen_ball hOK (hOK.trans hKB) hLimit
  let Ksmall := Metric.closedBall (0 : E4) (1 / 8)
  let μW := (volume : Measure E4).restrict W
  have hμWK : μW ≤ μK := Measure.restrict_mono (hWO.trans hOK) le_rfl
  have hSmallO : Ksmall ⊆ O := Metric.closedBall_subset_ball (by norm_num)
  have hSmallW : W ⊆ Ksmall := Metric.ball_subset_closedBall
  have hA6 (i : Fin 4) : MemLp (A i) 6 μW := by
    have hRec : MemLp (fun x => recoverNativeColorValue basis (fun c => v c i) x) 6 μW := by
      unfold recoverNativeColorValue
      refine memLp_finsetSum Finset.univ fun c _ => ?_
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis c)).comp_memLp'
        ((hv c i).mono_measure (hμWK.trans hμKI))
    have hh : (fun x => recoverNativeColorValue basis (fun c => v c i) x) = AA i :=
      funext fun x => basis.sum_repr (AA i x)
    rw [hh] at hRec
    exact MemLp.ae_eq (ae_mono hμWK (hAJ.mono fun _ hx => (hx.1 i).symm)) hRec
  obtain ⟨hWeakW, hJ6, _⟩ :=
    OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows.the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
      K O K W m basis X (fun _ => S) L hK Metric.isOpen_ball hWO hOK hLimit
  have hDJ : ∀ᵐ x ∂μW, ∀ j i, derivativeRow (A i) j x = J j i x := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    exact smooth_native_rows_are_the_same_weak_rows Metric.isOpen_ball Metric.isOpen_ball
      (isCompact_closedBall _ _) hSmallW hSmallO (A i) (fun j => J j i) (hSmooth i) (hA6 i)
      (fun j => hJ6 j i) (fun φ hφ hc hs j => hWeakW.2.2 φ hφ hc hs j i) j
  let Jsm := fun j k => derivativeRow (A k) j
  let Fsm := fun x => curvatureRow (fun k => A k x) (fun j k => Jsm j k x)
  have hFsm : ∀ᵐ x ∂μW, ∀ i j, Fsm x i j = F x i j := by
    filter_upwards [hDJ] with x hx i j
    simp only [Fsm, F, Jsm, curvatureRow, hx]
  have hSame : ∀ᵐ x ∂μW, (∀ i, A i x = AA i x) ∧
      (∀ j i, Jsm j i x = JJ j i x) ∧ ∀ i j, Fsm x i j = actualAd (U x) (H i j x) := by
    filter_upwards [ae_mono hμWK hAJ, hDJ, hFsm, ae_mono hμWK hF, ae_mono hμWK hAJGauge]
      with x hx hd hs hf hg
    exact ⟨hx.1, fun j i => (hd j i).trans (hx.2 j i),
      fun i j => (hs i j).trans ((hf i j).trans (hg i j))⟩
  have hJSmooth (j i : Fin 4) : ContDiffOn ℝ ∞ (Jsm j i) O :=
    ((hSmooth i).fderiv_of_isOpen (m := ∞) Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hFSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => Fsm x i j) O :=
    ((hJSmooth i j).sub (hJSmooth j i)).add ((bracket.contDiff.comp_contDiffOn (hSmooth i)).clm_apply (hSmooth j))
  refine ⟨A, hSmooth, hSame, ?_⟩
  intro x hx
  constructor
  · have hC : (fun x => ∑ i : Fin 4, Jsm i i x) =ᵐ[μW] (fun _ => 0) := by
      filter_upwards [hDJ, ae_mono (Measure.restrict_mono hWO le_rfl) hJCoulomb] with y hd hc
      simp only [Jsm, hd]
      exact hc
    exact Measure.eqOn_open_of_ae_eq hC Metric.isOpen_ball
      (continuousOn_finsetSum _ fun i _ => ((hJSmooth i i).continuousOn).mono hWO)
      continuousOn_const hx
  · intro p
    let i := pairFirst p
    let j := pairSecond p
    let k := pairFirst (complementaryPair p)
    let l := pairSecond (complementaryPair p)
    have hC : (fun y => Fsm y i j + Fsm y k l) =ᵐ[μW] (fun _ => 0) := by
      filter_upwards [hFsm, ae_mono hμWK hFASD] with y hy hp
      exact (congrArg₂ (· + ·) (hy i j) (hy k l)).trans (hp p)
    exact Measure.eqOn_open_of_ae_eq hC Metric.isOpen_ball
      (((hFSmooth i j).continuousOn.add (hFSmooth k l).continuousOn).mono hWO)
      continuousOn_const hx


open OriginalInfinityTransitionHasItsActualConformalJacobian
  (the_actual_infinity_transition_has_its_same_conformal_jacobian)
open OriginalInfinityJacobianKeepsItsActualASDEnergy
  (the_actual_infinity_jacobian_keeps_its_same_asd_energy)

private theorem same_infinity_affine_asd (F : E4 → Fin 4 → Fin 4 → V)
    (hSkew : ∀ x i j, F x i j = -F x j i)
    (hASD : ∀ x (p : Fin 6), F x (pairFirst p) (pairSecond p) +
      F x (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0)
    (s r : ℝ) (x : E4) (hx : r • x ≠ 0) :
    let G := fun i j => ∑ k : Fin 4, ∑ l : Fin 4,
      (jacobian (r • x) k i * jacobian (r • x) l j) • F (transition (r • x)) k l
    let H := fun i j => s ^ 2 • (r ^ 2 • G i j)
    ∀ p : Fin 6, H (pairFirst p) (pairSecond p) +
      H (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0 := by
  intro G H p
  have hGram := ((the_actual_infinity_transition_has_its_same_conformal_jacobian.2.2.2.1)
    (r • x) hx).2.2.2.2.1
  have hPull := (the_actual_infinity_jacobian_keeps_its_same_asd_energy V (r • x)
    (F (transition (r • x))) hx hGram (hSkew (transition (r • x)))).2.2
    (hASD (transition (r • x))) p
  change G (pairFirst p) (pairSecond p) +
    G (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0 at hPull
  simp only [H, ← smul_add, hPull, smul_zero]

theorem the_actual_observed_countable_connection_has_its_same_smooth_infinity_patch_rows :
    ExpectedActualObservedCountableConnectionKeepsItsSamePlateauMass := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    OriginalObservedCountableConnectionHasItsSameInfinityInteriorW16.the_actual_observed_countable_connection_has_its_same_infinity_interior_w16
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
  have hW16 := hTail hn
  refine ⟨hW16, ?_⟩
  have hSupport : ∀ᵐ x ∂μ, x ∈ Ball :=
    ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet
  have hrPatch : 0 < rPatch := div_pos hRnew (by positivity)
  have hASD : ∀ᵐ x ∂μ, ∀ p : Fin 6, Hpatch (pairFirst p) (pairSecond p) x +
      Hpatch (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0 := by
    filter_upwards [hSupport] with x hx p
    have hy : ψ x ∈ outer := hClosedPatch c hc ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
    have hy₀ : ψ x ≠ 0 := by
      intro hz
      have hf : (1 / 4 : ℝ) < ‖ψ x‖ := hy.1
      rw [hz, norm_zero] at hf
      norm_num at hf
    exact same_infinity_affine_asd Fglobal
      (fun y i j => ((hExactRows y).1 i j).2) (fun y => (hExactRows y).2)
      sPatch rPatch (ψ x) (smul_ne_zero hrPatch.ne' hy₀) p
  exact same_flat_patch_has_smooth_rows basisColor tr aPatch a₄ UPatch Hpatch Fchart
    (rPatch * sPatch) Eboot Zboot Qboot Cboot₃ Cboot₆ CbootSec hTrace hDelta
    hFchart hCurvature hASD hW16

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameSmoothInfinityPatchRows

-- Keep the proof's recursion allowance for the separately appended whole-type check.
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
