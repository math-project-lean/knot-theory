import KnotHolonomy.ProofExecution20261113.EndFrameCutStabilizerPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges
import KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTrivializesItsSameFlatAxisAnnulus
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSamePhysicalEnergyDensity
import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge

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

def ExpectedActualObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge : Prop :=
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
                                                          (eLpNorm (derivativeRow (aAnn n k) j) 6 bandVolume).toReal ≤ ε))))))))) ∨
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

open KnotHolonomy.Family.SU2NormalForm (matrix_shape)
open KnotHolonomy.Dots.Development.GaugeGeometry (matrix_contDiffAt_mul_coordinates)
open EndFrameCutStabilizerPrimitive (quaternionMatrix quaternion_star_mul)
open private matrixEntry from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
open private norm_matrix_mul_le mulBoundConst mulBoundConst_pos su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private def quaternionicCoefficients : Submodule ℝ Matrix2 where
  carrier := {M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) at hA
    change B 1 1 = star (B 0 0) ∧ B 1 0 = -star (B 0 1) at hB
    change (A + B) 1 1 = star ((A + B) 0 0) ∧ (A + B) 1 0 = -star ((A + B) 0 1)
    simp only [Matrix.add_apply, star_add, neg_add_rev, hA.1, hA.2, hB.1, hB.2, add_comm, true_and]
  smul_mem' := by
    intro r M hM
    change M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) at hM
    change (r • M) 1 1 = star ((r • M) 0 0) ∧ (r • M) 1 0 = -star ((r • M) 0 1)
    simp only [Matrix.smul_apply, hM.1, hM.2, star_smul, star_trivial, smul_neg, true_and]

private theorem quaternionic_coefficients_su2 (g : SU2) :
    (g : Matrix2) ∈ quaternionicCoefficients := by
  change (g : Matrix2) 1 1 = star ((g : Matrix2) 0 0) ∧
    (g : Matrix2) 1 0 = -star ((g : Matrix2) 0 1)
  rw [matrix_shape g]
  simp

private theorem quaternionic_coefficients_shape (M : Matrix2) (hM : M ∈ quaternionicCoefficients) :
    M = quaternionMatrix (M 0 0) (M 0 1) := by
  change M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, hM.1, hM.2]

private theorem quaternionic_det_shape (a b : ℂ) :
    (quaternionMatrix a b).det = (↑(Complex.normSq a + Complex.normSq b) : ℂ) := by
  rw [Matrix.det_fin_two]
  change a * star a - b * (-star b) = (↑(Complex.normSq a + Complex.normSq b) : ℂ)
  rw [mul_neg, sub_neg_eq_add, Complex.ofReal_add]
  simp [Complex.mul_conj]

private def normalizeQuaternionic (M : Matrix2) : Matrix2 :=
  (Real.sqrt M.det.re)⁻¹ • M

private theorem normalizeQuaternionic_one : normalizeQuaternionic (1 : Matrix2) = 1 := by
  simp [normalizeQuaternionic]

private theorem normalizeQuaternionic_smul_matrix (r : ℝ) (a b : ℂ) :
    r • quaternionMatrix a b = quaternionMatrix (r • a) (r • b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.smul_apply]

private theorem normalizedQuaternionic_is_unit (M : Matrix2)
    (hQ : M ∈ quaternionicCoefficients) (hPos : 0 < M.det.re) :
    normalizeQuaternionic M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let a := M 0 0
  let b := M 0 1
  let r := (Real.sqrt M.det.re)⁻¹
  have hShape : M = quaternionMatrix a b := quaternionic_coefficients_shape M hQ
  have hDet : M.det.re = Complex.normSq a + Complex.normSq b := by
    rw [hShape, quaternionic_det_shape, Complex.ofReal_re]
  have hSq : r ^ 2 * M.det.re = 1 := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hPos.le, inv_mul_cancel₀ hPos.ne']
  have hNorm : Complex.normSq (r • a) + Complex.normSq (r • b) = 1 := by
    change Complex.normSq ((r : ℂ) * a) + Complex.normSq ((r : ℂ) * b) = 1
    rw [Complex.normSq_mul, Complex.normSq_mul, ← mul_add, Complex.normSq_ofReal, ← hDet]
    simpa only [pow_two] using hSq
  have hN : normalizeQuaternionic M = quaternionMatrix (r • a) (r • b) := by
    change r • M = _
    conv_lhs => rw [hShape]
    exact normalizeQuaternionic_smul_matrix r a b
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · rw [hN, quaternion_star_mul, hNorm]
    simp
  · rw [hN, quaternionic_det_shape, hNorm]
    simp

private theorem normalizeQuaternionic_twosided (L G : SU2) (M : Matrix2) :
    normalizeQuaternionic ((L : Matrix2) * M * (G : Matrix2)) =
      (L : Matrix2) * normalizeQuaternionic M * (G : Matrix2) := by
  unfold normalizeQuaternionic
  have hL : (L : Matrix2).det = 1 := L.property.2
  have hG : (G : Matrix2).det = 1 := G.property.2
  rw [Matrix.det_mul, Matrix.det_mul, hL, hG, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul]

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


/-- Use the closure of a thinner annulus as the set on which the ambient
partition sums to one. All original chart and frame restrictions then remain valid. -/
private theorem annulus_compact_buffer (inner outer : ℝ)
    (hInner : 0 < inner) (hInner' : inner < 1 / 2) (hOuter : 1 < outer) :
    ∃ (a b : ℝ), inner < a ∧ a < 1 / 2 ∧ 1 < b ∧ b < outer ∧
      IsCompact {x : E4 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
  let a := (inner + 1 / 2) / 2
  let b := (1 + outer) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  refine ⟨a, b, by dsimp [a]; linarith, by dsimp [a]; linarith,
    by dsimp [b]; linarith, by dsimp [b]; linarith, ?_⟩
  have hClosed : IsClosed {x : E4 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : E4) b).of_isClosed_subset hClosed
    (fun x hx => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2))

private theorem rotated_patch_weights
    {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (D : ι → Set E4) (hD : ∀ c, IsOpen (D c))
    (K : Set E4) (hK : IsClosed K)
    (hInv : ∀ d, MapsTo (O d) K K)
    (hCover : ∀ x ∈ K, ∃ c, x ∈ D c) :
    ∃ p : Γ × ι → E4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (p i) ∧ (∀ x, 0 ≤ p i x) ∧
        tsupport (p i) ⊆ (O i.1⁻¹) ⁻¹' D i.2) ∧
      (∀ x ∈ K, ∑ i, p i x = 1) ∧
      ∀ (d : Γ) (i : Γ × ι) x, p (d * i.1, i.2) (O d x) = p i x := by
  classical
  have hCov : K ⊆ ⋃ c, D c := fun x hx => mem_iUnion.2 (hCover x hx)
  obtain ⟨ρ, hSub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E4)) hK D hD hCov
  let q : ℝ := (Fintype.card Γ : ℝ)⁻¹
  let p (i : Γ × ι) (x : E4) := q * ρ i.2 (O i.1⁻¹ x)
  have hPos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hq : 0 < q := inv_pos.2 hPos
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    have hρ : ContDiff ℝ ∞ (ρ i.2) := contMDiff_iff_contDiff.mp (ρ i.2).contMDiff
    have hL : ContDiff ℝ ∞ (O i.1⁻¹ : E4 → E4) :=
      (O i.1⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    refine ⟨contDiff_const.mul (hρ.comp hL), fun x => mul_nonneg hq.le (ρ.nonneg _ _), ?_⟩
    have hSupp : Function.support (p i) ⊆ (O i.1⁻¹) ⁻¹' tsupport (ρ i.2) := by
      intro x hx
      apply subset_tsupport (ρ i.2)
      exact fun hz => hx (by simp [p, hz])
    exact (closure_minimal hSupp (isClosed_closure.preimage (O i.1⁻¹).continuous)).trans
      (preimage_mono (hSub i.2))
  · intro x hx
    have hSum (d : Γ) : ∑ i : ι, ρ i (O d⁻¹ x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (hInv d⁻¹ hx)
    calc
      _ = ∑ d : Γ, q * ∑ i : ι, ρ i (O d⁻¹ x) := by
        rw [Fintype.sum_prod_type]
        simp only [p, Finset.mul_sum]
      _ = _ := by simp [hSum, q]
  · intro d i x
    have h := hO (d * i.1)⁻¹ d x
    rw [show (d * i.1)⁻¹ * d = i.1⁻¹ by group] at h
    exact congrArg (fun y : E4 => q * ρ i.2 y) h.symm

private theorem rotation_weighted_su2_average
    {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hτ : ∀ d e, τ (d * e) = τ d * τ e)
    (A : Set E4) (hA : IsOpen A) (hInv : ∀ d, MapsTo (O d) A A)
    (D : ι → Set E4) (hD : ∀ c, IsOpen (D c))
    (p : Γ × ι → E4 → ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i) ∧ (∀ x, 0 ≤ p i x) ∧
      tsupport (p i) ⊆ (O i.1⁻¹) ⁻¹' D i.2)
    (hP : ∀ (d : Γ) (i : Γ × ι) x, p (d * i.1, i.2) (O d x) = p i x)
    (g : ι → E4 → SU2)
    (hg : ∀ c, ContDiffOn ℝ ∞ (fun x => (g c x : Matrix2)) (A ∩ D c)) :
    let G := fun (i : Γ × ι) (x : E4) => τ i.1 * g i.2 (O i.1⁻¹ x) * (τ i.1)⁻¹
    let S := fun x => ∑ i : Γ × ι, p i x • (G i x : Matrix2)
    ContDiffOn ℝ ∞ S A ∧ (∀ x, S x ∈ quaternionicCoefficients) ∧
    ∀ d x, S (O d x) = (τ d : Matrix2) * S x * ((τ d)⁻¹ : SU2).val := by
  classical
  intro G S
  have hSmooth (i : Γ × ι) : ContDiffOn ℝ ∞ (fun x => p i x • (G i x : Matrix2)) A := by
    intro x hxA
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : x ∈ tsupport (p i)
    · have hpoint : O i.1⁻¹ x ∈ A ∩ D i.2 := ⟨hInv _ hxA, (hp i).2.2 hx⟩
      have hL : ContDiff ℝ ∞ (O i.1⁻¹ : E4 → E4) :=
        (O i.1⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      have hG : ContDiffAt ℝ ∞ (fun y => (g i.2 (O i.1⁻¹ y) : Matrix2)) x :=
        ((hg i.2).contDiffAt ((hA.inter (hD i.2)).mem_nhds hpoint)).comp x hL.contDiffAt
      exact (hp i).1.contDiffAt.smul
        (matrix_contDiffAt_mul_coordinates (matrix_contDiffAt_mul_coordinates contDiffAt_const hG)
          contDiffAt_const)
    · have hz : ∀ᶠ y in 𝓝 x, p i y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        by_contra h
        exact hy (subset_tsupport (p i) h)
      have hConst : ContDiffAt ℝ ∞ (fun _ : E4 => (0 : Matrix2)) x := contDiffAt_const
      apply hConst.congr_of_eventuallyEq
      exact hz.mono fun y hy => by simp [hy]
  have hQuaternion (x : E4) : S x ∈ quaternionicCoefficients := by
    exact quaternionicCoefficients.sum_mem (fun i _ =>
      quaternionicCoefficients.smul_mem _ (quaternionic_coefficients_su2 (G i x)))
  refine ⟨ContDiffOn.sum (s := Finset.univ) (fun i _ => hSmooth i), hQuaternion, ?_⟩
  intro d x
  let e : Γ × ι ≃ Γ × ι := (Equiv.mulLeft d).prodCongr (Equiv.refl ι)
  have hG (i : Γ × ι) : G (e i) (O d x) = τ d * G i x * (τ d)⁻¹ := by
    change τ (d * i.1) * g i.2 (O (d * i.1)⁻¹ (O d x)) * (τ (d * i.1))⁻¹ = _
    rw [← hO, show (d * i.1)⁻¹ * d = i.1⁻¹ by group, hτ]
    simp [G, _root_.mul_inv_rev, mul_assoc]
  have hP' (i : Γ × ι) : p (e i) (O d x) = p i x := hP d i x
  calc
    S (O d x) = ∑ i : Γ × ι, p (e i) (O d x) • (G (e i) (O d x) : Matrix2) := by
      exact (Equiv.sum_comp e (fun i => p i (O d x) • (G i (O d x) : Matrix2))).symm
    _ = _ := by
      simp only [hP', hG, S, Finset.mul_sum,
        Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
      rfl

private theorem normalized_average_stays_near_local_unit
    {ι : Type} [Fintype ι] (w : ι → ℝ) (g : ι → SU2) (q : SU2) (δ : ℝ)
    (hNonneg : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1)
    (hClose : ∀ i, w i ≠ 0 → ‖(g i : Matrix2) * ((q⁻¹ : SU2) : Matrix2) - 1‖ ≤ δ) :
    ‖(∑ i, w i • (g i : Matrix2)) * ((q⁻¹ : SU2) : Matrix2) - 1‖ ≤ δ := by
  have hEq : (∑ i, w i • (g i : Matrix2)) * ((q⁻¹ : SU2) : Matrix2) - 1 =
      ∑ i, w i • ((g i : Matrix2) * ((q⁻¹ : SU2) : Matrix2) - 1) := by
    simp only [Finset.sum_mul, Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hSum, one_smul]
  rw [hEq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * δ := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : w i = 0
      · simp [hi]
      · rw [norm_smul, Real.norm_of_nonneg (hNonneg i)]
        exact mul_le_mul_of_nonneg_left (hClose i hi) (hNonneg i)
    _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]


private theorem frame_correction_transition
    {G : Type*} [Group G] (t S T u v : G) :
    (t * (T⁻¹ * v) * t⁻¹) * (S⁻¹ * u)⁻¹ =
      t * T⁻¹ * (v * t⁻¹ * u⁻¹) * S := by
  group

private theorem frame_correction_limit
    {G : Type*} [Group G] (t S T l : G) (h : l * S = T * t⁻¹) :
    t * T⁻¹ * l * S = 1 := by
  rw [mul_assoc (t * T⁻¹) l S, h]
  group

private theorem frame_correction_norm (t S T u v l : SU2)
    (h : l * S = T * t⁻¹) :
    ‖(((t * (T⁻¹ * v) * t⁻¹) * (S⁻¹ * u)⁻¹ : SU2) : Matrix2) - 1‖ ≤
      mulBoundConst ^ 2 * ‖((v * t⁻¹ * u⁻¹ : SU2) : Matrix2) - (l : Matrix2)‖ := by
  let L := t * T⁻¹
  let q := v * t⁻¹ * u⁻¹
  have h1 : (L : Matrix2) * (l : Matrix2) * (S : Matrix2) = 1 :=
    congrArg (fun x : SU2 => (x : Matrix2)) (frame_correction_limit t S T l h)
  rw [frame_correction_transition]
  change ‖(L : Matrix2) * (q : Matrix2) * (S : Matrix2) - 1‖ ≤ _
  rw [← h1, ← sub_mul, ← mul_sub]
  let D := (q : Matrix2) - (l : Matrix2)
  have hL : ‖(L : Matrix2) * D‖ ≤ mulBoundConst * ‖D‖ := by
    calc
      _ ≤ mulBoundConst * ‖(L : Matrix2)‖ * ‖D‖ := norm_matrix_mul_le _ _
      _ ≤ mulBoundConst * ‖D‖ := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (su2_norm_le_one L) mulBoundConst_pos.le) (norm_nonneg _)
  calc
    ‖(L : Matrix2) * D * (S : Matrix2)‖ ≤
        mulBoundConst * ‖(L : Matrix2) * D‖ * ‖(S : Matrix2)‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * ‖(L : Matrix2) * D‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (su2_norm_le_one S)
        (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
    _ ≤ mulBoundConst * (mulBoundConst * ‖D‖) := mul_le_mul_of_nonneg_left hL mulBoundConst_pos.le
    _ = _ := by ring

private theorem corrected_piece_is_smooth {D : Set E4} (hD : IsOpen D)
    (u F : E4 → SU2) (hu : ContDiffOn ℝ ∞ (fun x => (u x : Matrix2)) D)
    (hF : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, F y = F x) :
    ContDiffOn ℝ ∞ (fun x => ((F x)⁻¹ * u x : SU2).val) D := by
  intro x hx
  have hAt := hu.contDiffAt (hD.mem_nhds hx)
  have hc : ContDiffAt ℝ ∞ (fun y => ((F x)⁻¹ * u y : SU2).val) x :=
    matrix_contDiffAt_mul_coordinates contDiffAt_const hAt
  exact (hc.congr_of_eventuallyEq ((hF x hx).mono fun y hy => by rw [hy])).contDiffWithinAt

private theorem normalized_average_gives_its_actual_equivariant_gauge
    {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hτ : ∀ d e, τ (d * e) = τ d * τ e)
    (A : Set E4) (hA : IsOpen A) (hInv : ∀ d, MapsTo (O d) A A)
    (D : ι → Set E4) (hD : ∀ c, IsOpen (D c))
    (hCover : ∀ x ∈ A, ∃ c, x ∈ D c)
    (p : Γ × ι → E4 → ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i) ∧ (∀ x, 0 ≤ p i x) ∧
      tsupport (p i) ⊆ (O i.1⁻¹) ⁻¹' D i.2)
    (hSum : ∀ x ∈ A, ∑ i, p i x = 1)
    (hP : ∀ (d : Γ) (i : Γ × ι) x, p (d * i.1, i.2) (O d x) = p i x)
    (g : ι → E4 → SU2) (hg : ∀ c, ContDiffOn ℝ ∞ (fun x => (g c x : Matrix2)) (A ∩ D c))
    (δ : ℝ) (hδ : ∀ M : Matrix2, ‖M - 1‖ < δ → 0 < M.det.re)
    (κ : ℝ) (hκ : κ < δ)
    (hClose : ∀ c, ∀ x ∈ A ∩ D c, ∀ i : Γ × ι, p i x ≠ 0 →
      ‖((τ i.1 * g i.2 (O i.1⁻¹ x) * (τ i.1)⁻¹ * (g c x)⁻¹ : SU2) : Matrix2) - 1‖ ≤ κ) :
    let G := fun (i : Γ × ι) x => τ i.1 * g i.2 (O i.1⁻¹ x) * (τ i.1)⁻¹
    let S := fun x => ∑ i : Γ × ι, p i x • (G i x : Matrix2)
    ∃ u : E4 → SU2,
      ContDiffOn ℝ ∞ (fun x => (u x : Matrix2)) A ∧
      (∀ x ∈ A, (u x : Matrix2) = normalizeQuaternionic (S x)) ∧
      (∀ c, ∀ x ∈ A ∩ D c, (u x * (g c x)⁻¹ : SU2).val =
        normalizeQuaternionic (S x * ((g c x)⁻¹ : SU2).val)) ∧
      ∀ d x, x ∈ A → u (O d x) = τ d * u x * (τ d)⁻¹ := by
  classical
  intro G S
  obtain ⟨hSmooth, hQ, hEq⟩ := rotation_weighted_su2_average O τ hO hτ A hA hInv D hD p hp hP g hg
  have hPos (x : E4) (hx : x ∈ A) : 0 < (S x).det.re := by
    obtain ⟨c, hc⟩ := hCover x hx
    have hNear := normalized_average_stays_near_local_unit (fun i => p i x) (fun i => G i x)
      (g c x) κ (fun i => (hp i).2.1 x) (hSum x hx) (hClose c x ⟨hx, hc⟩)
    have hPositive := hδ _ (hNear.trans_lt hκ)
    have hDet : ((g c x)⁻¹ : SU2).val.det = 1 := ((g c x)⁻¹ : SU2).property.2
    simpa only [Matrix.det_mul, hDet, mul_one] using hPositive
  let u (x : E4) : SU2 := if hx : x ∈ A then
    ⟨normalizeQuaternionic (S x), normalizedQuaternionic_is_unit _ (hQ x) (hPos x hx)⟩ else 1
  have hValue (x : E4) (hx : x ∈ A) : (u x : Matrix2) = normalizeQuaternionic (S x) := by
    simp only [u, dite_eq_left hx]
  refine ⟨u, ?_, hValue, ?_, ?_⟩
  · intro x hx
    have hNorm := (normalizeQuaternionic_smooth_at (S x) (hPos x hx)).comp x (hSmooth.contDiffAt (hA.mem_nhds hx))
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ A := hA.mem_nhds hx
    exact (hNorm.congr_of_eventuallyEq (hNear.mono fun y hy => hValue y hy)).contDiffWithinAt
  · intro c x hx
    change (u x : Matrix2) * ((g c x)⁻¹ : SU2).val = _
    rw [hValue x hx.1]
    simpa only [Submonoid.coe_one, one_mul] using
      (normalizeQuaternionic_twosided (1 : SU2) ((g c x)⁻¹) (S x)).symm
  · intro d x hx
    apply Subtype.ext
    change (u (O d x) : Matrix2) = (τ d : Matrix2) * (u x : Matrix2) * ((τ d)⁻¹ : SU2).val
    have hRot : S (O d x) = (τ d : Matrix2) * S x * ((τ d)⁻¹ : SU2).val := hEq d x
    rw [hValue _ (hInv d hx), hValue _ hx, hRot]
    exact normalizeQuaternionic_twosided (τ d) (τ d)⁻¹ (S x)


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
private theorem assemble_same_frames_average
    {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hτOne : τ 1 = 1) (hτ : ∀ d e, τ (d * e) = τ d * τ e)
    (A K : Set E4) (hA : IsOpen A) (hK : IsClosed K)
    (hAK : A ⊆ K) (hAInv : ∀ d, MapsTo (O d) A A) (hKInv : ∀ d, MapsTo (O d) K K)
    (s : ℝ) (hs : 0 < s) (c : ι → E4) (W : Set E4) (hW : IsOpen W)
    (hCover : ∀ y ∈ K, ∃ i, y ∈ (fun x : E4 => c i + s • x) '' W)
    (F : ι → E4 → SU2) (l : Γ → ι → ι → SU2) (U : ℕ → ι → E4 → SU2) (N₀ : ℕ)
    (hFrame : ∀ i y, y ∈ A → y ∈ (fun x : E4 => c i + s • x) '' W →
      ∀ᶠ z in 𝓝 y, F i z = F i y)
    (hFrameDeck : ∀ d i j y, y ∈ A → y ∈ (fun x : E4 => c i + s • x) '' W →
      O d y ∈ (fun x : E4 => c j + s • x) '' W →
      l d i j * F i y = F j (O d y) * τ d)
    (hU : ∀ n, N₀ ≤ n → ∀ i, ContDiffOn ℝ ∞ (fun x => (U n i x : Matrix2)) W)
    (hOverlapValue : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (d : Γ) (i j : ι) x, x ∈ W →
      annularChartPoint s (c j) (O d (c i + s • x)) ∈ W →
      ‖(U n j (annularChartPoint s (c j) (O d (c i + s • x))) * τ d * (U n i x)⁻¹ : SU2).val -
        (l d i j : Matrix2)‖ ≤ ε) :
    let D := fun i => A ∩ (fun x : E4 => c i + s • x) '' W
    let g := fun n i y => (F i y)⁻¹ * U n i (annularChartPoint s (c i) y)
    let piece := fun n (i : Γ × ι) y => τ i.1 * g n i.2 (O i.1⁻¹ y) * (τ i.1)⁻¹
    ∃ (N : ℕ) (p : Γ × ι → E4 → ℝ) (u : ℕ → E4 → SU2),
      N₀ ≤ N ∧
      (∀ i, ContDiff ℝ ∞ (p i) ∧ (∀ x, 0 ≤ p i x) ∧
        tsupport (p i) ⊆ (O i.1⁻¹) ⁻¹' ((fun x : E4 => c i.2 + s • x) '' W)) ∧
      (∀ x ∈ K, ∑ i, p i x = 1) ∧
      ∀ n, N ≤ n →
        ContDiffOn ℝ ∞ (fun x => (u n x : Matrix2)) A ∧
        (∀ d x, x ∈ A → u n (O d x) = τ d * u n x * (τ d)⁻¹) ∧
        ∀ i, ∀ x ∈ D i, let S := ∑ j : Γ × ι, p j x • (piece n j x : Matrix2)
          let M := S * ((g n i x)⁻¹ : SU2).val
          M ∈ quaternionicCoefficients ∧ 0 < M.det.re ∧
            (u n x * (g n i x)⁻¹ : SU2).val = normalizeQuaternionic M := by
  classical
  intro D g piece
  let images := fun i => (fun x : E4 => c i + s • x) '' W
  have hImages (i : ι) : IsOpen (images i) := by
    simpa only [univ_inter] using annularCharts_open hs (c i) hW isOpen_univ
  obtain ⟨p, hp, hSum, hWeightEq⟩ := rotated_patch_weights O hO images hImages K hK hKInv hCover
  obtain ⟨δ, hδ, hDet⟩ := determinant_positive_near_unit
  let ε := δ / (2 * (mulBoundConst^2))
  have hε : 0 < ε := div_pos hδ (mul_pos zero_lt_two (pow_pos mulBoundConst_pos _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hOverlapValue ε hε)
  have hCoverA : ∀ x ∈ A, ∃ c, x ∈ images c := fun x hx => hCover x (hAK hx)
  let H n := ∀ i, ContDiffOn ℝ ∞ (fun x => (g n i x : Matrix2)) (D i)
  have hD (i : ι) : IsOpen (D i) := hA.inter (hImages i)
  have hG (n : ℕ) (hn : N₀ ≤ n) : H n := by
    intro i
    apply corrected_piece_is_smooth (hD i)
    · exact (hU n hn i).comp (annularChartPoint_smooth s (c i)).contDiffOn
        (fun y hy => annularChartPoint_inside hs (c i) y W hy.2)
    · exact fun y hy => hFrame i y hy.1 hy.2
  have hClose (n : ℕ) (hn : N ≤ n) (i : ι) (y : E4) (hyD : y ∈ D i)
      (j : Γ × ι) (hj : p j y ≠ 0) :
      ‖(piece n j y * (g n i y)⁻¹ : SU2).val - 1‖ ≤ δ / 2 := by
    have hjImage : O j.1⁻¹ y ∈ images j.2 := (hp j).2.2 (subset_tsupport (p j) hj)
    have hyChart := annularChartPoint_inside hs (c i) y W hyD.2
    have hjChart := annularChartPoint_inside hs (c j.2) (O j.1⁻¹ y) W hjImage
    have he := annularChartPoint_right hs (c i) y
    have hInput := hN n hn j.1⁻¹ i j.2 (annularChartPoint s (c i) y) hyChart (by rwa [he])
    rw [he, annularLift_inverse τ hτOne hτ] at hInput
    have hFrameIn := hFrameDeck j.1⁻¹ i j.2 y hyD.1 hyD.2 hjImage
    rw [annularLift_inverse τ hτOne hτ] at hFrameIn
    have hComp := frame_correction_norm (τ j.1) (F i y) (F j.2 (O j.1⁻¹ y))
      (U n i (annularChartPoint s (c i) y))
      (U n j.2 (annularChartPoint s (c j.2) (O j.1⁻¹ y))) (l j.1⁻¹ i j.2) hFrameIn
    refine hComp.trans (le_trans (mul_le_mul_of_nonneg_left hInput (sq_nonneg _)) ?_)
    change mulBoundConst^2 * (δ / (2 * mulBoundConst^2)) ≤ δ / 2
    have hC : mulBoundConst ≠ 0 := mulBoundConst_pos.ne'
    rw [← mul_div_assoc]
    apply le_of_eq
    apply (div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero _ hC)) two_ne_zero).2
    ring
  have hStage (n : ℕ) (hn : max N₀ N ≤ n) :
      ∃ u : E4 → SU2,
        ContDiffOn ℝ ∞ (fun x => (u x : Matrix2)) A ∧
        (∀ d x, x ∈ A → u (O d x) = τ d * u x * (τ d)⁻¹) ∧
        ∀ i, ∀ x ∈ D i,
          let S := ∑ j : Γ × ι, p j x • (piece n j x : Matrix2)
          let M := S * ((g n i x)⁻¹ : SU2).val
          M ∈ quaternionicCoefficients ∧ 0 < M.det.re ∧
            (u x * (g n i x)⁻¹ : SU2).val = normalizeQuaternionic M := by
    obtain ⟨v, hv, _, hCorrect, hDeck⟩ :=
      normalized_average_gives_its_actual_equivariant_gauge O τ hO hτ A hA hAInv
        images hImages hCoverA p hp (fun x hx => hSum x (hAK hx)) hWeightEq
        (g n) (hG n ((le_max_left _ _).trans hn)) δ hDet (δ / 2) (by linarith)
        (hClose n ((le_max_right _ _).trans hn))
    refine ⟨v, hv, hDeck, ?_⟩
    intro i x hx
    dsimp only
    have hWeights := hSum x (hAK hx.1)
    have hNclose := normalized_average_stays_near_local_unit (fun j => p j x)
      (fun j => piece n j x) (g n i x) (δ / 2) (fun j => (hp j).2.1 x)
      hWeights (hClose n ((le_max_right _ _).trans hn) i x hx)
    have hPos := hDet _ (hNclose.trans_lt (by linarith))
    refine ⟨?_, hPos, hCorrect i x hx⟩
    rw [Finset.sum_mul]
    simp only [Matrix.smul_mul]
    exact quaternionicCoefficients.sum_mem (fun j _ => quaternionicCoefficients.smul_mem _
      (quaternionic_coefficients_su2 (piece n j x * (g n i x)⁻¹)))
  let u (n : ℕ) : E4 → SU2 := if h : max N₀ N ≤ n then (hStage n h).choose else fun _ => 1
  refine ⟨max N₀ N, p, u, le_max_left _ _, hp, hSum, ?_⟩
  intro n hn
  simpa only [u, dite_eq_left hn] using (hStage n hn).choose_spec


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
open private classical_overlap_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSamePhysicalEnergyDensity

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


open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (skewPart skewTracePart)

private theorem annularProjection_scalar (r : ℝ) :
    actualProject (r • (1 : Matrix2)) = 0 := by
  apply actualRead_injective
  rw [read_actualProject, map_zero]
  simp [skewTracePart, skewPart, star_smul, star_trivial]

private theorem quaternionic_mul_own_adjoint (M : Matrix2) (hM : M ∈ quaternionicCoefficients) :
    M * Mᴴ = M.det.re • (1 : Matrix2) := by
  obtain ⟨a,b,hShape⟩ : ∃ a b, M = quaternionMatrix a b :=
    ⟨M 0 0, M 0 1, quaternionic_coefficients_shape M hM⟩
  rw [hShape, quaternionic_det_shape, Complex.ofReal_re]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.real_smul] <;>
    ring

private theorem gaugeRow_contains_only_relative_jets
    (W : Set E4) (hW : IsOpen W) (q : E4 → SU2) (R : E4 → Matrix2) (B : Fin 4 → E4 → V)
    (hR : ContDiffOn ℝ ∞ R W)
    (hData : ∀ x ∈ W, R x ∈ quaternionicCoefficients ∧
      0 < (R x).det.re ∧ (q x : Matrix2) = normalizeQuaternionic (R x)) :
    ∀ x ∈ W, ∀ k, annularGaugeConnection q B k x =
      (R x).det.re⁻¹ • actualProject
        ((R x * matrixRead (B k x) - derivativeRow R k x) * (R x)ᴴ) := by
  intro x hx k
  obtain ⟨hQuaternion, hPos, hValue⟩ := hData x hx
  let U := fun y => (q y : Matrix2)
  let scaleNorm := fun y : E4 => (Real.sqrt (R y).det.re)⁻¹
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
  have hDataEq : U =ᶠ[𝓝 x] fun y => scaleNorm y • R y :=
    hNear.mono fun y hy => (hData y hy).2.2
  have hScalar : DifferentiableAt ℝ scaleNorm x := by
    have h := (Real.contDiffAt_sqrt hPos.ne').comp x
      (real_det_smooth.contDiffAt.comp x (hR.contDiffAt (hW.mem_nhds hx)))
    exact (h.inv (Real.sqrt_pos.2 hPos).ne').differentiableAt (by simp)
  have hDR : DifferentiableAt ℝ R x := (hR.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hD : derivativeRow U k x = derivativeRow scaleNorm k x • R x + scaleNorm x • derivativeRow R k x := by
    unfold derivativeRow
    have hEq : fderiv ℝ U x = fderiv ℝ (fun y => scaleNorm y • R y) x :=
      hDataEq.fderiv_eq (𝕜 := ℝ)
    have he := congrArg (fun f : E4 →L[ℝ] Matrix2 => f (S4StereographicMetric.basis k))
      (hEq.trans (fderiv_fun_smul hScalar hDR))
    exact he.trans (add_comm _ _)
  have hConj : (U x)ᴴ = scaleNorm x • (R x)ᴴ := by
    change ((q x : Matrix2)ᴴ) = _
    rw [hValue]
    simp [normalizeQuaternionic, scaleNorm, Matrix.conjTranspose_smul]
  have hG : annularGaugeRow q B k x =
      (scaleNorm x)^2 • ((R x * matrixRead (B k x) - derivativeRow R k x) * (R x)ᴴ) -
        ((scaleNorm x * derivativeRow scaleNorm k x) * (R x).det.re) • (1 : Matrix2) := by
    change ((U x * matrixRead (B k x) - derivativeRow U k x) * (U x)ᴴ) = _
    rw [hD, hConj]
    change ((↑(q x) * matrixRead (B k x) - (derivativeRow scaleNorm k x • R x + scaleNorm x • derivativeRow R k x)) *
      (scaleNorm x • (R x)ᴴ)) = _
    rw [hValue]
    change (((scaleNorm x • R x) * matrixRead (B k x) -
      (derivativeRow scaleNorm k x • R x + scaleNorm x • derivativeRow R k x)) * (scaleNorm x • (R x)ᴴ)) = _
    simp only [sub_mul, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      quaternionic_mul_own_adjoint _ hQuaternion, pow_two, smul_sub, mul_assoc]
    abel
  have hSq : (scaleNorm x)^2 = (R x).det.re⁻¹ := by
    dsimp only [scaleNorm]
    rw [inv_pow, Real.sq_sqrt hPos.le]
  change actualProject (annularGaugeRow q B k x) = _
  rw [hG, map_sub, map_smul, annularProjection_scalar, sub_zero, hSq]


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

private theorem actual_relative_connection_rows_are_small
    {D K : Set E4} (hD : IsOpen D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (q : ℕ → E4 → SU2) (R : ℕ → E4 → Matrix2)
    (B : ℕ → Fin 4 → E4 → V)
    (hR : AnnularFirstRows D K R)
    (hRd : ∀ k, AnnularFirstRows D K (fun n => derivativeRow (R n) k))
    (hSRd : ∀ k, SmallUniform K (fun n => derivativeRow (R n) k))
    (hB : ∀ k, AnnularFirstRows D K (fun n => B n k))
    (hSB : ∀ k, SmallUniform K (fun n => B n k))
    (hClose : SmallUniform K (fun n x => R n x - 1))
    (hData : ∀ᶠ n in atTop, ∀ x ∈ D, R n x ∈ quaternionicCoefficients ∧
      0 < (R n x).det.re ∧ (q n x : Matrix2) = normalizeQuaternionic (R n x)) :
    (∀ k, SmallUniform K (fun n => annularGaugeConnection (q n) (B n) k)) ∧
    ∀ j k, SmallL6 (volume.restrict K)
      (fun n => derivativeRow (annularGaugeConnection (q n) (B n) k) j) := by
  let val := fun k n x => actualRead (B n k x)
  let adj := fun n x => (R n x)ᴴ
  let rational := fun n x => ((R n x).det.re)⁻¹
  let rowVal := fun k n x => actualProject ((R n x * val k n x - derivativeRow (R n) k x) * adj n x)
  let out := fun k n x => rational n x • rowVal k n x
  have hVal (k : Fin 4) : AnnularFirstRows D K (val k) := (hB k).linear hD hK hKD actualRead
  have hAdj : AnnularFirstRows D K adj := hR.linear hD hK hKD realStar
  have hProd (k : Fin 4) : AnnularFirstRows D K (fun n x => R n x * val k n x) := by
    have he : (fun n x => annularMatrixMul (R n x) (val k n x)) =
        (fun n x => R n x * val k n x) := funext fun n => funext fun x => annularMatrixMul_apply _ _
    exact he ▸ hR.bilinear hD hK hKD annularMatrixMul (hVal k)
  have hV (k : Fin 4) : AnnularFirstRows D K (rowVal k) := by
    have hDiff := (hProd k).sub hD hK hKD (hRd k)
    have he : (fun n x => actualProject (annularMatrixMul
        (R n x * val k n x - derivativeRow (R n) k x) (adj n x))) = rowVal k :=
      funext fun n => funext fun x => congrArg actualProject (annularMatrixMul_apply _ _)
    exact he ▸ (hDiff.bilinear hD hK hKD annularMatrixMul hAdj).linear hD hK hKD actualProject
  have hSV (k : Fin 4) : SmallUniform K (rowVal k) := by
    have hsv : SmallUniform K (val k) := (hSB k).linear actualRead
    have hsp : SmallUniform K (fun n x => R n x * val k n x) := by
      have he : (fun n x => annularMatrixMul (R n x) (val k n x)) =
          (fun n x => R n x * val k n x) := funext fun n => funext fun x => annularMatrixMul_apply _ _
      exact he ▸ SmallUniform.bilinear_left_bound annularMatrixMul hR.bounded hsv
    have he : (fun n x => actualProject (annularMatrixMul
        (R n x * val k n x - derivativeRow (R n) k x) (adj n x))) = rowVal k :=
      funext fun n => funext fun x => congrArg actualProject (annularMatrixMul_apply _ _)
    exact he ▸ (SmallUniform.bilinear_right_bound annularMatrixMul
      (hsp.sub (hSRd k)) hAdj.bounded).linear actualProject
  have hEntry (a b : Fin 2) := hR.linear hD hK hKD (matrixEntry a b)
  have hDet : AnnularFirstRows D K (fun n x => (R n x).det.re) := by
    let M := ContinuousLinearMap.mul ℝ ℂ
    have p := (hEntry 0 0).bilinear hD hK hKD M (hEntry 1 1)
    have q := (hEntry 0 1).bilinear hD hK hKD M (hEntry 1 0)
    have he : (fun n x => Complex.reCLM (M (matrixEntry 0 0 (R n x)) (matrixEntry 1 1 (R n x)) -
        M (matrixEntry 0 1 (R n x)) (matrixEntry 1 0 (R n x)))) =
        (fun n x => (R n x).det.re) := by
      funext n x
      rw [Matrix.det_fin_two]
      rfl
    exact he ▸ (p.sub hD hK hKD q).linear hD hK hKD Complex.reCLM
  have hNear : {M : Matrix2 | (1/2 : ℝ) < M.det.re} ∈ 𝓝 (1 : Matrix2) := by
    exact (isOpen_lt continuous_const real_det_smooth.continuous).mem_nhds (by norm_num)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hLower : ∀ᶠ n in atTop, ∀ x ∈ K, (1/2 : ℝ) ≤ |(R n x).det.re| := by
    filter_upwards [hClose (ε/2) (half_pos hε)] with n hn
    intro x hx
    have h := hBall (show R n x ∈ Metric.ball (1 : Matrix2) ε from
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hn x hx).trans_lt (half_lt_self hε)))
    exact h.le.trans (le_abs_self _)
  have hInv : AnnularFirstRows D K rational :=
    hDet.inv_scalar hD hK hKD (hData.mono fun _ hn y hy => (hn y hy).2.1.ne')
      (1/2) (by norm_num) hLower
  have hOut (k : Fin 4) : AnnularFirstRows D K (out k) :=
    hInv.bilinear hD hK hKD ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)) (hV k)
  have hSOut (k : Fin 4) : SmallUniform K (out k) :=
    SmallUniform.bilinear_left_bound ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)) hInv.bounded (hSV k)
  have he (k : Fin 4) : ∀ᶠ n in atTop, EqOn (annularGaugeConnection (q n) (B n) k) (out k n) D := by
    filter_upwards [hR.smooth,hData] with n hRn hn
    intro x hx
    exact (gaugeRow_contains_only_relative_jets D hD (q n) (R n) (B n) hRn hn x hx k).trans
      (by simp only [out, rowVal, val, actualRead_eq, rational, adj])
  constructor
  · intro k ε hε
    filter_upwards [he k, hSOut k ε hε] with n hn hSmall
    exact fun x hx => (congrArg norm (hn (hKD hx))).trans_le (hSmall x hx)
  · intro j k
    apply smallL6_congr _ ((hOut k).small_rows j)
    filter_upwards [he k] with n hn
    filter_upwards [ae_restrict_mem hK] with x hx
    have hN : ∀ᶠ y in 𝓝 x, y ∈ D := hD.mem_nhds (hKD hx)
    exact (derivativeRow_eventuallyEq (hN.mono fun y hy => hn hy) j).symm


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

private theorem constant_bimultiplication_derivative
    (a b : Matrix2) (f : E4 → Matrix2) (y : E4) (k : Fin 4)
    (hf : DifferentiableAt ℝ f y) :
    derivativeRow (fun z => a * f z * b) k y = a * derivativeRow f k y * b := by
  have hA : DifferentiableAt ℝ (fun _ : E4 => a) y := differentiableAt_const _
  have hB : DifferentiableAt ℝ (fun _ : E4 => b) y := differentiableAt_const _
  have hProd := matrix_differentiableAt_mul hA hf
  have ha := matrix_fderiv_mul_apply hA hf (u := S4StereographicMetric.basis k)
  have hb := matrix_fderiv_mul_apply hProd hB (u := S4StereographicMetric.basis k)
  unfold derivativeRow
  rw [hb]
  change (fderiv ℝ (fun z => a * f z) y) (S4StereographicMetric.basis k) * b +
    (a * f y) * (fderiv ℝ (fun _ : E4 => b) y) (S4StereographicMetric.basis k) = _
  have hc := congrArg (fun M : Matrix2 => M * b) ha
  calc
    _ = (((fderiv ℝ (fun _ : E4 => a) y) (S4StereographicMetric.basis k)) * f y +
        a * ((fderiv ℝ f y) (S4StereographicMetric.basis k))) * b +
        a * f y * ((fderiv ℝ (fun _ : E4 => b) y) (S4StereographicMetric.basis k)) :=
      congrArg (fun M : Matrix2 => M + _) hc
    _ = _ := by simp; rfl

private theorem corrected_transition_ordered_jets
    (s : ℝ) (c : E4) (D W : Set E4) (hD : IsOpen D) (hW : IsOpen W)
    (hDW : MapsTo (annularChartPoint s c) D W)
    (f H : E4 → Matrix2) (L R : E4 → Matrix2)
    (hf : ContDiffOn ℝ ∞ f W)
    (hL : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, L z = L y)
    (hR : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, R z = R y)
    (hH : ∀ y ∈ D, H y = L y * f (annularChartPoint s c y) * R y) :
    (∀ y ∈ D, ∀ k, derivativeRow H k y =
      s⁻¹ • (L y * derivativeRow f k (annularChartPoint s c y) * R y)) ∧
    (∀ y ∈ D, ∀ j k, derivativeRow (derivativeRow H k) j y =
      (s⁻¹)^2 • (L y * derivativeRow (derivativeRow f k) j (annularChartPoint s c y) * R y)) := by
  have hDiff (y : E4) (hy : y ∈ D) : DifferentiableAt ℝ f (annularChartPoint s c y) :=
    ((hf.contDiffAt (hW.mem_nhds (hDW hy))).differentiableAt (by simp))
  have hFirst (y : E4) (hy : y ∈ D) (k : Fin 4) :
      derivativeRow H k y = s⁻¹ • (L y * derivativeRow f k (annularChartPoint s c y) * R y) := by
    have hN : ∀ᶠ z in 𝓝 y, z ∈ D := hD.mem_nhds hy
    have hEq : H =ᶠ[𝓝 y] fun z => L y * f (annularChartPoint s c z) * R y := by
      filter_upwards [hN, hL y hy, hR y hy] with z hz hl hr
      rw [hH z hz, hl, hr]
    have hF := congrArg (fun d : E4 →L[ℝ] Matrix2 => d (S4StereographicMetric.basis k))
      (hEq.fderiv_eq (𝕜 := ℝ))
    change derivativeRow H k y =
      derivativeRow (fun z => L y * (f ∘ annularChartPoint s c) z * R y) k y at hF
    rw [hF, constant_bimultiplication_derivative _ _ _ _ _
      ((hDiff y hy).comp y (annularChartPoint_hasFDerivAt s c y).differentiableAt),
      annularChartPoint_derivative _ _ _ _ _ (hDiff y hy), Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hFirst, ?_⟩
  intro y hy j k
  have hN : ∀ᶠ z in 𝓝 y, z ∈ D := hD.mem_nhds hy
  let P := derivativeRow f k
  have hP : ContDiffOn ℝ ∞ P W :=
    directionalRow_smooth hW hf (S4StereographicMetric.basis k)
  have hDP : DifferentiableAt ℝ P (annularChartPoint s c y) :=
    (hP.contDiffAt (hW.mem_nhds (hDW hy))).differentiableAt (by simp)
  have hEq : derivativeRow H k =ᶠ[𝓝 y] fun z =>
      s⁻¹ • (L y * P (annularChartPoint s c z) * R y) := by
    filter_upwards [hN, hL y hy, hR y hy] with z hz hl hr
    rw [hFirst z hz, hl, hr]
  have hF := congrArg (fun d : E4 →L[ℝ] Matrix2 => d (S4StereographicMetric.basis j))
    (hEq.fderiv_eq (𝕜 := ℝ))
  change derivativeRow (derivativeRow H k) j y = derivativeRow
    (fun z => s⁻¹ • (L y * (P ∘ annularChartPoint s c) z * R y)) j y at hF
  rw [hF]
  have hDC := hDP.comp y (annularChartPoint_hasFDerivAt s c y).differentiableAt
  have hProd := matrix_differentiableAt_mul
    (matrix_differentiableAt_mul (differentiableAt_const (L y)) hDC) (differentiableAt_const (R y))
  have hSmul :
      derivativeRow (fun z => s⁻¹ • (L y * (P ∘ annularChartPoint s c) z * R y)) j y =
        s⁻¹ • derivativeRow (fun z => L y * (P ∘ annularChartPoint s c) z * R y) j y := by
    unfold derivativeRow
    exact congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j))
      (hProd.hasFDerivAt.const_smul (s⁻¹)).fderiv
  rw [hSmul, constant_bimultiplication_derivative _ _ _ _ _ hDC,
    annularChartPoint_derivative P _ _ _ _ hDP, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two]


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


private theorem small_uniform_derivative_from_overlap_lipschitz
    {D : Set E4} (hD : IsOpen D) (f : ℕ → E4 → Matrix2)
    (hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) D)
    (hLip : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ D, ∀ y ∈ D,
      ‖f n x - f n y‖ ≤ ε * dist x y) (k : Fin 4) :
    SmallUniform D (fun n => derivativeRow (f n) k) := by
  intro ε hε
  let C : ℝ := ‖S4StereographicMetric.basis k‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ : ℝ≥0 := ⟨ε / C, (div_pos hε hC).le⟩
  filter_upwards [hSmooth, hLip δ (div_pos hε hC)] with n hn hnd
  intro x hx
  have hL : LipschitzOnWith δ (f n) D :=
    lipschitzOnWith_iff_norm_sub_le.mpr (fun x hx y hy => hnd x hx y hy)
  have hd := ((hn.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hLine : HasLineDerivAt ℝ (f n) (derivativeRow (f n) k x) x
      (S4StereographicMetric.basis k) := hd.hasLineDerivAt _
  calc
    _ ≤ (δ : ℝ) * ‖S4StereographicMetric.basis k‖ :=
      hLine.le_of_lipschitzOn (hD.mem_nhds hx) hL
    _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) δ.coe_nonneg
    _ = ε := div_mul_cancel₀ _ hC.ne'

private theorem annular_su2_bimultiplication_bound (L R : SU2) (M : Matrix2) :
    ‖(L : Matrix2) * M * (R : Matrix2)‖ ≤ mulBoundConst^2 * ‖M‖ := by
  have hL : ‖(L : Matrix2) * M‖ ≤ mulBoundConst * ‖M‖ :=
    (norm_matrix_mul_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (su2_norm_le_one L) mulBoundConst_pos.le) (norm_nonneg M))
  calc
    _ ≤ mulBoundConst * ‖(L : Matrix2) * M‖ * ‖(R : Matrix2)‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * ‖(L : Matrix2) * M‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (su2_norm_le_one R)
        (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
    _ ≤ mulBoundConst * (mulBoundConst * ‖M‖) := mul_le_mul_of_nonneg_left hL mulBoundConst_pos.le
    _ = _ := by ring

private theorem corrected_transition_controls_on_overlap
    (s : ℝ) (hs : 0 < s) (c : E4) {D W K : Set E4}
    (hD : IsOpen D) (hW : IsOpen W) (hK : MeasurableSet K)
    (hKD : K ⊆ D) (hDW : MapsTo (annularChartPoint s c) D W)
    (f : ℕ → E4 → Matrix2) (l : Matrix2) (L R : E4 → SU2)
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) W)
    (hL : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, L z = L y)
    (hR : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, R z = R y)
    (hLim : ∀ y ∈ D, (L y : Matrix2) * l * (R y : Matrix2) = 1)
    (hV : SmallUniform W (fun n x => f n x - l))
    (hD₁ : ∀ k, SmallUniform W (fun n => derivativeRow (f n) k))
    (hD₂ : ∀ j k, SmallL6 (volume.restrict W)
      (fun n => derivativeRow (derivativeRow (f n) k) j))
    (H : ℕ → E4 → Matrix2)
    (hH : ∀ n, ∀ y ∈ D, H n y = (L y : Matrix2) * f n (annularChartPoint s c y) * (R y : Matrix2) - 1) :
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H n) D) ∧ SmallUniform K H ∧
    (∀ k, SmallUniform K (fun n => derivativeRow (H n) k)) ∧
    ∀ j k, SmallL6 (volume.restrict K) (fun n => derivativeRow (derivativeRow (H n) k) j) := by
  have : TopologicalSpace.PseudoMetrizableSpace Matrix2 := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  let ψ := annularChartPoint s c
  let M := fun n y => H n y + 1
  have hEqM (n : ℕ) (y : E4) (hy : y ∈ D) :
      M n y = (L y : Matrix2) * f n (ψ y) * (R y : Matrix2) := by
    simp only [M, hH n y hy, sub_add_cancel, ψ]
  have hL' (y : E4) (hy : y ∈ D) : ∀ᶠ z in 𝓝 y, (L z : Matrix2) = L y :=
    (hL y hy).mono fun z hz => congrArg Subtype.val hz
  have hR' (y : E4) (hy : y ∈ D) : ∀ᶠ z in 𝓝 y, (R z : Matrix2) = R y :=
    (hR y hy).mono fun z hz => congrArg Subtype.val hz
  have hSmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (H n) D := by
    filter_upwards [hF] with n hn
    intro y hy
    have hAt := (hn.contDiffAt (hW.mem_nhds (hDW hy))).comp y
      (annularChartPoint_smooth s c).contDiffAt
    have hAt' := (matrix_contDiffAt_mul_coordinates
      (matrix_contDiffAt_mul_coordinates (contDiffAt_const (c := (L y : Matrix2))) hAt)
      (contDiffAt_const (c := (R y : Matrix2)))).sub (contDiffAt_const (c := (1 : Matrix2)))
    have he : H n =ᶠ[𝓝 y] fun z => (L y : Matrix2) * f n (ψ z) * (R y : Matrix2) - 1 := by
      filter_upwards [hD.mem_nhds hy, hL' y hy,hR' y hy] with z hz hl hr
      exact (hH n z hz).trans (by rw [hl, hr])
    exact (hAt'.congr_of_eventuallyEq he).contDiffWithinAt
  have hModel : ∀ᶠ n in atTop,
      (∀ y ∈ D, ∀ k, derivativeRow (H n) k y =
        s⁻¹ • ((L y : Matrix2) * derivativeRow (f n) k (ψ y) * (R y : Matrix2))) ∧
      (∀ y ∈ D, ∀ j k, derivativeRow (derivativeRow (H n) k) j y =
        (s⁻¹)^2 • ((L y : Matrix2) * derivativeRow (derivativeRow (f n) k) j (ψ y) * (R y : Matrix2))) := by
    filter_upwards [hF,hSmooth] with n hn hn'
    obtain ⟨hfirst,hsecond⟩ := corrected_transition_ordered_jets s c D W hD hW hDW
      (f n) (M n) (fun y => (L y : Matrix2)) (fun y => (R y : Matrix2)) hn hL' hR' (hEqM n)
    have he (k : Fin 4) (y : E4) (hy : y ∈ D) :
        derivativeRow (M n) k y = derivativeRow (H n) k y := by
      rw [show M n = (fun z => H n z + 1) from rfl,
        derivativeRow_add ((hn'.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp))
          (differentiableAt_const _)]
      simp [derivativeRow]
    refine ⟨fun y hy k => (he k y hy).symm.trans (hfirst y hy k), ?_⟩
    intro y hy j k
    have hEv : ∀ᶠ z in 𝓝 y, z ∈ D := hD.mem_nhds hy
    have hEq : derivativeRow (M n) k =ᶠ[𝓝 y] derivativeRow (H n) k :=
      hEv.mono (fun z hz => he k z hz)
    exact (derivativeRow_eventuallyEq hEq j).symm.trans (hsecond y hy j k)
  have hPull {f₀ : ℕ → E4 → Matrix2}
      (hf : SmallUniform W f₀) : SmallUniform K (fun n x => f₀ n (ψ x)) :=
    fun ε hε => (hf ε hε).mono (fun n hn x hx => hn _ (hDW (hKD hx)))
  refine ⟨hSmooth, ?_, ?_, ?_⟩
  · apply SmallUniform.of_domination ⟨mulBoundConst^2, sq_nonneg _⟩ (hPull hV)
    exact Eventually.of_forall fun n y hy => by
      rw [hH n y (hKD hy), ← hLim y (hKD hy), ← sub_mul, ← mul_sub]
      exact annular_su2_bimultiplication_bound (L y) (R y) (f n (ψ y) - l)
  · intro k
    apply SmallUniform.of_domination ⟨s⁻¹ * mulBoundConst^2, by positivity⟩ (hPull (hD₁ k))
    filter_upwards [hModel] with n hn
    intro y hy
    rw [hn.1 y (hKD hy) k, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    let Z := derivativeRow (f n) k (ψ y)
    change s⁻¹ * ‖(L y : Matrix2) * Z * (R y : Matrix2)‖ ≤
      (s⁻¹ * mulBoundConst^2) * ‖Z‖
    rw [mul_assoc (s⁻¹) (mulBoundConst^2)]
    exact mul_le_mul_of_nonneg_left (annular_su2_bimultiplication_bound (L y) (R y) Z)
      (inv_nonneg.2 hs.le)
  · intro j k
    have hf := smallL6_affine_chart s hs c K W hW.measurableSet
      (fun x hx => hDW (hKD hx)) _ (hD₂ j k)
    apply smallL6_of_ae_dominated ⟨(s⁻¹)^2 * mulBoundConst^2, by positivity⟩ hf
    filter_upwards [hModel,hSmooth] with n hn hns
    have h1 := directionalRow_smooth hD hns (S4StereographicMetric.basis k)
    have h2 := directionalRow_smooth hD h1 (S4StereographicMetric.basis j)
    refine ⟨(h2.continuousOn.mono hKD).aestronglyMeasurable hK, ?_⟩
    filter_upwards [ae_restrict_mem hK] with y hy
    rw [hn.2 y (hKD hy) j k, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    let Z := derivativeRow (derivativeRow (f n) k) j (ψ y)
    change (s⁻¹)^2 * ‖(L y : Matrix2) * Z * (R y : Matrix2)‖ ≤
      ((s⁻¹)^2 * mulBoundConst ^ 2) * ‖Z‖
    rw [mul_assoc ((s⁻¹)^2) (mulBoundConst^2)]
    exact mul_le_mul_of_nonneg_left (annular_su2_bimultiplication_bound (L y) (R y) Z) (sq_nonneg s⁻¹)


private theorem actual_corrected_overlap_estimates
    {Γ : Type} [Group Γ]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hτOne : τ 1 = 1) (hτ : ∀ d e, τ (d * e) = τ d * τ e)
    (s : ℝ) (hs : 0 < s) (c c' : E4) (d : Γ)
    {A W K : Set E4} (hA : IsOpen A) (hW : IsOpen W) (hK : MeasurableSet K)
    (hInv : MapsTo (O d⁻¹) A A)
    (F F' : E4 → SU2) (u u' : ℕ → E4 → SU2) (l : SU2) :
    let img := (fun x : E4 => c + s • x) '' W
    let img' := (fun x : E4 => c' + s • x) '' W
    let D := A ∩ img
    let G := (O d⁻¹) ⁻¹' img'
    let T := W ∩ (fun x => annularChartPoint s c' (O d⁻¹ (c + s • x))) ⁻¹' W
    let lift := fun n x => (u' n (annularChartPoint s c' (O d⁻¹ (c + s • x))) *
      τ d⁻¹ * (u n x)⁻¹ : SU2).val
    let rel := fun n y =>
      (τ d * ((F' (O d⁻¹ y))⁻¹ * u' n (annularChartPoint s c' (O d⁻¹ y))) *
        (τ d)⁻¹ * ((F y)⁻¹ * u n (annularChartPoint s c y))⁻¹ : SU2).val - 1
    K ⊆ D →
    (∀ y ∈ D, ∀ᶠ z in 𝓝 y, F z = F y) →
    (∀ y ∈ A ∩ img', ∀ᶠ z in 𝓝 y, F' z = F' y) →
    (∀ y ∈ D ∩ G, l * F y = F' (O d⁻¹ y) * τ d⁻¹) →
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (lift n) T) →
    SmallUniform T (fun n x => lift n x - (l : Matrix2)) →
    (∀ k, SmallUniform T (fun n => derivativeRow (lift n) k)) →
    (∀ k j, SmallL6 (volume.restrict T) (fun n => derivativeRow (derivativeRow (lift n) j) k)) →
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (rel n) (D ∩ G)) ∧ SmallUniform (K ∩ G) rel ∧
    (∀ k, SmallUniform (K ∩ G) (fun n => derivativeRow (rel n) k)) ∧
    ∀ k j, SmallL6 (volume.restrict (K ∩ G)) (fun n => derivativeRow (derivativeRow (rel n) j) k) := by
  intro img img' D G T lift rel hKD hF hF' hDeck hLift hV hD₁ hD₂
  have hImg : IsOpen img' := by
    simpa only [img', univ_inter] using annularCharts_open hs c' hW isOpen_univ
  have hD : IsOpen D := annularCharts_open hs c hW hA
  have hG : IsOpen G := hImg.preimage (O d⁻¹).continuous
  have hT : IsOpen T := by
    have hMove : Continuous (fun x : E4 => annularChartPoint s c' (O d⁻¹ (c + s • x))) :=
      (annularChartPoint_smooth s c').continuous.comp
        ((O d⁻¹).continuous.comp (continuous_const.add ((continuous_id : Continuous (id : E4 → E4)).const_smul s)))
    exact hW.inter (hW.preimage hMove)
  let L := fun y => τ d * (F' (O d⁻¹ y))⁻¹
  have hMaps : MapsTo (annularChartPoint s c) (D ∩ G) T := by
    intro y hy
    refine ⟨annularChartPoint_inside hs _ _ W hy.1.2, ?_⟩
    change annularChartPoint s c' (O d⁻¹ (c + s • annularChartPoint s c y)) ∈ W
    rw [annularChartPoint_right hs]
    exact annularChartPoint_inside hs _ _ W hy.2
  have hL (y : E4) (hy : y ∈ D ∩ G) : ∀ᶠ z in 𝓝 y, L z = L y := by
    have hb := hF' (O d⁻¹ y) ⟨hInv hy.1.1, hy.2⟩
    have hc := ((O d⁻¹).continuous.tendsto y).eventually hb
    exact hc.mono (fun z hz => by dsimp only [L]; rw [hz])
  have hLim (y : E4) (hy : y ∈ D ∩ G) : (L y : Matrix2) * (l : Matrix2) * (F y : Matrix2) = 1 := by
    have h := hDeck y hy
    rw [annularLift_inverse τ hτOne hτ] at h
    exact congrArg Subtype.val (frame_correction_limit (τ d) _ _ _ h)
  have hExpr (n : ℕ) (y : E4) (_ : y ∈ D ∩ G) :
      rel n y = (L y : Matrix2) * lift n (annularChartPoint s c y) * (F y : Matrix2) - 1 := by
    change _ = _ * (u' n (annularChartPoint s c' (O d⁻¹ (c + s • annularChartPoint s c y))) *
      τ d⁻¹ * (u n (annularChartPoint s c y))⁻¹ : SU2).val * _ - 1
    rw [annularChartPoint_right hs, annularLift_inverse τ hτOne hτ]
    exact congrArg (fun z : SU2 => (z : Matrix2) - 1)
      (frame_correction_transition (τ d) (F y) (F' (O d⁻¹ y)) _ _)
  exact corrected_transition_controls_on_overlap s hs c (hD.inter hG) hT (hK.inter hG.measurableSet)
    (fun y hy => ⟨hKD hy.1,hy.2⟩) hMaps lift l L F hLift hL (fun y hy => hF y hy.1)
    hLim hV hD₁ hD₂ rel hExpr


private theorem annular_stage_energy_envelope
    (centers : Finset E4) (energy : ℕ → E4 → E4 → ℝ) (C Csup : ℝ)
    (hC : 0 < C) (hCsup : 0 < Csup)
    (hE : ∀ n c x, 0 ≤ energy n c x)
    (hIntegrable : ∀ n c, c ∈ centers → IntegrableOn (energy n c) ClosedBall (volume : Measure E4))
    (hSum : Summable (fun n : ℕ => ∑ c ∈ centers,
      ∫ x in ClosedBall, energy n c x ∂(volume : Measure E4))) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ n c, c ∈ centers → ∀ b : ℝ, 0 ≤ b →
        b ≤ C * Real.sqrt (∫ x, energy n c x ∂μ) → Csup * (b + b^2) ≤ d n := by
  let total := fun n : ℕ => ∑ c ∈ centers, ∫ x in ClosedBall, energy n c x ∂(volume : Measure E4)
  let q := fun n => C * Real.sqrt (total n)
  let d := fun n => Csup * (q n + (q n)^2)
  have hT : Tendsto total atTop (𝓝 0) := hSum.tendsto_atTop_zero
  have hSqrt : Tendsto (Real.sqrt ∘ total) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hT
  rw [Real.sqrt_zero] at hSqrt
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa [q, Function.comp_apply] using (tendsto_const_nhds (x := C)).mul hSqrt
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      tendsto_const_nhds.mul (hq.add (hq.pow 2))
  refine ⟨d, hd, ?_⟩
  intro n c hc b hb hBound
  have hTotal : (∫ x, energy n c x ∂μ) ≤ total n := by
    calc
      _ ≤ ∫ x in ClosedBall, energy n c x ∂(volume : Measure E4) :=
        integral_mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
          (Eventually.of_forall (hE n c)) (hIntegrable n c hc)
      _ ≤ total n := Finset.single_le_sum
        (f := fun d => ∫ x in ClosedBall, energy n d x) (fun d _ => integral_nonneg (hE n d)) hc
  have hqbound : b ≤ q n := hBound.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTotal) hC.le)
  exact mul_le_mul_of_nonneg_left (add_le_add hqbound (pow_le_pow_left₀ hb hqbound _)) hCsup.le

private theorem same_frame_local_rows
    (s : ℝ) (hs : 0 < s) (c : E4) (W D : Set E4) (hW : IsOpen W) (hD : IsOpen D)
    (hDW : MapsTo (annularChartPoint s c) D W)
    (F U : E4 → SU2) (A B₀ : Fin 4 → E4 → V)
    (hF : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, F z = F y)
    (hU : ContDiffOn ℝ ∞ (fun x => (U x : Matrix2)) W)
    (hB : ∀ k, ContDiffOn ℝ ∞ (B₀ k) W)
    (hRow : ∀ x ∈ W, ∀ k,
      derivativeRow (fun y => (U y : Matrix2)) k x =
        (U x : Matrix2) * matrixRead (s • A k (c + s • x)) -
          matrixRead (B₀ k x) * (U x : Matrix2)) :
    let ψ := annularChartPoint s c
    let g := fun y => (F y)⁻¹ * U (ψ y)
    let B := fun k y => s⁻¹ • actualAd (F y)⁻¹ (B₀ k (ψ y))
    ContDiffOn ℝ ∞ (fun y => (g y : Matrix2)) D ∧
    (∀ k, ContDiffOn ℝ ∞ (B k) D) ∧
    (∀ y ∈ D, ∀ k, derivativeRow (fun z => (g z : Matrix2)) k y =
      (g y : Matrix2) * matrixRead (A k y) - matrixRead (B k y) * (g y : Matrix2)) ∧
    ∀ y ∈ D, ∀ j k, derivativeRow (B k) j y =
      (s⁻¹)^2 • actualAd (F y)⁻¹ (derivativeRow (B₀ k) j (ψ y)) := by
  intro ψ g B
  have hψ := (annularChartPoint_smooth s c)
  have hg : ContDiffOn ℝ ∞ (fun y => (g y : Matrix2)) D :=
    corrected_piece_is_smooth hD (fun y => U (ψ y)) F
      (hU.comp hψ.contDiffOn hDW) hF
  have hSmooth (k : Fin 4) : ContDiffOn ℝ ∞ (B k) D := by
    intro y hy
    let L := s⁻¹ • (actualAd (F y)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : ContDiffAt ℝ ∞ (fun z => L (B₀ k (ψ z))) y :=
      L.contDiff.contDiffAt.comp y
        (((hB k).contDiffAt (hW.mem_nhds (hDW hy))).comp y hψ.contDiffAt)
    have he : B k =ᶠ[𝓝 y] fun z => L (B₀ k (ψ z)) :=
      (hF y hy).mono fun z hz => by
        change s⁻¹ • actualAd (F z)⁻¹ (B₀ k (ψ z)) = s⁻¹ • actualAd (F y)⁻¹ (B₀ k (ψ z))
        rw [hz]
    exact (hL.congr_of_eventuallyEq he).contDiffWithinAt
  refine ⟨hg, hSmooth, ?_, ?_⟩
  · intro y hy k
    let P := fun z => (U (ψ z) : Matrix2)
    let G := fun z => (g z : Matrix2)
    let L := ((F y)⁻¹ : SU2).val
    let R := (F y : Matrix2)
    have hP : DifferentiableAt ℝ P y :=
      (((hU.contDiffAt (hW.mem_nhds (hDW hy))).comp y hψ.contDiffAt).differentiableAt (by simp))
    have hNear : G =ᶠ[𝓝 y] fun z => L * P z :=
      (hF y hy).mono fun z hz => by change ((F z)⁻¹ : SU2).val * P z = L * P z; rw [hz]
    have hD := derivativeRow_eventuallyEq hNear k
    have hDP := matrix_fderiv_mul_apply (differentiableAt_const L) hP (u := S4StereographicMetric.basis k)
    have hD' : derivativeRow G k y = L * derivativeRow P k y :=
      hD.trans (by simpa only [derivativeRow, fderiv_const_apply, _root_.zero_apply, zero_mul, zero_add] using hDP)
    have hSrc := hRow (ψ y) (hDW hy) k
    rw [show c + s • ψ y = y from annularChartPoint_right hs c y] at hSrc
    have hPX : derivativeRow P k y =
        s⁻¹ • derivativeRow (fun z => (U z : Matrix2)) k (ψ y) :=
      annularChartPoint_derivative (fun z => (U z : Matrix2)) s c y k
        ((hU.contDiffAt (hW.mem_nhds (hDW hy))).differentiableAt (by simp))
    change derivativeRow G k y = L * P y * matrixRead (A k y) -
      matrixRead (B k y) * (L * P y)
    rw [hD', hPX, hSrc]
    have hRead (r : ℝ) (v : V) : matrixRead (r • v) = r • matrixRead v := by
      simp only [← actualRead_eq, map_smul]
    have hBR : matrixRead (B k y) = s⁻¹ • (L * matrixRead (B₀ k (ψ y)) * R) := by
      dsimp only [B]
      rw [hRead, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2, inv_inv]
    rw [hBR, hRead]
    have hRL : R * L = 1 := su2_mul_inv_self (F y)
    have hc : (L * matrixRead (B₀ k (ψ y)) * R) * (L * P y) =
        L * (matrixRead (B₀ k (ψ y)) * P y) := by
      calc
        _ = L * matrixRead (B₀ k (ψ y)) * (R * L) * P y := by noncomm_ring
        _ = _ := by rw [hRL, mul_one, mul_assoc]
    rw [Matrix.smul_mul, hc]
    simp only [smul_sub, mul_sub, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul, mul_assoc]
    rfl
  · intro y hy j k
    let L := s⁻¹ • (actualAd (F y)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
    let f := B₀ k ∘ ψ
    have hf : DifferentiableAt ℝ (B₀ k) (ψ y) :=
      ((hB k).contDiffAt (hW.mem_nhds (hDW hy))).differentiableAt (by simp)
    have hef : B k =ᶠ[𝓝 y] fun z => L (f z) :=
      (hF y hy).mono fun z hz => by
        change s⁻¹ • actualAd (F z)⁻¹ (B₀ k (ψ z)) = s⁻¹ • actualAd (F y)⁻¹ (B₀ k (ψ z))
        rw [hz]
    have hf' : DifferentiableAt ℝ f y := hf.comp y (annularChartPoint_hasFDerivAt s c y).differentiableAt
    have hd := (L.hasFDerivAt.comp y hf'.hasFDerivAt).fderiv
    calc
      _ = L (derivativeRow f j y) := (derivativeRow_eventuallyEq hef j).trans
        (congrArg (fun D : E4 →L[ℝ] V => D (S4StereographicMetric.basis j)) hd)
      _ = _ := by
        change L (derivativeRow (B₀ k ∘ annularChartPoint s c) j y) = _
        rw [annularChartPoint_derivative (B₀ k) s c y j hf]
        change s⁻¹ • actualAd (F y)⁻¹ (s⁻¹ • derivativeRow (B₀ k) j (ψ y)) = _
        rw [map_smul, smul_smul, pow_two]


private theorem same_frame_local_connection_small
    {D K W : Set E4} (hD : IsOpen D) (hW : IsOpen W)
    (hK : MeasurableSet K) (hKD : K ⊆ D)
    (s : ℝ) (hs : 0 < s) (c : E4) (hDW : MapsTo (annularChartPoint s c) D W)
    (F : E4 → SU2) (U : ℕ → E4 → SU2) (A B₀ : ℕ → Fin 4 → E4 → V)
    (hF : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, F z = F y)
    (hU : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun x => (U n x : Matrix2)) W)
    (hB : ∀ᶠ n in atTop, ∀ k, ContDiffOn ℝ ∞ (B₀ n k) W)
    (hRow : ∀ᶠ n in atTop, ∀ x ∈ W, ∀ k,
      derivativeRow (fun y => (U n y : Matrix2)) k x =
        (U n x : Matrix2) * matrixRead (s • A n k (c + s • x)) -
          matrixRead (B₀ n k x) * (U n x : Matrix2))
    (hVal : ∀ k, SmallUniform W (fun n => B₀ n k))
    (hDer : ∀ j k, SmallL6 (volume.restrict W) (fun n => derivativeRow (B₀ n k) j)) :
    let ψ := annularChartPoint s c
    let g := fun n y => (F y)⁻¹ * U n (ψ y)
    let B := fun n k y => s⁻¹ • actualAd (F y)⁻¹ (B₀ n k (ψ y))
    (∀ k, AnnularFirstRows D K (fun n => B n k)) ∧
    (∀ k, SmallUniform K (fun n => B n k)) ∧
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun y => (g n y : Matrix2)) D ∧
       ∀ y ∈ D, ∀ k, derivativeRow (fun z => (g n z : Matrix2)) k y =
         (g n y : Matrix2) * matrixRead (A n k y) - matrixRead (B n k y) * (g n y : Matrix2) := by
  intro ψ g B
  have hAll : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (fun y => (g n y : Matrix2)) D ∧
      (∀ k, ContDiffOn ℝ ∞ (B n k) D) ∧
      (∀ y ∈ D, ∀ k, derivativeRow (fun z => (g n z : Matrix2)) k y =
        (g n y : Matrix2) * matrixRead (A n k y) - matrixRead (B n k y) * (g n y : Matrix2)) ∧
      ∀ y ∈ D, ∀ j k, derivativeRow (B n k) j y =
        (s⁻¹)^2 • actualAd (F y)⁻¹ (derivativeRow (B₀ n k) j (ψ y)) := by
    filter_upwards [hU,hB,hRow] with n hn hnB hnr
    exact same_frame_local_rows s hs c W D hW hD hDW F (U n) (A n) (B₀ n) hF hn hnB hnr
  have hSmall (k : Fin 4) : SmallUniform K (fun n => B n k) := by
    have hf : SmallUniform K (fun n x => B₀ n k (ψ x)) :=
      fun ε hε => ((hVal k) ε hε).mono (fun n hn x hx => hn _ (hDW (hKD hx)))
    apply SmallUniform.of_domination ⟨s⁻¹, inv_nonneg.2 hs.le⟩ hf
    exact Eventually.of_forall fun n x _ => by
      change ‖s⁻¹ • actualAd (F x)⁻¹ (B₀ n k (ψ x))‖ ≤ s⁻¹ * ‖B₀ n k (ψ x)‖
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), LinearIsometryEquiv.norm_map]
      exact le_rfl
  refine ⟨?_,hSmall,hAll.mono fun n hn => ⟨hn.1,hn.2.2.1⟩⟩
  intro k
  refine ⟨hAll.mono (fun n hn => hn.2.1 k), (hSmall k).bounded, ?_⟩
  intro j
  have hf := smallL6_affine_chart s hs c K W hW.measurableSet
    (fun x hx => hDW (hKD hx)) _ (hDer j k)
  apply smallL6_of_ae_dominated ⟨(s⁻¹)^2,sq_nonneg _⟩ hf
  filter_upwards [hAll] with n hn
  have hS := directionalRow_smooth hD (hn.2.1 k) (S4StereographicMetric.basis j)
  refine ⟨(hS.continuousOn.mono hKD).aestronglyMeasurable hK, ?_⟩
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [hn.2.2.2 x (hKD hx) j k]
  simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg _), LinearIsometryEquiv.norm_map, Function.comp_apply]
  exact le_rfl


private theorem annular_basis_eq (i : Fin 4) :
    S4StereographicMetric.basis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem annular_matrixRead_sum (w : Fin 4 → ℝ) (a : Fin 4 → V) :
    matrixRead (∑ i, w i • a i) = ∑ i, w i • matrixRead (a i) := by
  simp only [← actualRead_eq, map_sum, map_smul]

private theorem annular_rotation_derivative (R : E4 ≃ₗᵢ[ℝ] E4)
    (F : E4 → Matrix2) (x : E4) (k : Fin 4) (hF : DifferentiableAt ℝ F (R x)) :
    derivativeRow (F ∘ R) k x =
      ∑ l : Fin 4, (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • derivativeRow F l (R x) := by
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (R : E4 → E4) L x := L.hasFDerivAt
  let v := R (EuclideanSpace.basisFun (Fin 4) ℝ k)
  have hv : (∑ l : Fin 4, v l • S4StereographicMetric.basis l) = v := by
    simpa only [annular_basis_eq, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hD : fderiv ℝ (F ∘ R) x = (fderiv ℝ F (R x)).comp L :=
    (hF.hasFDerivAt.comp x hL).fderiv
  unfold derivativeRow
  calc
    _ = fderiv ℝ F (R x) v := by
      have hBasis : L (S4StereographicMetric.basis k) = v := by
        change R (S4StereographicMetric.basis k) = v
        rw [annular_basis_eq]
      exact (congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis k)) hD).trans
        (congrArg (fderiv ℝ F (R x)) hBasis)
    _ = fderiv ℝ F (R x) (∑ l : Fin 4, v l • S4StereographicMetric.basis l) := by rw [hv]
    _ = _ := by
      simp only [map_sum, map_smul]
      rfl

private theorem annular_constant_conjugation_derivative
    (T : SU2) (u : E4 → Matrix2) (x : E4) (k : Fin 4) (hu : DifferentiableAt ℝ u x) :
    derivativeRow (fun y => (T : Matrix2) * u y * (T⁻¹ : SU2).val) k x =
      (T : Matrix2) * derivativeRow u k x * (T⁻¹ : SU2).val := by
  let L := fun y => (T : Matrix2) * u y
  let Q := fun _ : E4 => (T⁻¹ : SU2).val
  have hL : DifferentiableAt ℝ L x := matrix_differentiableAt_mul (differentiableAt_const _) hu
  have hQ : DifferentiableAt ℝ Q x := differentiableAt_const _
  have hLeft := matrix_fderiv_mul_apply (differentiableAt_const (T : Matrix2)) hu
    (u := S4StereographicMetric.basis k)
  have hRight := matrix_fderiv_mul_apply hL hQ (u := S4StereographicMetric.basis k)
  change derivativeRow (fun y => L y * Q y) k x = _
  rw [derivativeRow] at *
  rw [hRight]
  change (fderiv ℝ L x (S4StereographicMetric.basis k)) * Q x +
    L x * fderiv ℝ Q x (S4StereographicMetric.basis k) = _
  dsimp only [L, Q]
  have hLeft' : derivativeRow L k x = (T : Matrix2) * derivativeRow u k x := by
    unfold derivativeRow
    simpa only [fderiv_const_apply, _root_.zero_apply, zero_mul, zero_add] using hLeft
  calc
    _ = ((T : Matrix2) * derivativeRow u k x) * (T⁻¹ : SU2).val +
        (T : Matrix2) * u x * fderiv ℝ (fun _ : E4 => (T⁻¹ : SU2).val) x (S4StereographicMetric.basis k) :=
      congrArg (fun M : Matrix2 => (M * (T⁻¹ : SU2).val) + _) hLeft'
    _ = _ := by simp

private theorem annularGaugeConnection_equivariant {W : Set E4} (hW : IsOpen W)
    (R : E4 ≃ₗᵢ[ℝ] E4) (hR : MapsTo R W W) (T : SU2)
    (u : E4 → SU2) (A : Fin 4 → E4 → V)
    (hu : ContDiffOn ℝ ∞ (fun y => (u y : Matrix2)) W)
    (hU : ∀ x ∈ W, u (R x) = T * u x * T⁻¹)
    (hA : ∀ k x, x ∈ W →
      (∑ l : Fin 4, (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • A l (R x)) =
        actualAd T (A k x)) :
    ∀ k x, x ∈ W →
      (∑ l : Fin 4, (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
        annularGaugeConnection u A l (R x)) =
        actualAd T (annularGaugeConnection u A k x) := by
  intro k x hx
  let U := fun y => (u y : Matrix2)
  let w : Fin 4 → ℝ := fun l => (R (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
  let Tm := (T : Matrix2)
  let Ti := ((T⁻¹ : SU2) : Matrix2)
  have hDiffAt (y : E4) (hy : y ∈ W) : DifferentiableAt ℝ U y :=
    (hu.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hEqU : (U ∘ R) =ᶠ[𝓝 x] (fun y => Tm * U y * Ti) := by
    have hN : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
    exact hN.mono fun y hy => congrArg (fun z : SU2 => (z : Matrix2)) (hU y hy)
  have hRot : ∑ l, w l • derivativeRow U l (R x) = Tm * derivativeRow U k x * Ti := by
    calc
      _ = derivativeRow (U ∘ R) k x :=
        (annular_rotation_derivative R U x k (hDiffAt _ (hR hx))).symm
      _ = derivativeRow (fun y => Tm * U y * Ti) k x :=
        congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis k))
          (hEqU.fderiv_eq (𝕜 := ℝ))
      _ = _ := annular_constant_conjugation_derivative T U x k (hDiffAt x hx)
  have hUR : U (R x) = Tm * U x * Ti := hEqU.eq_of_nhds
  have hIR : ((u (R x))⁻¹ : SU2).val = Tm * ((u x)⁻¹ : SU2).val * Ti := by
    rw [hU x hx]
    change ((T * u x * T⁻¹)⁻¹ : SU2).val = ((T * (u x)⁻¹ * T⁻¹ : SU2) : Matrix2)
    simp [_root_.mul_inv_rev, mul_assoc]
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  change matrixRead (∑ l, w l • annularGaugeConnection u A l (R x)) = _
  rw [annular_matrixRead_sum, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2,
    annularGaugeConnection_matrix hW u A hu k x hx, annularGaugeRow_formula]
  have hSummand (l : Fin 4) :
      matrixRead (annularGaugeConnection u A l (R x)) =
        (U (R x) * matrixRead (A l (R x)) - derivativeRow U l (R x)) * ((u (R x))⁻¹ : SU2).val :=
    (annularGaugeConnection_matrix hW u A hu l (R x) (hR hx)).trans (annularGaugeRow_formula u A l (R x))
  have hWeighted (l : Fin 4) :
      w l • matrixRead (annularGaugeConnection u A l (R x)) =
        (U (R x) * (w l • matrixRead (A l (R x))) - w l • derivativeRow U l (R x)) *
          ((u (R x))⁻¹ : SU2).val := by
    rw [hSummand, ← Matrix.smul_mul, smul_sub, ← Matrix.mul_smul]
  simp only [hWeighted]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← annular_matrixRead_sum,
    show (∑ l, w l • A l (R x)) = actualAd T (A k x) from hA k x hx,
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2, hRot, hUR, hIR]
  let AD := fun P : Matrix2 => Tm * P * Ti
  have hCancel : Ti * Tm = 1 := su2_inv_mul_self T
  have hMul (P Q : Matrix2) : AD P * AD Q = AD (P * Q) := by
    unfold AD
    calc
      _ = Tm * P * (Ti * Tm) * Q * Ti := by noncomm_ring
      _ = _ := by rw [hCancel, mul_one, mul_assoc Tm P Q]
  have hSub (P Q : Matrix2) : AD P - AD Q = AD (P - Q) := by
    unfold AD
    noncomm_ring
  change (AD (U x) * AD (matrixRead (A k x)) - AD (derivativeRow U k x)) *
      AD ((u x)⁻¹ : SU2).val = AD ((U x * matrixRead (A k x) - derivativeRow U k x) * ((u x)⁻¹ : SU2).val)
  rw [hMul, hSub, hMul]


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


private theorem finite_frames_give_the_same_small_annular_rows
    {Γ ι : Type} [Fintype Γ] [Group Γ] [Fintype ι]
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (hO : ∀ d e x, O (d * e) x = O d (O e x))
    (hτOne : τ 1 = 1) (hτ : ∀ d e, τ (d * e) = τ d * τ e)
    (A K J : Set E4) (hA : IsOpen A) (hK : IsCompact K)
    (hAK : A ⊆ K) (hJ : MeasurableSet J) (hJA : J ⊆ A)
    [IsFiniteMeasure ((volume : Measure E4).restrict J)]
    (hAInv : ∀ d, MapsTo (O d) A A) (hKInv : ∀ d, MapsTo (O d) K K)
    (s : ℝ) (hs : 0 < s) (c : ι → E4) (W : Set E4) (hW : IsOpen W)
    (hCover : ∀ y ∈ K, ∃ i, y ∈ (fun x : E4 => c i + s • x) '' W)
    (F : ι → E4 → SU2) (l : Γ → ι → ι → SU2) (U : ℕ → ι → E4 → SU2)
    (raw : ℕ → Fin 4 → E4 → V) (B₀ : ℕ → ι → Fin 4 → E4 → V) (N₀ : ℕ)
    (hFrame : ∀ i y, y ∈ A → y ∈ (fun x : E4 => c i + s • x) '' W →
      ∀ᶠ z in 𝓝 y, F i z = F i y)
    (hFrameDeck : ∀ d i j y, y ∈ A → y ∈ (fun x : E4 => c i + s • x) '' W →
      O d y ∈ (fun x : E4 => c j + s • x) '' W →
      l d i j * F i y = F j (O d y) * τ d)
    (hRaw : ∀ n k, ContDiffOn ℝ ∞ (raw n k) A)
    (hU : ∀ n, N₀ ≤ n → ∀ i, ContDiffOn ℝ ∞ (fun x => (U n i x : Matrix2)) W)
    (hB : ∀ n, N₀ ≤ n → ∀ i k, ContDiffOn ℝ ∞ (B₀ n i k) W)
    (hRow : ∀ n, N₀ ≤ n → ∀ i x, x ∈ W → ∀ k,
      derivativeRow (fun y => (U n i y : Matrix2)) k x =
        (U n i x : Matrix2) * matrixRead (s • raw n k (c i + s • x)) -
          matrixRead (B₀ n i k x) * (U n i x : Matrix2))
    (hBVal : ∀ i k, SmallUniform W (fun n => B₀ n i k))
    (hBRow : ∀ i j k, SmallL6 (volume.restrict W) (fun n => derivativeRow (B₀ n i k) j)) :
    let move := fun d i j x => annularChartPoint s (c j) (O d (c i + s • x))
    let overlap := fun d i j => W ∩ move d i j ⁻¹' W
    let lift := fun n d i j x => (U n j (move d i j x) * τ d * (U n i x)⁻¹ : SU2).val
    (∀ d i j, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (lift n d i j) (overlap d i j)) →
    (∀ d i j, SmallUniform (overlap d i j) (fun n x => lift n d i j x - (l d i j : Matrix2))) →
    (∀ d i j k, SmallUniform (overlap d i j) (fun n => derivativeRow (lift n d i j) k)) →
    (∀ d i j p k, SmallL6 (volume.restrict (overlap d i j))
      (fun n => derivativeRow (derivativeRow (lift n d i j) k) p)) →
    ∃ (N : ℕ) (u : ℕ → E4 → SU2),
      (∀ n, N ≤ n → ContDiffOn ℝ ∞ (fun x => (u n x : Matrix2)) A ∧
        ∀ d x, x ∈ A → u n (O d x) = τ d * u n x * (τ d)⁻¹) ∧
      (∀ k, SmallUniform J (fun n => annularGaugeConnection (u n) (raw n) k)) ∧
      ∀ j k, SmallL6 (volume.restrict J)
        (fun n => derivativeRow (annularGaugeConnection (u n) (raw n) k) j) := by
  classical
  intro move overlap lift hLift hV hD₁ hD₂
  let img := fun i => (fun x : E4 => c i + s • x) '' W
  have hI (i : ι) : IsOpen (img i) := by
    simpa only [img, univ_inter] using annularCharts_open hs (c i) hW isOpen_univ
  have hAllV (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ d i j,
      ∀ x ∈ overlap d i j, ‖lift n d i j x - (l d i j : Matrix2)‖ ≤ ε :=
    Filter.eventually_all.mpr fun d => Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => hV d i j ε hε
  obtain ⟨N,p,u,_,hp,hsum,hu⟩ := assemble_same_frames_average O τ hO hτOne hτ A K hA hK.isClosed
    hAK hAInv hKInv s hs c W hW hCover F l U N₀ hFrame hFrameDeck hU
      (fun ε hε => (hAllV ε hε).mono (fun n hn d i j x hx hy => hn d i j x ⟨hx,hy⟩))
  have huEv : ∀ᶠ n in atTop, N ≤ n := eventually_ge_atTop N
  refine ⟨N,u,fun n hn => ⟨(hu n hn).1,(hu n hn).2.1⟩, ?_⟩
  let D := fun i => A ∩ img i
  let g := fun n i y => (F i y)⁻¹ * U n i (annularChartPoint s (c i) y)
  let piece := fun n (j : Γ × ι) y => τ j.1 * g n j.2 (O j.1⁻¹ y) * (τ j.1)⁻¹
  let q := fun i n y => u n y * (g n i y)⁻¹
  let R := fun i n y =>
    (∑ j : Γ × ι, p j y • (piece n j y : Matrix2)) * ((g n i y)⁻¹ : SU2).val
  let B := fun i n k y => s⁻¹ • actualAd (F i y)⁻¹ (B₀ n i k (annularChartPoint s (c i) y))
  let a := fun k n => annularGaugeConnection (u n) (raw n) k
  let localK := fun i => J ∩ D i
  let G := fun (j : Γ × ι) => (O j.1⁻¹) ⁻¹' img j.2
  let rel := fun i j n y => (piece n j y * (g n i y)⁻¹ : SU2).val - 1
  have hD (i : ι) : IsOpen (D i) := hA.inter (hI i)
  have hG (j : Γ × ι) : IsOpen (G j) := (hI j.2).preimage (O j.1⁻¹).continuous
  have hCov (x : E4) (hx : x ∈ J) : ∃ i, x ∈ D i := by
    obtain ⟨i,hi⟩ := hCover x (hAK (hJA hx))
    exact ⟨i, hJA hx, hi⟩
  have hSmall (i : ι) :
      (∀ k, SmallUniform (localK i) (a k)) ∧
      ∀ j k, SmallL6 (volume.restrict (localK i)) (fun n => derivativeRow (a k n) j) := by
    have hKmeas : MeasurableSet (localK i) := hJ.inter (hD i).measurableSet
    have hSub : localK i ⊆ D i := Set.inter_subset_right
    have hSubC : localK i ⊆ K := fun x hx => hAK hx.2.1
    have : IsFiniteMeasure ((volume : Measure E4).restrict (localK i)) := by
      exact isFiniteMeasure_of_le ((volume : Measure E4).restrict J)
        (Measure.restrict_mono_set _ Set.inter_subset_left)
    have hRel (j : Γ × ι) :
        (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (rel i j n) (D i ∩ G j)) ∧
        SmallUniform (localK i ∩ G j) (rel i j) ∧
        (∀ k, SmallUniform (localK i ∩ G j) (fun n => derivativeRow (rel i j n) k)) ∧
        ∀ k l, SmallL6 (volume.restrict (localK i ∩ G j))
          (fun n => derivativeRow (derivativeRow (rel i j n) l) k) := by
      exact actual_corrected_overlap_estimates O τ hτOne hτ s hs (c i) (c j.2) j.1
        hA hW hKmeas (hAInv j.1⁻¹) (F i) (F j.2) (fun n => U n i) (fun n => U n j.2)
        (l j.1⁻¹ i j.2) hSub (fun y hy => hFrame i y hy.1 hy.2)
        (fun y hy => hFrame j.2 y hy.1 hy.2)
        (fun y hy => hFrameDeck j.1⁻¹ i j.2 y hy.1.1 hy.1.2 hy.2)
        (hLift j.1⁻¹ i j.2) (hV j.1⁻¹ i j.2) (hD₁ j.1⁻¹ i j.2) (hD₂ j.1⁻¹ i j.2)
    have hSumR : ∀ᶠ n in atTop, ∀ x ∈ D i, R i n x = 1 + ∑ j, p j x • rel i j n x := by
      exact Eventually.of_forall fun n x hx => by
        have hS := hsum x (hAK hx.1)
        change (∑ j, p j x • (piece n j x : Matrix2)) * ((g n i x)⁻¹ : SU2).val =
          1 + ∑ j, p j x • ((piece n j x * (g n i x)⁻¹ : SU2).val - 1)
        rw [Finset.sum_mul]
        simp only [Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, hS, one_smul]
        rw [add_comm (1 : Matrix2), sub_add_cancel]
        exact Finset.sum_congr rfl fun j _ => rfl
    obtain ⟨hR,hRrows,hRUniform,hRclose⟩ := patchwise_weighted_average_first_rows (hD i) hKmeas
      hSub hSubC hK p G (rel i) (fun j => (hp j).1) hG (fun j => (hp j).2.2)
        (fun j => (hRel j).1) (fun j => (hRel j).2.1)
        (fun j => (hRel j).2.2.1) (fun j => (hRel j).2.2.2) (R i) hSumR
    obtain ⟨hBsmall,hBUniform,hGRow⟩ := same_frame_local_connection_small (hD i) hW hKmeas hSub
      s hs (c i) (fun x hx => annularChartPoint_inside hs _ _ W hx.2)
      (F i) (fun n => U n i) raw (fun n => B₀ n i) (fun x hx => hFrame i x hx.1 hx.2)
      ((eventually_ge_atTop N₀).mono fun n hn => hU n hn i)
      ((eventually_ge_atTop N₀).mono fun n hn => hB n hn i)
      ((eventually_ge_atTop N₀).mono fun n hn x hx => hRow n hn i x hx)
      (hBVal i) (hBRow i)
    have hRData : ∀ᶠ n in atTop, ∀ x ∈ D i, R i n x ∈ quaternionicCoefficients ∧
        0 < (R i n x).det.re ∧ (q i n x : Matrix2) = normalizeQuaternionic (R i n x) :=
      huEv.mono (fun n hn => (hu n hn).2.2 i)
    obtain ⟨hLocalC0,hLocalL6⟩ := actual_relative_connection_rows_are_small (hD i) hKmeas hSub
      (q i) (R i) (B i) hR hRrows hRUniform hBsmall hBUniform hRclose hRData
    have hAEq (k : Fin 4) : ∀ᶠ n in atTop, EqOn
        (a k n) (annularGaugeConnection (q i n) (B i n) k) (D i) := by
      filter_upwards [huEv,hGRow] with n hn hg
      intro y hy
      exact annularGaugeConnection_compose (hD i) (u n) (g n i) (raw n) (B i n)
         ((hu n hn).1.mono Set.inter_subset_left) hg.1 hg.2 y hy k
    refine ⟨?_, ?_⟩
    · intro k ε hε
      filter_upwards [hAEq k, hLocalC0 k ε hε] with n hn he
      exact fun x hx => (congrArg norm (hn (hSub hx))).trans_le (he x hx)
    · intro j k
      apply smallL6_congr _ (hLocalL6 j k)
      filter_upwards [hAEq k] with n hn
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      have hN : ∀ᶠ y in 𝓝 x, y ∈ D i := (hD i).mem_nhds (hSub hx)
      exact (derivativeRow_eventuallyEq (hN.mono fun y hy => hn hy) j).symm
  constructor
  · intro k
    exact smallUniform_all_of_cover D hCov (a k) (fun i => (hSmall i).1 k)
  · intro j k
    apply smallL6_all_of_cover hJ D (fun i => (hD i).measurableSet) hCov _ _ (fun i => (hSmall i).2 j k)
    filter_upwards [huEv] with n hn
    have hS := annularGaugeConnection_smooth hA (u n) (raw n) (hu n hn).1 (hRaw n) k
    have hSRow : ContinuousOn (derivativeRow (a k n) j) J :=
      (directionalRow_smooth hA hS (S4StereographicMetric.basis j)).continuousOn.mono hJA
    exact hSRow.aestronglyMeasurable hJ


private theorem extend_same_small_equivariant_annular_parent :
    OriginalObservedCountableAtlasTrivializesItsSameFlatAxisAnnulus.ExpectedActualObservedCountableAtlasTrivializesItsSameFlatAxisAnnulus → ExpectedActualObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge := by
  classical
  intro parent m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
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
    have hAxisOne (x : E4) : Oaxis 1 x = x := by
      have h := hLimOne (x - b)
      change Oaxis 1 (x - b + b) - b = x - b at h
      rw [sub_add_cancel] at h
      exact sub_left_inj.mp h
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
    intro shellScale hShellScale aout ainner binner bout band oldOuter B Gv Br Gr flatMetric flatDensity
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
      inner, outer, shellFrame, hInner, hInnerBand, hOuterBand, hOuter, hOldOpen, hOldSimply,
      hOldInv, hCoverOld, hFrameLocal, hFrameOverlap, hFrameDeck⟩ := hOverlapLimits
    refine ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis, ?_⟩
    obtain ⟨a,b',ha0,ha1,hb1,hb2,hKcompact⟩ :=
      annulus_compact_buffer inner outer hInner hInnerBand hOuterBand
    let Ann := {x : E4 | a < ‖x‖ ∧ ‖x‖ < b'}
    let Kbuf := {x : E4 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
    let Jband := {x : E4 | (1/2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
    let OldAnn := {x : E4 | inner < ‖x‖ ∧ ‖x‖ < outer}
    let Wp := Metric.ball (0 : E4) (1/8)
    let img := fun (c : (centersShell : Set E4)) => (fun x : E4 => c.1 + sPatch • x) '' Wp
    have ha : 0 < a := hInner.trans ha0
    have hAnn : IsOpen Ann :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hSimply : IsSimplyConnected Ann :=
      (OriginalPositiveAnnuliAreActuallySimplyConnected.the_actual_positive_annuli_are_simply_connected
        a b' ha (by linarith)).2
    have hAK : Ann ⊆ Kbuf := fun x hx => ⟨hx.1.le,hx.2.le⟩
    have hKOld : Kbuf ⊆ OldAnn := fun x hx => ⟨ha0.trans_le hx.1,hx.2.trans_lt hb2⟩
    have hAOld : Ann ⊆ OldAnn := hAK.trans hKOld
    have hJA : Jband ⊆ Ann := fun x hx => ⟨ha1.trans_le hx.1,hx.2.trans_lt hb1⟩
    have hJclosed : IsClosed Jband :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hJcomp : IsCompact Jband := hKcompact.of_isClosed_subset hJclosed (hJA.trans hAK)
    have : IsFiniteMeasure ((volume : Measure E4).restrict Jband) :=
      isFiniteMeasure_restrict.mpr (hJcomp.measure_lt_top (μ := (volume : Measure E4))).ne
    have hAnnDeck (d : DeckGroup ν) : MapsTo (Oaxis d) Ann Ann := fun x hx => by
      change a < ‖Oaxis d x‖ ∧ ‖Oaxis d x‖ < b'
      rw [LinearIsometryEquiv.norm_map]
      exact hx
    have hKDeck (d : DeckGroup ν) : MapsTo (Oaxis d) Kbuf Kbuf := fun x hx => by
      change a ≤ ‖Oaxis d x‖ ∧ ‖Oaxis d x‖ ≤ b'
      rw [LinearIsometryEquiv.norm_map]
      exact hx
    have hCoverK (x : E4) (hx : x ∈ Kbuf) :
        ∃ i : ↥(centersShell : Set E4), x ∈ img i := by
      obtain ⟨i, hi⟩ := hCoverOld x (hKOld hx)
      exact ⟨i, hi.2⟩
    refine ⟨a,b',shellFrame,ha,ha1,hb1,hb2.trans hOuter,hAnn,hSimply,hAnnDeck,
      fun x hx => by obtain ⟨i,hi⟩ := hCoverK x (hAK hx); exact ⟨i,hx,hi⟩,
      fun i x hx => hFrameLocal i x ⟨hAOld hx.1,hx.2⟩,
      fun i j x hxi hxj => hFrameOverlap i j x ⟨hAOld hxi.1,hxi.2⟩ ⟨hAOld hxj.1,hxj.2⟩,
      fun d i j x hxi hxj => hFrameDeck d i j x ⟨hAOld hxi.1,hxi.2⟩ ⟨hAOld hxj.1,hxj.2⟩, ?_⟩
    let τ := actualFiniteDeckLift ν ell
    let AI := B
    let FI := fun x (k l : Fin 4) => Gv k l x
    let rscale := fun n : ℕ => RPatch / (2 : ℝ)^n
    let scale := fun n => rscale (tShell n)
    let rawStage := fun n => annularScaleA (scale n) AI
    let rawCurv := fun n => annularScaleF (scale n) FI
    let UStage := fun n => Usmall (tShell n)
    let AStage := fun n => Asmall (tShell n)
    let overlaps := fun (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) =>
      Wp ∩ (fun x => annularChartPoint sPatch j.1 (Oaxis d (i.1 + sPatch • x))) ⁻¹' Wp
    let lift := fun n (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) (x : E4) =>
      (Usmall n j (annularChartPoint sPatch j.1 (Oaxis d (i.1 + sPatch • x))) *
        τ d * (Usmall n i x)⁻¹ : SU2).val
    let energy := fun n c x =>
      coordinateTwoSquare (fun i j => sPatch ^ 2 • Gr (rscale n) i j (c + sPatch • x))
    have hEid (n : ℕ) (c x : E4) :
        energy n c x = coordinateTwoSquare
          (fun i j => (rscale n * sPatch) ^ 2 • FI (rscale n • (c + sPatch • x)) i j) := by
      unfold energy
      congr 1
      funext i j
      change sPatch^2 • ((rscale n)^2 • Gv i j (rscale n • (c + sPatch • x))) =
        (rscale n * sPatch)^2 • Gv i j (rscale n • (c + sPatch • x))
      rw [smul_smul]
      congr 1
      ring
    have hSpatialMul (d e : DeckGroup ν) (x : E4) :
        Oaxis (d * e) x = Oaxis d (Oaxis e x) := by
      have h := hLimMul d e (x - b)
      change Oaxis (d * e) (x - b + b) - b =
        Oaxis d (Oaxis e (x - b + b) - b + b) - b at h
      simpa only [sub_add_cancel] using congrArg (fun y : E4 => y + b) h
    have hrscale (n : ℕ) : 0 < rscale n := div_pos hRPatch (pow_pos (by norm_num) _)
    have hspositive (n : ℕ) : 0 < scale n := hrscale _
    have hNZ (x : E4) (hx : x ∈ Ann) : x ≠ 0 := by
      rintro rfl
      have := hx.1
      simp only [norm_zero] at this
      exact ha.not_gt this
    have hSmoothAI : ∀ k, ContDiffOn ℝ ∞ (AI k) {x | x ≠ (0 : E4)} := hInvSmooth
    have hSmoothRaw (n : ℕ) : ∀ k, ContDiffOn ℝ ∞ (rawStage n k) Ann :=
      annularScaleA_smooth _ (hspositive n) AI Ann hNZ hSmoothAI
    obtain ⟨_,_,_,_,_,_,_,_,hEnergyChange,_,_,hEnergySum⟩ := hEnergyShell
    let sameEnergy := fun n c x =>
      coordinateTwoSquare (fun i j => (rscale n * sPatch)^2 • FI (rscale n • (c + sPatch • x)) i j)
    have hEnergyEq (n : ℕ) (c : E4) : energy n c = sameEnergy n c :=
      funext (hEid n c)
    have hEint (n : ℕ) (c : E4) (hc : c ∈ centersShell) :
        IntegrableOn (energy n c) ClosedBall (volume : Measure E4) := by
      rw [hEnergyEq n c]
      exact (hEnergyChange n c hc ClosedBall Metric.isClosed_closedBall.measurableSet Subset.rfl).1
    have hSumEq :
        (fun n : ℕ => ∑ c ∈ centersShell, ∫ x in ClosedBall, energy n c x ∂(volume : Measure E4)) =
        (fun n : ℕ => ∑ c ∈ centersShell, ∫ x in ClosedBall, sameEnergy n c x ∂(volume : Measure E4)) := by
      funext n
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun f => ∫ x in ClosedBall, f x ∂(volume : Measure E4)) (hEnergyEq n c)
    have hSum : Summable (fun n : ℕ => ∑ c ∈ centersShell, ∫ x in ClosedBall,
        energy n c x ∂(volume : Measure E4)) := by
      rw [hSumEq]
      exact hEnergySum
    obtain ⟨dBound,hdBound,hBound⟩ := annular_stage_energy_envelope centersShell energy C Csup
      hC hCsup (fun n c x => by unfold energy coordinateTwoSquare; positivity) hEint hSum
    have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hSameLocal (n : ℕ) (i : ↥(centersShell : Set E4)) :
        (∀ k, ContDiffOn ℝ ∞ (AStage n i k) Wp) ∧
        (∀ k x, x ∈ Wp → ‖AStage n i k x‖ ≤ dBound (tShell n)) ∧
        (∀ j k, MemLp (derivativeRow (AStage n i k) j) 6 (volume.restrict Wp) ∧
          lpNorm (derivativeRow (AStage n i k) j) 6 (volume.restrict Wp) ≤ dBound (tShell n)) ∧
        ContDiffOn ℝ ∞ (fun x => (UStage n i x : Matrix2)) Wp ∧
        (∀ x ∈ Wp, ∀ k, derivativeRow (fun z => (UStage n i z : Matrix2)) k x =
          (UStage n i x : Matrix2) * matrixRead (sPatch • rawStage n k (i.1 + sPatch • x)) -
            matrixRead (AStage n i k x) * (UStage n i x : Matrix2)) := by
      obtain ⟨_,_,_,_,_,a₄,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hBudget₄,_,hTail⟩ :=
        hFixedPatches (tShell n) i.1 i.2
      obtain ⟨_,hS,hV,hD,_,_,hU,_,hRow,_,_⟩ := hTail (htShellStart n)
      have hEn : Csup * (‖a₄‖ + ‖a₄‖^2) ≤ dBound (tShell n) := by
        apply hBound _ _ i.2 _ (norm_nonneg _)
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans hBudget₄
      refine ⟨fun k => (hS k).mono (Metric.ball_subset_ball (by norm_num)), ?_, ?_, hU,hRow⟩
      · exact fun k x hx => (hV k x hx).trans hEn
      · intro j k
        exact ⟨(hD j k).1, by rw [← toReal_eLpNorm]; exact (hD j k).2.trans hEn⟩
    have hBoundEv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, dBound (tShell n) ≤ ε := by
      have h := hdBound.comp htShell.tendsto_atTop
      exact ((tendsto_order.1 h).2 ε hε).mono (fun _ hn => hn.le)
    have hLiftSmooth (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) :
        ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (lift (tShell n) d i j) (overlaps d i j) :=
      Eventually.of_forall (fun n => (hPatchJets _ (htShellStart n) d i j).2.2.1)
    have hLiftOpen (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) :
        IsOpen (overlaps d i j) := by
      exact (hPatchJets _ (htShellStart 0) d i j).1
    have hLiftV (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) :
        SmallUniform (overlaps d i j) (fun n x => lift (tShell n) d i j x - (rowLim d i j : Matrix2)) := by
      intro ε hε
      by_cases h : (overlaps d i j).Nonempty
      · have hm := (Metric.tendstoUniformlyOn_iff.mp (hRowLimit d i j h)) ε hε
        filter_upwards [hm] with n hn
        intro x hx
        have hh := hn x hx
        change dist (rowLim d i j : Matrix2) (lift (tShell n) d i j x) < ε at hh
        rw [dist_comm (rowLim d i j : Matrix2), dist_eq_norm] at hh
        exact hh.le
      · exact Eventually.of_forall fun _ x hx => (h ⟨x,hx⟩).elim
    have hPatchDecayEv (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in atTop, ∀ d i j,
          (∀ x y, x ∈ overlaps d i j → y ∈ overlaps d i j →
            ‖lift (tShell n) d i j x - lift (tShell n) d i j y‖ ≤ ε * dist x y) ∧
          (∀ p k, MemLp (derivativeRow (derivativeRow (lift (tShell n) d i j) k) p) 6
            (volume.restrict (overlaps d i j)) ∧
            lpNorm (derivativeRow (derivativeRow (lift (tShell n) d i j) k) p) 6
              (volume.restrict (overlaps d i j)) ≤ ε) := by
      obtain ⟨N,_,hN⟩ := hPatchDecay ε hε
      filter_upwards [htShell.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
      intro d i j
      refine ⟨(hN _ hn d i j).1, ?_⟩
      intro p k
      have hh := (hN _ hn d i j).2.2 p k
      let f := derivativeRow (derivativeRow (lift (tShell n) d i j) k) p
      let vol := (volume : Measure E4).restrict (overlaps d i j)
      change MemLp f 6 vol ∧ (eLpNorm f 6 vol).toReal ≤ ε at hh
      exact ⟨hh.1, by rw [← toReal_eLpNorm]; exact hh.2⟩
    have hLiftFirst (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) (k : Fin 4) :
        SmallUniform (overlaps d i j) (fun n => derivativeRow (lift (tShell n) d i j) k) :=
      small_uniform_derivative_from_overlap_lipschitz (hLiftOpen d i j) _ (hLiftSmooth d i j)
        (fun ε hε => (hPatchDecayEv ε hε).mono fun n hn x hx y hy => (hn d i j).1 x y hx hy) k
    have hLiftSecond (d : DeckGroup ν) (i j : ↥(centersShell : Set E4)) (p k : Fin 4) :
        SmallL6 (volume.restrict (overlaps d i j))
          (fun n => derivativeRow (derivativeRow (lift (tShell n) d i j) k) p) :=
      fun ε hε => (hPatchDecayEv ε hε).mono (fun n hn => (hn d i j).2 p k)
    obtain ⟨Ntail,uAnn,hGauge,hC0,hDer⟩ := finite_frames_give_the_same_small_annular_rows
      Oaxis τ hSpatialMul hLiftOne hLiftMul Ann Kbuf Jband hAnn hKcompact hAK hJclosed.measurableSet hJA
      hAnnDeck hKDeck sPatch hsPatch (fun i : ↥(centersShell : Set E4) => i.1) Wp Metric.isOpen_ball
      hCoverK shellFrame rowLim UStage rawStage AStage 0
      (fun i x hx hxi => hFrameLocal i x ⟨hAOld hx,hxi⟩)
      (fun d i j x hx hxi hxj => hFrameDeck d i j x ⟨hAOld hx,hxi⟩ ⟨hAOld (hAnnDeck d hx),hxj⟩)
      hSmoothRaw (fun n _ i => (hSameLocal n i).2.2.2.1)
      (fun n _ i => (hSameLocal n i).1) (fun n _ i => (hSameLocal n i).2.2.2.2)
      (fun i k ε hε => (hBoundEv ε hε).mono fun n hn x hx => ((hSameLocal n i).2.1 k x hx).trans hn)
      (fun i j k ε hε => (hBoundEv ε hε).mono fun n hn =>
        ⟨((hSameLocal n i).2.2.1 j k).1, ((hSameLocal n i).2.2.1 j k).2.trans hn⟩)
      hLiftSmooth hLiftV hLiftFirst hLiftSecond
    let aAnn := fun n => annularGaugeConnection (uAnn n) (rawStage n)
    let annCurv := fun n x k l => actualAd (uAnn n x) (rawCurv n x k l)
    refine ⟨Ntail,uAnn,aAnn,?_,?_⟩
    · intro n hn
      obtain ⟨hU,hUdeck⟩ := hGauge n hn
      have hAn := annularGaugeConnection_smooth hAnn (uAnn n) (rawStage n) hU (hSmoothRaw n)
      refine ⟨hU,hAn,hUdeck,?_,fun k x hx =>
        annularGaugeConnection_relativeRow hAnn (uAnn n) (rawStage n) hU k x hx, ?_⟩
      · intro d k x hx
        exact annularGaugeConnection_equivariant hAnn (Oaxis d) (hAnnDeck d) (τ d)
          (uAnn n) (rawStage n) hU (hUdeck d) (fun k x hx =>
            annularScaleA_covariance (Oaxis d) (τ d) (scale n) (hspositive n) AI
              (hInvPullA d) k x (hNZ x hx)) k x hx
      · intro x hx
        have hNormZero : scale n • x ≠ 0 := smul_ne_zero (hspositive n).ne' (hNZ x hx)
        obtain ⟨hFRead,hFASD,hFEnergy⟩ := hInvCurv _ hNormZero
        have hFinvRead := annularScaleF_native_curvature (scale n) (hspositive n) AI FI hSmoothAI
          (fun y hy k l => ((hInvCurv y hy).1 k l).1)
        have hRead := annularGaugeConnection_curvature hAnn (uAnn n) (rawStage n) (rawCurv n)
          hU (hSmoothRaw n) (fun y hy => hFinvRead y (hNZ y hy)) x hx
        refine ⟨fun k l => ⟨hRead k l,?_⟩, ?_, ?_⟩
        · change actualAd (uAnn n x) ((scale n)^2 • FI (scale n • x) k l) =
            -actualAd (uAnn n x) ((scale n)^2 • FI (scale n • x) l k)
          have hAnti : FI (scale n • x) k l = -FI (scale n • x) l k := (hFRead k l).2
          rw [hAnti, smul_neg, map_neg]
        · intro q
          change actualAd (uAnn n x) ((scale n)^2 • FI (scale n • x) (pairFirst q) (pairSecond q)) +
            actualAd (uAnn n x) ((scale n)^2 • FI (scale n • x)
              (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) = 0
          have hAntiSelf : FI (scale n • x) (pairFirst q) (pairSecond q) +
              FI (scale n • x) (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 :=
            hFASD q
          rw [← map_add, ← smul_add, hAntiSelf, smul_zero, map_zero]
        · exact (annularGaugeCurvature_energy (scale n) (uAnn n) FI (fun y => coordinateTwoSquare (FI y))
            (fun _ _ => rfl) (hspositive n) x (hNZ x hx)).trans (congrArg ((scale n)^4 * ·) hFEnergy)
    · intro ε hε
      have hAllC : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ Jband, ‖aAnn n k x‖ ≤ ε :=
        Filter.eventually_all.mpr (fun k => hC0 k ε hε)
      have hAllD : ∀ᶠ n in atTop, ∀ j k, MemLp (derivativeRow (aAnn n k) j) 6 (volume.restrict Jband) ∧
          (eLpNorm (derivativeRow (aAnn n k) j) 6 (volume.restrict Jband)).toReal ≤ ε := by
        apply Filter.eventually_all.mpr
        intro j
        apply Filter.eventually_all.mpr
        intro k
        simpa only [← toReal_eLpNorm] using hDer j k ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hAllC.and hAllD)
      exact ⟨max Ntail N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩
  · exact Or.inr hFar


theorem the_actual_observed_countable_atlas_gives_its_same_small_equivariant_annular_gauge :
    ExpectedActualObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge :=
  extend_same_small_equivariant_annular_parent OriginalObservedCountableAtlasTrivializesItsSameFlatAxisAnnulus.the_actual_observed_countable_atlas_trivializes_its_same_flat_axis_annulus
end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge


set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
