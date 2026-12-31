import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge
import KnotHolonomy.ProofExecution20261113.OriginalAnnulusTracesSelectTheirActualCommonSphere

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere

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

def ExpectedActualObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere : Prop :=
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
                                                            (∀ j, size₆ (dNormal n j) ε) ∧ (∀ j i, size₆ (dTangential n j i) ε))))))))) ∨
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

open scoped NNReal

private abbrev CutSphere := Metric.sphere (0 : E4) 1

private abbrev cutSurface : Measure CutSphere := (volume : Measure E4).toSphere

private abbrev cutScale : ℝ := 3 / 4

private abbrev cutBand : Set E4 := {x | (3 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 5 / 4}

private abbrev annularBand : Set E4 := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

private abbrev cutVolume : Measure E4 := volume.restrict cutBand

private abbrev annularVolume : Measure E4 := volume.restrict annularBand

private lemma cutBand_open : IsOpen cutBand :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma cut_dilation_mem {x : E4} (hx : x ∈ cutBand) : cutScale • x ∈ annularBand := by
  rcases hx with ⟨hl, hu⟩
  change (1 / 2 : ℝ) ≤ ‖cutScale • x‖ ∧ ‖cutScale • x‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ cutScale)]
  constructor <;> dsimp [cutScale] <;> linarith

private lemma band_inside {inner outer : ℝ} (hi : inner < 1 / 2) (ho : 1 < outer) :
    annularBand ⊆ {x : E4 | inner < ‖x‖ ∧ ‖x‖ < outer} :=
  fun _ hx => ⟨hi.trans_le hx.1, hx.2.trans_lt ho⟩

private lemma cut_radial_mem {r : ℝ} (hl : (3 / 4 : ℝ) < r) (hu : r < 5 / 4) (θ : CutSphere) :
    r • θ.1 ∈ cutBand := by
  have hθ := mem_sphere_zero_iff_norm.mp θ.property
  change (3 / 4 : ℝ) < ‖r • θ.1‖ ∧ ‖r • θ.1‖ < 5 / 4
  have hr : 0 ≤ r := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hθ, mul_one]
  exact ⟨hl, hu⟩

private lemma derivativeRow_continuousOn {D : Set E4} (hD : IsOpen D)
    {a : E4 → V} (ha : ContDiffOn ℝ ∞ a D) (j : Fin 4) :
    ContinuousOn (derivativeRow a j) D := by
  exact (ha.continuousOn_fderiv_of_isOpen hD (by simp)).clm_apply continuousOn_const

private lemma cut_derivative_exact {a : E4 → V} {x : E4}
    (ha : DifferentiableAt ℝ a (cutScale • x)) (j : Fin 4) :
    derivativeRow (fun z : E4 => cutScale • a (cutScale • z)) j x =
      cutScale ^ 2 • derivativeRow a j (cutScale • x) := by
  let L : E4 →L[ℝ] E4 := cutScale • ContinuousLinearMap.id ℝ E4
  have hL : HasFDerivAt (fun z : E4 => cutScale • z) L x := by
    exact L.hasFDerivAt
  have h : HasFDerivAt (fun z : E4 => cutScale • a (cutScale • z))
      (cutScale • ((fderiv ℝ a (cutScale • x)).comp L)) x :=
    (ha.hasFDerivAt.comp x hL).const_smul cutScale
  unfold derivativeRow
  rw [h.fderiv]
  change cutScale • (fderiv ℝ a (cutScale • x)) (cutScale • S4StereographicMetric.basis j) = _
  rw [map_smul, smul_smul, pow_two]

private lemma six_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x) :
    (Integrable (fun x => f x ^ 6) μ ↔ MemLp f 6 μ) ∧
      (∫ x, f x ^ 6 ∂μ) = (lpNorm f 6 μ) ^ 6 := by
  constructor
  · simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (h0 _)] using
      (integrable_norm_rpow_iff (p := (6 : ℝ≥0∞)) hf (by norm_num) (by simp))
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (6 : ℝ≥0∞) ≠ 0)
      (by simp) hf]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    let I : ℝ := ∫ x, f x ^ 6 ∂μ
    have hI : 0 ≤ I := integral_nonneg fun x => pow_nonneg (h0 x) 6
    change I = (I ^ (6 : ℝ)⁻¹) ^ (6 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI, show (6 : ℝ)⁻¹ * ((6 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]

private lemma annularVolume_finite : IsFiniteMeasure annularVolume := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hsub : annularBand ⊆ Metric.closedBall (0 : E4) 1 :=
    fun _ hx => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2)
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : E4) 1).measure_lt_top

private noncomputable def cutJacobian : ℝ≥0 :=
  Real.toNNReal (abs (cutScale ^ Module.finrank ℝ E4)⁻¹)

private lemma cut_map_le :
    Measure.map (fun x : E4 => cutScale • x) cutVolume ≤ cutJacobian • annularVolume := by
  let D : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero cutScale (by norm_num)
  have emb : MeasurableEmbedding (fun x : E4 => cutScale • x) := D.measurableEmbedding
  calc
    _ = (Measure.map (fun x : E4 => cutScale • x) (volume : Measure E4)).restrict
        ((fun x : E4 => cutScale • x) '' cutBand) := by
      rw [emb.restrict_map, Set.preimage_image_eq _ emb.injective]
    _ = cutJacobian • (volume : Measure E4).restrict ((fun x : E4 => cutScale • x) '' cutBand) := by
      rw [Measure.map_addHaar_smul (volume : Measure E4) (by norm_num : cutScale ≠ 0), Measure.restrict_smul]
      rfl
    _ ≤ _ := by
      let image : Set E4 := (fun x : E4 => cutScale • x) '' cutBand
      have hImage : image ⊆ annularBand := by
        rintro _ ⟨x, hx, rfl⟩
        exact cut_dilation_mem hx
      have hμ : (volume : Measure E4).restrict image ≤ annularVolume :=
        Measure.restrict_mono_set (volume : Measure E4) hImage
      exact smul_le_smul_left cutJacobian hμ

private abbrev TraceSlot := Sum (Fin 4) (Fin 4 × Fin 4)

private def slotNorm (a : Fin 4 → E4 → V) : TraceSlot → E4 → ℝ
  | .inl i => fun x => ‖a i x‖
  | .inr (j, i) => fun x => ‖derivativeRow (a i) j x‖

private def traceEnvelope (a : Fin 4 → E4 → V) : E4 → ℝ :=
  ∑ t : TraceSlot, slotNorm a t

private lemma slot_nonneg (a : Fin 4 → E4 → V) (t : TraceSlot) (x : E4) :
    0 ≤ slotNorm a t x := by
  cases t with
  | inl i => exact norm_nonneg _
  | inr ji => exact norm_nonneg _

private lemma envelope_nonneg (a : Fin 4 → E4 → V) (x : E4) : 0 ≤ traceEnvelope a x := by
  rw [traceEnvelope, Finset.sum_apply]
  exact Finset.sum_nonneg fun t _ => slot_nonneg a t x

private lemma slot_le_envelope (a : Fin 4 → E4 → V) (t : TraceSlot) (x : E4) :
    slotNorm a t x ≤ traceEnvelope a x := by
  rw [traceEnvelope, Finset.sum_apply]
  exact Finset.single_le_sum (fun k _ => slot_nonneg a k x) (Finset.mem_univ t)

private def cutEnvelope (a : Fin 4 → E4 → V) : E4 → ℝ :=
  cutBand.indicator fun x => traceEnvelope a (cutScale • x)

private lemma cutEnvelope_nonneg (a : Fin 4 → E4 → V) (x : E4) :
    0 ≤ cutEnvelope a x := by
  by_cases hx : x ∈ cutBand
  · simpa [cutEnvelope, Set.indicator_of_mem hx] using envelope_nonneg a (cutScale • x)
  · simp [cutEnvelope, Set.indicator_of_notMem hx]

private lemma cutEnvelope_measurable {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D) :
    Measurable (cutEnvelope a) := by
  classical
  have hslot (t : TraceSlot) : ContinuousOn (slotNorm a t) D := by
    cases t with
    | inl i => exact (ha i).continuousOn.norm
    | inr ji => exact (derivativeRow_continuousOn hD (ha ji.2) ji.1).norm
  have hEnv : ContinuousOn (traceEnvelope a) D := by
    have heq : traceEnvelope a = (fun x : E4 => ∑ t : TraceSlot, slotNorm a t x) := by
      funext x
      rw [traceEnvelope, Finset.sum_apply]
    rw [heq]
    exact continuousOn_finsetSum (Finset.univ : Finset TraceSlot) (fun t _ => hslot t)
  have hScale : Continuous (fun x : E4 => cutScale • x) :=
    (continuous_id : Continuous (id : E4 → E4)).const_smul cutScale
  have hComp := hEnv.comp hScale.continuousOn (fun _ hx => hBand (cut_dilation_mem hx))
  have hZero : ContinuousOn (0 : E4 → ℝ) cutBandᶜ := continuousOn_const
  simpa only [cutEnvelope, Set.piecewise_eq_indicator, Function.comp_def] using
    hComp.measurable_piecewise hZero cutBand_open.measurableSet

private abbrev cutVolumeFactor : ℝ :=
  ((cutJacobian ^ ((6 : ℝ≥0∞).toReal)⁻¹ : ℝ≥0) : ℝ)

private def envelopeBound : ℝ :=
  20 * (1 + lpNorm (fun _ : E4 => (1 : ℝ)) 6 annularVolume) * (1 + cutVolumeFactor)

private lemma envelopeBound_pos : 0 < envelopeBound := by
  unfold envelopeBound
  have h1 : 0 ≤ lpNorm (fun _ : E4 => (1 : ℝ)) 6 annularVolume := lpNorm_nonneg
  have h2 : 0 ≤ cutVolumeFactor := NNReal.coe_nonneg _
  exact mul_pos (mul_pos (by norm_num) (by linarith only [h1])) (by linarith only [h2])

private lemma cutEnvelope_bound {D : Set E4} (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hCoeff : ∀ i x, x ∈ annularBand → ‖a i x‖ ≤ δ)
    (hJet : ∀ j i, MemLp (derivativeRow (a i) j) 6 annularVolume ∧
      lpNorm (derivativeRow (a i) j) 6 annularVolume ≤ δ) :
    MemLp (cutEnvelope a) 6 cutVolume ∧ lpNorm (cutEnvelope a) 6 cutVolume ≤ envelopeBound * δ := by
  let : IsFiniteMeasure annularVolume := annularVolume_finite
  let B : ℝ := 1 + lpNorm (fun _ : E4 => (1 : ℝ)) 6 annularVolume
  have hOne : 0 ≤ lpNorm (fun _ : E4 => (1 : ℝ)) 6 annularVolume := lpNorm_nonneg
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hOne]
  have hr (t : TraceSlot) : MemLp (slotNorm a t) 6 annularVolume ∧
      lpNorm (slotNorm a t) 6 annularVolume ≤ B * δ := by
    cases t with
    | inl i =>
      have hMeas : AEStronglyMeasurable (slotNorm a (.inl i)) annularVolume :=
        ((ha i).continuousOn.norm.mono hBand).aestronglyMeasurable
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)).measurableSet
      have hConst : MemLp (fun _ : E4 => δ) 6 annularVolume := memLp_const δ
      have hLe : ∀ᵐ x ∂annularVolume, ‖slotNorm a (.inl i) x‖ ≤ δ := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
          (((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)).measurableSet :
            MeasurableSet annularBand)] with x hx
        change ‖(‖a i x‖ : ℝ)‖ ≤ δ
        rw [Real.norm_of_nonneg (norm_nonneg (a i x))]
        exact hCoeff i x hx
      refine ⟨hConst.mono' hMeas hLe, ?_⟩
      have hmono := ENNReal.toReal_mono hConst.eLpNorm_ne_top (eLpNorm_mono_ae_real hMeas hLe)
      have heq : lpNorm (fun _ : E4 => δ) 6 annularVolume =
          δ * lpNorm (fun _ : E4 => (1 : ℝ)) 6 annularVolume := by
        let one : E4 → ℝ := fun _ => 1
        have hEq : (fun _ : E4 => δ) = δ • one := by
          funext x
          change δ = δ * 1
          rw [mul_one]
        rw [hEq, lpNorm_const_smul]
        change ‖δ‖ * lpNorm one 6 annularVolume = δ * lpNorm one 6 annularVolume
        rw [Real.norm_of_nonneg hδ]
      have hmono' : lpNorm (slotNorm a (.inl i)) 6 annularVolume ≤
          lpNorm (fun _ : E4 => δ) 6 annularVolume := hmono
      rw [heq] at hmono'
      exact hmono'.trans (by
        dsimp only [B]
        rw [add_mul, one_mul, mul_comm δ]
        exact le_add_of_nonneg_left hδ)
    | inr ji =>
      rcases ji with ⟨j, i⟩
      have hj := hJet j i
      refine ⟨hj.1.norm, ?_⟩
      have heq : lpNorm (slotNorm a (.inr (j, i))) 6 annularVolume =
          lpNorm (derivativeRow (a i) j) 6 annularVolume := by
        exact lpNorm_norm hj.1.aestronglyMeasurable 6
      rw [heq]
      exact hj.2.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hδ)
  have hmem : MemLp (traceEnvelope a) 6 annularVolume :=
    memLp_finsetSum' (Finset.univ : Finset TraceSlot) fun t _ => (hr t).1
  have hnorm : lpNorm (traceEnvelope a) 6 annularVolume ≤ 20 * B * δ := by
    calc
      _ ≤ ∑ t : TraceSlot, lpNorm (slotNorm a t) 6 annularVolume := by
        simpa only [traceEnvelope] using
          (lpNorm_sum_le (s := (Finset.univ : Finset TraceSlot)) (f := slotNorm a)
            (fun t _ => (hr t).1) (by norm_num : (1 : ℝ≥0∞) ≤ 6))
      _ ≤ ∑ _ : TraceSlot, B * δ := Finset.sum_le_sum fun t _ => (hr t).2
      _ = _ := by simp [TraceSlot]; ring
  have hScaled := hmem.smul_measure (c := (cutJacobian : ℝ≥0∞)) ENNReal.coe_ne_top
  have hPushMem : MemLp (traceEnvelope a) 6
      (Measure.map (fun x : E4 => cutScale • x) cutVolume) := hScaled.mono_measure cut_map_le
  have hDilation : Measurable (fun x : E4 => cutScale • x) :=
    ((continuous_id : Continuous (id : E4 → E4)).const_smul cutScale).measurable
  have hComp := hPushMem.comp_of_map hDilation.aemeasurable
  have hEqual : (traceEnvelope a ∘ fun x : E4 => cutScale • x) =ᵐ[cutVolume] cutEnvelope a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) cutBand_open.measurableSet] with x hx
    rw [Function.comp_apply, cutEnvelope, Set.indicator_of_mem (show x ∈ cutBand from hx)]
  refine ⟨hComp.ae_eq hEqual, ?_⟩
  have hMapNorm := eLpNorm_map_measure (p := (6 : ℝ≥0∞))
    hPushMem.aestronglyMeasurable hDilation.aemeasurable
  have hCompare := eLpNorm_mono_measure (traceEnvelope a) cut_map_le (p := (6 : ℝ≥0∞))
  rw [hMapNorm, eLpNorm_congr_ae hEqual] at hCompare
  have hReal := ENNReal.toReal_mono hScaled.eLpNorm_ne_top hCompare
  change lpNorm (cutEnvelope a) 6 cutVolume ≤ lpNorm (traceEnvelope a) 6 (cutJacobian • annularVolume) at hReal
  rw [lpNorm_smul_measure_of_ne_top (by simp : (6 : ℝ≥0∞) ≠ ⊤) cutJacobian] at hReal
  change lpNorm (cutEnvelope a) 6 cutVolume ≤ cutVolumeFactor * lpNorm (traceEnvelope a) 6 annularVolume at hReal
  have hFactor : 0 ≤ cutVolumeFactor := NNReal.coe_nonneg _
  refine hReal.trans ((mul_le_mul_of_nonneg_left hnorm hFactor).trans ?_)
  change cutVolumeFactor * (20 * B * δ) ≤ 20 * B * (1 + cutVolumeFactor) * δ
  calc
    _ ≤ (1 + cutVolumeFactor) * (20 * B * δ) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hB)) hδ)
    _ = _ := by ring

private def cutDensity (a : Fin 4 → E4 → V) (x : E4) : ℝ := (cutEnvelope a x) ^ 6

private lemma density_select {a : Fin 4 → E4 → V}
    (hMeas : Measurable (cutEnvelope a)) (hMem : MemLp (cutEnvelope a) 6 cutVolume) :
    ∃ r : Set.Ioi (0 : ℝ), (3 / 4 : ℝ) < r.1 ∧ r.1 < 5 / 4 ∧
      Integrable (fun θ : CutSphere => cutDensity a (r.1 • θ.1)) cutSurface ∧
      (∫ θ : CutSphere, cutDensity a (r.1 • θ.1) ∂cutSurface) ≤
        (32 / 17 : ℝ) * (lpNorm (cutEnvelope a) 6 cutVolume) ^ 6 := by
  have hDensity : Measurable (cutDensity a) := hMeas.pow_const _
  have hInt := ((six_integral hMeas.aestronglyMeasurable (cutEnvelope_nonneg a)).1).2 hMem
  let polar := OriginalAnnulusTracesSelectTheirActualCommonSphere.the_actual_annulus_traces_select_their_same_common_sphere
  obtain ⟨r, hr, -, hF, -, -, hb⟩ := polar.2 (cutDensity a) (cutDensity a) (fun _ => True)
    hDensity hDensity (fun x _ => ⟨pow_nonneg (cutEnvelope_nonneg a x) _,
      pow_nonneg (cutEnvelope_nonneg a x) _⟩) hInt hInt (Filter.Eventually.of_forall fun _ => trivial)
  refine ⟨r, hr.1, hr.2, hF, hb.trans_eq ?_⟩
  congr 1
  exact (six_integral hMeas.aestronglyMeasurable (cutEnvelope_nonneg a)).2

private lemma selected_envelope_bound {a : Fin 4 → E4 → V} {r : Set.Ioi (0 : ℝ)}
    (hMeas : Measurable (cutEnvelope a))
    (hInt : Integrable (fun θ : CutSphere => cutDensity a (r.1 • θ.1)) cutSurface)
    (hIntegral : (∫ θ : CutSphere, cutDensity a (r.1 • θ.1) ∂cutSurface) ≤
      (32 / 17 : ℝ) * (lpNorm (cutEnvelope a) 6 cutVolume) ^ 6) :
    let G := fun θ : CutSphere => cutEnvelope a (r.1 • θ.1)
    MemLp G 6 cutSurface ∧ lpNorm G 6 cutSurface ≤ 2 * lpNorm (cutEnvelope a) 6 cutVolume := by
  intro G
  have hG : Measurable G := hMeas.comp
    ((continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul r.1).measurable
  have hSix := six_integral (μ := cutSurface) hG.aestronglyMeasurable (fun θ => cutEnvelope_nonneg a _)
  have hPos : 0 ≤ 2 * lpNorm (cutEnvelope a) 6 cutVolume :=
    mul_nonneg (by norm_num) lpNorm_nonneg
  refine ⟨hSix.1.1 hInt, le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) hPos ?_⟩
  rw [← hSix.2]
  refine hIntegral.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (pow_nonneg lpNorm_nonneg _)



private def sphereCoeff (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (θ : CutSphere) : V :=
  cutScale • a i (cutScale • (r • θ.1))

private def sphereAngular (a : Fin 4 → E4 → V) (r : ℝ) (j i : Fin 4) (θ : CutSphere) : V :=
  let c := fun i (x : E4) => cutScale • a i (cutScale • x)
  r • (derivativeRow (c i) j (r • θ.1) -
    θ.1 j • ∑ k : Fin 4, θ.1 k • derivativeRow (c i) k (r • θ.1))

private def sphereNormal (a : Fin 4 → E4 → V) (r : ℝ) (θ : CutSphere) : V :=
  ∑ i : Fin 4, θ.1 i • sphereCoeff a r i θ

private def sphereTangent (a : Fin 4 → E4 → V) (r : ℝ) (i : Fin 4) (θ : CutSphere) : V :=
  sphereCoeff a r i θ - θ.1 i • sphereNormal a r θ

private def sphereProjection (j i : Fin 4) (θ : CutSphere) : ℝ :=
  (if j = i then 1 else 0) - θ.1 j * θ.1 i

private def sphereDNormal (a : Fin 4 → E4 → V) (r : ℝ) (j : Fin 4) (θ : CutSphere) : V :=
  ∑ i : Fin 4, (sphereProjection j i θ • sphereCoeff a r i θ +
    θ.1 i • sphereAngular a r j i θ)

private def sphereDTangent (a : Fin 4 → E4 → V) (r : ℝ) (j i : Fin 4) (θ : CutSphere) : V :=
  sphereAngular a r j i θ - sphereProjection j i θ • sphereNormal a r θ -
    θ.1 i • sphereDNormal a r j θ

private lemma cut_abs_coord (θ : CutSphere) (i : Fin 4) : |θ.1 i| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← mem_sphere_zero_iff_norm.mp θ.property]
  exact PiLp.norm_apply_le θ.1 i

private lemma cut_smul_norm {c K B : ℝ} {v : V} (hc : |c| ≤ K) (hv : ‖v‖ ≤ B) :
    ‖c • v‖ ≤ K * B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hc hv (norm_nonneg _) ((abs_nonneg _).trans hc)

private lemma cut_sum_norm {F : Fin 4 → V} {B : ℝ} (h : ∀ i, ‖F i‖ ≤ B) :
    ‖∑ i : Fin 4, F i‖ ≤ 4 * B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp [nsmul_eq_mul]

private lemma cut_pointwise_size {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D)
    {r : ℝ} (hl : (3 / 4 : ℝ) < r) (hu : r < 5 / 4) (θ : CutSphere) :
    let G := cutEnvelope a (r • θ.1)
    ‖sphereNormal a r θ‖ ≤ 64 * G ∧ (∀ i, ‖sphereTangent a r i θ‖ ≤ 64 * G) ∧
      (∀ j, ‖sphereDNormal a r j θ‖ ≤ 64 * G) ∧
      (∀ j i, ‖sphereDTangent a r j i θ‖ ≤ 64 * G) := by
  intro G
  have hG : 0 ≤ G := cutEnvelope_nonneg _ _
  have hx := cut_radial_mem hl hu θ
  have hSource := hBand (cut_dilation_mem hx)
  have hEnv : G = traceEnvelope a (cutScale • (r • θ.1)) := Set.indicator_of_mem hx _
  have hCoeff (i : Fin 4) : ‖sphereCoeff a r i θ‖ ≤ G := by
    have hslot : ‖a i (cutScale • (r • θ.1))‖ ≤ G := by
      rw [hEnv]
      exact slot_le_envelope a (.inl i) _
    simpa only [sphereCoeff, one_mul] using
      (cut_smul_norm (c := cutScale) (K := 1) (by norm_num [cutScale]) hslot)
  let c := fun i (x : E4) => cutScale • a i (cutScale • x)
  have hJet (j i : Fin 4) : ‖derivativeRow (c i) j (r • θ.1)‖ ≤ G := by
    have hslot : ‖derivativeRow (a i) j (cutScale • (r • θ.1))‖ ≤ G := by
      rw [hEnv]
      exact slot_le_envelope a (.inr (j, i)) _
    change ‖derivativeRow (fun x : E4 => cutScale • a i (cutScale • x)) j (r • θ.1)‖ ≤ G
    rw [cut_derivative_exact (((ha i).contDiffAt (hD.mem_nhds hSource)).differentiableAt (by simp)) j]
    simpa only [one_mul] using
      (cut_smul_norm (c := cutScale ^ 2) (K := 1) (by norm_num [cutScale]) hslot)
  have hProj (j i : Fin 4) : |sphereProjection j i θ| ≤ 2 := by
    let kr : ℝ := if j = i then 1 else 0
    let q : ℝ := θ.1 j * θ.1 i
    have hk : |kr| ≤ 1 := by dsimp [kr]; split_ifs <;> norm_num
    have hq : |q| ≤ 1 := by
      dsimp [q]
      rw [abs_mul]
      simpa using mul_le_mul (cut_abs_coord θ j) (cut_abs_coord θ i) (abs_nonneg _) (zero_le_one (α := ℝ))
    change |kr - q| ≤ 2
    calc
      _ ≤ |kr| + |q| := by simpa [sub_eq_add_neg] using abs_add_le kr (-q)
      _ ≤ 2 := by linarith only [hk, hq]
  have hAngular (j i : Fin 4) : ‖sphereAngular a r j i θ‖ ≤ 7 * G := by
    have hSum : ‖∑ k : Fin 4, θ.1 k • derivativeRow (c i) k (r • θ.1)‖ ≤ 4 * G :=
      cut_sum_norm (fun k => by simpa only [one_mul] using cut_smul_norm (cut_abs_coord θ k) (hJet k i))
    have hSecond := cut_smul_norm (cut_abs_coord θ j) hSum
    have hSub := (norm_sub_le _ _).trans (add_le_add (hJet j i) hSecond)
    have h0r : 0 ≤ r := by linarith only [hl]
    have hr : |r| ≤ 5 / 4 := by
      rw [abs_of_nonneg h0r]
      exact hu.le
    refine (cut_smul_norm hr hSub).trans ?_
    ring_nf
    linarith
  have hNormal : ‖sphereNormal a r θ‖ ≤ 4 * G :=
    cut_sum_norm (fun i => by simpa only [one_mul] using cut_smul_norm (cut_abs_coord θ i) (hCoeff i))
  have hTan (i : Fin 4) : ‖sphereTangent a r i θ‖ ≤ 5 * G := by
    refine (norm_sub_le _ _).trans ((add_le_add (hCoeff i) (cut_smul_norm (cut_abs_coord θ i) hNormal)).trans ?_)
    ring_nf
    exact le_rfl
  have hNormalD (j : Fin 4) : ‖sphereDNormal a r j θ‖ ≤ 36 * G := by
    unfold sphereDNormal
    have hTerm (i : Fin 4) :
        ‖sphereProjection j i θ • sphereCoeff a r i θ + θ.1 i • sphereAngular a r j i θ‖ ≤ 9 * G := by
      refine (norm_add_le _ _).trans ((add_le_add (cut_smul_norm (hProj j i) (hCoeff i))
        (cut_smul_norm (cut_abs_coord θ i) (hAngular j i))).trans ?_)
      ring_nf
      exact le_rfl
    exact (cut_sum_norm hTerm).trans_eq (by ring)
  have hTanD (j i : Fin 4) : ‖sphereDTangent a r j i θ‖ ≤ 51 * G := by
    unfold sphereDTangent
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hAngular j i) (cut_smul_norm (hProj j i) hNormal)))
      (cut_smul_norm (cut_abs_coord θ i) (hNormalD j))).trans ?_)
    ring_nf
    exact le_rfl
  exact ⟨hNormal.trans (by linarith), fun i => (hTan i).trans (by linarith),
    fun j => (hNormalD j).trans (by linarith), fun j i => (hTanD j i).trans (by linarith)⟩

private def sphereSize (f : CutSphere → V) (ε : ℝ) : Prop :=
  MemLp f 6 cutSurface ∧ lpNorm f 6 cutSurface ≤ ε

private lemma cut_all_sizes {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    {a : Fin 4 → E4 → V} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) D)
    {r : ℝ} (hl : (3 / 4 : ℝ) < r) (hu : r < 5 / 4)
    {ε : ℝ} (hG : MemLp (fun θ : CutSphere => cutEnvelope a (r • θ.1)) 6 cutSurface)
    (hNorm : 64 * lpNorm (fun θ : CutSphere => cutEnvelope a (r • θ.1)) 6 cutSurface ≤ ε) :
    sphereSize (sphereNormal a r) ε ∧ (∀ i, sphereSize (sphereTangent a r i) ε) ∧
      (∀ j, sphereSize (sphereDNormal a r j) ε) ∧
      ∀ j i, sphereSize (sphereDTangent a r j i) ε := by
  let X := fun θ : CutSphere => cutScale • (r • θ.1)
  have hX : Continuous X :=
    ((continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul r).const_smul cutScale
  have hXd : MapsTo X univ D := fun θ _ => hBand (cut_dilation_mem (cut_radial_mem hl hu θ))
  have hCoeff (i : Fin 4) : Continuous (sphereCoeff a r i) :=
    (continuousOn_univ.mp ((ha i).continuousOn.comp hX.continuousOn hXd)).const_smul cutScale
  let c := fun i (x : E4) => cutScale • a i (cutScale • x)
  have hJet (j i : Fin 4) : Continuous (fun θ : CutSphere => derivativeRow (c i) j (r • θ.1)) := by
    have h := continuousOn_univ.mp ((derivativeRow_continuousOn hD (ha i) j).comp hX.continuousOn hXd)
    convert h.const_smul (cutScale ^ 2) using 1
    funext θ
    exact cut_derivative_exact (((ha i).contDiffAt (hD.mem_nhds (hXd (Set.mem_univ θ)))).differentiableAt (by simp)) j
  have hCoord (i : Fin 4) : Continuous (fun θ : CutSphere => θ.1 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hAngular (j i : Fin 4) : Continuous (sphereAngular a r j i) := by
    unfold sphereAngular
    exact ((hJet j i).sub ((hCoord j).smul
      (continuous_finsetSum _ fun k _ => (hCoord k).smul (hJet k i)))).const_smul r
  have hProjection (j i : Fin 4) : Continuous (sphereProjection j i) :=
    continuous_const.sub ((hCoord j).mul (hCoord i))
  have hNormal : Continuous (sphereNormal a r) :=
    continuous_finsetSum _ fun i _ => (hCoord i).smul (hCoeff i)
  have hTangential (i : Fin 4) : Continuous (sphereTangent a r i) :=
    (hCoeff i).sub ((hCoord i).smul hNormal)
  have hDNormal (j : Fin 4) : Continuous (sphereDNormal a r j) :=
    continuous_finsetSum _ fun i _ => ((hProjection j i).smul (hCoeff i)).add ((hCoord i).smul (hAngular j i))
  have hDTangential (j i : Fin 4) : Continuous (sphereDTangent a r j i) :=
    ((hAngular j i).sub ((hProjection j i).smul hNormal)).sub ((hCoord i).smul (hDNormal j))
  have hDom := hG.const_smul (64 : ℝ)
  have hSize {f : CutSphere → V} (hf : Continuous f)
      (hle : ∀ θ, ‖f θ‖ ≤ 64 * cutEnvelope a (r • θ.1)) : sphereSize f ε := by
    exact ⟨hDom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hle),
      (lpNorm_mono_real hDom hle).trans (by
        rw [lpNorm_const_smul]
        change ‖(64 : ℝ)‖ * _ ≤ ε
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
        exact hNorm)⟩
  have hBound := cut_pointwise_size hD hBand ha hl hu
  exact ⟨hSize hNormal (fun θ => (hBound θ).1),
    fun i => hSize (hTangential i) (fun θ => (hBound θ).2.1 i),
    fun j => hSize (hDNormal j) (fun θ => (hBound θ).2.2.1 j),
    fun j i => hSize (hDTangential j i) (fun θ => (hBound θ).2.2.2 j i)⟩



private lemma cut_smul_apply (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) (l : Fin 4) :
    ∑ k : Fin 4, (O (EuclideanSpace.basisFun (Fin 4) ℝ k)) l * x k = (O x) l := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hx : (∑ k, x k • b k) = x := by simpa [b] using b.sum_repr x
  have h := congrArg (fun y : E4 => inner ℝ (b l) (O y)) hx
  simpa only [b, map_sum, map_smul, inner_sum, inner_smul_right, EuclideanSpace.basisFun_inner,
    mul_comm] using h

private lemma cut_transposed_rows (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) (k : Fin 4) :
    ∑ l : Fin 4, (O (EuclideanSpace.basisFun (Fin 4) ℝ k)) l * (O x) l = x k := by
  have h := O.inner_map_map (EuclideanSpace.basisFun (Fin 4) ℝ k) x
  have hRead : inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ k) x = x k :=
    EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 4) x k
  calc
    _ = inner ℝ (O (EuclideanSpace.basisFun (Fin 4) ℝ k)) (O x) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ = x k := h.trans hRead

private lemma cut_deck_covariance {G : Type*} (O : G → E4 ≃ₗᵢ[ℝ] E4) (τ : G → SU2)
    {D : Set E4} (hBand : annularBand ⊆ D) {a : Fin 4 → E4 → V}
    (u : E4 → SU2)
    (hGauge : ∀ d x, x ∈ D → u (O d x) = τ d * u x * (τ d)⁻¹)
    (hCoeff : ∀ d k x, x ∈ D →
      (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • a l (O d x)) =
        actualAd (τ d) (a k x))
    {r : ℝ} (hl : (3 / 4 : ℝ) < r) (hu : r < 5 / 4)
    (d : G) (θ θ' : CutSphere) (hθ : θ'.1 = O d θ.1) :
    let rows := fun l k : Fin 4 => (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
    u (cutScale • (r • θ'.1)) = τ d * u (cutScale • (r • θ.1)) * (τ d)⁻¹ ∧
      sphereNormal a r θ' = actualAd (τ d) (sphereNormal a r θ) ∧
      ∀ k, (∑ l : Fin 4, rows l k • sphereTangent a r l θ') =
        actualAd (τ d) (sphereTangent a r k θ) := by
  intro rows
  let z := cutScale • (r • θ.1)
  have hz : z ∈ D := hBand (cut_dilation_mem (cut_radial_mem hl hu θ))
  have hmove : cutScale • (r • θ'.1) = O d z := by
    simp only [z, hθ, map_smul]
  have hcoeff (k : Fin 4) : (∑ l : Fin 4, rows l k • sphereCoeff a r l θ') =
      actualAd (τ d) (sphereCoeff a r k θ) := by
    simp only [sphereCoeff, hmove, map_smul]
    calc
      _ = cutScale • ∑ l : Fin 4, rows l k • a l (O d z) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
      _ = _ := congrArg (cutScale • ·) (hCoeff d k z hz)
  have hrows (l : Fin 4) : (∑ k : Fin 4, θ.1 k * rows l k) = θ'.1 l := by
    rw [hθ]
    simpa only [mul_comm] using cut_smul_apply (O d) θ.1 l
  have htrans (k : Fin 4) : (∑ l : Fin 4, rows l k * θ'.1 l) = θ.1 k := by
    rw [hθ]
    exact cut_transposed_rows (O d) θ.1 k
  have hNormal : sphereNormal a r θ' = actualAd (τ d) (sphereNormal a r θ) := by
    unfold sphereNormal
    simp only [map_sum, map_smul, ← hcoeff, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hrows]
  refine ⟨?_, hNormal, fun k => ?_⟩
  · rw [hmove]
    exact hGauge d z hz
  · simp only [sphereTangent, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, htrans,
    hNormal, hcoeff, map_sub, map_smul]

private lemma same_annular_cut_sphere {G : Type*} (O : G → E4 ≃ₗᵢ[ℝ] E4) (τ : G → SU2)
    {D : Set E4} (hD : IsOpen D) (hBand : annularBand ⊆ D)
    (Ntail : ℕ) (u : ℕ → E4 → SU2) (a : ℕ → Fin 4 → E4 → V)
    (hUSmooth : ∀ n, Ntail ≤ n → ContDiffOn ℝ ∞ (fun x => (u n x : Matrix2)) D)
    (hASmooth : ∀ n, Ntail ≤ n → ∀ i, ContDiffOn ℝ ∞ (a n i) D)
    (hGauge : ∀ n, Ntail ≤ n → ∀ d x, x ∈ D → u n (O d x) = τ d * u n x * (τ d)⁻¹)
    (hCoeff : ∀ n, Ntail ≤ n → ∀ d k x, x ∈ D →
      (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l • a n l (O d x)) =
        actualAd (τ d) (a n k x))
    (hSmall : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
      (∀ i x, x ∈ annularBand → ‖a n i x‖ ≤ δ) ∧
      (∀ j i, MemLp (derivativeRow (a n i) j) 6 annularVolume ∧
        lpNorm (derivativeRow (a n i) j) 6 annularVolume ≤ δ)) :
    ∃ cut : ℕ → Set.Ioi (0 : ℝ),
      (∀ n, Ntail ≤ n → (3 / 4 : ℝ) < (cut n).1 ∧ (cut n).1 < 5 / 4 ∧
        Continuous (fun θ : CutSphere => (u n (cutScale • ((cut n).1 • θ.1)) : Matrix2)) ∧
        (∀ i θ, sphereCoeff (a n) (cut n).1 i θ =
          sphereTangent (a n) (cut n).1 i θ + θ.1 i • sphereNormal (a n) (cut n).1 θ) ∧
        ∀ d (θ θ' : CutSphere), θ'.1 = O d θ.1 →
          u n (cutScale • ((cut n).1 • θ'.1)) = τ d * u n (cutScale • ((cut n).1 • θ.1)) * (τ d)⁻¹ ∧
          sphereNormal (a n) (cut n).1 θ' = actualAd (τ d) (sphereNormal (a n) (cut n).1 θ) ∧
          ∀ k, (∑ l : Fin 4, (O d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l •
            sphereTangent (a n) (cut n).1 l θ') = actualAd (τ d) (sphereTangent (a n) (cut n).1 k θ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, Ntail ≤ N ∧ ∀ n, N ≤ n →
        sphereSize (sphereNormal (a n) (cut n).1) ε ∧
        (∀ i, sphereSize (sphereTangent (a n) (cut n).1 i) ε) ∧
        (∀ j, sphereSize (sphereDNormal (a n) (cut n).1 j) ε) ∧
        ∀ j i, sphereSize (sphereDTangent (a n) (cut n).1 j i) ε) := by
  classical
  obtain ⟨N₁, hN₁, hAt₁⟩ := hSmall 1 (by norm_num)
  have hMeas (n : ℕ) (hn : Ntail ≤ n) : Measurable (cutEnvelope (a n)) :=
    cutEnvelope_measurable hD hBand (hASmooth n hn)
  let Good := fun n (r : Set.Ioi (0 : ℝ)) =>
    (3 / 4 : ℝ) < r.1 ∧ r.1 < 5 / 4 ∧
    Integrable (fun θ : CutSphere => cutDensity (a n) (r.1 • θ.1)) cutSurface ∧
    (∫ θ : CutSphere, cutDensity (a n) (r.1 • θ.1) ∂cutSurface) ≤
      (32 / 17 : ℝ) * (lpNorm (cutEnvelope (a n)) 6 cutVolume) ^ 6
  have hChoose (n : ℕ) (hn : N₁ ≤ n) : ∃ r, Good n r := by
    have hnt := hN₁.trans hn
    obtain ⟨coeff, jet⟩ := hAt₁ n hn
    exact density_select (hMeas n hnt) (cutEnvelope_bound hBand (hASmooth n hnt)
      (by norm_num) coeff jet).1
  let one : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let cut := fun n => if hn : N₁ ≤ n then (hChoose n hn).choose else one
  have hGood (n : ℕ) (hn : N₁ ≤ n) : Good n (cut n) := by
    rw [show cut n = (hChoose n hn).choose from dite_eq_left hn]
    exact (hChoose n hn).choose_spec
  have hRange (n : ℕ) : (3 / 4 : ℝ) < (cut n).1 ∧ (cut n).1 < 5 / 4 := by
    by_cases hn : N₁ ≤ n
    · exact ⟨(hGood n hn).1, (hGood n hn).2.1⟩
    · norm_num [cut, hn, one]
  refine ⟨cut, ?_, ?_⟩
  · intro n hn
    obtain ⟨hl, hu⟩ := hRange n
    refine ⟨hl, hu, ?_, fun i θ => ?_, ?_⟩
    · have hX : Continuous (fun θ : CutSphere => cutScale • ((cut n).1 • θ.1)) :=
        ((continuous_subtype_val : Continuous (Subtype.val : CutSphere → E4)).const_smul
          (cut n).1).const_smul cutScale
      exact continuousOn_univ.mp ((hUSmooth n hn).continuousOn.comp hX.continuousOn
        (fun θ _ => hBand (cut_dilation_mem (cut_radial_mem hl hu θ))))
    · unfold sphereTangent
      exact (sub_add_cancel _ _).symm
    · exact cut_deck_covariance O τ hBand (u n) (hGauge n hn) (hCoeff n hn) hl hu
  · intro ε hε
    let δ := ε / (128 * envelopeBound)
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) envelopeBound_pos)
    have hCancel : 128 * (envelopeBound * δ) = ε := by
      dsimp [δ]
      field_simp [ne_of_gt envelopeBound_pos]
    obtain ⟨Nδ, hNδ, hAtδ⟩ := hSmall δ hδ
    refine ⟨max Nδ N₁, hNδ.trans (le_max_left _ _), fun n hn => ?_⟩
    have hnδ := (le_max_left Nδ N₁).trans hn
    have hn₁ := (le_max_right Nδ N₁).trans hn
    have hnt := hNδ.trans hnδ
    obtain ⟨coeff, jet⟩ := hAtδ n hnδ
    have hV := cutEnvelope_bound hBand (hASmooth n hnt) hδ.le coeff jet
    obtain ⟨hl, hu, hInt, hIntegral⟩ := hGood n hn₁
    have hS := selected_envelope_bound (hMeas n hnt) hInt hIntegral
    refine cut_all_sizes hD hBand (hASmooth n hnt) hl hu hS.1 ?_
    calc
      _ ≤ 64 * (2 * lpNorm (cutEnvelope (a n)) 6 cutVolume) :=
        mul_le_mul_of_nonneg_left hS.2 (by norm_num)
      _ ≤ 128 * (envelopeBound * δ) := by linarith [hV.2]
      _ = ε := hCancel



theorem the_actual_observed_countable_atlas_selects_its_same_axis_infinity_full_trace_sphere :
    ExpectedActualObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere := by
  have previous := OriginalObservedCountableAtlasGivesItsSameSmallEquivariantAnnularGauge.the_actual_observed_countable_atlas_gives_its_same_small_equivariant_annular_gauge
  classical
  intro m basisColor ν ell typeclass K₀ O U θ g₀ A J M E₀
  specialize previous m basisColor ν ell K₀ O U θ g₀ A J M E₀
  intro raw e d₀ F₀ ξ₀ observed cutoffMeasure input input1 input2 input3 input4 input5 input6 input7 input8 input9 input10 input11 input12 input13 input14 input15 input16
  specialize previous input input1 input2 input3 input4 input5 input6 input7 input8 input9 input10 input11 input12 input13 input14 input15 input16
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas, previous⟩ := previous
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas, ?_⟩
  obtain ⟨keep, keep1, keep2, keep3, keep4, keep5, keep6, keep7, keep8, keep9, previous⟩ := previous
  refine ⟨keep, keep1, keep2, keep3, keep4, keep5, keep6, keep7, keep8, keep9, ?_⟩
  intro x₀ a₀ budget z₀ r₀
  specialize previous x₀ a₀ budget z₀ r₀
  intro centered input17 input18 input19 input20 input21 input22 input23 input24 input25
  specialize previous input17 input18 input19 input20 input21 input22 input23 input24 input25
  obtain ⟨keep10, previous⟩ := previous
  refine ⟨keep10, ?_⟩
  obtain ⟨s₀, mass, N, cover, α, R, y, ρ, previous⟩ := previous
  refine ⟨s₀, mass, N, cover, α, R, y, ρ, ?_⟩
  obtain ⟨keep11, keep12, keep13, keep14, keep15, keep16, keep17, keep18, keep19, keep20, keep21, keep22, keep23, keep24, keep25, keep26, keep27, keep28, keep29, keep30, keep31, keep32, previous⟩ := previous
  refine ⟨keep11, keep12, keep13, keep14, keep15, keep16, keep17, keep18, keep19, keep20, keep21, keep22, keep23, keep24, keep25, keep26, keep27, keep28, keep29, keep30, keep31, keep32, ?_⟩
  refine ⟨?_, previous.2⟩
  have selected := previous.1
  intro r
  specialize selected r
  intro input26 input27
  specialize selected input26 input27
  obtain ⟨Odeck, z, N1, localOrder, local_instance, s, v, Ain, f, selected⟩ := selected
  refine ⟨Odeck, z, N1, localOrder, local_instance, s, v, Ain, f, ?_⟩
  obtain ⟨keep33, keep34, keep35, keep36, keep37, keep38, selected⟩ := selected
  refine ⟨keep33, keep34, keep35, keep36, keep37, keep38, ?_⟩
  obtain ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀1, β, L₀, v₀, Ain₀, localOrder₀, local_instance1, selected⟩ := selected
  refine ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀1, β, L₀, v₀, Ain₀, localOrder₀, local_instance1, ?_⟩
  obtain ⟨keep39, keep40, keep41, keep42, keep43, keep44, keep45, keep46, keep47, keep48, keep49, keep50, keep51, keep52, keep53, keep54, keep55, keep56, keep57, keep58, keep59, keep60, selected⟩ := selected
  refine ⟨keep39, keep40, keep41, keep42, keep43, keep44, keep45, keep46, keep47, keep48, keep49, keep50, keep51, keep52, keep53, keep54, keep55, keep56, keep57, keep58, keep59, keep60, ?_⟩
  obtain ⟨r₁, start, L, selected⟩ := selected
  refine ⟨r₁, start, L, ?_⟩
  obtain ⟨keep61, keep62, keep63, keep64, keep65, keep66, keep67, keep68, selected⟩ := selected
  refine ⟨keep61, keep62, keep63, keep64, keep65, keep66, keep67, keep68, ?_⟩
  obtain ⟨keep69, keep70, keep71, keep72, keep73, keep74, selected⟩ := selected
  refine ⟨keep69, keep70, keep71, keep72, keep73, keep74, ?_⟩
  obtain ⟨Kex, C, selected⟩ := selected
  refine ⟨Kex, C, ?_⟩
  obtain ⟨keep75, keep76, selected⟩ := selected
  refine ⟨keep75, keep76, ?_⟩
  obtain ⟨r₂, startH, Lh, H, DH, selected⟩ := selected
  refine ⟨r₂, startH, Lh, H, DH, ?_⟩
  obtain ⟨keep77, keep78, keep79, keep80, keep81, keep82, keep83, keep84, keep85, keep86, selected⟩ := selected
  refine ⟨keep77, keep78, keep79, keep80, keep81, keep82, keep83, keep84, keep85, keep86, ?_⟩
  obtain ⟨keep87, keep88, selected⟩ := selected
  refine ⟨keep87, keep88, ?_⟩
  obtain ⟨indexAt, selected⟩ := selected
  refine ⟨indexAt, ?_⟩
  obtain ⟨keep89, selected⟩ := selected
  refine ⟨keep89, ?_⟩
  refine ⟨?_, selected.2⟩
  have selected1 := selected.1
  obtain ⟨keep90, keep91, keep92, keep93, keep94, keep95, keep96, keep97, keep98, selected1⟩ := selected1
  refine ⟨keep90, keep91, keep92, keep93, keep94, keep95, keep96, keep97, keep98, ?_⟩
  obtain ⟨keep99, keep100, keep101, keep102, keep103, keep104, keep105, keep106, keep107, keep108, keep109, keep110, keep111, selected1⟩ := selected1
  refine ⟨keep99, keep100, keep101, keep102, keep103, keep104, keep105, keep106, keep107, keep108, keep109, keep110, keep111, ?_⟩
  obtain ⟨Gu, Av, selected1⟩ := selected1
  refine ⟨Gu, Av, ?_⟩
  obtain ⟨keep112, keep113, keep114, keep115, keep116, keep117, keep118, keep119, keep120, selected1⟩ := selected1
  refine ⟨keep112, keep113, keep114, keep115, keep116, keep117, keep118, keep119, keep120, ?_⟩
  obtain ⟨Odeck1, selected1⟩ := selected1
  refine ⟨Odeck1, ?_⟩
  obtain ⟨keep121, keep122, keep123, keep124, keep125, keep126, keep127, keep128, keep129, selected1⟩ := selected1
  refine ⟨keep121, keep122, keep123, keep124, keep125, keep126, keep127, keep128, keep129, ?_⟩
  rcases selected1 with selected1 | hEscaping
  swap
  · exact Or.inr hEscaping
  apply Or.inl
  obtain ⟨sub, b, selected1⟩ := selected1
  refine ⟨sub, b, ?_⟩
  obtain ⟨keep130, keep131, keep132, keep133, keep134, keep135, keep136, keep137, keep138, selected1⟩ := selected1
  refine ⟨keep130, keep131, keep132, keep133, keep134, keep135, keep136, keep137, keep138, ?_⟩
  obtain ⟨keep139, keep140, keep141, keep142, keep143, keep144, keep145, keep146, keep147, keep148, selected1⟩ := selected1
  refine ⟨keep139, keep140, keep141, keep142, keep143, keep144, keep145, keep146, keep147, keep148, ?_⟩
  obtain ⟨keep149, keep150, selected1⟩ := selected1
  refine ⟨keep149, keep150, ?_⟩
  obtain ⟨keep151, selected1⟩ := selected1
  refine ⟨keep151, ?_⟩
  obtain ⟨rDeck, KDeck, startDeck, LDeck, liftLim, liftRows, selected1⟩ := selected1
  refine ⟨rDeck, KDeck, startDeck, LDeck, liftLim, liftRows, ?_⟩
  obtain ⟨keep152, keep153, keep154, keep155, keep156, keep157, keep158, keep159, keep160, keep161, keep162, keep163, selected1⟩ := selected1
  refine ⟨keep152, keep153, keep154, keep155, keep156, keep157, keep158, keep159, keep160, keep161, keep162, keep163, ?_⟩
  obtain ⟨Λ, selected1⟩ := selected1
  refine ⟨Λ, ?_⟩
  obtain ⟨keep164, keep165, keep166, keep167, keep168, selected1⟩ := selected1
  refine ⟨keep164, keep165, keep166, keep167, keep168, ?_⟩
  obtain ⟨keep169, keep170, keep171, keep172, keep173, keep174, keep175, keep176, keep177, keep178, selected1⟩ := selected1
  refine ⟨keep169, keep170, keep171, keep172, keep173, keep174, keep175, keep176, keep177, keep178, ?_⟩
  obtain ⟨Q, P, Ru, Arad, selected1⟩ := selected1
  refine ⟨Q, P, Ru, Arad, ?_⟩
  obtain ⟨keep179, keep180, keep181, keep182, keep183, keep184, keep185, keep186, keep187, keep188, selected1⟩ := selected1
  refine ⟨keep179, keep180, keep181, keep182, keep183, keep184, keep185, keep186, keep187, keep188, ?_⟩
  obtain ⟨keep189, keep190, keep191, keep192, keep193, keep194, keep195, keep196, selected1⟩ := selected1
  refine ⟨keep189, keep190, keep191, keep192, keep193, keep194, keep195, keep196, ?_⟩
  obtain ⟨X, tr, δg, ε, C1, selected1⟩ := selected1
  refine ⟨X, tr, δg, ε, C1, ?_⟩
  obtain ⟨keep197, keep198, keep199, keep200, keep201, keep202, selected1⟩ := selected1
  refine ⟨keep197, keep198, keep199, keep200, keep201, keep202, ?_⟩
  intro ρ1
  specialize selected1 ρ1
  intro input28
  specialize selected1 input28
  obtain ⟨s1, δ, centers1, selected1⟩ := selected1
  refine ⟨s1, δ, centers1, ?_⟩
  obtain ⟨keep203, keep204, keep205, keep206, keep207, keep208, keep209, selected1⟩ := selected1
  refine ⟨keep203, keep204, keep205, keep206, keep207, keep208, keep209, ?_⟩
  obtain ⟨R1, selected1⟩ := selected1
  refine ⟨R1, ?_⟩
  obtain ⟨keep210, keep211, keep212, keep213, keep214, selected1⟩ := selected1
  refine ⟨keep210, keep211, keep212, keep213, keep214, ?_⟩
  obtain ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup, selected1⟩ := selected1
  refine ⟨N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec, Csup, ?_⟩
  obtain ⟨keep215, keep216, keep217, keep218, keep219, keep220, keep221, selected1⟩ := selected1
  refine ⟨keep215, keep216, keep217, keep218, keep219, keep220, keep221, ?_⟩
  obtain ⟨Asmall, Usmall, selected1⟩ := selected1
  refine ⟨Asmall, Usmall, ?_⟩
  obtain ⟨keep222, keep223, keep224, keep225, keep226, keep227, keep228, selected1⟩ := selected1
  refine ⟨keep222, keep223, keep224, keep225, keep226, keep227, keep228, ?_⟩
  obtain ⟨tShell, rowLim, selected1⟩ := selected1
  refine ⟨tShell, rowLim, ?_⟩
  obtain ⟨keep229, keep230, keep231, keep232, keep233, keep234, selected1⟩ := selected1
  refine ⟨keep229, keep230, keep231, keep232, keep233, keep234, ?_⟩
  obtain ⟨inner, outer, frame, selected1⟩ := selected1
  refine ⟨inner, outer, frame, ?_⟩
  obtain ⟨keep235, hInnerHalf, hOuterOne, keep236, hOpenAnnular, keep237, keep238, keep239, keep240, keep241, keep242, selected1⟩ := selected1
  refine ⟨keep235, hInnerHalf, hOuterOne, keep236, hOpenAnnular, keep237, keep238, keep239, keep240, keep241, keep242, ?_⟩
  obtain ⟨Ntail, uAnn, aAnn, hAnn, hSmall⟩ := selected1
  refine ⟨Ntail, uAnn, aAnn, hAnn, hSmall, ?_⟩
  exact same_annular_cut_sphere Odeck1 (actualFiniteDeckLift ν ell) hOpenAnnular
    (band_inside hInnerHalf hOuterOne) Ntail uAnn aAnn
    (fun n hn => (hAnn n hn).1) (fun n hn => (hAnn n hn).2.1)
    (fun n hn => (hAnn n hn).2.2.1) (fun n hn => (hAnn n hn).2.2.2.1) hSmall

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSelectsItsSameAxisInfinityFullTraceSphere


set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
set_option debug.skipKernelTC false
