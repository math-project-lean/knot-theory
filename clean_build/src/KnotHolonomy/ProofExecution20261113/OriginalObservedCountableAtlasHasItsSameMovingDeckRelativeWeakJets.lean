import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasMatchesItsSameMovingDeckGaugeRows

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsSameMovingDeckRelativeWeakJets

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

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

def ExpectedActualObservedCountableConnectionCountsItsSameDeckOrbitEnergy : Prop :=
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
                                ∀ d i j, ∃ C : ℝ, 0 ≤ C ∧
                                  ∀ W₀ : Set E4, IsOpen W₀ → IsCompact (closure W₀) →
                                    closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
                                    let μ₀ := (volume : Measure E4).restrict W₀
                                    MatrixOverlapJet W₀ (fibreStage n d i j) (D n d i j) (Q n d i j) ∧
                                    (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
                                    (∀ k, (eLpNorm (D n d i j k) 6 μ₀).toReal ≤ C) ∧
                                    (∀ l k, (eLpNorm (Q n d i j l k) 6 μ₀).toReal ≤ C))))) ∨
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


open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeW26
    the_actual_weak_gauges_restrict_to_their_original_overlap)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine actualRotateMatrix rotatedMatrixValue rotatedMatrixFirst
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    the_actual_orthogonal_gauge_read_keeps_the_same_first_weak_rows)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (fieldColor derivativeColor the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStageBounds)

open private orthogonalAffineHomeomorph inverse_test_direction
  weighted_weak rotation_coefficient_bound from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
open private moving_deck_orthogonal_formula from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasMatchesItsSameMovingDeckGaugeRows
open private relative_w26_of_common_gauge_rows inverse_test_support from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private isFiniteMeasure_restrict_of_subset_ball su2_norm_le_one mulBoundConst
  mulBoundConst_pos overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private lpSix_mono_measure lpSix_const_smul same_color_sum_memLp same_color_sum_lpSix
  stage_color_graph_and_bound stage_native_weak_rows read_native_weak_rows stage_uniform_bound
  relative_overlap_bounds from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets

local instance : ContinuousENorm Matrix2 := SeminormedAddGroup.toContinuousENorm
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem deck_rotation_entry (R : E4 ≃ₗᵢ[ℝ] E4) (j i : Fin 4) :
    rotationEntry R j i = (R (EuclideanSpace.basisFun (Fin 4) ℝ i)) j := by
  rw [EuclideanSpace.basisFun_apply]
  unfold rotationEntry S4StereographicMetric.basis
  rw [EuclideanSpace.inner_single_left]
  simp

private def deck_right_matrix (τ : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    { toFun := fun A => A * τ
      map_add' := fun A B => add_mul A B τ
      map_smul' := fun s A => Matrix.smul_mul s A τ }).toContinuousLinearMap

private theorem tested_integrable_matrix {ν : Measure E4} {f : E4 → Matrix2} {ψ : E4 → ℝ}
    (hf : AEStronglyMeasurable f ν) (hψ : Continuous ψ)
    (h : Integrable (fun x => ‖ψ x • f x‖) ν) :
    Integrable (fun x => ψ x • f x) ν :=
  (integrable_norm_iff (hψ.aestronglyMeasurable.smul hf)).mp h

/-- Weak orthogonal affine pullback at the original exponent with a fixed matrix map. -/
private theorem deck_affine_weak_rows (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4)
    (L : Matrix2 →L[ℝ] Matrix2) {W : Set E4} (hW : IsOpen W) {f : E4 → Matrix2}
    {P : Fin 4 → E4 → Matrix2} (hf : AEStronglyMeasurable f (volume.restrict W))
    (hP : ∀ i, AEStronglyMeasurable (P i) (volume.restrict W) ∧ overlapWeakDerivative W f (P i) i)
    (i : Fin 4) :
    overlapWeakDerivative (actualOrthogonalAffine t R ⁻¹' W)
      (fun x => L (f (actualOrthogonalAffine t R x)))
      (fun x => ∑ j : Fin 4, rotationEntry R j i • L (P j (actualOrthogonalAffine t R x))) i := by
  intro φ hφ hφcs hφsupp
  let e := orthogonalAffineHomeomorph t R
  let ψ : E4 → ℝ := φ ∘ e.symm
  let ν : Measure E4 := volume.restrict W
  let ν' : Measure E4 := volume.restrict (actualOrthogonalAffine t R ⁻¹' W)
  let c : Fin 4 → ℝ := fun j => rotationEntry R j i
  obtain ⟨hEmbed, _, hMeasure, _⟩ :=
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW.measurableSet
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (φ ∘ fun y => R.symm (y - t))
    exact hφ.comp (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hψcs : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [inverse_test_support e φ]
    exact hφcs.image e.continuous
  have hψsupp : tsupport ψ ⊆ W := by
    rw [inverse_test_support e φ]
    rintro y ⟨x, hx, rfl⟩
    exact hφsupp hx
  let left : Fin 4 → E4 → Matrix2 := fun j y => ψ y • P j y
  let right : Fin 4 → E4 → Matrix2 := fun j y => direction ψ j y • f y
  have hWeak (j : Fin 4) :
      Integrable (left j) ν ∧ Integrable (right j) ν ∧
      (∫ y, left j y ∂ν) = -(∫ y, right j y ∂ν) := by
    obtain ⟨hl, hr, heq⟩ := (hP j).2 ψ hψ hψcs hψsupp
    exact ⟨tested_integrable_matrix (hP j).1 hψ.continuous hl,
      tested_integrable_matrix hf ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) hr, heq⟩
  have hPull {g : E4 → Matrix2} (hg : Integrable g ν) :
      Integrable (fun x => L (g (e x))) ν' :=
    L.integrable_comp (hMeasure.integrable_comp_of_integrable hg)
  have hInt {g : E4 → Matrix2} (hg : Integrable g ν) :
      (∫ x, L (g (e x)) ∂ν') = L (∫ y, g y ∂ν) := by
    have hg' : Integrable (fun x => g (e x)) ν' :=
      hMeasure.integrable_comp_of_integrable hg
    calc
      _ = L (∫ x, g (e x) ∂ν') := L.integral_comp_comm hg'
      _ = _ := congrArg L (hMeasure.integral_comp hEmbed g)
  have hLeft (x : E4) :
      φ x • (∑ j : Fin 4, c j • L (P j (e x))) = ∑ j : Fin 4, c j • L (left j (e x)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hEval : ψ (e x) = φ x := congrArg φ (e.symm_apply_apply x)
    simp only [left, hEval, map_smul, smul_comm (φ x)]
  have hRight (x : E4) :
      direction φ i x • L (f (e x)) = ∑ j : Fin 4, c j • L (right j (e x)) := by
    rw [inverse_test_direction t R hφ i x, Finset.sum_smul]
    simp only [right, map_smul, smul_assoc, c, ψ, e]
  have hLeftInt (j : Fin 4) : Integrable (fun x => c j • L (left j (e x))) ν' :=
    (hPull (hWeak j).1).smul (c j)
  have hRightInt (j : Fin 4) : Integrable (fun x => c j • L (right j (e x))) ν' :=
    (hPull (hWeak j).2.1).smul (c j)
  change Integrable (fun x => ‖φ x • (∑ j : Fin 4, c j • L (P j (e x)))‖) ν' ∧
    Integrable (fun x => ‖direction φ i x • L (f (e x))‖) ν' ∧
    (∫ x, φ x • (∑ j : Fin 4, c j • L (P j (e x))) ∂ν') =
      -(∫ x, direction φ i x • L (f (e x)) ∂ν')
  simp only [hLeft, hRight]
  refine ⟨(integrable_finsetSum _ fun j _ => hLeftInt j).norm,
    (integrable_finsetSum _ fun j _ => hRightInt j).norm, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hLeftInt j), integral_finsetSum _ (fun j _ => hRightInt j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_smul, integral_smul, hInt (hWeak j).1, hInt (hWeak j).2.1, (hWeak j).2.2,
      map_neg, smul_neg]

private theorem deck_sum_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {ν : Measure E4} {f : Fin 4 → E4 → F} (c : Fin 4 → ℝ)
    (hf : ∀ j, MemLp (f j) p ν) : MemLp (fun x => ∑ j : Fin 4, c j • f j x) p ν :=
  memLp_finsetSum Finset.univ fun j _ => (hf j).const_smul (c j)

private theorem deck_sum_lpSix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure E4} {f : Fin 4 → E4 → F} (c : Fin 4 → ℝ)
    (hc : ∀ j, |c j| ≤ 1) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ j, MemLp (f j) 6 ν ∧ lpNorm (f j) 6 ν ≤ B) :
    lpNorm (fun x => ∑ j : Fin 4, c j • f j x) 6 ν ≤ 4 * B := by
  let g (j : Fin 4) (x : E4) := c j • f j x
  have hFun : (fun x => ∑ j : Fin 4, c j • f j x) = ∑ j : Fin 4, g j := by
    funext x
    simp [g, Finset.sum_apply]
  rw [hFun]
  refine (lpNorm_sum_le (fun j _ => (hf j).1.const_smul (c j)) (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans ?_
  calc
    _ ≤ ∑ j : Fin 4, B := Finset.sum_le_sum fun j _ => by
      change lpNorm (fun x => c j • f j x) 6 ν ≤ B
      rw [lpSix_const_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hc j) (hf j).2 lpNorm_nonneg zero_le_one).trans_eq (one_mul B)
    _ = 4 * B := by simp

private theorem deck_sum_ae_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure E4} {f : Fin 4 → E4 → F} (c : Fin 4 → ℝ)
    (hc : ∀ j, |c j| ≤ 1) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ j, ∀ᵐ x ∂ν, ‖f j x‖ ≤ B) :
    ∀ᵐ x ∂ν, ‖∑ j : Fin 4, c j • f j x‖ ≤ 4 * B := by
  filter_upwards [Filter.eventually_all.mpr hf] with x hx
  calc
    _ ≤ ∑ j : Fin 4, ‖c j • f j x‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 4, B := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hc j) (hx j) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    _ = 4 * B := by simp

private theorem deck_native_chart_rows {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (s : NativeCoulombStage X) (O : Set E4)
    (hO : IsOpen O) (hOB : O ⊆ Ball) (hInner : O ⊆ innerBall)
    (E Q C₃ C₆ C_sec A₀ M B : ℝ) (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆)
    (hs : ‖s.a₄‖ ≤ A₀ ∧ SamePhysicalLocalW16 b s.a s.a₄ s.d E 8 Q C₃ C₆ C_sec M)
    (hB : ∀ k, ∀ᵐ x ∂((volume : Measure E4).restrict O), ‖(s.a k).val.1 x‖ ≤ B) :
    let ν := (volume : Measure E4).restrict O
    let R := C₃ * (2 * |M| + |1 + E + 8| * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀)))
    let D := (m : ℝ) * (C₆ * (2 * |M| + |1 + E + 8| * R + Q * R ^ 2))
    (∀ k, MemLp (fun x => (s.a k).val.1 x) ⊤ ν) ∧
    ∀ l k, MemLp (fun x => (s.a k).val.2 l x) 6 ν ∧
      lpNorm (fun x => (s.a k).val.2 l x) 6 ν ≤ D ∧
      overlapWeakDerivative O (fun x => matrixRead ((s.a k).val.1 x))
        (fun x => matrixRead ((s.a k).val.2 l x)) l := by
  intro ν R D
  have hMeasInner : ν ≤ (volume : Measure E4).restrict innerBall :=
    Measure.restrict_mono hInner le_rfl
  obtain ⟨ha, hJ, hWeak⟩ := stage_color_graph_and_bound b s E 8 Q C₃ C₆ C_sec A₀ M
    hQ hC₃ hC₆ hs.1 hs.2
  have hNative := stage_native_weak_rows b s O hOB
    (fun α k => (ha α k).mono_measure hMeasInner)
    (fun α l k => (hJ α l k).1.mono_measure hMeasInner)
    (hWeak O hO hInner)
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  refine ⟨fun k => memLp_top_of_bound (hNative.1 k).aestronglyMeasurable B (hB k), ?_⟩
  intro l k
  let G := fun α => derivativeColor b s.a α l k
  have hFullMem (α : Fin m) : MemLp (G α) 6 ((volume : Measure E4).restrict innerBall) :=
    (hJ α l k).1
  have hEq : recoverNativeColorValue b G = fun x => (s.a k).val.2 l x := funext fun x =>
    (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 _
  refine ⟨?_, ?_, ?_⟩
  · rw [← hEq]
    exact same_color_sum_memLp b G (fun α => (hFullMem α).mono_measure hMeasInner)
  · rw [← hEq]
    exact same_color_sum_lpSix b G (fun α => (hFullMem α).mono_measure hMeasInner) _
      (fun α => (lpSix_mono_measure (hFullMem α) hMeasInner).trans (hJ α l k).2)
  · simpa only [hRead] using read_native_weak_rows read hOB hNative l k

private theorem deck_pulled_native_rows (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4)
    (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball)
    (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hA : ∀ k, MemLp (a k) ⊤ (volume.restrict W) ∧ ∀ᵐ x ∂(volume.restrict W), ‖a k x‖ ≤ B)
    (hJ : ∀ l k, MemLp (J l k) 6 (volume.restrict W) ∧ lpNorm (J l k) 6 (volume.restrict W) ≤ D ∧
      overlapWeakDerivative W (fun x => matrixRead (a k x)) (fun x => matrixRead (J l k x)) l) :
    let g := actualOrthogonalAffine t R
    let U := g ⁻¹' W
    let ν := (volume : Measure E4).restrict U
    let c := rotationEntry R
    let aR := fun k x => ∑ s : Fin 4, c s k • a s (g x)
    let JR := fun l k x => ∑ t : Fin 4, ∑ s : Fin 4, (c t l * c s k) • J t s (g x)
    (∀ k, MemLp (aR k) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖aR k x‖ ≤ 4 * B) ∧
    ∀ l k, MemLp (JR l k) 6 ν ∧ lpNorm (JR l k) 6 ν ≤ 16 * D ∧
      overlapWeakDerivative U (fun x => matrixRead (aR k x)) (fun x => matrixRead (JR l k x)) l := by
  intro g U ν c aR JR
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    isFiniteMeasure_restrict_of_subset_ball hWB
  obtain ⟨_, _, hPres, _⟩ := the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    t R W hW.measurableSet
  have hBoundEntry (k : Fin 4) (s : Fin 4) : |c s k| ≤ 1 := rotation_coefficient_bound R s k
  have hPullJ (l k : Fin 4) :
      MemLp (fun x => J l k (g x)) 6 ν ∧
        lpNorm (fun x => J l k (g x)) 6 ν ≤ D := by
    refine ⟨(hJ l k).1.comp_measurePreserving hPres, ?_⟩
    have he := eLpNorm_comp_measurePreserving (p := 6) (hJ l k).1.aestronglyMeasurable hPres
    exact (congrArg ENNReal.toReal he).le.trans (hJ l k).2.1
  let jR (l s : Fin 4) (x : E4) := ∑ t : Fin 4, c t l • J t s (g x)
  have hInner (l s : Fin 4) :
      MemLp (jR l s) 6 ν ∧ lpNorm (jR l s) 6 ν ≤ 4 * D :=
    ⟨deck_sum_memLp (F := V) (ν := ν) (f := fun t x => J t s (g x))
      (c · l) (fun t => (hPullJ t s).1),
      deck_sum_lpSix (F := V) (ν := ν) (f := fun t x => J t s (g x))
        (c · l) (hBoundEntry l) D hD (fun t => hPullJ t s)⟩
  have hOrder (l k : Fin 4) : JR l k = fun x => ∑ s : Fin 4, c s k • jR l s x := by
    funext x
    dsimp [JR, jR]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (c _ k)]
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hWeak (l s : Fin 4) :
      overlapWeakDerivative U (fun x => read (a s (g x))) (fun x => read (jR l s x)) l := by
    have h := deck_affine_weak_rows t R (ContinuousLinearMap.id ℝ Matrix2) hW
      (f := fun x => read (a s x)) (P := fun l x => read (J l s x))
      (read.comp_memLp' (hA s).1).aestronglyMeasurable
      (fun l => ⟨(read.comp_memLp' (hJ l s).1).aestronglyMeasurable,
        by simpa only [hRead] using (hJ l s).2.2⟩) l
    simpa only [ContinuousLinearMap.id_apply, jR, map_sum, map_smul] using h
  refine ⟨fun k => ⟨deck_sum_memLp (F := V) (ν := ν) (f := fun s x => a s (g x))
    (c · k) (fun s => (hA s).1.comp_measurePreserving hPres),
    deck_sum_ae_bound (F := V) (ν := ν) (f := fun s x => a s (g x))
      (c · k) (hBoundEntry k) B hB (fun s => hPres.quasiMeasurePreserving.ae (hA s).2)⟩, ?_⟩
  intro l k
  refine ⟨?_, ?_, ?_⟩
  · rw [hOrder]
    exact deck_sum_memLp (F := V) (ν := ν) (f := jR l) (c · k) (fun s => (hInner l s).1)
  · rw [hOrder]
    exact (deck_sum_lpSix (F := V) (ν := ν) (f := jR l) (c · k)
      (hBoundEntry k) (4 * D) (by positivity) (hInner l)).trans_eq (by ring)
  · rw [hOrder]
    simp only [← hRead, aR, map_sum, map_smul]
    exact weighted_weak (c · k)
      (fun s => read.comp_memLp' (((hA s).1.mono_exponent le_top).comp_measurePreserving hPres))
      (fun s => read.comp_memLp' (hInner l s).1) (hWeak l)

private theorem deck_pulled_gauge_rows (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (W : Set E4) (hW : IsOpen W) (u : E4 → SU2) (P : Fin 4 → E4 → Matrix2)
    (hU : MemLp (fun x => (u x : Matrix2)) ⊤ (volume.restrict W))
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict W) ∧
      overlapWeakDerivative W (fun x => (u x : Matrix2)) (P i) i) :
    let g := actualOrthogonalAffine t R
    let O := g ⁻¹' W
    let uR := fun x => (u (g x) * τ : SU2)
    let PR := fun k x => (∑ s : Fin 4, rotationEntry R s k • P s (g x)) * (τ : Matrix2)
    MemLp (fun x => (uR x : Matrix2)) ⊤ (volume.restrict O) ∧
    ∀ k, MemLp (PR k) 2 (volume.restrict O) ∧
      overlapWeakDerivative O (fun x => (uR x : Matrix2)) (PR k) k := by
  intro g O uR PR
  let L := deck_right_matrix (τ : Matrix2)
  obtain ⟨_, _, hPres, _⟩ := the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    t R W hW.measurableSet
  have hVal : (fun x => (uR x : Matrix2)) = fun x => L (u (g x) : Matrix2) := rfl
  have hRow (k : Fin 4) :
      PR k = fun x => ∑ s : Fin 4, rotationEntry R s k • L (P s (g x)) := by
    funext x
    change L (∑ s : Fin 4, rotationEntry R s k • P s (g x)) = _
    simp only [map_sum, map_smul]
  refine ⟨hVal ▸ L.comp_memLp' (hU.comp_measurePreserving hPres), fun k => ?_⟩
  rw [hVal, hRow]
  exact ⟨deck_sum_memLp (F := Matrix2) (ν := volume.restrict O)
      (f := fun s x => L (P s (g x))) (fun s => rotationEntry R s k)
      (fun s => L.comp_memLp' ((hP s).1.comp_measurePreserving hPres)),
    deck_affine_weak_rows t R L hW hU.aestronglyMeasurable
      (fun s => ⟨(hP s).1.aestronglyMeasurable, (hP s).2⟩) k⟩

private def deckWindowBudget (op A B D E : ℝ) : ℝ :=
  let V := lpNorm (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict Ball)
  let F := mulBoundConst * op
  let R := F * (A + B)
  V + R * V + (F * R * (A + B)) * V + F * (D + E)

private theorem deckWindowBudget_nonneg (op A B D E : ℝ)
    (hOp : 0 ≤ op) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 ≤ deckWindowBudget op A B D E := by
  unfold deckWindowBudget
  dsimp
  have hF : 0 ≤ mulBoundConst * op := mul_nonneg mulBoundConst_pos.le hOp
  have hAB := add_nonneg hA hB
  have hR := mul_nonneg hF hAB
  have hV : 0 ≤ lpNorm (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict Ball) := lpNorm_nonneg
  exact add_nonneg (add_nonneg (add_nonneg hV (mul_nonneg hR hV))
    (mul_nonneg (mul_nonneg (mul_nonneg hF hR) hAB) hV)) (mul_nonneg hF (add_nonneg hD hE))

private theorem deck_window_bounds (O : Set E4) (hOB : O ⊆ Ball)
    (op A B D E : ℝ) (hOp : 0 ≤ op) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖)
    (f : E4 → Matrix2) (a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V)
    (hW : overlapRelativeW26 O f a b J K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ha : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖a i x‖ ≤ A)
    (hb : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖b i x‖ ≤ B)
    (hJ : ∀ l k, MemLp (J l k) 6 (volume.restrict O) ∧ lpNorm (J l k) 6 (volume.restrict O) ≤ D)
    (hK : ∀ l k, MemLp (K l k) 6 (volume.restrict O) ∧ lpNorm (K l k) 6 (volume.restrict O) ≤ E) :
    let ν := (volume : Measure E4).restrict O
    let C := deckWindowBudget op A B D E
    lpNorm f 6 ν ≤ C ∧ (∀ i, lpNorm (overlapRelativeRow f a b i) 6 ν ≤ C) ∧
      ∀ l k, lpNorm (overlapRelativeSecondRow f a b J K l k) 6 ν ≤ C := by
  intro ν C
  let W := lpNorm (fun _ : E4 => (1 : ℝ)) 6 ν
  let F := mulBoundConst * op
  let R := F * (A + B)
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict Ball) :=
    isFiniteMeasure_restrict_of_subset_ball (Subset.rfl : Ball ⊆ Ball)
  have hConst : MemLp (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict Ball) :=
    memLp_const _
  have hVol : W ≤ lpNorm (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict Ball) :=
    lpSix_mono_measure hConst (Measure.restrict_mono hOB le_rfl)
  have hF : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp
  have hAB := add_nonneg hA hB
  have hR : 0 ≤ R := mul_nonneg hF hAB
  have hC : W + R * W + (F * R * (A + B)) * W + F * (D + E) ≤ C := by
    unfold C deckWindowBudget
    dsimp only
    exact add_le_add (add_le_add (add_le_add hVol (mul_le_mul_of_nonneg_left hVol hR))
      (mul_le_mul_of_nonneg_left hVol (mul_nonneg (mul_nonneg hF hR) hAB))) le_rfl
  obtain ⟨_, hf', hD', hQ'⟩ :=
    relative_overlap_bounds O hOB op hOp hRead f a b J K A B D E hA hB hD hE
      hW hf ha hb hJ hK
  exact ⟨hf'.trans hC, fun i => (hD' i).trans hC, fun l k => (hQ' l k).trans hC⟩


open OriginalObservedCountableAtlasMatchesItsSameMovingDeckGaugeRows (the_actual_observed_countable_atlas_matches_its_same_moving_deck_gauge_rows)

theorem the_actual_observed_countable_atlas_has_its_same_moving_deck_relative_weak_jets :
    ExpectedActualObservedCountableConnectionCountsItsSameDeckOrbitEnergy := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    the_actual_observed_countable_atlas_matches_its_same_moving_deck_gauge_rows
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
    hαPositive, hαGlobal, hDeckEnergy⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let startAll : Option I → ℕ := fun i => i.elim offset offsets
  let stageAll (i : Option I) : ℕ → NativeCoulombStage XAtlas :=
    i.elim (sAtlas ⟨c₀, hc₀⟩) s
  let vAll (i : Option I) : ℕ → GaugeSecondJet := i.elim v₀ v
  let baseIndex := fun n => s₀ (n + Nbase)
  let seq : ℕ → ℕ := fun n => g (r₂ n)
  let zAxis (n : ℕ) := x₀ + ASDGeometry.tangentialProjection (y (seq n) - x₀)
  let off (n : ℕ) := (ρ (seq n))⁻¹ • (y (seq n) - zAxis n)
  let stageInput (n : ℕ) (i : Option I) (k : Fin 4) (x : E4) :=
    (ρ n * r) • A (baseIndex n) k (ψ n i x)
  have hGaugeValue (i : Option I) (k : ℕ) :
      (fun x : E4 => (vAll i k).1 x) =ᵐ[μ]
        fun x => ((stageAll i k).aGauge x : Matrix2) := by
    cases i with
    | none => exact (hWeakGauge₀ k).2
    | some i =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hWeakI, _⟩ := hEach i
      exact (hWeakI k).2
  have hStageBounds (i : Option I) :
      NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
        C_secAtlas δAtlas M (stageAll i) := by
    cases i with
    | none => exact hBounds₀ ⟨c₀, hc₀⟩
    | some i => exact (hEach i).1
  have hULoc : IsOpen Uloc := Metric.isOpen_ball
  have hULocBall : Uloc ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hULocInner : Uloc ⊆ innerBall := Metric.ball_subset_ball (by norm_num)
  have hULocK : Uloc ⊆ K := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by norm_num))
  have hUniform (i : Option I) := stage_uniform_bound basisColor
    (fun n => stored i (r₂ (start i + n))) _ hULoc.measurableSet hULocK (hNative i)
  choose B hB hUniform using hUniform
  let R := C₃Atlas * (2 * |M| + |1 + EAtlas + 8| *
    ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * δAtlas)))
  let Dv := (m : ℝ) * (C₆Atlas * (2 * |M| + |1 + EAtlas + 8| * R + QAtlas * R ^ 2))
  have hDv : 0 ≤ Dv := by dsimp [Dv, R]; positivity
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨op, hOp, hOpBound⟩ := read.bound
  have hReadBound (v : V) : ‖matrixRead v‖ ≤ op * ‖v‖ := by
    rw [← hRead]
    exact hOpBound v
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
    obtain ⟨hWeakGauge, hCommonRows⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, ?_⟩
    let Tdeck (n : ℕ) (d : DeckGroup ν) (x : E4) := Oaxis d (x + off n) - off n
    let Tlim (d : DeckGroup ν) (x : E4) := Oaxis d (x + b) - b
    let fChart (i : Option I) (x : E4) := centerAll i + r • x
    let pChart (i : Option I) (x : E4) := r⁻¹ • (x - centerAll i)
    let move (n : ℕ) (d : DeckGroup ν) (i j : Option I) (x : E4) :=
      pChart j (Tdeck (sub n) d (fChart i x))
    let moveLim (d : DeckGroup ν) (i j : Option I) (x : E4) :=
      pChart j (Tlim d (fChart i x))
    let Wlim (d : DeckGroup ν) (i j : Option I) := Uloc ∩ (moveLim d i j) ⁻¹' Uloc
    let idx (n : ℕ) := r₂ (sub n)
    let w (n : ℕ) (i : Option I) := vAll i (seq (sub n) - startAll i)
    let τdeck := actualFiniteDeckLift ν ell
    let rows (d : DeckGroup ν) (l k : Fin 4) :=
      (Oaxis d (EuclideanSpace.basisFun (Fin 4) ℝ k)) l
    let input (n : ℕ) (i : Option I) (k : Fin 4) (x : E4) :=
      stageInput (seq (sub n)) i k x
    let pulledGauge (n : ℕ) (d : DeckGroup ν) (i j : Option I) (x : E4) :=
      u j (idx n) (move n d i j x) * τdeck d
    let pulledA (n : ℕ) (d : DeckGroup ν) (i j : Option I) (k : Fin 4) (x : E4) :=
      ∑ l : Fin 4, rows d l k • a j (idx n) l (move n d i j x)
    let pulledD (n : ℕ) (d : DeckGroup ν) (i j : Option I) (k : Fin 4) (x : E4) :=
      (∑ l : Fin 4, rows d l k • (w n j).2.1 l (move n d i j x)) * (τdeck d : Matrix2)
    let pulledJ (n : ℕ) (d : DeckGroup ν) (i j : Option I) (l k : Fin 4) (x : E4) :=
      ∑ t : Fin 4, ∑ s : Fin 4, (rows d t l * rows d s k) • Jdel j (idx n) t s (move n d i j x)
    let fibreStage (n : ℕ) (d : DeckGroup ν) (i j : Option I) :=
      overlapGaugeValue (pulledGauge n d i j) (u i (idx n))
    have hValue (n : ℕ) (i : Option I) :
        (fun x : E4 => (w n i).1 x) =ᵐ[μ] fun x => (u i (idx n) x : Matrix2) :=
      hGaugeValue i (seq (sub n) - startAll i)
    have hChart (n : ℕ) (i : Option I) (hi : start i ≤ sub n) (O' : Set E4)
        (hO' : IsOpen O') (hOU : O' ⊆ Uloc) :
        let μ' := (volume : Measure E4).restrict O'
        (∀ k, MemLp (a i (idx n) k) ⊤ μ' ∧ ∀ᵐ x ∂μ', ‖a i (idx n) k x‖ ≤ B i) ∧
        ∀ l k, MemLp (Jdel i (idx n) l k) 6 μ' ∧ lpNorm (Jdel i (idx n) l k) 6 μ' ≤ Dv ∧
          overlapWeakDerivative O' (fun x => matrixRead (a i (idx n) k x))
            (fun x => matrixRead (Jdel i (idx n) l k x)) l := by
      intro μ'
      let sNow := stored i (idx n)
      have hIndex : start i + (sub n - start i) = sub n := Nat.add_sub_of_le hi
      have hA (k : Fin 4) : ∀ᵐ x ∂μ', ‖a i (idx n) k x‖ ≤ B i := by
        have hk := hUniform i (sub n - start i) k
        rw [hIndex] at hk
        exact ae_mono (Measure.restrict_mono hOU le_rfl) hk
      have hNow := (hStageBounds i).2.2.2.2 (g (idx n) - startAll i)
      have hRows := deck_native_chart_rows basisColor sNow O' hO' (hOU.trans hULocBall)
        (hOU.trans hULocInner) EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas δAtlas M (B i)
        hQAtlas hC₃Atlas.le hC₆Atlas.le ⟨hNow.2.1, hNow.2.2.1⟩ hA
      exact ⟨fun k => ⟨hRows.1 k, hA k⟩, hRows.2⟩
    let firstRow (n : ℕ) (d : DeckGroup ν) (i j : Option I) :=
      overlapRelativeRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
    let secondRow (n : ℕ) (d : DeckGroup ν) (i j : Option I) :=
      overlapRelativeSecondRow (fibreStage n d i j) (pulledA n d i j) (a i (idx n))
        (pulledJ n d i j) (Jdel i (idx n))
    change ∀ d i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ W₀ : Set E4, IsOpen W₀ →
      IsCompact (closure W₀) → closure W₀ ⊆ Wlim d i j → ∀ᶠ n in atTop,
      let μ₀ := (volume : Measure E4).restrict W₀
      MatrixOverlapJet W₀ (fibreStage n d i j) (firstRow n d i j) (secondRow n d i j) ∧
      (eLpNorm (fibreStage n d i j) 6 μ₀).toReal ≤ C ∧
      (∀ k, (eLpNorm (firstRow n d i j k) 6 μ₀).toReal ≤ C) ∧
      (∀ l k, (eLpNorm (secondRow n d i j l k) 6 μ₀).toReal ≤ C)
    intro d i j
    refine ⟨deckWindowBudget op (4 * B j) (B i) (16 * Dv) Dv,
      deckWindowBudget_nonneg op _ _ _ _ hOp.le
        (mul_nonneg (by norm_num) (hB j)) (hB i) (by positivity) hDv, ?_⟩
    intro W₀ hW₀ hCompact₀ hWithin
    have hLeft : W₀ ⊆ Uloc := fun x hx => (hWithin (subset_closure hx)).1
    have hLeftBall : W₀ ⊆ Ball := hLeft.trans hULocBall
    have hTail : ∀ᶠ n in atTop, max (start i) (start j) ≤ sub n :=
      hSub.tendsto_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hTail, hMoves d i j (closure W₀) hCompact₀ hWithin,
      hCommonRows d i j (closure W₀) hCompact₀ hWithin] with n hn hMove hAE
    let c := r⁻¹ • (Oaxis d (centerAll i + off (sub n)) - off (sub n) - centerAll j)
    let E := orthogonalAffineHomeomorph c (Oaxis d)
    let Wj := E '' W₀
    have hAff : move n d i j = actualOrthogonalAffine c (Oaxis d) := by
      funext x
      exact moving_deck_orthogonal_formula r hr (centerAll i) (centerAll j) (off (sub n)) (Oaxis d) x
    have hPullW : actualOrthogonalAffine c (Oaxis d) ⁻¹' Wj = W₀ := by
      change E ⁻¹' (E '' W₀) = W₀
      exact E.injective.preimage_image _
    have hOpenWj : IsOpen Wj := E.isOpenMap W₀ hW₀
    have hRight : Wj ⊆ Uloc := by
      rintro x ⟨y, hy, rfl⟩
      change actualOrthogonalAffine c (Oaxis d) y ∈ Uloc
      rw [← hAff]
      exact hMove (subset_closure hy)
    obtain ⟨hAᵢ, hJᵢ⟩ := hChart n i ((le_max_left ..).trans hn) W₀ hW₀ hLeft
    obtain ⟨hAⱼ, hJⱼ⟩ := hChart n j ((le_max_right ..).trans hn) Wj hOpenWj hRight
    obtain ⟨hUᵢ, hPᵢ⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
      W₀ (w n i) (u i (idx n)) hW₀ hLeftBall (hWeakGauge n i) (hValue n i)
    obtain ⟨hUⱼ, hPⱼ⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
      Wj (w n j) (u j (idx n)) hOpenWj (hRight.trans hULocBall) (hWeakGauge n j) (hValue n j)
    have hPulledGauge := deck_pulled_gauge_rows c (Oaxis d) (τdeck d) Wj hOpenWj (u j (idx n))
      (fun k x => (w n j).2.1 k x) hUⱼ hPⱼ
    dsimp only at hPulledGauge
    rw [hPullW, ← hAff] at hPulledGauge
    simp only [deck_rotation_entry] at hPulledGauge
    have hPulledNative := deck_pulled_native_rows c (Oaxis d) Wj hOpenWj (hRight.trans hULocBall)
      (a j (idx n)) (Jdel j (idx n)) (B j) Dv (hB j) hDv hAⱼ hJⱼ
    dsimp only at hPulledNative
    rw [hPullW, ← hAff] at hPulledNative
    simp only [deck_rotation_entry] at hPulledNative
    obtain ⟨hUᵣ, hPᵣ⟩ := hPulledGauge
    obtain ⟨hAᵣ, hJᵣ⟩ := hPulledNative
    have hOn := ae_mono (Measure.restrict_mono (μ := (volume : Measure E4))
        (subset_closure (s := W₀)) le_rfl) hAE
    have hRelative := relative_w26_of_common_gauge_rows W₀ (pulledGauge n d i j) (u i (idx n))
      (input n i) (pulledA n d i j) (a i (idx n)) (pulledD n d i j) (fun k x => (w n i).2.1 k x)
      (pulledJ n d i j) (Jdel i (idx n)) hW₀ hLeftBall hUᵣ hUᵢ hPᵣ hPᵢ
      (Filter.Eventually.mono (f := ae ((volume : Measure E4).restrict W₀)) hOn
        (fun _ hx => hx.2.2.2.2))
      (Filter.Eventually.mono (f := ae ((volume : Measure E4).restrict W₀)) hOn
        (fun _ hx => hx.2.2.2.1))
      (fun k => ⟨(hAᵣ k).1, (hAᵢ k).1⟩)
      (fun l k => ⟨(hJᵣ l k).1, (hJᵢ l k).1, (hJᵣ l k).2.2, (hJᵢ l k).2.2⟩)
    have hNorm := deck_window_bounds W₀ hLeftBall op (4 * B j) (B i) (16 * Dv) Dv
      hOp.le (mul_nonneg (by norm_num) (hB j)) (hB i) (by positivity) hDv hReadBound (fibreStage n d i j)
      (pulledA n d i j) (a i (idx n)) (pulledJ n d i j) (Jdel i (idx n)) hRelative
      (fun x => su2_norm_le_one (pulledGauge n d i j x * (u i (idx n) x)⁻¹))
      (fun k => (hAᵣ k).2) (fun k => (hAᵢ k).2)
      (fun l k => ⟨(hJᵣ l k).1, (hJᵣ l k).2.1⟩)
      (fun l k => ⟨(hJᵢ l k).1, (hJᵢ l k).2.1⟩)
    exact ⟨the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet W₀
      (fibreStage n d i j) (pulledA n d i j) (a i (idx n)) (pulledJ n d i j) (Jdel i (idx n))
      hRelative, hNorm⟩
  · exact Or.inr hFar


end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsSameMovingDeckRelativeWeakJets

-- Keep the proof's recursion allowance for the separately appended whole-type check.
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
