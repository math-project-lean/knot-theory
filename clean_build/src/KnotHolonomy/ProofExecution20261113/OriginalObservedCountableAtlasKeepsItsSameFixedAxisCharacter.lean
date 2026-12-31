import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasKeepsItsSameAxisLiftAndCurvature

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasKeepsItsSameFixedAxisCharacter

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

def ExpectedActualObservedCountableAtlasKeepsItsSameFixedAxisCharacter : Prop :=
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
                                         Matrix.trace (τdeck d : Matrix2))))))) ∨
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


open scoped Convolution
set_option backward.isDefEq.respectTransparency false
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

private abbrev unitVolume : Measure E4 := (volume : Measure E4).restrict Ball

private theorem continuous_integrable_unit {F : Type*} [NormedAddCommGroup F]
    {f : E4 → F} (hf : Continuous f) : Integrable f unitVolume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem affine_nonnegative_unit_bound {f : E4 → ℝ} (hf : Integrable f unitVolume)
    (hf₀ : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 1 / 2 ≤ a) (b : E4)
    (hball : MapsTo (fun z => b + a • z) Ball Ball) :
    (∫ z, f (b + a • z) ∂unitVolume) ≤ 16 * ∫ z, f z ∂unitVolume := by
  have ha₀ : 0 < a := by linarith
  let D : E4 →L[ℝ] E4 := a • ContinuousLinearMap.id ℝ E4
  have hderiv (z : E4) : HasFDerivAt (fun x => b + a • x) D z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).const_add b
  have hinj : Function.Injective (fun z : E4 => b + a • z) := by
    intro u v huv
    have h : a • u = a • v := add_left_cancel huv
    simpa [smul_smul, ha₀.ne'] using congrArg (fun z : E4 => a⁻¹ • z) h
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp
  have hdet : |D.det| = a ^ 4 := by
    change |(a • LinearMap.id (R := ℝ) (M := E4)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, hdim, mul_one, abs_of_nonneg (by positivity)]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul (s := Ball) (volume : Measure E4)
    Metric.isOpen_ball.measurableSet (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn f
  simp_rw [hdet, smul_eq_mul, integral_const_mul] at hsub
  have hbound := setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall hball.image_subset)
  rw [hsub, mul_comm] at hbound
  have hle := (le_div_iff₀ (pow_pos ha₀ 4)).mpr hbound
  have ha4 : (1 / 16 : ℝ) ≤ a ^ 4 :=
    (show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) ha _)
  rw [div_eq_inv_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 16) ha4)
    (integral_nonneg hf₀))

private def halfSegment (x y : E4) (t : ℝ) : E4 := x + t • ((1 / 2 : ℝ) • (y - x))

private theorem smooth_half_segment_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E4 → F} (hf : ContDiff ℝ ∞ f) (y : E4) (hy : y ∈ Ball) :
    (∫ x, ‖f (halfSegment x y 1) - f x‖ ∂unitVolume) ≤
      16 * ∫ x, ‖fderiv ℝ f x‖ ∂unitVolume := by
  let J : Set ℝ := Ioc 0 1
  let ν : Measure ℝ := volume.restrict J
  let g := fderiv ℝ f
  let k := fun x t => ‖g (halfSegment x y t)‖
  have hg : Continuous g := hf.continuous_fderiv (by norm_num)
  have hk : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k halfSegment
    fun_prop
  have hprod : Integrable (Function.uncurry k) (unitVolume.prod ν) := by
    dsimp only [unitVolume, ν]
    rw [Measure.prod_restrict]
    exact (hk.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : E4) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self)
  have htime : ν.real univ = 1 := by simp [ν, J, measureReal_def, Real.volume_Ioc]
  have hxbound (x : E4) (hx : x ∈ Ball) : ‖(1 / 2 : ℝ) • (y - x)‖ ≤ 1 := by
    have hx' : ‖x‖ < 1 := by simpa [Ball] using hx
    have hy' : ‖y‖ < 1 := by simpa [Ball] using hy
    rw [norm_smul_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith [norm_sub_le y x]
  have hpt (x : E4) (hx : x ∈ Ball) :
      ‖f (halfSegment x y 1) - f x‖ ≤ ∫ t, k x t ∂ν := by
    let v := (1 / 2 : ℝ) • (y - x)
    have hpath (t : ℝ) : HasDerivAt (fun s => halfSegment x y s) v t := by
      simpa [halfSegment, v] using HasDerivAt.const_add x ((hasDerivAt_id t).smul_const v)
    have hdF (t : ℝ) : HasDerivAt (fun s => f (halfSegment x y s))
        (g (halfSegment x y t) v) t :=
      (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hpath t)
    have hc : Continuous (fun t => g (halfSegment x y t) v) := by unfold halfSegment; fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdF t)
      (hc.intervalIntegrable (μ := volume) 0 1)
    have hFTC' : (∫ t, g (halfSegment x y t) v ∂ν) = f (halfSegment x y 1) - f x := by
      simpa [ν, J, intervalIntegral.integral_of_le zero_le_one, halfSegment, v] using hFTC
    rw [← hFTC']
    refine (norm_integral_le_integral_norm _).trans ?_
    have hkc : Continuous (k x) := by unfold k halfSegment; fun_prop
    refine setIntegral_mono_on (hc.norm.intervalIntegrable 0 1).1
      (hkc.intervalIntegrable 0 1).1 measurableSet_Ioc (fun t _ => ?_)
    exact ((g (halfSegment x y t)).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hxbound x hx))
  have hbound (t : ℝ) (ht : t ∈ J) :
      (∫ x, k x t ∂unitVolume) ≤ 16 * ∫ z, ‖g z‖ ∂unitVolume := by
    let a := 1 - t / 2
    let b := (t / 2) • y
    have ha : 1 / 2 ≤ a := by have h := ht.2; dsimp [a]; linarith
    have he (x : E4) : halfSegment x y t = b + a • x := by
      simp only [halfSegment, a, b, smul_sub, sub_smul, one_smul, mul_smul, div_eq_mul_inv]; abel
    have hmap : MapsTo (fun z => b + a • z) Ball Ball := by
      intro x hx
      have hx' : ‖x‖ < 1 := by simpa [Ball] using hx
      have hy' : ‖y‖ < 1 := by simpa [Ball] using hy
      have ha' : 0 < a := by linarith
      have ht' : 0 ≤ t / 2 := by have h := ht.1; linarith
      rw [Metric.mem_ball, dist_zero_right]
      calc
        _ ≤ ‖b‖ + ‖a • x‖ := norm_add_le _ _
        _ = (t / 2) * ‖y‖ + a * ‖x‖ := by
          simp only [b, norm_smul_of_nonneg ht', norm_smul_of_nonneg ha'.le]
        _ < (t / 2) * 1 + a * 1 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy'.le ht')
            (mul_lt_mul_of_pos_left hx' ha')
        _ = 1 := by dsimp [a]; ring
    simp only [k, he]
    exact affine_nonnegative_unit_bound (continuous_integrable_unit hg.norm)
      (fun z => norm_nonneg (g z)) ha b hmap
  calc
    _ ≤ ∫ x, ∫ t, k x t ∂ν ∂unitVolume :=
      setIntegral_mono_on (continuous_integrable_unit (by unfold halfSegment; fun_prop))
        hprod.integral_prod_left Metric.isOpen_ball.measurableSet hpt
    _ = ∫ t, ∫ x, k x t ∂unitVolume ∂ν := integral_integral_swap hprod
    _ ≤ ∫ _, (16 * ∫ z, ‖g z‖ ∂unitVolume) ∂ν :=
      setIntegral_mono_on hprod.integral_prod_right (integrable_const _) measurableSet_Ioc hbound
    _ = _ := by rw [integral_const, htime, one_smul]

private theorem unit_rotation_preserving (R : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving R unitVolume unitVolume := by
  have h := R.measurePreserving
  have hp : R ⁻¹' Ball = Ball := by
    ext x
    simp [Ball, Metric.mem_ball, dist_zero_right]
  simpa [unitVolume, hp] using h.restrict_preimage (Metric.isOpen_ball.measurableSet : MeasurableSet Ball)

private theorem smooth_unit_rotation_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E4 → F} (hf : ContDiff ℝ ∞ f) (R : E4 ≃ₗᵢ[ℝ] E4) :
    (∫ x, ‖f (R x) - f x‖ ∂unitVolume) ≤ 64 * ∫ x, ‖fderiv ℝ f x‖ ∂unitVolume := by
  let v := unitVolume.real Set.univ
  let G := ∫ x, ‖fderiv ℝ f x‖ ∂unitVolume
  let d (x y : E4) : ℝ := ‖f y - f x‖
  let h (x y : E4) : ℝ := ‖f (halfSegment x y 1) - f x‖
  have hv : 0 < v := by
    rw [show v = (volume : Measure E4).real Ball by simp [v, measureReal_def, unitVolume]]
    exact ENNReal.toReal_pos
      (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩))
      measure_ball_lt_top.ne
  have intPair {f : E4 × E4 → ℝ} (hf : Continuous f) :
      Integrable f (unitVolume.prod unitVolume) := by
    rw [unitVolume, Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : E4) 1).prod
      (isCompact_closedBall (0 : E4) 1))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hhInt : Integrable (Function.uncurry h) (unitVolume.prod unitVolume) :=
    intPair (by unfold Function.uncurry h halfSegment; fun_prop)
  have hdInt : Integrable (Function.uncurry d) (unitVolume.prod unitVolume) :=
    intPair (by unfold Function.uncurry d; fun_prop)
  have hhalf (x y : E4) : halfSegment x y 1 = halfSegment y x 1 := by
    simp only [halfSegment, one_smul, smul_sub]
    have ex (a : E4) : a - (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • a := by
      conv_lhs => lhs; rw [← one_smul ℝ a]
      rw [← sub_smul]
      norm_num
    calc
      _ = x - (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by abel
      _ = (1 / 2 : ℝ) • x + (y - (1 / 2 : ℝ) • y) := by rw [ex, ex]
      _ = _ := by abel
  let osc := ∫ x, ∫ y, d x y ∂unitVolume ∂unitVolume
  have hosc : osc ≤ 32 * v * G := by
    have hleft : (∫ x, ∫ y, h x y ∂unitVolume ∂unitVolume) ≤ v * (16 * G) := by
      rw [integral_integral_swap hhInt, ← show (∫ _x : E4, (16 * G) ∂unitVolume) =
        v * (16 * G) by rw [integral_const, smul_eq_mul]]
      exact setIntegral_mono_on hhInt.integral_prod_right (integrable_const _)
        Metric.isOpen_ball.measurableSet (fun y hy => smooth_half_segment_integral hf y hy)
    have hright : (∫ x, ∫ y, h y x ∂unitVolume ∂unitVolume) =
        ∫ x, ∫ y, h x y ∂unitVolume ∂unitVolume := by
      exact (integral_integral_swap hhInt).symm
    have hdiag (x : E4) : (∫ y, d x y ∂unitVolume) ≤
        (∫ y, h x y ∂unitVolume) + (∫ y, h y x ∂unitVolume) := by
      have hxy : Integrable (h x) unitVolume :=
        continuous_integrable_unit (by unfold h halfSegment; fun_prop)
      have hyx : Integrable (fun y => h y x) unitVolume :=
        continuous_integrable_unit (by unfold h halfSegment; fun_prop)
      rw [← integral_add hxy hyx]
      apply integral_mono (continuous_integrable_unit (by unfold d; fun_prop)) (hxy.add hyx)
      intro y
      have H := norm_sub_le_norm_sub_add_norm_sub (f y) (f (halfSegment x y 1)) (f x)
      rw [norm_sub_rev (f y) (f (halfSegment x y 1))] at H
      exact H.trans_eq (by
        change _ = ‖f (halfSegment x y 1) - f x‖ + ‖f (halfSegment y x 1) - f y‖
        rw [← hhalf x y, add_comm])
    dsimp [osc]
    calc
      _ ≤ ∫ x, (∫ y, h x y ∂unitVolume) + (∫ y, h y x ∂unitVolume) ∂unitVolume :=
        integral_mono (hdInt.integral_prod_left) (hhInt.integral_prod_left.add hhInt.integral_prod_right) hdiag
      _ = _ + _ := integral_add hhInt.integral_prod_left hhInt.integral_prod_right
      _ ≤ 32 * v * G := by rw [hright]; linarith
  have hp := unit_rotation_preserving R
  have hdrot : (∫ x, ∫ y, d (R x) y ∂unitVolume ∂unitVolume) = osc :=
    hp.integral_comp R.toHomeomorph.measurableEmbedding (fun x => ∫ y, d x y ∂unitVolume)
  have htri (x : E4) : v * ‖f (R x) - f x‖ ≤
      (∫ y, d (R x) y ∂unitVolume) + (∫ y, d x y ∂unitVolume) := by
    have h₁ : Integrable (d (R x)) unitVolume := continuous_integrable_unit (by unfold d; fun_prop)
    have h₂ : Integrable (d x) unitVolume := continuous_integrable_unit (by unfold d; fun_prop)
    rw [← integral_add h₁ h₂, ← show (∫ _y : E4, ‖f (R x) - f x‖ ∂unitVolume) =
      v * ‖f (R x) - f x‖ by rw [integral_const, smul_eq_mul]]
    refine integral_mono (integrable_const _) (h₁.add h₂) (fun y => ?_)
    have H := norm_sub_le_norm_sub_add_norm_sub (f (R x)) (f y) (f x)
    simpa [d, norm_sub_rev (f (R x))] using H
  have hle : v * (∫ x, ‖f (R x) - f x‖ ∂unitVolume) ≤ 64 * v * G := by
    rw [← integral_const_mul]
    have hint₁ : Integrable (fun x => ∫ y, d (R x) y ∂unitVolume) unitVolume :=
      hp.integrable_comp_of_integrable hdInt.integral_prod_left
    have hint₂ : Integrable (fun x => ∫ y, d x y ∂unitVolume) unitVolume := hdInt.integral_prod_left
    calc
      _ ≤ ∫ x, (∫ y, d (R x) y ∂unitVolume) + (∫ y, d x y ∂unitVolume) ∂unitVolume :=
        integral_mono ((continuous_integrable_unit (by fun_prop)).const_mul _) (hint₁.add hint₂) htri
      _ = osc + osc := by rw [integral_add hint₁ hint₂, hdrot]
      _ ≤ _ := by linarith
  apply (mul_le_mul_iff_right₀ hv).mp
  calc
    _ ≤ 64 * v * G := hle
    _ = _ := by change 64 * v * G = v * (64 * G); ring


open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixRep)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open private tangential_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (normalRotation)

private theorem fixed_of_normal_projection {ν : ℕ} [NeZero ν]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (hO : ∀ (k : ℤ) (x : E4), O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x)
    (d : DeckGroup ν) (x : E4) (hx : ASDGeometry.normalProjection x = 0) : O d x = x := by
  let k : ℤ := Int.ofNat (Multiplicative.toAdd d).val
  have hk : Multiplicative.ofAdd (k : ZMod ν) = d := by
    have hCast : (k : ZMod ν) = Multiplicative.toAdd d :=
      (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd d))
    exact congrArg Multiplicative.ofAdd hCast
  rw [← hk, hO]
  change ASDGeometry.tangentialProjection x +
    ASDGeometry.normalInclusion (normalRotation (ASDAdjoint.deckCircle ν k)
      (ASDGeometry.normalProjection x)) = x
  rw [hx, map_zero, map_zero, add_zero]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact (tangential_apply x).1
  · exact (tangential_apply x).2.1
  · exact (tangential_apply x).2.2.1.trans
      ((congrArg (fun z => z 0) hx).symm.trans (normalProjection_apply x).1)
  · exact (tangential_apply x).2.2.2.trans
      ((congrArg (fun z => z 1) hx).symm.trans (normalProjection_apply x).2)

private theorem trace_frame_conjugation (g τ : SU2) :
    Matrix.trace (((g⁻¹ : SU2) : Matrix2) * (τ : Matrix2) * (g : Matrix2)) =
      Matrix.trace (τ : Matrix2) := by
  have hunit : (g : Matrix2) * ((g⁻¹ : SU2) : Matrix2) = 1 :=
    congrArg (fun a : SU2 => (a : Matrix2)) (mul_inv_cancel g)
  rw [Matrix.trace_mul_cycle, hunit, one_mul]

private theorem trace_tendsto {ι : Type} {l : Filter ι} {f : ι → Matrix2} {a : Matrix2}
    (h : Tendsto f l (𝓝 a)) : Tendsto (fun n => Matrix.trace (f n)) l (𝓝 (Matrix.trace a)) := by
  have hc : Continuous (fun M : Matrix2 => Matrix.trace M) :=
    continuous_finsetSum _ (fun i _ => continuous_apply_apply i i)
  exact hc.continuousAt.tendsto.comp h

private theorem selected_representative_trace {K : Set E4} (h : ℕ → E4 → Matrix2)
    (D : ℕ → Fin 4 → E4 → Matrix2) (L : OverlapWindowLimit K)
    (hL : OverlapWindowLimitOf h D L) (x : E4) (hx : x ∈ K) (xseq : ℕ → E4)
    (hxseq : Tendsto xseq atTop (𝓝 x)) (hmem : ∀ᶠ n in atTop, xseq n ∈ K)
    (c : ℂ)
    (hTrace : ∀ᶠ n in atTop, ∀ hm : xseq n ∈ K, Matrix.trace (L.rep n ⟨xseq n, hm⟩) = c) :
    Matrix.trace (onAmbient L.value x) = c := by
  classical
  let z (n : ℕ) : K := if h : xseq n ∈ K then ⟨xseq n, h⟩ else ⟨x, hx⟩
  have hz : Tendsto z atTop (𝓝 ⟨x, hx⟩) := by
    apply tendsto_subtype_rng.mpr
    apply hxseq.congr'
    filter_upwards [hmem] with n hn
    simp [z, hn]
  have hpoint : Tendsto (fun n => L.rep n (z n)) atTop (𝓝 (L.value ⟨x,hx⟩)) :=
    (continuous_eval : Continuous (fun p : (K →ᵇ Matrix2) × K => p.1 p.2)).continuousAt.tendsto.comp
      (hL.2.2.1.prodMk_nhds hz)
  have hh := trace_tendsto hpoint
  have hconst : Tendsto (fun n => Matrix.trace (L.rep n (z n))) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmem, hTrace] with n hn ht
    simpa [z, hn] using (ht hn).symm
  simpa [onAmbient, hx] using tendsto_nhds_unique hh hconst


open private dilRadius dilRadius_bounds tendsto_dilRadius mollBump
  tendsto_mollify_dilate_eLpNorm weak_ball_mollifier_deriv eLpNorm_add_le_real dir from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

private instance : IsFiniteMeasure unitVolume :=
  ⟨by rw [unitVolume, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private theorem weak_unit_approximation (f : E4 → Matrix2) (p : Fin 4 → E4 → Matrix2)
    (hf : MemLp f 2 unitVolume) (hp : ∀ i, MemLp (p i) 2 unitVolume)
    (h : ∀ i, overlapWeakDerivative Ball f (p i) i) :
    ∃ F : ℕ → E4 → Matrix2, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 unitVolume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => direction (F n) i x - p i x) 2 unitVolume)
        atTop (𝓝 0) := by
  let ep := ENNReal.ofReal (2 : ℝ)
  have hep : ep = 2 := by simp [ep]
  have hp1 : (1 : ℝ) ≤ 2 := by norm_num
  have hp_gt1 : (1 : ℝ) < 2 := by norm_num
  have hep1 : 1 ≤ ep := by rw [hep]; norm_num
  have hf' : MemLp f ep unitVolume := hep.symm ▸ hf
  have hp' (i : Fin 4) : MemLp (p i) ep unitVolume := hep.symm ▸ hp i
  let u := hf'.toLp f
  let g (i : Fin 4) := (hp' i).toLp (p i)
  have hWeak (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ Ball) (i : Fin 4) :
      (∫ x, ψ x • g i x ∂unitVolume) = -(∫ x, dir ψ i x • u x ∂unitVolume) := by
    have hgEq := (hp' i).coeFn_toLp
    have huEq := hf'.coeFn_toLp
    rw [integral_congr_ae (hgEq.mono fun x hx => congrArg (fun m : Matrix2 => ψ x • m) hx),
      integral_congr_ae (huEq.mono fun x hx => congrArg (fun m : Matrix2 => dir ψ i x • m) hx)]
    exact (h i ψ hψ hc hs).2.2
  let u₀ : E4 → Matrix2 := Ball.indicator u
  let g₀ : Fin 4 → E4 → Matrix2 := fun i => Ball.indicator (g i)
  have hu₀_mem : MemLp u₀ ep volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (Lp.memLp u)
  have hg₀_mem : ∀ i : Fin 4, MemLp (g₀ i) ep volume := fun i =>
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (Lp.memLp (g i))
  let fApprox : ℕ → E4 → Matrix2 := fun n =>
    (fun y => u₀ (dilRadius n • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      ((mollBump n).normed volume)
  have hMol := fun n => weak_ball_mollifier_deriv hp1 u g (fun ψ hψ i => hWeak ψ hψ.1 hψ.2.1 hψ.2.2 i) n
  have hf_smooth : ∀ n, ContDiff ℝ ∞ (fApprox n) ∧ HasCompactSupport (fApprox n) :=
    fun n => ⟨(hMol n).1, (hMol n).2.1⟩
  have hf_tendsto : Tendsto (fun n => eLpNorm (fun x => fApprox n x - u x) ep unitVolume) atTop (𝓝 0) := by
    have hGlobal := tendsto_mollify_dilate_eLpNorm hp_gt1 hu₀_mem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlobal (fun _ => bot_le)
      fun n => ?_
    calc
      eLpNorm (fun x => fApprox n x - u x) ep unitVolume
          = eLpNorm (fun x => fApprox n x - u₀ x) ep unitVolume := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
            simp [u₀, hx]
      _ ≤ eLpNorm (fun x => fApprox n x - u₀ x) ep volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
  have hdf_tendsto : ∀ i : Fin 4,
      Tendsto (fun n => eLpNorm (fun x => dir (fApprox n) i x - g i x) ep unitVolume) atTop (𝓝 0) := by
    intro i
    have hGlobal := tendsto_mollify_dilate_eLpNorm hp_gt1 (hg₀_mem i)
    have hScaleLim : Tendsto
        (fun n =>
          eLpNorm (fun x => ((fun y => g₀ i (dilRadius n • y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)) x -
            g₀ i x) ep volume +
          ENNReal.ofReal (1 - dilRadius n) * eLpNorm (g₀ i) ep volume)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (1 - dilRadius n) * eLpNorm (g₀ i) ep volume)
          atTop (𝓝 0) := by
        have hSub0 : Tendsto (fun n => ENNReal.ofReal (1 - dilRadius n)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => 1 - dilRadius n) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_dilRadius
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h1
        simpa using ENNReal.Tendsto.mul_const hSub0 (Or.inr (hg₀_mem i).eLpNorm_lt_top.ne)
      simpa only [zero_add] using hGlobal.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScaleLim (fun _ => bot_le)
      fun n => ?_
    let r := dilRadius n
    have hr_bounds := dilRadius_bounds n
    have hr_pos : 0 < r := by linarith [hr_bounds.1]
    let ρ := (mollBump n).normed (volume : Measure E4)
    let conv_g := (fun y => g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ
    have hConvSmul : ∀ x : E4,
        ((fun y => r • g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
          r • conv_g x := by
      intro x
      change (∫ y, ρ (x - y) • (r • g₀ i (r • y)) ∂volume) = r • ∫ y, ρ (x - y) • g₀ i (r • y) ∂volume
      simp_rw [smul_comm (ρ _) r]
      exact integral_smul r _
    have hEqB : (fun x => dir (fApprox n) i x - g i x) =ᵐ[unitVolume]
        (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [(hMol n).2.2 x hx i, hConvSmul x]
      dsimp only [g₀]
      rw [Set.indicator_of_mem hx]; module
    have hConvMeas : AEStronglyMeasurable conv_g volume :=
      ((hg₀_mem i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hr_pos.ne')).convolution _
        (mollBump n).continuous_normed.aestronglyMeasurable
    calc
      eLpNorm (fun x => dir (fApprox n) i x - g i x) ep unitVolume
          = eLpNorm (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) ep unitVolume :=
            eLpNorm_congr_ae hEqB
      _ ≤ eLpNorm (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) ep volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (fun x => r • (conv_g x - g₀ i x)) ep volume +
            eLpNorm (fun x => (r - 1) • g₀ i x) ep volume :=
            eLpNorm_add_le_real hep1
              ((hConvMeas.sub (hg₀_mem i).aestronglyMeasurable).const_smul r)
              ((hg₀_mem i).aestronglyMeasurable.const_smul (r - 1))
      _ = ENNReal.ofReal r * eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by
            have h1 := eLpNorm_const_smul r (fun x => conv_g x - g₀ i x) ep volume
            have h2 := eLpNorm_const_smul (r - 1) (g₀ i) ep volume
            change eLpNorm (r • fun x => conv_g x - g₀ i x) ep volume +
                eLpNorm ((r - 1) • g₀ i) ep volume = _
            refine (congrArg₂ (· + ·) h1 h2).trans ?_
            rw [Real.enorm_eq_ofReal hr_pos.le,
              show ‖r - 1‖ₑ = ENNReal.ofReal (1 - r) by
                rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (by linarith [hr_bounds.2.1]), neg_sub]]
      _ ≤ 1 * eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by
            have hr1 : ENNReal.ofReal r ≤ 1 := by
              simpa using ENNReal.ofReal_le_ofReal hr_bounds.2.1.le
            exact add_le_add (mul_le_mul_of_nonneg_right hr1 bot_le) le_rfl
      _ = eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by rw [one_mul]
  refine ⟨fApprox, fun n => (hf_smooth n).1, ?_, fun i => ?_⟩
  · have hE (n : ℕ) : eLpNorm (fun x => fApprox n x - u x) ep unitVolume =
        eLpNorm (fun x => fApprox n x - f x) ep unitVolume :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub
        (show (fun x => u x) =ᵐ[unitVolume] f from hf'.coeFn_toLp))
    simpa only [hep] using hf_tendsto.congr' (Filter.Eventually.of_forall hE)
  · have hE (n : ℕ) : eLpNorm (fun x => dir (fApprox n) i x - g i x) ep unitVolume =
        eLpNorm (fun x => direction (fApprox n) i x - p i x) ep unitVolume :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub
        (show (fun x => g i x) =ᵐ[unitVolume] p i from (hp' i).coeFn_toLp))
    simpa only [hep] using (hdf_tendsto i).congr' (Filter.Eventually.of_forall hE)

private theorem basis_operator_bound (D : E4 →L[ℝ] Matrix2) :
    ‖D‖ ≤ ∑ i : Fin 4, ‖D (S4StereographicMetric.basis i)‖ := by
  let b := S4StereographicMetric.basis
  apply ContinuousLinearMap.opNorm_le_bound D (Finset.sum_nonneg fun i _ => norm_nonneg (D (b i)))
  intro z
  have hz : z = ∑ i : Fin 4, z i • b i := by
    ext j
    simp [b, S4StereographicMetric.basis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    _ ≤ ∑ i : Fin 4, ‖D (z i • b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖z i‖ * ‖D (b i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin 4, ‖z‖ * ‖D (b i)‖ := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem limit_integral_of_norms {F : ℕ → E4 → Matrix2} {f : E4 → Matrix2}
    (hf : MemLp f 2 unitVolume) (hF : ∀ n, Integrable (F n) unitVolume)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 unitVolume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖F n x‖ ∂unitVolume) atTop (𝓝 (∫ x, ‖f x‖ ∂unitVolume)) := by
  apply tendsto_integral_of_L1'
  · exact Filter.Eventually.of_forall fun n => (hF n).norm
  let C := unitVolume Set.univ ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hlim : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 unitVolume * C) atTop (𝓝 0) := by
    simpa [hC] using ENNReal.Tendsto.mul_const h (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  have hmeas := (hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable
  exact (eLpNorm_mono ((hF n).aestronglyMeasurable.norm.sub
    hf.aestronglyMeasurable.norm) (fun x => abs_norm_sub_norm_le (F n x) (f x))).trans
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hmeas)

private theorem weak_unit_rotation_integral (f : E4 → Matrix2) (p : Fin 4 → E4 → Matrix2)
    (hf : MemLp f 2 unitVolume) (hp : ∀ i, MemLp (p i) 2 unitVolume)
    (h : ∀ i, overlapWeakDerivative Ball f (p i) i) (R : E4 ≃ₗᵢ[ℝ] E4) :
    (∫ x, ‖f (R x) - f x‖ ∂unitVolume) ≤ 64 * ∑ i, ∫ x, ‖p i x‖ ∂unitVolume := by
  obtain ⟨F, hF, hconv, hPconv⟩ := weak_unit_approximation f p hf hp h
  have hR := unit_rotation_preserving R
  let d (a : E4 → Matrix2) (x : E4) := a (R x) - a x
  have hdMem : MemLp (d f) 2 unitVolume :=
    (hf.comp_measurePreserving hR).sub hf
  have hdConv : Tendsto (fun n => eLpNorm (fun x => d (F n) x - d f x) 2 unitVolume)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hconv.add hconv) (fun _ => bot_le) fun n => ?_
    let g := fun x => F n x - f x
    have hg : AEStronglyMeasurable g unitVolume :=
      (hF n).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable
    have he : (fun x => d (F n) x - d f x) = g ∘ R - g := by
      funext x
      dsimp [d, g]
      abel
    rw [he]
    calc
      _ ≤ eLpNorm (g ∘ R) 2 unitVolume + eLpNorm g 2 unitVolume :=
        eLpNorm_sub_le (by norm_num)
      _ = _ := by rw [eLpNorm_comp_measurePreserving hg hR]
  have hdLim := limit_integral_of_norms hdMem
    (fun n => continuous_integrable_unit (by unfold d; fun_prop)) hdConv
  have hPLim (i : Fin 4) := limit_integral_of_norms (hp i)
    (fun n => continuous_integrable_unit (by
      unfold direction
      exact ((hF n).continuous_fderiv (by norm_num)).clm_apply continuous_const))
    (hPconv i)
  have hsumLim := (tendsto_finsetSum Finset.univ (fun i _ => hPLim i)).const_mul 64
  apply le_of_tendsto_of_tendsto' hdLim hsumLim
  intro n
  refine (smooth_unit_rotation_integral (hF n) R).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hcts (i : Fin 4) : Continuous (fun x => ‖direction (F n) i x‖) := by
    unfold direction
    exact (((hF n).continuous_fderiv (by norm_num)).clm_apply continuous_const).norm
  rw [← integral_finsetSum _ (fun i _ => continuous_integrable_unit (hcts i))]
  apply integral_mono (continuous_integrable_unit (((hF n).continuous_fderiv (by norm_num)).norm))
    (continuous_integrable_unit (continuous_finsetSum _ (fun i _ => hcts i)))
  intro x
  exact basis_operator_bound (fderiv ℝ (F n) x)


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative
   the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads)
open private affine_pull_integral affine_pull_ae affine_map_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private norm_matrix_mul_le mulBoundConst mulBoundConst_pos su2_norm_le_one
  memLp_matrix_mul_left_top memLp_matrix_mul_right_top memLp_matrixRead overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem centered_image_ball (z : E4) (r : ℝ) (hr : 0 < r) :
    (fun y : E4 => z + r • y) '' Ball = Metric.ball z r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ‖y‖ < 1 := by simpa [Ball] using hy
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left hy' hr
  · intro hx
    have hx' : ‖x - z‖ < r := by simpa [dist_eq_norm] using hx
    refine ⟨r⁻¹ • (x - z), ?_, ?_⟩
    · rw [Ball, Metric.mem_ball, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hr.le)]
      simpa [hr.ne'] using mul_lt_mul_of_pos_left hx' (inv_pos.mpr hr)
    · simp [smul_smul, hr.ne']

private theorem shrinking_ball_volume (z : E4) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (volume : Measure E4) (Metric.ball z (r n))) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n => ENNReal.ofReal ((r n) ^ Module.finrank ℝ E4)) atTop (𝓝 0) := by
    have hn : Module.finrank ℝ E4 ≠ 0 := by simp
    simpa [hn, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0 ^ Module.finrank ℝ E4)).comp
      (hlim.pow (Module.finrank ℝ E4))
  have hb : (volume : Measure E4) (Metric.ball (0 : E4) 1) ≠ ⊤ := measure_ball_lt_top.ne
  simpa only [Measure.addHaar_ball_of_pos _ _ (hr _), zero_mul] using
    ENNReal.Tendsto.mul_const h₀ (Or.inr hb)

private theorem rescaled_four_norm_small (z : E4) (W : Set E4) (P : E4 → Matrix2)
    (hP : MemLp P 4 ((volume : Measure E4).restrict W))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (hsub : ∀ n, Metric.ball z (r n) ⊆ W) :
    (∀ n, MemLp (fun y => r n • P (z + r n • y)) 4 unitVolume) ∧
      Tendsto (fun n => ∫ y, ‖r n • P (z + r n • y)‖ ∂unitVolume) atTop (𝓝 0) := by
  have hmem (n : ℕ) : MemLp (fun y => r n • P (z + r n • y)) 4 unitVolume := by
    change MemLp (r n • (P ∘ fun y : E4 => z + r n • y)) 4 unitVolume
    apply MemLp.const_smul _ _
    apply (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads z (r n) Ball
      (hr n) Metric.isOpen_ball.measurableSet).1
    rw [centered_image_ball z (r n) (hr n)]
    exact hP.mono_measure (Measure.restrict_mono (hsub n) le_rfl)
  refine ⟨hmem, ?_⟩
  have hpow : Integrable (fun x => ‖P x‖ ^ (4 : ℕ)) (volume.restrict W) :=
    hP.integrable_norm_pow (by norm_num)
  have hvol : Tendsto (fun n => (volume : Measure E4).restrict W (Metric.ball z (r n)))
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (shrinking_ball_volume z hr hlim) (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  have hi := hpow.tendsto_setIntegral_nhds_zero hvol
  have hI : Tendsto (fun n => ∫ y, ‖r n • P (z + r n • y)‖ ^ (4 : ℕ) ∂unitVolume) atTop (𝓝 0) := by
    apply hi.congr' (Filter.Eventually.of_forall (fun n => ?_))
    have hB : MeasurableSet (Metric.ball z (r n)) := Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_restrict hB, Set.inter_eq_left.mpr (hsub n)]
    rw [show (∫ y, ‖r n • P (z + r n • y)‖ ^ (4 : ℕ) ∂unitVolume) =
        (r n) ^ 4 * (∫ y, ‖P (z + r n • y)‖ ^ (4 : ℕ) ∂unitVolume) by
      rw [← integral_const_mul]; congr 1; funext y
      rw [norm_smul_of_nonneg (hr n).le, mul_pow]]
    rw [affine_pull_integral z (r n) (hr n) Ball (fun x => ‖P x‖ ^ (4 : ℕ)),
      centered_image_ball z (r n) (hr n), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (hr n).ne'), one_mul]
  have heq (n : ℕ) : eLpNorm (fun y => r n • P (z + r n • y)) 4 unitVolume =
      ENNReal.ofReal ((∫ y, ‖r n • P (z + r n • y)‖ ^ (4 : ℕ) ∂unitVolume) ^ (1 / 4 : ℝ)) := by
    simpa [Real.rpow_natCast, one_div] using
      (hmem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h4 : Tendsto (fun n => eLpNorm (fun y => r n • P (z + r n • y)) 4 unitVolume)
      atTop (𝓝 0) := by
    simp_rw [heq]
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ)))).continuousAt.tendsto.comp hI
  let C := unitVolume Set.univ ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hRight := ENNReal.Tendsto.mul_const h4 (Or.inr hC)
  have h1 : Tendsto (fun n => eLpNorm (fun y => r n • P (z + r n • y)) 1 unitVolume)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [C] using hRight) (fun _ => bot_le) (fun n =>
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 4) (by norm_num) (hmem n).aestronglyMeasurable)
  have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  have hEq (n : ℕ) : (eLpNorm (fun y => r n • P (z + r n • y)) 1 unitVolume).toReal =
      ∫ y, ‖r n • P (z + r n • y)‖ ∂unitVolume := by
    rw [integral_norm_eq_lintegral_enorm (hmem n).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hmem n).aestronglyMeasurable]
  simpa only [Function.comp_def, hEq, ENNReal.toReal_zero] using h2

private theorem scaled_rotation_tends_to_zero (z : E4) (W : Set E4)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hf : MemLp f 2 (volume.restrict W))
    (hP : ∀ i, MemLp (P i) 4 (volume.restrict W))
    (hWeak : ∀ i, overlapWeakDerivative W f (P i) i)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (hsub : ∀ n, Metric.ball z (r n) ⊆ W) :
    Tendsto (fun n => ∫ y, ‖f (z + r n • R y) - f (z + r n • y)‖ ∂unitVolume)
      atTop (𝓝 0) := by
  have hsmall := fun i => rescaled_four_norm_small z W (P i) (hP i) hr hlim hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_finsetSum Finset.univ (fun i _ => (hsmall i).2)).const_mul 64)
    (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
  let T : E4 → E4 := fun y => z + r n • y
  have hB : T '' Ball = Metric.ball z (r n) := centered_image_ball z (r n) (hr n)
  have hmem : MemLp (f ∘ T) 2 unitVolume :=
    (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads z (r n) Ball (hr n)
      Metric.isOpen_ball.measurableSet).1 2 f
      (hf.mono_measure (Measure.restrict_mono (hB.symm ▸ hsub n) le_rfl))
  have hrow (i : Fin 4) : overlapWeakDerivative Ball (f ∘ T)
      (fun y => r n • P i (T y)) i :=
    the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative z (r n) Ball f (P i) i
      (hr n) Metric.isOpen_ball
        (overlapWeakDerivative_restrict (hB.symm ▸ hsub n) (hWeak i))
  exact weak_unit_rotation_integral (f ∘ T) (fun i y => r n • P i (T y)) hmem
    (fun i => ((hsmall i).1 n).mono_exponent (by norm_num)) hrow R


open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_window_matrix_representatives_restrict_to_the_same_values)
open OriginalCoulombOverlapHasItsActualRelativeGauge (the_actual_weak_gauges_restrict_to_their_original_overlap)

private theorem norm_trace_bound (M : Matrix2) : ‖Matrix.trace M‖ ≤ 2 * ‖M‖ := by
  change ‖∑ i : Fin 2, M i i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hh (i : Fin 2) : ‖M i i‖ ≤ ‖M‖ := by
    exact (norm_le_pi_norm (M i) i).trans (norm_le_pi_norm M i)
  exact (Finset.sum_le_sum fun i _ => hh i).trans_eq (by simp)

private theorem gauge_rotation_trace_bound (g h τ : SU2) :
    ‖Matrix.trace ((h * τ * g⁻¹ : SU2) : Matrix2) - Matrix.trace (τ : Matrix2)‖ ≤
      (2 * mulBoundConst ^ 2) * ‖(h : Matrix2) - (g : Matrix2)‖ := by
  have eqTrace : Matrix.trace ((g * τ * g⁻¹ : SU2) : Matrix2) = Matrix.trace (τ : Matrix2) := by
    change Matrix.trace ((g : Matrix2) * (τ : Matrix2) * ((g⁻¹ : SU2) : Matrix2)) = _
    simpa only [inv_inv] using trace_frame_conjugation g⁻¹ τ
  rw [← eqTrace, ← Matrix.trace_sub]
  change ‖Matrix.trace (((h : Matrix2) * (τ : Matrix2) * ((g⁻¹ : SU2) : Matrix2)) -
      ((g : Matrix2) * (τ : Matrix2) * ((g⁻¹ : SU2) : Matrix2)))‖ ≤ _
  rw [← sub_mul, ← sub_mul]
  let X := (h : Matrix2) - (g : Matrix2)
  have hmul₁ := norm_matrix_mul_le X (τ : Matrix2)
  have hmul₂ := norm_matrix_mul_le (X * (τ : Matrix2)) ((g⁻¹ : SU2) : Matrix2)
  have hε : 0 ≤ mulBoundConst := mulBoundConst_pos.le
  have h₁ : ‖X * (τ : Matrix2)‖ ≤ mulBoundConst * ‖X‖ :=
    hmul₁.trans (mul_le_of_le_one_right (by positivity) (su2_norm_le_one τ))
  have h₂ : ‖X * (τ : Matrix2) * ((g⁻¹ : SU2) : Matrix2)‖ ≤
      mulBoundConst * (mulBoundConst * ‖X‖) :=
    (hmul₂.trans (mul_le_of_le_one_right (by positivity) (su2_norm_le_one g⁻¹))).trans
      (mul_le_mul_of_nonneg_left h₁ hε)
  exact (norm_trace_bound _).trans (by
    calc
      _ ≤ 2 * (mulBoundConst * (mulBoundConst * ‖X‖)) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
      _ = _ := by change _ = (2 * mulBoundConst ^ 2) * ‖X‖; ring)

private theorem actual_stage_fixed_trace {K : Set E4} (hK : IsCompact K)
    (z : E4) (hz : z ∈ interior K) (R : E4 ≃ₗᵢ[ℝ] E4)
    (u : E4 → SU2) (τ : SU2) (L : K →ᵇ Matrix2) (P : Fin 4 → E4 → Matrix2)
    (hU : MemLp (fun y => (u y : Matrix2)) 2 (volume.restrict (interior K)))
    (hP : ∀ i, MemLp (P i) 4 (volume.restrict (interior K)))
    (hWeak : ∀ i, overlapWeakDerivative (interior K) (fun y => (u y : Matrix2)) (P i) i)
    (hrep : MatrixRep K (fun y => ((u (z + R (y - z)) * τ * (u y)⁻¹ : SU2) : Matrix2)) L) :
    Matrix.trace (onAmbient L z) = Matrix.trace (τ : Matrix2) := by
  let W := interior K
  let f (y : E4) : Matrix2 := (u y : Matrix2)
  let g (y : E4) : ℂ := Matrix.trace (onAmbient L y)
  obtain ⟨hRepEq, hCont⟩ :=
    the_actual_window_matrix_representatives_restrict_to_the_same_values K W _
      L hK.isClosed.measurableSet.nullMeasurableSet interior_subset hrep
  have ht : Continuous (fun M : Matrix2 => Matrix.trace M) :=
    continuous_finsetSum _ (fun i _ => continuous_apply_apply i i)
  have hg : ContinuousOn g W := ht.comp_continuousOn hCont
  by_contra he
  let c : ℝ := ‖g z - Matrix.trace (τ : Matrix2)‖
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousWithinAt_iff.mp (hg z hz) (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hinside⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let r (n : ℕ) : ℝ := δ * ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrle (n : ℕ) : r n ≤ δ := by
    dsimp [r]
    exact mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hRlim : Tendsto r atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [r, Function.comp_def] using hh.const_mul δ
  have hsub (n : ℕ) : Metric.ball z (r n) ⊆ W :=
    (Metric.ball_subset_ball ((hrle n).trans (min_le_right _ _))).trans hinside
  have hFinal := scaled_rotation_tends_to_zero z W f P R hU hP hWeak hr hRlim hsub
  let B := 2 * mulBoundConst ^ 2
  have hB : 0 < B := by dsimp [B]; positivity [mulBoundConst_pos]
  have hV : 0 < unitVolume.real Set.univ := by
    rw [show unitVolume.real Set.univ = (volume : Measure E4).real Ball by
      simp [measureReal_def, unitVolume]]
    exact ENNReal.toReal_pos
      (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩))
      measure_ball_lt_top.ne
  have hLower (n : ℕ) : unitVolume.real Set.univ * (c / (2 * B)) ≤
      ∫ y, ‖f (z + r n • R y) - f (z + r n • y)‖ ∂unitVolume := by
    let T : E4 → E4 := fun y => z + r n • y
    have hTI : T '' Ball = Metric.ball z (r n) := centered_image_ball z (r n) (hr n)
    have hMem : MemLp (f ∘ T) 2 unitVolume :=
      (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads z (r n) Ball
        (hr n) Metric.isOpen_ball.measurableSet).1 2 f (hU.mono_measure
          (Measure.restrict_mono (hTI.symm ▸ hsub n) le_rfl))
    have hNorm : Integrable (fun y => ‖f (T (R y)) - f (T y)‖) unitVolume :=
      (((hMem.comp_measurePreserving (unit_rotation_preserving R)).sub hMem).integrable
        (by norm_num)).norm
    rw [← show (∫ _ : E4, c / (2 * B) ∂unitVolume) =
      unitVolume.real Set.univ * (c / (2 * B)) by rw [integral_const, smul_eq_mul]]
    apply integral_mono_ae (integrable_const _) hNorm
    have hLocal := hRepEq.filter_mono
      (ae_mono (Measure.restrict_mono (hTI.symm ▸ hsub n) le_rfl))
    have hAE := affine_pull_ae z (r n) (hr n) Ball hLocal
    filter_upwards [hAE, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyball
    have hyT : T y ∈ Metric.ball z (r n) := hTI ▸ ⟨y, hyball, rfl⟩
    have hdist : dist (T y) z < δ₁ := hyT.trans_le ((hrle n).trans (min_le_left _ _))
    have hclose := hnear (hsub n hyT) hdist
    rw [dist_eq_norm] at hclose
    have hunitary : z + R (T y - z) = T (R y) := by
      simp [T, map_smul, add_sub_cancel_left]
    have hUpper : ‖g (T y) - Matrix.trace (τ : Matrix2)‖ ≤
        B * ‖f (T (R y)) - f (T y)‖ := by
      have hg' : g (T y) = Matrix.trace (((u (T (R y)) * τ * (u (T y))⁻¹ : SU2)) : Matrix2) := by
        change Matrix.trace (onAmbient L (T y)) = _
        rw [show onAmbient L (T y) = _ from hy, hunitary]
      rw [hg']
      exact gauge_rotation_trace_bound (u (T y)) (u (T (R y))) τ
    have hTri := norm_sub_le_norm_sub_add_norm_sub (g z) (g (T y)) (Matrix.trace (τ : Matrix2))
    rw [norm_sub_rev (g z) (g (T y))] at hTri
    apply (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr
    change c ≤ ‖f (T (R y)) - f (T y)‖ * (2 * B)
    linarith [show ‖g z - Matrix.trace (τ : Matrix2)‖ = c from rfl]
  have hpos : 0 < unitVolume.real Set.univ * (c / (2 * B)) := by positivity
  obtain ⟨n, hn⟩ := (hFinal.eventually (gt_mem_nhds hpos)).exists
  exact (not_lt_of_ge (hLower n)) hn

private theorem affine_stage_input_memLp (A : E4 → V) (K : Set E4) (z : E4) (s : ℝ)
    (hA : MemLp A 4 (volume.restrict K)) (hs : 0 < s)
    (hImage : (fun y : E4 => z + s • y) '' ClosedBall ⊆ K) :
    MemLp (fun y => s • A (z + s • y)) 4 unitVolume := by
  change MemLp (s • (A ∘ fun y : E4 => z + s • y)) 4 unitVolume
  apply MemLp.const_smul _ _
  apply (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads z s Ball
    hs Metric.isOpen_ball.measurableSet).2.1
  exact hA.mono_measure (Measure.restrict_mono
    ((image_mono Metric.ball_subset_closedBall).trans hImage) le_rfl)

private theorem actual_gauge_weak_critical_rows (W : Set E4) (v : GaugeSecondJet)
    (u : E4 → SU2) (A a : Fin 4 → E4 → V)
    (hW : IsOpen W) (hWB : W ⊆ Ball)
    (hWeak : weakMatrixSecond v) (hRead : (fun x => v.1 x) =ᵐ[μ] fun x => (u x : Matrix2))
    (hA : ∀ i, MemLp (A i) 4 unitVolume) (ha : ∀ i, MemLp (a i) 4 unitVolume)
    (hD : ∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
      (u x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (u x : Matrix2)) :
    MemLp (fun x => (u x : Matrix2)) 2 (volume.restrict W) ∧
      (∀ i, MemLp (fun x => v.2.1 i x) 4 (volume.restrict W)) ∧
      ∀ i, overlapWeakDerivative W (fun x => (u x : Matrix2)) (fun x => v.2.1 i x) i := by
  obtain ⟨hu, hrows⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap W v u hW hWB hWeak hRead
  have hMeasure : (volume : Measure E4).restrict W ≤ μ := Measure.restrict_mono hWB le_rfl
  have : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨lt_of_le_of_lt (hMeasure univ) (measure_lt_top μ univ)⟩
  refine ⟨hu.mono_exponent le_top, fun i => ?_, fun i => (hrows i).2⟩
  have hLeft := memLp_matrix_mul_left_top hu (memLp_matrixRead ((hA i).mono_measure hMeasure))
  have hRight := memLp_matrix_mul_right_top (memLp_matrixRead ((ha i).mono_measure hMeasure)) hu
  exact MemLp.ae_eq ((hD.filter_mono (ae_mono hMeasure)).mono fun x hx => (hx i).symm)
    (hLeft.sub hRight)

private theorem chart_inverse_left (c y : E4) (r : ℝ) (hr : r ≠ 0) :
    c + r • (r⁻¹ • (y - c)) = y := by simp [smul_smul, hr]

private theorem chart_inverse_right (c x : E4) (r : ℝ) (hr : r ≠ 0) :
    r⁻¹ • (c + r • x - c) = x := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

private theorem same_chart_rotation_about_fixed_center (R : E4 ≃ₗᵢ[ℝ] E4) (a c x v : E4)
    (r : ℝ) (hr : r ≠ 0) (hfix : R x = x) :
    let f := fun y : E4 => c + r • y
    let p := fun y : E4 => r⁻¹ • (y - c)
    p (R (f v + a) - a) = p (x - a) + R (v - p (x - a)) := by
  intro f p
  have hfixed': x - a = f (p (x - a)) := (chart_inverse_left c (x - a) r hr).symm
  have hdiff : f v + a = x + r • (v - p (x - a)) := by
    calc
      f v + a = x + (f v - (x - a)) := by abel
      _ = x + (f v - f (p (x - a))) := congrArg (fun q => x + (f v - q)) hfixed'
      _ = x + r • (v - p (x - a)) := by
        simp only [f, smul_sub]
        abel
  rw [hdiff, map_add, map_smul, hfix]
  have happ := chart_inverse_right c (p (x - a) + R (v - p (x - a))) r hr
  change p (f _) = _ at happ
  rw [← happ]
  congr 1
  rw [show f (p (x - a) + R (v - p (x - a))) =
    f (p (x - a)) + r • R (v - p (x - a)) by simp [f, smul_add, add_assoc]]
  rw [← hfixed']
  abel

theorem the_actual_observed_countable_atlas_keeps_its_same_fixed_axis_character :
    ExpectedActualObservedCountableAtlasKeepsItsSameFixedAxisCharacter := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    OriginalObservedCountableAtlasKeepsItsSameAxisLiftAndCurvature.the_actual_observed_countable_atlas_keeps_its_same_axis_lift_and_curvature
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
    hαPositive, hαGlobal, hGlobalFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let fChart (i : Option I) (x : E4) := centerAll i + r • x
  let p (i : Option I) (x : E4) := r⁻¹ • (x - centerAll i)
  let Uphys (i : Option I) := fChart i '' Uloc
  obtain ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable,
    hDeckEnergy⟩ := hGlobalFrame
  refine ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable, ?_⟩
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
      hLimId, hLimDiag, hLimProduct, hSmoothRows, hGlobalLift⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, ?_⟩
    obtain ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, hAxisLift⟩ := hGlobalLift
    refine ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, ?_⟩
    obtain ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurv,
      hAxisASD, hAxisCov, hAxisEnergy⟩ := hAxisLift
    refine ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurv,
      hAxisASD, hAxisCov, hAxisEnergy, ?_⟩

    let seq (n : ℕ) := g (r₂ n)
    let yseq := y ∘ seq
    let rseq := ρ ∘ seq
    let off (n : ℕ) := (rseq n)⁻¹ •
      (yseq n - (x₀ + ASDGeometry.tangentialProjection (yseq n - x₀)))
    let Tlim (d : DeckGroup ν) (x : E4) := Oaxis d (x + b) - b
    let move (n : ℕ) (d : DeckGroup ν) (i j : Option I) (x : E4) :=
      p j (Oaxis d (fChart i x + off (sub n)) - off (sub n))
    let moveLim (d : DeckGroup ν) (i j : Option I) (x : E4) :=
      p j (Tlim d (fChart i x))
    let Wlim (d : DeckGroup ν) (i j : Option I) :=
      Uloc ∩ (moveLim d i j) ⁻¹' Uloc
    let τdeck := actualFiniteDeckLift ν ell
    let startAll (i : Option I) := i.elim offset offsets
    let vAll (i : Option I) := i.elim v₀ v
    let stageAll (i : Option I) := i.elim (sAtlas ⟨c₀, hc₀⟩) s
    let baseIndex (n : ℕ) := s₀ (n + Nbase)
    let Bmap (n : ℕ) (x : E4) := y n + ρ n • x
    let l (n : ℕ) := ρ n * r
    have hUloc : Uloc ⊆ Ball := Metric.ball_subset_ball (by norm_num)
    have hChartStage (i : Option I) (n : ℕ) (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball) :
        MemLp (fun x => ((stageAll i n).aGauge x : Matrix2)) 2 (volume.restrict W) ∧
          (∀ k, MemLp (fun x => (vAll i n).2.1 k x) 4 (volume.restrict W)) ∧
          ∀ k, overlapWeakDerivative W (fun x => ((stageAll i n).aGauge x : Matrix2))
            (fun x => (vAll i n).2.1 k x) k := by
      have hRaw (N : ℕ) (c : E4)
          (hPos : 0 < l (n + N))
          (hSupport : (fun x : E4 => Bmap (n + N) c + l (n + N) • x) '' ClosedBall ⊆ U)
          (Ain' : Fin 4 → XAtlas)
          (hSource' : ∀ k, (fun x => (Ain' k).val.1 x) =ᵐ[μ] fun x =>
            l (n + N) • A (baseIndex (n + N)) k (Bmap (n + N) c + l (n + N) • x)) :
          ∀ k, MemLp (fun x => (Ain' k).val.1 x) 4 unitVolume := by
        intro k
        exact MemLp.ae_eq (hSource' k).symm (affine_stage_input_memLp (A (baseIndex (n + N)) k) K₀ (Bmap (n + N) c) (l (n + N))
          (hA _ k) hPos (hSupport.trans (hUO.trans hOK)))
      cases i with
      | none =>
        have hh := hBounds₀ ⟨c₀, hc₀⟩
        have hL4 (k : Fin 4) : MemLp (fun x => (((sAtlas ⟨c₀,hc₀⟩ n).a k).val.1 x)) 4 unitVolume :=
          MemLp.ae_eq ((hh.2.2.2.2 n).1 k) (Lp.memLp ((sAtlas ⟨c₀,hc₀⟩ n).a₄ k))
        exact actual_gauge_weak_critical_rows W (v₀ n) (sAtlas ⟨c₀,hc₀⟩ n).aGauge
          (fun k x => (Ain₀ n k).val.1 x) (fun k x => ((sAtlas ⟨c₀,hc₀⟩ n).a k).val.1 x)
          hW hWB (hWeakGauge₀ n).1 (hWeakGauge₀ n).2
          (hRaw offset c₀ (hScale₀ n).2.2.1 (hScale₀ n).2.2.2.2 (Ain₀ n) (hAin₀ n))
          hL4 (hGaugeSource₀ n)
      | some i =>
        obtain ⟨hh, _, _, hSc, _, _, hInput, _, _, hWeak, _, hGauge, _⟩ := hEach i
        have hL4 (k : Fin 4) : MemLp (fun x => ((s i n).a k).val.1 x) 4 unitVolume :=
          MemLp.ae_eq ((hh.2.2.2.2 n).1 k) (Lp.memLp ((s i n).a₄ k))
        exact actual_gauge_weak_critical_rows W (v i n) (s i n).aGauge
          (fun k x => (Ain i n k).val.1 x) (fun k x => ((s i n).a k).val.1 x)
          hW hWB (hWeak n).1 (hWeak n).2
          (hRaw (offsets i) (z i) (hSc n).2.2.1 (hSc n).2.2.2.2 (Ain i n) (hInput n))
          hL4 (hGauge n)

    intro d x hx
    have hfix := fixed_of_normal_projection Oaxis hSpatial d x hx
    let y₀ := x - b
    let i := indexAt y₀
    let xloc := p i y₀
    have hiy : y₀ ∈ Uphys i := hAt y₀
    have hfp : fChart i xloc = y₀ := chart_inverse_left (centerAll i) y₀ r hr.ne'
    have hxloc : xloc ∈ Uloc := by
      obtain ⟨z', hz', he⟩ := hiy
      change fChart i z' = y₀ at he
      have hpz := chart_inverse_right (centerAll i) z' r hr.ne'
      change p i (fChart i z') = z' at hpz
      rw [he] at hpz
      change p i y₀ ∈ Uloc
      rwa [hpz]
    have hTlim : Tlim d y₀ = y₀ := by
      change Oaxis d (x - b + b) - b = x - b
      rw [sub_add_cancel, hfix]
    have hWloc : xloc ∈ Wlim d i i := by
      refine ⟨hxloc, ?_⟩
      change p i (Tlim d (fChart i xloc)) ∈ Uloc
      rwa [hfp, hTlim]
    obtain ⟨k, hk⟩ := (hKDeck d i i).2 xloc hWloc
    let K' := KDeck d i i k
    let N (n : ℕ) := rDeck (startDeck d i i k + n)
    let xSeq (n : ℕ) := p i (x - off (sub (N n)))
    have hN : Tendsto N atTop atTop := by
      simpa only [N, Function.comp_def, Nat.add_comm] using
        hrDeck.tendsto_atTop.comp (tendsto_add_atTop_nat (startDeck d i i k))
    have hLim : Tendsto xSeq atTop (𝓝 xloc) := by
      have hOff : Tendsto (fun n => off (sub (N n))) atTop (𝓝 b) := hOffTendsto.comp hN
      have hpC : Continuous (p i) := by unfold p; fun_prop
      exact hpC.continuousAt.tendsto.comp (tendsto_const_nhds.sub hOff)
    have hMem : ∀ᶠ n in atTop, xSeq n ∈ interior K' :=
      hLim.eventually (isOpen_interior.mem_nhds hk)
    have hKW : K' ⊆ Wlim d i i := ((hKDeck d i i).1 k).2.1
    have hBall : interior K' ⊆ Ball :=
      interior_subset.trans (hKW.trans (Set.inter_subset_left.trans hUloc))
    have hK' : IsCompact K' := ((hKDeck d i i).1 k).1
    have hTraceStage : ∀ᶠ n in atTop, ∀ h : xSeq n ∈ K',
        Matrix.trace ((LDeck d i i k).rep n ⟨xSeq n,h⟩) = Matrix.trace (τdeck d : Matrix2) := by
      filter_upwards [hMem] with n hn hm
      let q := seq (sub (N n)) - startAll i
      have hRead := hChartStage i q (interior K') isOpen_interior hBall
      have hRot (w : E4) : move (N n) d i i w = xSeq n + Oaxis d (w - xSeq n) :=
        same_chart_rotation_about_fixed_center (Oaxis d) (off (sub (N n))) (centerAll i) x w
          r hr.ne' hfix
      have hRep := (hLDeck d i i k).1 n
      have hRep' : MatrixRep K'
          (fun w => (((stageAll i q).aGauge (xSeq n + Oaxis d (w - xSeq n)) *
            τdeck d * ((stageAll i q).aGauge w)⁻¹ : SU2) : Matrix2))
          ((LDeck d i i k).rep n) := by
        change MatrixRep K'
          (fun w => (((stageAll i q).aGauge (move (N n) d i i w) *
            τdeck d * ((stageAll i q).aGauge w)⁻¹ : SU2) : Matrix2))
          ((LDeck d i i k).rep n) at hRep
        simpa only [hRot] using hRep
      have hVal := actual_stage_fixed_trace hK' (xSeq n) hn (Oaxis d) (stageAll i q).aGauge
        (τdeck d) ((LDeck d i i k).rep n) (fun k w => (vAll i q).2.1 k w)
        hRead.1 hRead.2.1 hRead.2.2 hRep'
      simpa [onAmbient, hm] using hVal
    have hTraceWindow := selected_representative_trace _ _ (LDeck d i i k) (hLDeck d i i k)
      xloc (interior_subset hk) xSeq hLim (hMem.mono fun _ hn => interior_subset hn)
      (Matrix.trace (τdeck d : Matrix2)) hTraceStage
    have hLocalTrace : Matrix.trace (liftLim d i i xloc) = Matrix.trace (τdeck d : Matrix2) :=
      ((congrArg Matrix.trace ((hEqDeck d i i k).1 hk)).symm.trans hTraceWindow)
    have hTlimMem : Tlim d y₀ ∈ Uphys i := by rwa [hTlim]
    have hg := hLiftPhysical d y₀ i i hiy hTlimMem
    change (Λ d y₀ : Matrix2) =
      (((Gu i (Tlim d y₀))⁻¹ : SU2) : Matrix2) * liftLim d i i xloc * (Gu i y₀ : Matrix2) at hg
    rw [hTlim] at hg
    let Gaxis : SU2 := ⟨liftLim d i i xloc, hSUDeck d i i xloc hWloc⟩
    change Matrix.trace (Λ d y₀ : Matrix2) = Matrix.trace (τdeck d : Matrix2)
    rw [hg]
    exact (trace_frame_conjugation (Gu i y₀) Gaxis).trans hLocalTrace
  · exact Or.inr hFar

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasKeepsItsSameFixedAxisCharacter

-- Keep the proof's recursion allowance for the separately appended whole-type check.
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
