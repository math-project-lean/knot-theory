import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsActualOverlapLimit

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
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (onAmbient)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)

def ExpectedActualOriginalObservedBubbleAtlasHasItsActualOverlapLimit : Prop :=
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
              (¬ (∀ᵐ x ∂((volume : Measure E4).restrict core), ∀ i j,
                actualCommonLimitCurvature basisColor (L ⟨c, hc⟩) x i j = 0)) ∧
              let I := {c : E4 // c ∈ centers}
              let u := t ∘ r
              let Uc : Set E4 := Metric.ball 0 (1 / 8)
              let T := actualAtlasCoordinateTransition (fun i : I => i.val) (fun i => radius i.val)
              let W := fun i j => Uc ∩ T i j ⁻¹' Uc
              let h := fun n (i j : I) => overlapGaugeValue (sAtlas i (u n)).aGauge
                ((sAtlas j (u n)).aGauge ∘ T i j)
              let aL := fun n (i : I) k x => ((sAtlas i (u n)).a k).val.1 x
              let aR := fun n (i j : I) k x => (radius i.val / radius j.val) • aL n j k (T i j x)
              let JL := fun n (i : I) l k x => ((sAtlas i (u n)).a k).val.2 l x
              let JR := fun n (i j : I) l k x =>
                (radius i.val / radius j.val)^2 • JL n j l k (T i j x)
              let D := fun n (i j : I) => overlapRelativeRow (h n i j) (aL n i) (aR n i j)
              (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (aL n i) (aR n i j) (JL n i) (JR n i j)) ∧
              ∀ (K : I × I → Set E4),
                (∀ i j, IsCompact (K (i,j)) ∧ K (i,j) ⊆ W i j) →
                ∃ (r' : ℕ → ℕ) (Lh : (ij : I × I) → OverlapWindowLimit (K ij)),
                  StrictMono r' ∧ StrictMono (t ∘ r ∘ r') ∧
                  (∀ i, NativeCoulombLimitOf (Metric.ball (0 : E4) (3 / 16)) core basisColor
                    (sAtlas i ∘ t ∘ r ∘ r') ⟨(L i).reps ∘ r', (L i).value, (L i).jet⟩) ∧
                  Tendsto (fun n => ∫ x in core, fAtlas (u (r' n)) c x) atTop (𝓝 β) ∧
                  (∀ i j, OverlapWindowLimitOf (fun n => h (r' n) i j)
                    (fun n => D (r' n) i j) (Lh (i,j))) ∧
                  (∀ i j x, x ∈ interior (K (i,j)) →
                    onAmbient (Lh (i,j)).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                  (∀ i x, x ∈ interior (K (i,i)) → onAmbient (Lh (i,i)).value x = 1) ∧
                  ∀ i j k x, x ∈ interior (K (i,j)) → T i j x ∈ interior (K (j,k)) →
                    x ∈ interior (K (i,k)) →
                    onAmbient (Lh (i,j)).value x * onAmbient (Lh (j,k)).value (T i j x) =
                      onAmbient (Lh (i,k)).value x)) ∧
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


set_option Elab.async false
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
  (the_same_actual_observed_bubble_atlas_has_its_same_positive_native_limit)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets
  (the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
  (the_same_actual_overlap_jets_have_one_subsequence_on_their_separate_windows
    the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
    the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
    the_actual_window_matrix_representatives_restrict_to_the_same_values
    the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open private nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

private theorem window_identity_on_interior {K : Set E4} (hK : IsCompact K)
    {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2} {L : OverlapWindowLimit K}
    (hLimit : OverlapWindowLimitOf h D L) (hIdentity : ∀ n x, h n x = 1)
    {x : E4} (hx : x ∈ interior K) : onAmbient L.value x = 1 := by
  classical
  have hEval : Tendsto (fun n => L.rep n ⟨x, interior_subset hx⟩) atTop
      (𝓝 (L.value ⟨x, interior_subset hx⟩)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const
      (⟨x, interior_subset hx⟩ : K)).continuous.continuousAt.tendsto).comp hLimit.2.2.1
  have hRepIdentity (n : ℕ) : onAmbient (L.rep n) x = 1 := by
    obtain ⟨hAE, hContinuous⟩ :=
      the_actual_window_matrix_representatives_restrict_to_the_same_values K (interior K)
        (h n) (L.rep n) hK.isClosed.measurableSet.nullMeasurableSet interior_subset (hLimit.1 n)
    have hAEOne : onAmbient (L.rep n) =ᵐ[(volume : Measure E4).restrict (interior K)]
        (fun _ => (1 : Matrix2)) := hAE.trans (Eventually.of_forall (hIdentity n))
    exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
      (interior K) _ _ isOpen_interior hContinuous continuousOn_const hAEOne hx
  have hLim : Tendsto (fun n => onAmbient (L.rep n) x) atTop (𝓝 (onAmbient L.value x)) := by
    simpa [onAmbient, interior_subset hx] using hEval
  exact tendsto_nhds_unique_of_forall hLim (tendsto_const_nhds (x := (1 : Matrix2))) hRepIdentity

theorem the_same_actual_original_observed_bubble_atlas_has_its_actual_overlap_limit :
    ExpectedActualOriginalObservedBubbleAtlasHasItsActualOverlapLimit := by
  classical
  intro m basisColor ν ell hν K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    the_same_actual_observed_bubble_atlas_has_its_same_positive_native_limit
      m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, ?_⟩
  intro x₀ a₀ budget z₀ r₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hr₀ hObserved
  obtain ⟨heRaw, s₀, mass, N, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hAtlas, hBubble⟩ :=
    hObservation x₀ a₀ budget z₀ r₀ hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hr₀ hObserved
  refine ⟨heRaw, s₀, mass, N, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, ?_, hBubble⟩
  intro Cpt radius hCpt hRadius base l ψ eChart plateauCoord core chart small
  obtain ⟨centers, NAtlas, fAtlas, sAtlas, hCenters, hCptCover, hTailMono, hWindowMass,
    hCharts, hPositiveChart⟩ := hAtlas Cpt radius hCpt hRadius
  refine ⟨centers, NAtlas, fAtlas, sAtlas, hCenters, hCptCover, hTailMono, hWindowMass, hCharts, ?_⟩
  intro hPlateauSubset
  obtain ⟨c, t, β, hc, ht, hLowerPos, hβLower, hβUpper, hSmallMeas, hSmallBall,
    hSmallImage, hSmallMass, hSmallLower, hCoreMass, hLimitMass, r, L, hr, hLimits,
    hStageEnergy, hSameMass, hNonflat⟩ := hPositiveChart hPlateauSubset
  refine ⟨c, t, β, hc, ht, hLowerPos, hβLower, hβUpper, hSmallMeas, hSmallBall,
    hSmallImage, hSmallMass, hSmallLower, hCoreMass, hLimitMass,
    r, L, hr, hLimits, hStageEnergy, hSameMass, hNonflat, ?_⟩
  intro I u Uc T W h aL aR JL JR D
  let tail := fun n : ℕ => n + NAtlas
  let baseIndex := fun n => s₀ (n + N)
  let index := tail ∘ u
  let stage := fun i : I => sAtlas i ∘ u
  have hRadiusPos (i : I) : 0 < radius i.val := (hRadius i.val (hCenters i.property)).1
  choose localOrder localNeZero q G gm d normal Γ F aGauge v Ain a a₄ hFields using hCharts
  choose hStage hFixed hMoving hEquiv hScale hSmooth hMetric hCoeff hGM hGMInv hΓ hΓAt
    hGMNear hGMInvNear hΓNear hAin hJin hF hWeakGauge hDeckGauge hGaugeRelation
    hCoulomb hRepresent hCurvGauge hXi hXiAE hGaugeAE hEChart hGaugeMass
    hEChartChange hDensity using hFields
  have hStageW16 (n : ℕ) (i : I) :
      ‖(stage i n).a₄‖ ≤ δAtlas ∧
        SamePhysicalLocalW16 basisColor (stage i n).a (stage i n).a₄ (stage i n).d
          EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M := by
    change ‖(sAtlas i (u n)).a₄‖ ≤ δAtlas ∧
        SamePhysicalLocalW16 basisColor (sAtlas i (u n)).a (sAtlas i (u n)).a₄
          (sAtlas i (u n)).d EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M
    have hStageEq := hStage i.val i.property (u n)
    change sAtlas i (u n) = _ at hStageEq
    rw [hStageEq]
    have hBound := hCoulomb i.val i.property (u n)
    exact ⟨hBound.1, hBound.2.2.2⟩
  let g := fun (i : I) n => v i.val i.property (u n)
  have hStageGauge (n : ℕ) (i : I) : weakMatrixSecond (g i n) ∧
      ((fun x : E4 => (g i n).1 x) =ᵐ[μ] fun x => ((stage i n).aGauge x : Matrix2)) := by
    change weakMatrixSecond (g i n) ∧
      ((fun x : E4 => (g i n).1 x) =ᵐ[μ] fun x => ((sAtlas i (u n)).aGauge x : Matrix2))
    have hStageEq := hStage i.val i.property (u n)
    change sAtlas i (u n) = _ at hStageEq
    rw [hStageEq]
    have hGauge := hWeakGauge i.val i.property (u n)
    exact ⟨hGauge.1, hGauge.2.2⟩
  have hStageSource (n : ℕ) (i : I) :
      ∀ᵐ x ∂μ, ∀ k, (g i n).2.1 k x =
        ((stage i n).aGauge x : Matrix2) *
          matrixRead ((ρ (index n) * radius i.val) •
            A (baseIndex (index n)) k ((y (index n) + ρ (index n) • i.val) +
              (ρ (index n) * radius i.val) • x)) -
        matrixRead (((stage i n).a k).val.1 x) * ((stage i n).aGauge x : Matrix2) := by
    change ∀ᵐ x ∂μ, ∀ k, (g i n).2.1 k x =
        ((sAtlas i (u n)).aGauge x : Matrix2) *
          matrixRead ((ρ (index n) * radius i.val) •
            A (baseIndex (index n)) k ((y (index n) + ρ (index n) • i.val) +
              (ρ (index n) * radius i.val) • x)) -
        matrixRead (((sAtlas i (u n)).a k).val.1 x) * ((sAtlas i (u n)).aGauge x : Matrix2)
    have hStageEq := hStage i.val i.property (u n)
    change sAtlas i (u n) = _ at hStageEq
    rw [hStageEq]
    filter_upwards [hGaugeRelation i.val i.property (u n),
      ae_all_iff.mpr (hAin i.val i.property (u n))] with x hGaugeAt hInput k
    change (v i.val i.property (u n)).2.1 k x = _
    rw [hGaugeAt k, hInput k]
    rfl
  obtain ⟨_, hOpen, hDiagonal, hCocycle, C, hC, hRelative⟩ :=
    the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets
      I (fun i => i.val) (fun i => radius i.val) (y ∘ index) (ρ ∘ index)
      (baseIndex ∘ index) A m basisColor XAtlas hRadiusPos
      (fun n => (hPlateau (index n)).2.1) stage L g
      EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas δAtlas M
      hδAtlas.le hQAtlas hC₃Atlas.le hC₆Atlas.le hStageW16 hLimits hStageGauge hStageSource
  refine ⟨fun n i j => (hRelative n i j).1, ?_⟩
  intro K hK
  let Q := fun n (i j : I) =>
    overlapRelativeSecondRow (h n i j) (aL n i) (aR n i j) (JL n i) (JR n i j)
  obtain ⟨r', Lh, hr', hLimit⟩ :=
    the_same_actual_overlap_jets_have_one_subsequence_on_their_separate_windows
      (I × I) K (fun ij => W ij.1 ij.2)
      (fun ij => ⟨(hK ij.1 ij.2).1, (hOpen ij.1 ij.2).1, (hK ij.1 ij.2).2⟩)
      (fun ij n => h n ij.1 ij.2) (fun ij n => D n ij.1 ij.2)
      (fun ij n => Q n ij.1 ij.2) C hC
      (fun ij n => the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
        (W ij.1 ij.2) (h n ij.1 ij.2) (aL n ij.1) (aR n ij.1 ij.2)
        (JL n ij.1) (JR n ij.1 ij.2) (hRelative n ij.1 ij.2).1)
      (fun ij n => (hRelative n ij.1 ij.2).2.1)
      (fun ij n => (hRelative n ij.1 ij.2).2.2.1)
      (fun ij n => (hRelative n ij.1 ij.2).2.2.2)
      id strictMono_id
  refine ⟨r', Lh, hr', ht.comp (hr.comp hr'), ?_, ?_, fun i j => hLimit (i,j), ?_, ?_, ?_⟩
  · intro i
    exact nativeLimit_subsequence (hLimits i) hr'
  · exact hLimitMass.comp (hr.comp hr').tendsto_atTop
  · intro i j
    apply the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
      (K (i,j)) (interior (K (i,j))) (hK i j).1 isOpen_interior interior_subset
      (fun n => h (r' n) i j) (fun n => D (r' n) i j) (Lh (i,j)) (hLimit (i,j))
    intro n x _
    exact ((sAtlas i (u (r' n))).aGauge x *
      ((sAtlas j (u (r' n))).aGauge (T i j x))⁻¹ : SU2).property
  · intro i x hx
    exact window_identity_on_interior (hK i i).1 (hLimit (i,i))
      (fun n => hDiagonal (r' n) i) hx
  · intro i j k x hxij hxjk hxik
    let z := (radius j.val)⁻¹ • (i.val - j.val)
    let a := radius i.val / radius j.val
    have hAffine (w : E4) : T i j w = z + a • w :=
      ((the_actual_affine_charts_identify_their_common_point
        i.val j.val (radius i.val) (radius j.val) (hRadiusPos i) (hRadiusPos j)).2.2.1 w).2
    let Ω := interior (K (i,j)) ∩ T i j ⁻¹' interior (K (j,k)) ∩ interior (K (i,k))
    have hT : Continuous (T i j) := by
      rw [show T i j = (fun w : E4 => z + a • w) from funext hAffine]
      fun_prop
    have hΩ : IsOpen Ω := (isOpen_interior.inter (isOpen_interior.preimage hT)).inter isOpen_interior
    have h₁ : Ω ⊆ K (i,j) := fun _ hw => interior_subset hw.1.1
    have h₂ : (fun w : E4 => z + a • w) '' Ω ⊆ K (j,k) := by
      rintro _ ⟨w, hw, rfl⟩
      change z + a • w ∈ K (j,k)
      rw [← hAffine w]
      exact interior_subset hw.1.2
    have h₃ : Ω ⊆ K (i,k) := fun _ hw => interior_subset hw.2
    have hTriple := the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law
      (K (i,j)) (K (j,k)) (K (i,k)) Ω z a
      (hK i j).1 (hK j k).1 (hK i k).1 hΩ (div_pos (hRadiusPos i) (hRadiusPos j)) h₁ h₂ h₃
      (fun n => h (r' n) i j) (fun n => h (r' n) j k) (fun n => h (r' n) i k)
      (fun n => D (r' n) i j) (fun n => D (r' n) j k) (fun n => D (r' n) i k)
      (Lh (i,j)) (Lh (j,k)) (Lh (i,k)) (hLimit (i,j)) (hLimit (j,k)) (hLimit (i,k))
      (fun n w _ => by
        change h (r' n) i j w * h (r' n) j k (z + a • w) = h (r' n) i k w
        rw [← hAffine w]
        exact hCocycle (r' n) i j k w)
    exact (by simpa only [← hAffine] using hTriple.2 x ⟨⟨hxij, hxjk⟩, hxik⟩)

#print axioms the_same_actual_original_observed_bubble_atlas_has_its_actual_overlap_limit
end KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsActualOverlapLimit
