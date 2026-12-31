import KnotHolonomy.ProofExecution20261113.OriginalObservedDeckPlateauYieldsItsActualLocalBubble
import KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedDeckBubbleSuppliesItsSameCompactWindows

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

def ExpectedActualOriginalObservedDeckBubbleSuppliesItsSameCompactWindows : Prop :=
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
      0 < α ∧ α < (mass {x₀}).toReal ∧ 0 < R ∧ (cover.card : ℝ) * α < budget ∧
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
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (the_actual_native_curvature_cutoff_keeps_its_own_energy
    the_same_actual_observed_native_curvature_feeds_its_inner_plateau)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_same_actual_original_finite_deck_separates_its_moving_concentration)
open OriginalAxisPlateauYieldsItsActualPositiveLocalBubble
  (the_same_actual_original_axis_plateau_yields_its_positive_local_bubble)
open OriginalSeparatedDeckPlateauYieldsItsActualLocalBubble
  (the_same_actual_original_separated_deck_plateau_yields_its_local_bubble)
open private tangential_center_has_zero_normal from
  KnotHolonomy.ProofExecution20261113.OriginalObservedDeckPlateauYieldsItsActualLocalBubble
open OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow
  (the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass
    the_same_actual_selected_rescale_has_its_finite_good_ball_windows)

private theorem compact_windows_of_the_selected_rescale
    (x₀ : E4) (U : Set E4) (R α : ℝ) (Y : ℕ → E4) (r ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hR : 0 < R) (hα : 0 < α)
    (hY : Tendsto Y atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 0))
    (hScale : ∀ n, 0 < r n ∧ r n ≤ 8 * ρ n)
    (he : ∀ n, Integrable (e n) (volume : Measure E4))
    (heNonneg : ∀ n x, 0 ≤ e n x)
    (hSmall : ∀ n w, w ∈ Metric.closedBall x₀ R → ∀ h ≤ ρ n,
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (ι n) x)))
        (Metric.closedBall w h) ≤ ENNReal.ofReal α) :
    let ψ := fun n (x : E4) => Y n + r n • x
    let eStage := fun n x => (r n)^4 * e (ι n) (ψ n x)
    ∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
      (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
      ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
        (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) ∧
        Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
        (∀ᶠ n in atTop, ∀ c ∈ centers,
          ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
          (∫ x in Metric.closedBall c (radius c), eStage n x) =
            (∫ x in Metric.closedBall (ψ n c) (r n * radius c), e (ι n) x) ∧
          (∫ x in Metric.closedBall c (radius c), eStage n x) ≤ α) ∧
        (∀ᶠ n in atTop, (∫ x in Cpt, eStage n x) ≤ (centers.card : ℝ) * α) := by
  intro ψ eStage Cpt radius hCpt hRadius
  obtain ⟨_, _, _, hBallBounds⟩ :=
    the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass
      x₀ U R α Y r ρ e ι hU hx₀ hR hα hY hr hScale he heNonneg hSmall
  obtain ⟨centers, hCenters, hRadii, hCover, _, hTotal⟩ :=
    the_same_actual_selected_rescale_has_its_finite_good_ball_windows
      x₀ U R α Y r ρ e ι hU hx₀ hR hα hY hr hScale he heNonneg hSmall Cpt radius hCpt hRadius
  refine ⟨centers, hCenters, hRadii, hCover, ?_, hTotal⟩
  filter_upwards [hBallBounds Cpt hCpt] with n hn
  intro c hc
  obtain ⟨hImage, hIntegral, _, hMass⟩ :=
    hn c (hCenters hc) (radius c) (hRadii c hc).1.le (hRadii c hc).2
  exact ⟨hImage, hIntegral, hMass⟩

theorem the_same_actual_original_observed_deck_bubble_supplies_its_compact_windows :
    ExpectedActualOriginalObservedDeckBubbleSuppliesItsSameCompactWindows := by
  classical
  intro m basisColor ν ell hν K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource x₀ a₀ budget z₀ r₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hr₀ hObserved
  obtain ⟨Xaxis, trAxis, εAxis, δAxis, EAxis, QAxis, C₃Axis, C₆Axis, CSecAxis,
    hTraceAxis, hClosedAxis, hCompleteAxis, hεAxis, hδAxis, hEAxis, hQAxis, hC₃Axis, hC₆Axis,
    hCSecAxis, hAxisBubble⟩ :=
    the_same_actual_original_axis_plateau_yields_its_positive_local_bubble m basisColor
  obtain ⟨Xsep, trSep, εSep, δSep, ESep, QSep, C₃Sep, C₆Sep, CSecSep,
    hTraceSep, hClosedSep, hCompleteSep, hεSep, hδSep, hESep, hQSep, hC₃Sep, hC₆Sep,
    hCSecSep, hSeparatedBubble⟩ :=
    the_same_actual_original_separated_deck_plateau_yields_its_local_bubble m basisColor
  let threshold := min budget (min (εAxis ^ 2) (εSep ^ 2))
  have hThreshold : 0 < threshold := lt_min hBudget (lt_min (pow_pos hεAxis 2) (pow_pos hεSep 2))
  have hUK := hUO.trans hOK
  obtain ⟨heRaw, s₀, mass, hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak,
    _, _, _, _, _, cover, α, R, N, y, ρ, hα, hαAtom, hR, hCoverSub, hCover, hCoverSmall,
    hy, hρ, hPlateau, hBaseInt, hBaseChange, _, hBaseWindow, hBaseSmall, hBaseCover, hCutoffs⟩ :=
    the_same_actual_observed_native_curvature_feeds_its_inner_plateau
      K₀ U θ g₀ A J E₀ hK₀ hU hUK hE₀ hθ hθBounds hθOne
      (fun i j => (hgRegular i j).1) hgPositive hA (fun n => (hWeak n).2.1) hRawBound
      x₀ a₀ threshold z₀ r₀ hx₀ ha₀ hThreshold hz₀ hr₀ hObserved
  refine ⟨heRaw, s₀, mass, N, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak,
    hα, hαAtom, hR, hCoverSmall.trans_le (min_le_left _ _), hCoverSub, hCover,
    hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, ?_⟩
  let baseIndex (n : ℕ) := s₀ (n + N)
  have hBaseIndex : StrictMono baseIndex := hs₀.comp (strictMono_id.add_const N)
  have hρPos (n : ℕ) : 0 < ρ n := (hPlateau n).2.1
  have hgPosU (x : E4) (hx : x ∈ U) : (g₀ x).PosDef := hgPositive x (hUK hx)
  have hCutEnergy (n : ℕ) :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g₀ (A n) (J n)
      hK₀ hUK hθ hθBounds hθOne (fun i j => (hgRegular i j).1) hgPositive (hA n) (hWeak n).2.1
  have heNative (n : ℕ) : Integrable (e n) (volume : Measure E4) ∧
      e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x) := by
    refine ⟨(hCutEnergy n).2.1, ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hU.measurableSet] with x hx
    exact heRaw n hx
  have heNonneg (n : ℕ) (x : E4) : 0 ≤ e n x := (hCutEnergy n).2.2.1 x
  have hCoverNonempty : cover.Nonempty := by
    obtain ⟨p, hp, _⟩ := hCover (0 : E4) (by simp)
    exact ⟨p, hp⟩
  have hCoverCard : (1 : ℝ) ≤ (cover.card : ℝ) := by
    exact_mod_cast (Finset.one_le_card.mpr hCoverNonempty)
  have hαLeCover : α ≤ (cover.card : ℝ) * α := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoverCard hα.le
  have hCoverAxis : (cover.card : ℝ) * α < εAxis ^ 2 :=
    hCoverSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCoverSep : (cover.card : ℝ) * α < εSep ^ 2 :=
    hCoverSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rcases the_same_actual_original_finite_deck_separates_its_moving_concentration ν x₀ y ρ hρPos
    with ⟨l, C, hl, hC, _, hNearAxis⟩ | ⟨hSeparated, _⟩
  · let z (p : ℕ) := x₀ + ASDGeometry.tangentialProjection (y (l p) - x₀)
    let axisIndex := baseIndex ∘ l
    obtain ⟨centres, radius, c, uLim, k, βLimit, j, q, G, gm, d, normal, Γ, F, aGauge, v,
      Ain, a, a₄, t, aLim, jLim, hk, hu, hc, hRadiusPos, hRadiusLe, hβ, hβLimit, hβUpper,
      hAxisBall, hOverlapMass, _, hChange, hCoreLimit, hY, hr, hAxisDeck, hOrbit,
      hj, hWindow, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ,
      hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄, hCovariance,
      hForcing, hForcingRead, hEnergy, hDensity, ht, hWeakLimit, hCoulombLimit, hASD,
      hFMem, hFLimMem, hFStrong, hDensityStrong, hMass, hLimitMass, hNonflat⟩ :=
      hAxisBubble ν ell K₀ O U x₀ g₀ (A ∘ axisIndex) (J ∘ axisIndex) (e ∘ axisIndex) M
        hK₀ hO hU hUO hOK hx₀ hgAt hgMeas (fun i j => (hgRegular i j).2) hgPosU hgDeck
        (fun n => hWeak (axisIndex n)) (fun n => hDeckA (axisIndex n))
        (fun n => heNative (axisIndex n)) hM (fun n => hSource (axisIndex n))
        (y ∘ l) z (ρ ∘ l) R C α hR hC hα (hαLeCover.trans_lt hCoverAxis)
        (hy.comp hl.tendsto_atTop) (hρ.comp hl.tendsto_atTop) (fun n => hρPos (l n))
        (fun n => tangential_center_has_zero_normal x₀ (y (l n))) hNearAxis
        (fun n => heNonneg (axisIndex n)) (fun n => (hPlateau (l n)).2.2.2.2.1)
        (fun n => (hPlateau (l n)).2.2.2.2.2)
    let τ (n : ℕ) := l (k (j n))
    have hτ : StrictMono τ := hl.comp (hk.comp hj)
    let L : ℝ := 8 * (C + 1)
    let scale (p : ℕ) := L * ρ (l p)
    let Y (n : ℕ) := z (k (j n)) + scale (k (j n)) • c
    let r (n : ℕ) := scale (k (j n)) * radius c
    have hL : 0 < L := by
      dsimp [L]
      linarith only [hC]
    have hRadiusFactor : L * radius c ≤ 1 := calc
      _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left hRadiusLe hL.le
      _ = 1 := mul_inv_cancel₀ hL.ne'
    have hrLe (n : ℕ) : r n ≤ 8 * ρ (τ n) := calc
      r n = ρ (τ n) * (L * radius c) := by
        simp only [r, scale, τ]
        ring
      _ ≤ ρ (τ n) * 1 := mul_le_mul_of_nonneg_left hRadiusFactor (hρPos (τ n)).le
      _ = ρ (τ n) := mul_one _
      _ ≤ 8 * ρ (τ n) := by linarith only [(hρPos (τ n)).le]
    have hWindows := compact_windows_of_the_selected_rescale
      x₀ U R α Y r (ρ ∘ τ) e (baseIndex ∘ τ) hU hx₀ hR hα
      (hY.comp hj.tendsto_atTop) (hr.comp hj.tendsto_atTop)
      (fun n => ⟨(hWindow n).1, hrLe n⟩) (fun n => (heNative n).1) heNonneg
      (fun n => (hPlateau (τ n)).2.2.2.2.2)
    let localOrder := @ite ℕ (ASDGeometry.normalProjection c = 0) (Classical.propDecidable _) ν 1
    have hOrder : 0 < localOrder := by
      by_cases hcAxis : ASDGeometry.normalProjection c = 0
      · rw [show localOrder = ν from ite_eq_left hcAxis]
        exact Nat.pos_of_ne_zero (NeZero.ne ν)
      · rw [show localOrder = 1 from ite_eq_right hcAxis]
        exact Nat.zero_lt_one
    refine ⟨Xaxis, trAxis, εAxis, δAxis, EAxis, QAxis, C₃Axis, C₆Axis, CSecAxis,
      α / (centres.card : ℝ), βLimit, localOrder, τ, t, Y, r, q, G, gm, d, normal, Γ, F, aGauge, v,
      Ain, a, a₄, aLim, jLim, hTraceAxis, hClosedAxis, hCompleteAxis,
      hεAxis, hCoverAxis, hδAxis, hEAxis, hQAxis, hC₃Axis, hC₆Axis, hCSecAxis,
      hOrder, hβ, hβLimit, hβUpper, hτ, hBaseIndex.comp hτ, ht,
      hY.comp hj.tendsto_atTop, hr.comp hj.tendsto_atTop,
      fun n => ⟨(hWindow n).1, (hWindow n).2.1, hrLe n, (hWindow n).2.2⟩,
      fun n B hB => hChange (j n) B hB,
      hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ,
      hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄, hCovariance,
      hForcing, hForcingRead, hEnergy, hDensity, hWeakLimit, hCoulombLimit, hASD, hFMem, hFLimMem,
      hFStrong, hDensityStrong, hMass, hLimitMass, hNonflat,
      hCoreLimit.comp (hj.tendsto_atTop.comp ht.tendsto_atTop), Or.inl ?_, hWindows⟩
    refine ⟨l, k, j, C, centres, radius, c, uLim, hl, hk, hj, hC, hNearAxis, hu, hc,
      hRadiusPos, hRadiusLe, rfl, fun n => ⟨rfl, rfl, rfl⟩,
      fun n => hAxisBall (j n), fun n => hOverlapMass (j n), ?_⟩
    by_cases hcAxis : ASDGeometry.normalProjection c = 0
    · exact Or.inl ⟨hcAxis, ite_eq_left hcAxis, fun n => hAxisDeck hcAxis (j n)⟩
    · exact Or.inr ⟨hcAxis, ite_eq_right hcAxis, fun n => hOrbit hcAxis (j n)⟩
  · obtain ⟨χ, θ₁, W₁, _, _, _, _, _, _, _, _, _, _, _, hStages⟩ := hCutoffs
    obtain ⟨hScaleLim, _, _, _, _, _, _, _, _, hChange, hInnerMass, hSmall, _⟩ := hStages
    obtain ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, t, aLim, jLim,
      hs, hWindow, hImage, hOrbit, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual,
      hGram, hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄,
      hCovariance, hForcing, hForcingRead, hEnergy, hDensity, ht, hWeakLimit, hCoulombLimit,
      hASD, hFMem, hFLimMem, hFStrong, hDensityStrong, hMass, hLimitMass, hNonflat⟩ :=
      hSeparatedBubble ν ell K₀ O U x₀ g₀ (A ∘ baseIndex) (J ∘ baseIndex) (e ∘ baseIndex) M
        hK₀ hO hU hUO hOK hx₀ hgAt hgMeas (fun i j => (hgRegular i j).2) hgPosU
        (fun n => hWeak (baseIndex n)) (fun n => heNative (baseIndex n)) hM
        (fun n => hSource (baseIndex n)) y ρ α hy hρ hρPos hSeparated hα
        (fun n => (hInnerMass n).2)
        (hSmall.mono fun n hn => hn.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    let Y := y ∘ s
    let r (n : ℕ) := 8 * ρ (s n)
    have hrLe (n : ℕ) : r n ≤ 8 * ρ (s n) := le_rfl
    have hWindows := compact_windows_of_the_selected_rescale
      x₀ U R α Y r (ρ ∘ s) e (baseIndex ∘ s) hU hx₀ hR hα
      (hy.comp hs.tendsto_atTop) (hScaleLim.comp hs.tendsto_atTop)
      (fun n => ⟨(hWindow n).1, hrLe n⟩) (fun n => (heNative n).1) heNonneg
      (fun n => (hPlateau (s n)).2.2.2.2.2)
    refine ⟨Xsep, trSep, εSep, δSep, ESep, QSep, C₃Sep, C₆Sep, CSecSep,
      α, α, 1, s, t, Y, r, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, aLim, jLim,
      hTraceSep, hClosedSep, hCompleteSep, hεSep, hCoverSep, hδSep, hESep, hQSep, hC₃Sep, hC₆Sep,
      hCSecSep, Nat.zero_lt_one, hα, le_rfl, le_rfl, hs, hBaseIndex.comp hs, ht,
      hy.comp hs.tendsto_atTop, hScaleLim.comp hs.tendsto_atTop,
      fun n => ⟨(hWindow n).1, (hWindow n).2.1, hrLe n, (hWindow n).2.2⟩,
      fun n B hB => hChange (s n) B hB,
      hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ,
      hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄, hCovariance,
      hForcing, hForcingRead, fun n => ⟨(hEnergy n).1, (hEnergy n).2.ge⟩, hDensity,
      hWeakLimit, hCoulombLimit, hASD, hFMem, hFLimMem, hFStrong, hDensityStrong,
      fun n => (hMass n).ge, hLimitMass, hNonflat, ?_,
      Or.inr ⟨hSeparated, rfl, rfl, rfl, fun n => ⟨rfl, rfl, hImage n⟩,
        fun n => (hEnergy n).2, hOrbit⟩, hWindows⟩
    exact tendsto_const_nhds.congr fun n => (hEnergy (t n)).2.symm

end KnotHolonomy.ProofExecution20261113.OriginalObservedDeckBubbleSuppliesItsSameCompactWindows
