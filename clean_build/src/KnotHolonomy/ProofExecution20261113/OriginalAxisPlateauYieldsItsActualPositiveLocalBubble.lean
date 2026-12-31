import KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit
import KnotHolonomy.ProofExecution20261113.OriginalAxisPlateauSelectsItsActualPositiveSmallChart

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisPlateauYieldsItsActualPositiveLocalBubble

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

def ExpectedActualOriginalAxisPlateauYieldsItsSamePositiveLocalBubble : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν]
      (K₀ O U : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M : ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∀ (y z : ℕ → E4) (ρ : ℕ → ℝ) (R C α : ℝ),
      0 < R → 0 ≤ C → 0 < α → α < ε^2 →
      Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) → (∀ n, 0 < ρ n) →
      (∀ n, ASDGeometry.normalProjection (z n - x₀) = 0) →
      (∀ n, ‖y n - z n‖ ≤ C * ρ n) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, (∫ x in Metric.closedBall (y n) (ρ n), e n x) = α) →
      (∀ n (w : E4), w ∈ Metric.closedBall x₀ R → ∀ τ ≤ ρ n,
        ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x)))
          (Metric.closedBall w τ) ≤ ENNReal.ofReal α) →
    ∃ (centers : Finset E4) (radius : E4 → ℝ) (c uLim : E4) (k : ℕ → ℕ) (βLim : ℝ)
      (s : ℕ → ℕ) (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (t : ℕ → ℕ) (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let L : ℝ := 8 * (C + 1)
      let axisScale := fun n => L * ρ n
      let u := fun n => (axisScale n)⁻¹ • (y n - z n)
      let axisMap := fun n (x : E4) => z n + axisScale n • x
      let axisEnergy := fun n x => (axisScale n)^4 * e n (axisMap n x)
      let axisP := fun n => Metric.closedBall (u n) L⁻¹
      let r := fun n => axisScale (k n) * radius c
      let localY := fun n => z (k n) + axisScale (k n) • c
      let ψ := fun n (x : E4) => localY n + r n • x
      let eLoc := fun n x => (r n)^4 * e (k n) (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ (k n) (ψ n x) p
      let orbitPhysical := fun n (γ : ZMod ν) => x₀ + integerDeck ν (Int.ofNat γ.val) (localY n - x₀)
      let localOrder := @ite ℕ (ASDGeometry.normalProjection c = 0)
        (Classical.propDecidable _) ν 1
      let β := α / (centers.card : ℝ)
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 uLim) ∧
      c ∈ centers ∧ 0 < radius c ∧ radius c ≤ L⁻¹ ∧
      0 < β ∧ β ≤ βLim ∧ βLim ≤ α ∧
      (∀ n, axisMap (k n) '' axisP (k n) = Metric.closedBall (y (k n)) (ρ (k n))) ∧
      (∀ n, β ≤ ∫ x in axisP (k n) ∩ Metric.closedBall c (radius c / 8), axisEnergy (k n) x) ∧
      (∀ n x, ψ n x = axisMap (k n) (c + radius c • x)) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        (∫ x in Q, eLoc n x) = (∫ x in ψ n '' Q, e (k n) x)) ∧
      Tendsto (fun n => ∫ x in P, eLoc n x) atTop (𝓝 βLim) ∧
      Tendsto localY atTop (𝓝 x₀) ∧ Tendsto r atTop (𝓝 0) ∧
      (ASDGeometry.normalProjection c = 0 → ∀ n (h : ℤ) x,
        ψ n (integerDeck ν h x) = centered h (ψ n x)) ∧
      (ASDGeometry.normalProjection c ≠ 0 → ∀ n,
        (∀ γ δ : ZMod ν, γ ≠ δ →
          Disjoint (Metric.closedBall (orbitPhysical n γ) (r n))
            (Metric.closedBall (orbitPhysical n δ) (r n))) ∧
        ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbitPhysical n γ) (r n) →
          ASDGeometry.normalProjection (x - x₀) ≠ 0) ∧
      StrictMono s ∧ (∀ n, 0 < r (s n) ∧ r (s n) ≤ 1 ∧ ψ (s n) '' ClosedBall ⊆ U) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (s n) x) ∧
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
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r (s n) • A (k (s n)) i (ψ (s n) x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r (s n))^2 • J (k (s n)) j i (ψ (s n) x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r (s n))^2 • F₀ (k (s n)) (ψ (s n) x) i j) ∧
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
      (∀ n p, MemLp (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ (s n) x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r (s n))^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ (s n) x p‖ ≤ (r (s n))^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ (s n) x p) ∧
      (∀ n, Integrable (eLoc (s n)) (volume : Measure E4) ∧ β ≤ (∫ x in P, eLoc (s n) x)) ∧
      (∀ n, f n =ᵐ[μ] eLoc (s n)) ∧
      StrictMono t ∧
      OriginalNativeAffineWeakRows K OLoc aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict OLoc), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => Fg (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, β ≤ (∫ x in P, f (t n) x)) ∧
      (∫ x in P, coordinateTwoSquare (FLim x)) = βLim ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0)


set_option Elab.async false
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalAxisPlateauSelectsItsActualPositiveSmallChart
  (the_same_actual_moving_axis_plateau_selects_its_positive_small_chart)
open OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit
  (the_same_actual_small_physical_deck_charts_yield_their_native_nonflat_limit)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_order_one_deck_and_lift_are_trivial)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalSampledCoreMassKeepsItsActualPositiveLimit
  (the_same_actual_sampled_ball_mass_keeps_its_positive_native_limit)
open private order_one_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages

private theorem coordinate_two_square_integrable
    (νP : Measure E4) (F : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 νP) :
    Integrable (fun x => coordinateTwoSquare (F x)) νP := by
  have hSquare (i j : Fin 4) : Integrable (fun x => ‖F x i j‖ ^ 2) νP :=
    (hF i j).integrable_norm_pow (p := 2) (by decide)
  have hInner (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, ‖F x i j‖ ^ 2) νP :=
    integrable_finsetSum' Finset.univ (fun j _ => hSquare i j)
  have hSum : Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, ‖F x i j‖ ^ 2) νP :=
    integrable_finsetSum' Finset.univ (fun i _ => hInner i)
  exact hSum.const_mul (1 / 2 : ℝ)

/-- The selected physical chart and the native limit carry the same protected core mass. -/
theorem the_same_actual_original_axis_plateau_yields_its_positive_local_bubble :
    ExpectedActualOriginalAxisPlateauYieldsItsSamePositiveLocalBubble := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hBubble⟩ :=
    the_same_actual_small_physical_deck_charts_yield_their_native_nonflat_limit m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀ hK₀ hO hU hUO hOK hx₀ hgAt
    hgMeas hgSmooth hgPositive hgDeck hWeak hDeckA he hM hSource
    y z ρ R C α hR hC hα hThreshold hy hρ hρPos hAxisZ hOffset hNonneg hPlateau hSmall
  obtain ⟨centers, radius, c, uLim, k, βLim, hk, hu, _, _, _, hc, _, hRadius,
    hβ, hβLim, hβUpper, hLocalY, hScale, hScaleLim, hOriginalBall, hOverlap, hCompose,
    hSmallEnergy, hChartIntegrals, hCoreLower, hCoreLim, hAxisDeck, hOrbit⟩ :=
    the_same_actual_moving_axis_plateau_selects_its_positive_small_chart ν x₀ y z ρ e R C α
      hR hC hα hy hρ hρPos hAxisZ hOffset (fun n => (he n).1) hNonneg hPlateau hSmall
  let L : ℝ := 8 * (C + 1)
  let axisScale := fun n => L * ρ n
  let r := fun n => axisScale (k n) * radius c
  let localY := fun n => z (k n) + axisScale (k n) • c
  let ψ := fun n (x : E4) => localY n + r n • x
  let eLoc := fun n x => (r n)^4 * e (k n) (ψ n x)
  let β := α / (centers.card : ℝ)
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let localOrder := @ite ℕ (ASDGeometry.normalProjection c = 0) (Classical.propDecidable _) ν 1
  have hAxisOrder (hcAxis : ASDGeometry.normalProjection c = 0) : localOrder = ν := ite_eq_left hcAxis
  have hOrdinaryOrder (hcOff : ASDGeometry.normalProjection c ≠ 0) : localOrder = 1 := ite_eq_right hcOff
  have hOrderNonzero : NeZero localOrder := ⟨by
    by_cases hcAxis : ASDGeometry.normalProjection c = 0
    · rw [hAxisOrder hcAxis]
      exact NeZero.ne ν
    · rw [hOrdinaryOrder hcAxis]
      exact one_ne_zero⟩

  -- The order-one analysis chart still lies in the original physical deck orbit.
  have hOrdinaryCenter (hcOff : ASDGeometry.normalProjection c ≠ 0) (j : ℤ) (x : E4) :
      x₀ + integerDeck localOrder j (x - x₀) = x := by
    rw [hOrdinaryOrder hcOff, (the_actual_order_one_deck_and_lift_are_trivial ell j).1]
    abel
  have hFixed (n : ℕ) (j : ℤ) :
      integerDeck localOrder j (localY n - x₀) = localY n - x₀ := by
    by_cases hcAxis : ASDGeometry.normalProjection c = 0
    · rw [hAxisOrder hcAxis]
      obtain ⟨D, hD, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
      have hZero : integerDeck ν j (0 : E4) = 0 := by
        change ASDAdjoint.deckCoordinates ν j (0 : E4) = 0
        rw [← hD j, map_zero]
      have hCenter := hAxisDeck hcAxis n j (0 : E4)
      change localY n + r n • integerDeck ν j (0 : E4) =
        x₀ + integerDeck ν j (localY n + r n • (0 : E4) - x₀) at hCenter
      simp only [hZero, smul_zero, add_zero] at hCenter
      calc
        _ = (x₀ + integerDeck ν j (localY n - x₀)) - x₀ := by abel
        _ = _ := congrArg (fun x : E4 => x - x₀) hCenter.symm
    · rw [hOrdinaryOrder hcAxis]
      exact (the_actual_order_one_deck_and_lift_are_trivial ell j).1 _
  have hgLocalDeck :
      ∀ (j : ℤ) x, x ∈ U → x₀ + integerDeck localOrder j (x - x₀) ∈ U →
        ∀ i i' : Fin 4,
          g₀ (x₀ + integerDeck localOrder j (x - x₀)) i i' = ∑ p : Fin 4, ∑ q : Fin 4,
            integerRotationEntry localOrder j i p * g₀ x p q * integerRotationEntry localOrder j i' q := by
    by_cases hcAxis : ASDGeometry.normalProjection c = 0
    · simpa only [hAxisOrder hcAxis] using hgDeck
    · intro j x _ _ i i'
      have hEntry := (the_actual_order_one_deck_and_lift_are_trivial ell j).2.2
      rw [hOrdinaryCenter hcAxis j x]
      simp [hOrdinaryOrder hcAxis, hEntry, Matrix.one_apply]
  have hALocalDeck :
      ∀ n (j : ℤ) i, A (k n) i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ i' : Fin 4, integerRotationEntry localOrder j i' i •
          actualAd (integerLift localOrder ell j)⁻¹ (A (k n) i' (x₀ + integerDeck localOrder j (x - x₀))) := by
    by_cases hcAxis : ASDGeometry.normalProjection c = 0
    · intro n j i
      simpa only [hAxisOrder hcAxis] using hDeckA (k n) j i
    · intro n j i
      obtain ⟨_, hLift, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell j
      exact Eventually.of_forall fun x => by
        change A (k n) i x = ∑ i' : Fin 4, integerRotationEntry localOrder j i' i •
          actualAd (integerLift localOrder ell j)⁻¹
            (A (k n) i' (x₀ + integerDeck localOrder j (x - x₀)))
        rw [hOrdinaryCenter hcAxis j x]
        simp [hOrdinaryOrder hcAxis, hLift, hEntry, Matrix.one_apply,
          order_one_adjoint]
  have hGoodMass : ∀ᶠ n in atTop, β ≤ (∫ x in P, eLoc n x) ∧
      (∫ x in Ball, eLoc n x) < ε^2 :=
    Eventually.of_forall fun n => ⟨hCoreLower n, (hSmallEnergy n).2.trans_lt hThreshold⟩

  obtain ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, t, aLim, jLim,
    hs, hWindow, _, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram,
    hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄,
    hCovariance, hForcing, hForcingRead, hEnergy, hDensity, ht, hWeakLimit,
    hCoulombLimit, hASD, hFMem, hFLimMem, hFStrong, hDensityStrong, hMass, _, _⟩ :=
    @hBubble localOrder ell hOrderNonzero K₀ O U x₀ g₀ (A ∘ k) (J ∘ k) (e ∘ k) M
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPositive hgLocalDeck
      (fun n => hWeak (k n)) hALocalDeck (fun n => he (k n)) hM (fun n => hSource (k n))
      localY r β hLocalY hScaleLim (fun n => (hScale n).1) hFixed hβ hGoodMass

  -- Both subsequences read the density of the same selected physical chart.
  let μP : Measure E4 := volume.restrict P
  let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
  let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
  let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
  have hPBall : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hAEMass (n : ℕ) : f (t n) =ᵐ[μP] eLoc (s (t n)) :=
    ae_mono (Measure.restrict_mono_set volume hPBall) (hDensity (t n))
  have hf (n : ℕ) : Integrable (f (t n)) μP :=
    (integrable_congr (hAEMass n)).2 (hEnergy (t n)).1.integrableOn
  have hLimitInt : Integrable (fun x => coordinateTwoSquare (FLim x)) μP :=
    coordinate_two_square_integrable μP FLim hFLimMem
  have hst : Tendsto (s ∘ t) atTop atTop := hs.tendsto_atTop.comp ht.tendsto_atTop
  have hSampleMass : Tendsto (fun n => ∫ x in P, f (t n) x) atTop (𝓝 βLim) :=
    (hCoreLim.comp hst).congr fun n => (integral_congr_ae (hAEMass n)).symm
  obtain ⟨hLimitMass, hNonflat⟩ := the_same_actual_sampled_ball_mass_keeps_its_positive_native_limit
    P (fun _ => (0 : E4)) 0 (1 / 8) βLim (f ∘ t) FLim (hβ.trans_le hβLim)
    tendsto_const_nhds (fun _ => Subset.rfl) Subset.rfl hf hLimitInt hDensityStrong hSampleMass
  exact ⟨centers, radius, c, uLim, k, βLim, s, q, G, gm, d, normal, Γ, F, aGauge, v,
    Ain, a, a₄, t, aLim, jLim, hk, hu, hc, (hRadius c hc).1, (hRadius c hc).2,
    hβ, hβLim, hβUpper, hOriginalBall, hOverlap, fun n x => (hCompose n x).1,
    fun n S hS => (hChartIntegrals n S hS).2, hCoreLim, hLocalY, hScaleLim, hAxisDeck, hOrbit,
    hs, hWindow, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ,
    hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄, hCovariance,
    hForcing, hForcingRead, hEnergy, hDensity, ht, hWeakLimit, hCoulombLimit, hASD,
    hFMem, hFLimMem, hFStrong, hDensityStrong, hMass, hLimitMass, hNonflat⟩

end KnotHolonomy.ProofExecution20261113.OriginalAxisPlateauYieldsItsActualPositiveLocalBubble
