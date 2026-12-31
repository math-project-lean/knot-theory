import KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit
import KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedDeckPlateauYieldsItsActualLocalBubble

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

def ExpectedActualOriginalSeparatedDeckPlateauYieldsItsSameLocalBubble : Prop :=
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
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∀ (y : ℕ → E4) (ρ : ℕ → ℝ) (α : ℝ),
      let r := fun n => 8 * ρ n
      let ψ := fun n (x : E4) => y n + r n • x
      let eLoc := fun n x => (r n)^4 * e n (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ n (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let orbitPhysical := fun n (γ : ZMod ν) =>
        x₀ + integerDeck ν (Int.ofNat γ.val) (y n - x₀)
      Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) → (∀ n, 0 < ρ n) →
      Tendsto (fun n => ‖ASDGeometry.normalProjection (y n - x₀)‖ / ρ n) atTop atTop →
      0 < α → (∀ n, (∫ x in P, eLoc n x) = α) →
      (∀ᶠ n in atTop, (∫ x in Ball, eLoc n x) < ε^2) →
    ∃ (s : ℕ → ℕ) (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (t : ℕ → ℕ) (aLim : Fin 4 → E4 → V) (jLim : Fin 4 → Fin 4 → E4 → V),
      let OLoc := Metric.ball (0 : E4) (3 / 16)
      let μK : Measure E4 := volume.restrict K
      let μP : Measure E4 := volume.restrict P
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      StrictMono s ∧ (∀ n, 0 < r (s n) ∧ r (s n) ≤ 1 ∧ ψ (s n) '' ClosedBall ⊆ U) ∧
      (∀ n, ψ (s n) '' P = Metric.closedBall (y (s n)) (ρ (s n))) ∧
      (∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
        (∀ γ δ : ZMod ν, γ ≠ δ →
          Disjoint (Metric.closedBall (orbitPhysical (s n) γ) (R * ρ (s n)))
            (Metric.closedBall (orbitPhysical (s n) δ) (R * ρ (s n)))) ∧
        ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbitPhysical (s n) γ) (R * ρ (s n)) →
          ASDGeometry.normalProjection (x - x₀) ≠ 0) ∧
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
      (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x => r (s n) • A (s n) i (ψ (s n) x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ]
        fun x => (r (s n))^2 • J (s n) j i (ψ (s n) x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r (s n))^2 • F₀ (s n) (ψ (s n) x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck 1 k x)) =ᵐ[μ]
        fun x => integerLift 1 ell k * aGauge n x * (integerLift 1 ell k)⁻¹) ∧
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
      (∀ n, Integrable (eLoc (s n)) (volume : Measure E4) ∧ (∫ x in P, eLoc (s n) x) = α) ∧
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
      (∀ n, (∫ x in P, f (t n) x) = α) ∧
      (∫ x in P, coordinateTwoSquare (FLim x)) = α ∧
      ¬ (∀ᵐ x ∂μP, ∀ i j, FLim x i j = 0)


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalSmallPhysicalDeckChartsYieldTheirNativeNonflatLimit
  (the_same_actual_small_physical_deck_charts_yield_their_native_nonflat_limit)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_order_one_deck_and_lift_are_trivial
    the_actual_tangential_projection_gives_the_original_fixed_center
    the_same_actual_original_finite_deck_separates_its_moving_concentration)
open OriginalSampledCoreMassKeepsItsActualPositiveLimit
  (the_same_actual_sampled_ball_mass_keeps_its_positive_native_limit)
open private order_one_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
open private affineHomeomorph affine_distance from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
open private coordinate_square_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy

private theorem original_protected_ball_image (y : E4) (ρ : ℝ) (hρ : 0 < ρ) :
    (fun x : E4 => y + (8 * ρ) • x) '' Metric.closedBall (0 : E4) (1 / 8) =
      Metric.closedBall y ρ := by
  let r := 8 * ρ
  let ψ := fun x : E4 => y + r • x
  have hr : 0 < r := by positivity
  have hImageCenter : ψ 0 = y := by simp [ψ]
  have hRadius : r * (1 / 8 : ℝ) = ρ := by dsimp [r]; ring
  have hPreimage : ψ ⁻¹' Metric.closedBall y ρ = Metric.closedBall (0 : E4) (1 / 8) := by
    ext x
    change dist (ψ x) y ≤ ρ ↔ dist x 0 ≤ 1 / 8
    rw [← hImageCenter, affine_distance y r hr x 0, ← hRadius]
    exact mul_le_mul_iff_of_pos_left hr
  change ψ '' Metric.closedBall (0 : E4) (1 / 8) = Metric.closedBall y ρ
  have hSurj : Function.Surjective ψ := (affineHomeomorph y r hr.ne').surjective
  rw [← hPreimage, Set.image_preimage_eq _ hSurj]

theorem the_same_actual_original_separated_deck_plateau_yields_its_local_bubble :
    ExpectedActualOriginalSeparatedDeckPlateauYieldsItsSameLocalBubble := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hStages⟩ :=
    the_same_actual_small_physical_deck_charts_yield_their_native_nonflat_limit m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M d₀ F₀ ξ₀ hK₀ hO hU hUO hOK hx₀ hgAt
    hgMeas hgSmooth hgPositive hWeak he hM hSource
    y ρ α r ψ eLoc ξ K P orbitPhysical hy hρ hρPos hRatio hα hMass hSmall
  have hFar : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      (∀ γ δ : ZMod ν, γ ≠ δ →
        Disjoint (Metric.closedBall (orbitPhysical n γ) (R * ρ n))
          (Metric.closedBall (orbitPhysical n δ) (R * ρ n))) ∧
      ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbitPhysical n γ) (R * ρ n) →
        ASDGeometry.normalProjection (x - x₀) ≠ 0 := by
    rcases the_same_actual_original_finite_deck_separates_its_moving_concentration ν x₀ y ρ hρPos with
      ⟨k, C, hk, _hC, _hFixed, hNear⟩ | ⟨_, hSeparated⟩
    · obtain ⟨n, hn⟩ := ((hRatio.comp hk.tendsto_atTop).eventually_ge_atTop (C + 1)).exists
      have hDist :=
        (the_actual_tangential_projection_gives_the_original_fixed_center ν x₀ (y (k n))).2.2
      have hLe : ‖ASDGeometry.normalProjection (y (k n) - x₀)‖ / ρ (k n) ≤ C :=
        (div_le_iff₀ (hρPos (k n))).2 (hDist ▸ hNear n)
      change C + 1 ≤ ‖ASDGeometry.normalProjection (y (k n) - x₀)‖ / ρ (k n) at hn
      linarith
    · exact hSeparated

  -- The local chart has order one. The physical orbit still uses the original ν.
  have hMetricDeck (k : ℤ) (x : E4) (_hx : x ∈ U)
      (_hDeckx : x₀ + integerDeck 1 k (x - x₀) ∈ U) (i j : Fin 4) :
      g₀ (x₀ + integerDeck 1 k (x - x₀)) i j =
        ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry 1 k i p * g₀ x p q * integerRotationEntry 1 k j q := by
    obtain ⟨hDeck, _, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
    simp [hDeck, hEntry, Matrix.one_apply]
  have hConnectionDeck (n : ℕ) (k : ℤ) (i : Fin 4) :
      A n i =ᵐ[(volume : Measure E4).restrict U] fun x : E4 =>
        ∑ j : Fin 4, integerRotationEntry 1 k j i •
          actualAd (integerLift 1 ell k)⁻¹ (A n j (x₀ + integerDeck 1 k (x - x₀))) := by
    obtain ⟨hDeck, hLift, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
    exact Eventually.of_forall fun x => by
      simp [hDeck, hLift, hEntry, Matrix.one_apply, order_one_adjoint]
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_const_nhds (x := (8 : ℝ))).mul hρ
  obtain ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, t, aLim, jLim,
    hs, hWindow, _hIntertwining, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual,
    hGram, hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative,
    hCoulomb, hRead₄, hCovariance, hForcing, hForcingRead, hEnergy, hDensity, ht,
    hWeakLimit, hCoulombLimit, hASD, hFMem, hFLimMem, hFStrong, hDensityStrong,
    _hLowerMass, _hLowerLimit, _hNonflat⟩ :=
    hStages 1 ell K₀ O U x₀ g₀ A J e M hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth
      hgPositive hMetricDeck hWeak hConnectionDeck he hM hSource y r α hy hr
      (fun n => mul_pos (by norm_num) (hρPos n))
      (fun n k => (the_actual_order_one_deck_and_lift_are_trivial ell k).1 (y n - x₀)) hα
      (hSmall.mono fun n hn => ⟨(hMass n).ge, hn⟩)
  let FLim : E4 → Fin 4 → Fin 4 → V := fun x =>
    curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
  let f : ℕ → E4 → ℝ := fun n x =>
    protectedCurvatureDensity (d n x) (q n) x
      (curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x))
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hfOnP (n : ℕ) : f n =ᵐ[(volume : Measure E4).restrict P] eLoc (s n) :=
    ae_mono (Measure.restrict_mono_set volume hPB) (hDensity n)
  have hf (n : ℕ) : Integrable (f (t n)) ((volume : Measure E4).restrict P) :=
    ((hEnergy (t n)).1.restrict).congr (hfOnP (t n)).symm
  have hExactMass (n : ℕ) : (∫ x in P, f (t n) x) = α :=
    (integral_congr_ae (hfOnP (t n))).trans (hMass (s (t n)))
  have hExactTendsto : Tendsto (fun n => ∫ x in P, f (t n) x) atTop (𝓝 α) := by
    simp_rw [hExactMass]
    exact tendsto_const_nhds
  obtain ⟨hLimitMass, hNonflat⟩ :=
    the_same_actual_sampled_ball_mass_keeps_its_positive_native_limit
      P (fun _ => 0) 0 (1 / 8) α (f ∘ t) FLim hα tendsto_const_nhds
      (fun _ => subset_rfl) subset_rfl hf (coordinate_square_integrable FLim hFLimMem)
      hDensityStrong hExactTendsto
  exact ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄, t, aLim, jLim,
    hs, hWindow, fun n => original_protected_ball_image (y (s n)) (ρ (s n)) (hρPos (s n)),
    fun R hR => hs.tendsto_atTop.eventually (hFar R hR),
    hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual, hGram, hInv, hΓ,
    hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb, hRead₄,
    hCovariance, hForcing, hForcingRead, fun n => ⟨(hEnergy n).1, hMass (s n)⟩,
    hDensity, ht, hWeakLimit, hCoulombLimit, hASD, hFMem, hFLimMem, hFStrong,
    hDensityStrong, hExactMass, hLimitMass, hNonflat⟩

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedDeckPlateauYieldsItsActualLocalBubble
