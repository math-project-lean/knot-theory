import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit
import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

def ExpectedActualOriginalOrdinaryObservationsGiveTheirSameCoulombStageFamily : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (M E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (raw n x))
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
    ∀ (x₀ : E4) (a₀ : ℝ) (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
      x₀ ∈ U → g₀ x₀ = 1 → 0 < a₀ →
      Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
      (∃ᶠ n in atTop, ENNReal.ofReal a₀ ≤ observed n (Metric.closedBall (z₀ n) (r₀ n))) →
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (α δ E Q C₃ C₆ C_sec : ℝ) (s : ℕ → ℕ)
      (y : ℕ → E4) (r : ℕ → ℝ)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
      (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2)
      (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      let ψ := fun n (x : E4) => y n + r n • x
      let eStage := fun n x => (r n)^4 * e (s n) (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ (s n) (ψ n x) p
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < α ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      StrictMono s ∧ Tendsto y atTop (𝓝 x₀) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ ψ n '' ClosedBall ⊆ U ∧
        ψ n '' P = Metric.closedBall (y n) (r n / 8)) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ n x) ∧
        q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
      (∀ n, Measurable (gm n)) ∧
      (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
      (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ i j,
        ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x => (r n)^2 • F₀ (s n) (ψ n x) i j) ∧
      (∀ n, Measurable (aGauge n) ∧ ‖a₄ n‖ ≤ δ ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j,
        curvatureRow (fun k => (a n k).val.1 x) (fun k l => (a n l).val.2 k x) i j =
          actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r n)^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (r n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ n x p) ∧
      (∀ n, Integrable (eStage n) (volume : Measure E4) ∧ (∫ x in P, eStage n x) = α) ∧
      (∀ n, (fun x => protectedCurvatureDensity (d n x) (q n) x
        (curvatureRow (fun k => (a n k).val.1 x) (fun k l => (a n l).val.2 k x))) =ᵐ[μ] eStage n)

set_option Elab.async false
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (the_same_actual_observed_native_curvature_feeds_its_inner_plateau)
open OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge
  (the_same_actual_protected_affine_stage_has_its_coulomb_gauge)
open OriginalMovedRescalingHasItsActualPhysicalStageMargins
  (the_same_actual_moving_rescaling_has_its_physical_stage_margins)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_order_one_deck_and_lift_are_trivial)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerRotationEntry integerLift)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (colorRead the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalMovedRescalingHasItsActualSmoothMetric (actualAffineScale actualCentredRotation)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

private theorem actual_source_color_on_volume (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (U : Set E4) (d : E4 → ℝ) (v : E4 → V) (M : ℝ) (hU : MeasurableSet U)
    (hd : Measurable d) (hdPos : ∀ x ∈ U, 0 < d x) (hM : 0 ≤ M)
    (hMem : MemLp v ⊤ (physicalVolume U d))
    (hNorm : eLpNorm v ⊤ (physicalVolume U d) ≤ ENNReal.ofReal M) (c : Fin m) :
    AEStronglyMeasurable (fun x => colorRead b c (v x)) ((volume : Measure E4).restrict U) ∧
    (∀ᵐ x ∂(volume : Measure E4).restrict U, ‖colorRead b c (v x)‖ ≤ M) := by
  have hAC : (volume : Measure E4).restrict U ≪ physicalVolume U d :=
    withDensity_absolutelyContinuous' hd.ennreal_ofReal.aemeasurable
      ((ae_restrict_mem hU).mono fun x hx => (ENNReal.ofReal_pos.mpr (hdPos x hx)).ne')
  have hVBound : ∀ᵐ x ∂physicalVolume U d, ‖v x‖ ≤ M := by
    rw [eLpNorm_exponent_top hMem.aestronglyMeasurable] at hNorm
    filter_upwards [ae_le_eLpNormEssSup (μ := physicalVolume U d) (f := v)] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (by simpa only [ofReal_norm] using hx.trans hNorm)
  refine ⟨(colorRead b c).continuous.comp_aestronglyMeasurable
    (hMem.aestronglyMeasurable.mono_ac hAC), ?_⟩
  have hOp := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).1 c
  filter_upwards [hAC.ae_le hVBound] with x hx
  calc
    ‖colorRead b c (v x)‖ ≤ ‖colorRead b c‖ * ‖v x‖ :=
      ContinuousLinearMap.le_opNorm (colorRead b c) (v x)
    _ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg _)
    _ = ‖v x‖ := one_mul _
    _ ≤ M := hx

private theorem identity_rotation_entry :
    rotationEntry (LinearIsometryEquiv.refl ℝ E4) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  simp [rotationEntry, S4StereographicMetric.basis, EuclideanSpace.inner_single_left,
    Matrix.one_apply, PiLp.single_apply]

private theorem order_one_adjoint (v : V) : actualAd (1 : SU2) v = v := by
  have h := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  simpa using h.2.2.2.2 (1 : SU2) v

theorem the_same_actual_original_ordinary_observations_give_their_coulomb_stage_family :
    ExpectedActualOriginalOrdinaryObservationsGiveTheirSameCoulombStageFamily := by
  intro m basisColor K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hEnergy
    hM hSource x₀ a₀ z₀ r₀ hx₀ hgAt ha₀ hz₀ hr₀ hConcentrates
  have hUK := hUO.trans hOK
  have hd₀ : Measurable d₀ :=
    Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp hgMeas)
  have hd₀Pos (x : E4) (hx : x ∈ U) : 0 < d₀ x :=
    Real.sqrt_pos.2 (hgPositive x (hUK hx)).det_pos
  obtain ⟨X, tr, η, ηNear, δ, δW, ε, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hη, hηNear, hδ, hδW, hε, hC, hE, hQ, hC₃, hC₆, hCsec, hStageGauge⟩ :=
    the_same_actual_protected_affine_stage_has_its_coulomb_gauge m basisColor
  obtain ⟨heRaw, s₀, ν, hs₀, _, _, _, _, _, _, _, _, _, _, hPlateau⟩ :=
    the_same_actual_observed_native_curvature_feeds_its_inner_plateau
      K₀ U θ g₀ A J E₀ hK₀ hU hUK hE₀ hθ hθBounds hθOne
      (fun i j => (hgRegular i j).1) hgPositive hA (fun n => (hWeak n).2.1) hEnergy
      x₀ a₀ (ε ^ 2) z₀ r₀ hx₀ ha₀ (pow_pos hε 2) hz₀ hr₀ hConcentrates
  obtain ⟨centres, α, R, N₀, y₀, ρ, hα, _, _, _, _, _, hy₀, _, _, _, _, _, _, _, _,
    hCutoffs⟩ := hPlateau
  obtain ⟨χ, θ₁, W₁, _, _, _, _, _, _, _, _, _, _, _, hStages⟩ := hCutoffs
  obtain ⟨hScale, hScalePos, hK, _, _, _, _, _, hIntegrable, _, hMass, hSmall, _⟩ := hStages
  let scale (n : ℕ) := 8 * ρ n
  let source (n : ℕ) := s₀ (n + N₀)
  let ζ (n : ℕ) (c : Fin m) (p : Fin 6) (x : E4) := colorRead basisColor c (ξ₀ (source n) x p)
  have hColor (n : ℕ) (c : Fin m) (p : Fin 6) :=
    actual_source_color_on_volume m basisColor U d₀ (fun x => ξ₀ (source n) x p) M
      hU.measurableSet hd₀ hd₀Pos hM (hSource (source n) p).1 (hSource (source n) p).2 c
  obtain ⟨W, gm₀, Γ₀, Z, _, _, hWU, hgm₀, hInv₀, hΓ₀, hRead, hCompact, hStageMetric⟩ :=
    the_same_actual_moving_rescaling_has_its_physical_stage_margins
      Unit (fun _ => LinearIsometryEquiv.refl ℝ E4) U x₀ g₀ hU hx₀
      (fun i j => (hgRegular i j).2) (fun x hx => hgPositive x (hUK hx)) hgAt
      (by
        intro γ x hx hγx
        simp [actualCentredRotation, pullGram, identity_rotation_entry])
      y₀ scale hy₀ hScale hScalePos (fun _ _ => rfl)
      m ζ M hM (fun n c p => (hColor n c p).1) (fun n c p => (hColor n c p).2)
  have hScaleOne : ∀ᶠ n in atTop, scale n ≤ 1 :=
    (hScale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  have hReady := (hStageMetric ηNear hηNear η hη (min η 1) (lt_min hη zero_lt_one)).and
    (hScaleOne.and hSmall)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hReady
  let tail (n : ℕ) := n + N
  have hTail : Tendsto tail atTop atTop := tendsto_add_atTop_nat N
  let s (n : ℕ) := source (tail n)
  let y (n : ℕ) := y₀ (tail n)
  let r (n : ℕ) := scale (tail n)
  let gm (n : ℕ) := gm₀ (tail n)
  let Γ (n : ℕ) := Γ₀ (tail n)
  let K := Metric.closedBall (0 : E4) (3 / 16)
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let ψ (n : ℕ) (x : E4) := y n + r n • x
  let eStage (n : ℕ) (x : E4) := (r n)^4 * e (s n) (ψ n x)
  let ξ (n : ℕ) (x : E4) (p : Fin 6) := (r n)^2 • ξ₀ (s n) (ψ n x) p
  have hTailReady (n : ℕ) := hN (tail n) (Nat.le_add_left N n)
  choose q G d normal hSmooth hRows hSame hDeriv hChristoffel hInvBound hGBound
    hGDeriv hDensity hZ hMetricDeck using fun n => (hTailReady n).1
  have hClosedImage (n : ℕ) : ψ n '' ClosedBall ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hWU (hSame n x hx).1
  have hBallImage (n : ℕ) : ψ n '' Ball ⊆ U :=
    (Set.image_mono Metric.ball_subset_closedBall).trans (hClosedImage n)
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hKClosed : K ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hOriginalMetric (n : ℕ) (x : E4) (hx : x ∈ ClosedBall) :
      q n x = g₀ (ψ n x) := (hSame n x hx).2.2.1.trans (hRead (tail n) x (hSame n x hx).1).1
  have hSourceRestricted (n : ℕ) (p : Fin 6) :
      MemLp (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ n '' Ball) d₀) ∧
      eLpNorm (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ n '' Ball) d₀) ≤ ENNReal.ofReal M := by
    have hMeasure : physicalVolume (ψ n '' Ball) d₀ ≤ physicalVolume U d₀ := by
      unfold physicalVolume
      rw [← restrict_withDensity' _ _, ← restrict_withDensity' _ _]
      exact Measure.restrict_mono (hBallImage n) le_rfl
    exact ⟨(hSource (s n) p).1.mono_measure hMeasure,
      (eLpNorm_mono_measure (fun z => ξ₀ (s n) z p) hMeasure).trans (hSource (s n) p).2⟩
  have hGauged (n : ℕ) :
      ∃ (F : Curvature 2) (aGauge : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
        (∀ i j, (fun x => F i j x) =ᵐ[μ] fun x => (r n)^2 • F₀ (s n) (ψ n x) i j) ∧
        (Measurable aGauge ∧ ‖a₄‖ ≤ δ ∧
          metricDelta (d n) (G n) (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          SamePhysicalLocalW16 basisColor a a₄ (d n) E 8 Q C₃ C₆ C_sec M) ∧
        (∀ i, (fun x => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
        (∀ᵐ x ∂μ, ∀ i j,
          curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
            actualAd (aGauge x) (F i j x)) ∧
        (∀ p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ∧
          eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((r n)^2 * M)) ∧
        (∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
          ‖ξ n x p‖ ≤ (r n)^2 * M ∧
          positiveProjectedPair (q n x) (nativePairRead (fun i j => F i j x)) p = ξ n x p) ∧
        (fun x => protectedCurvatureDensity (d n x) (q n) x
          (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage n := by
    have hIntertwining (k : ℤ) (x : E4) :
        ψ n (integerDeck 1 k x) = x₀ + integerDeck 1 k (ψ n x - x₀) := by
      simp only [(the_actual_order_one_deck_and_lift_are_trivial 0 k).1]
      abel
    have hGDeck (k : ℤ) (x : E4) (_hx : x ∈ ClosedBall) (i j : Fin 4) :
        G n (integerDeck 1 k x) i j = ∑ p : Fin 4, ∑ q' : Fin 4,
          integerRotationEntry 1 k i p * G n x p q' * integerRotationEntry 1 k j q' := by
      obtain ⟨hDeck, _, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial 0 k
      simp [hDeck, hEntry, Matrix.one_apply]
    have hADeck (k : ℤ) (i : Fin 4) :
        A (s n) i =ᵐ[(volume : Measure E4).restrict (ψ n '' Ball)] fun z : E4 =>
          ∑ j : Fin 4, integerRotationEntry 1 k j i •
            actualAd (integerLift 1 0 k)⁻¹ (A (s n) j (x₀ + integerDeck 1 k (z - x₀))) := by
      obtain ⟨hDeck, hLift, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial 0 k
      exact Filter.Eventually.of_forall fun z => by
        simp [hDeck, hLift, hEntry, Matrix.one_apply, order_one_adjoint]
    have hOriginalDensity :
        ∀ᵐ z ∂(volume : Measure E4).restrict (ψ n '' Ball),
          e (s n) z = protectedCurvatureDensity (d₀ z) g₀ z (F₀ (s n) z) := by
      filter_upwards [ae_mono (Measure.restrict_mono (hBallImage n) le_rfl)
        (ae_restrict_mem (μ := (volume : Measure E4)) hU.measurableSet)] with z hz
      exact heRaw (s n) hz
    have hDerivative (x : E4) (hx : x ∈ ClosedBall) (i j k : Fin 4) :=
      hGDeriv n x hx i j k
    obtain ⟨A', F, v, aGauge, a, a₄, _, _, hF, _, _, hGauge, _, _, _, _, hCoulomb, hA₄,
      hδ₄, _, _, hCovariance, hForcing, hForcingRead, hDensityEq, _, hW16⟩ :=
      hStageGauge 1 0 K₀ O P x₀ (y n) (r n) α M (d n) g₀ (q n) (G n) (normal n)
        (A (s n)) (J (s n)) (e (s n)) (ξ₀ (s n)) hK₀ hO hOK ((hBallImage n).trans hUO)
        hPB (hScalePos (tail n)) (hTailReady n).2.1 hα hM (hSmooth n)
        (fun x hx => (hSame n x hx).2.1) (hRows n) hd₀
        (fun x hx => ⟨hOriginalMetric n x hx, hDensity n x hx⟩)
        (hInvBound n) (hGBound n)
        (fun x hx i j k => (hDerivative x hx i j k).trans (min_le_left _ _))
        (fun x hx => (hSame n x hx).2.2.2)
        (fun x hx i j k => by
          rw [Real.norm_eq_abs]
          exact (hDerivative x (Metric.ball_subset_closedBall hx) i j k).trans (min_le_right _ _))
        hIntertwining hGDeck (hWeak (s n)) hADeck hOriginalDensity (hIntegrable (tail n))
        (hMass (tail n)).2 (hTailReady n).2.2 (Filter.Eventually.of_forall fun _ _ => rfl)
        (hSourceRestricted n)
    exact ⟨F, aGauge, a, a₄, hF, ⟨hGauge, hδ₄.le, hCoulomb, hW16⟩,
      hA₄, hCovariance, hForcing, hForcingRead, hDensityEq⟩
  choose F aGauge a a₄ hF hGauge hA₄ hCovariance hForcing hForcingRead hDensityEq using hGauged
  obtain ⟨hMetricLimit, hInverseLimit, hChristoffelLimit, _, _, _⟩ := hCompact K hK
  refine ⟨X, tr, α, δ, E, Q, C₃, C₆, C_sec, s, y, r, q, G, gm, d, normal, Γ,
    F, aGauge, a, a₄, hGraph, hClosed, hComplete, hα, hδ, hE, hQ, hC₃, hC₆, hCsec,
    (hs₀.comp (strictMono_id.add_const N₀)).comp (strictMono_id.add_const N),
    hy₀.comp hTail, hScale.comp hTail, ?_, hSmooth, ?_, hRows,
    fun n => hgm₀ (tail n), fun n => hInv₀ (tail n), fun n => hΓ₀ (tail n), ?_,
    fun ε' hε' => hTail.eventually (hMetricLimit ε' hε'),
    fun ε' hε' => hTail.eventually (hInverseLimit ε' hε'),
    fun ε' hε' => hTail.eventually (hChristoffelLimit ε' hε'),
    hF, hGauge, hA₄, hCovariance, hForcing, hForcingRead,
    fun n => ⟨hIntegrable (tail n), (hMass (tail n)).2⟩, hDensityEq⟩
  · intro n
    refine ⟨hScalePos (tail n), (hTailReady n).2.1, hClosedImage n, ?_⟩
    have hRadius : r n / 8 = ρ (tail n) := by
      change (8 * ρ (tail n)) / 8 = ρ (tail n)
      ring
    rw [hRadius]
    exact (hMass (tail n)).1
  · intro n x hx
    exact ⟨(hSame n x hx).2.1, hOriginalMetric n x hx, (hSame n x hx).2.2.1,
      hDensity n x hx⟩
  · intro n x j i k hx
    exact (hChristoffel n x (hKClosed hx) j i k).symm

end KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
