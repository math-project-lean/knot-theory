import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open OriginalGoodAffineWindowsHaveTheirActualCoulombGauges
  (the_same_actual_affine_stage_has_its_coulomb_gauge_at_zero_core_mass)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalMovedRescalingHasItsActualPhysicalStageMargins
  (the_same_actual_moving_rescaling_has_its_physical_stage_margins)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalMovedRescalingHasItsActualSmoothMetric (actualAffineScale actualCentredRotation)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

open private actual_source_color_on_volume from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
open private deck_intCast_surjective from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedDeckBallGaugesAllWeakConnectionsWithoutACoreMassFloor

theorem all_actual_weak_rows_admit_their_original_coulomb_gauges_on_each_sufficiently_small_common_deck_ball :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ C E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < C ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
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
    ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      (∀ᶠ n in atTop, ∀ j, (∫ x in Ball, (r n)^4 * e j (x₀ + r n • x)) < ε^2) →
      ∀ᶠ n in atTop,
        let t := r n
        let ψ := fun x : E4 => x₀ + t • x
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∀ j : ℕ,
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
        ∃ (Ain : Fin 4 → X) (F : Curvature 2) (v : GaugeSecondJet)
          (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M
  ) := by
  intro m basisColor
  obtain ⟨X, tr, η, ηNear, δ, _, ε, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hη, hηNear, hδ, _, hε, hC, hE, hQ, hC₃, hC₆, hCsec, hStageGauge⟩ :=
    the_same_actual_affine_stage_has_its_coulomb_gauge_at_zero_core_mass m basisColor
  refine ⟨X, tr, ε, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hC, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPositive hgDeck hWeak hOriginalADeck
    he hM hSource r hr hrPos hSmallEnergy
  let y : ℕ → E4 := fun _ => x₀
  let φ := fun n (x : E4) => y n + r n • x
  have hy : Tendsto y atTop (𝓝 x₀) := tendsto_const_nhds
  obtain ⟨rot, hSpatial, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let rep (k : ℤ) : DeckGroup ν := Multiplicative.ofAdd (k : ZMod ν)
  have hDeckCoord (k : ℤ) (x : E4) : rot (rep k) x = integerDeck ν k x := hSpatial k x
  have hEntry (k : ℤ) (i j : Fin 4) :
      rotationEntry (rot (rep k)) i j = integerRotationEntry ν k i j := by
    unfold rotationEntry integerRotationEntry
    rw [hDeckCoord]
  have hRotFixed (n : ℕ) (γ : DeckGroup ν) : rot γ (y n - x₀) = y n - x₀ := by
    simp [y]
  have hOriginalMetricDeck (γ : DeckGroup ν) (x : E4) (hx : x ∈ U)
      (hγx : actualCentredRotation x₀ (rot γ) x ∈ U) :
      g₀ (actualCentredRotation x₀ (rot γ) x) = pullGram (rot γ) (g₀ x) := by
    obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
    have hCenter : actualCentredRotation x₀ (rot (rep k)) x = centered k x := by
      unfold actualCentredRotation
      exact congrArg (x₀ + ·) (hDeckCoord k (x - x₀))
    ext i j
    rw [hCenter] at hγx ⊢
    rw [hgDeck k x hx hγx i j]
    let R : Matrix (Fin 4) (Fin 4) ℝ := rotationEntry (rot (rep k))
    change _ = ((R * g₀ x) * Rᵀ) i j
    rw [Matrix.mul_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.transpose_apply]
    dsimp only [R]
    rw [hEntry, hEntry]
  have hIntertwining (n : ℕ) (k : ℤ) (x : E4) :
      φ n (integerDeck ν k x) = centered k (φ n x) := by
    change y n + r n • integerDeck ν k x = x₀ + integerDeck ν k (y n + r n • x - x₀)
    rw [← hDeckCoord k x, ← hDeckCoord k (y n + r n • x - x₀)]
    rw [show y n + r n • x - x₀ = (y n - x₀) + r n • x by abel,
      map_add, map_smul, hRotFixed n (rep k)]
    abel
  have hd₀ : Measurable d₀ :=
    Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp hgMeas)
  have hd₀Pos (x : E4) (hx : x ∈ U) : 0 < d₀ x :=
    Real.sqrt_pos.2 (hgPositive x hx).det_pos
  let ζ (n : ℕ) (c : Fin m) (p : Fin 6) (x : E4) := colorRead basisColor c (ξ₀ n x p)
  have hColor (n : ℕ) (c : Fin m) (p : Fin 6) :=
    actual_source_color_on_volume m basisColor U d₀ (fun x => ξ₀ n x p) M
      hU.measurableSet hd₀ hd₀Pos hM (hSource n p).1 (hSource n p).2 c
  obtain ⟨W, gm₀, Γ₀, _, _, _, hWU, _, _, _, hRead, _, hStageMetric⟩ :=
    the_same_actual_moving_rescaling_has_its_physical_stage_margins
      (DeckGroup ν) rot U x₀ g₀ hU hx₀ hgSmooth hgPositive hgAt hOriginalMetricDeck
      y r hy hr hrPos hRotFixed m ζ M hM
      (fun n c p => (hColor n c p).1) (fun n c p => (hColor n c p).2)
  have hScaleOne : ∀ᶠ n in atTop, r n ≤ 1 :=
    (hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  have hReady := (hStageMetric ηNear hηNear η hη (min η 1) (lt_min hη zero_lt_one)).and
    (hScaleOne.and hSmallEnergy)
  refine hReady.mono ?_
  intro n hn t ψ
  obtain ⟨g, G, d, normal, hSmooth, hRows, hSame, _, _, hInvBound, hGBound,
    hGDeriv, hDensity, _, hMetricDeck⟩ := hn.1
  have hClosedImage : ψ '' ClosedBall ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hWU (hSame x hx).1
  have hBallImage : ψ '' Ball ⊆ U :=
    (Set.image_mono Metric.ball_subset_closedBall).trans hClosedImage
  have hOriginalMetric (x : E4) (hx : x ∈ ClosedBall) :
      g x = g₀ (ψ x) := (hSame x hx).2.2.1.trans (hRead n x (hSame x hx).1).1
  have hGDeck (k : ℤ) (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
        integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q := by
    simpa only [hDeckCoord, hEntry] using (hMetricDeck (rep k) x hx).2.2 i j
  refine ⟨hrPos n, hn.2.1, hClosedImage, g, G, d, normal, hSmooth,
    fun x hx => ⟨(hSame x hx).2.1, hOriginalMetric x hx, hDensity x hx⟩,
    hRows, hIntertwining n, hGDeck, ?_⟩
  intro j eStage ξ
  let P := Metric.closedBall (0 : E4) (1 / 8)
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hMeasure : physicalVolume (ψ '' Ball) d₀ ≤ physicalVolume U d₀ := by
    unfold physicalVolume
    rw [← restrict_withDensity' _ _, ← restrict_withDensity' _ _]
    exact Measure.restrict_mono hBallImage le_rfl
  have hSourceRestricted (p : Fin 6) :
      MemLp (fun z => ξ₀ j z p) ⊤ (physicalVolume (ψ '' Ball) d₀) ∧
      eLpNorm (fun z => ξ₀ j z p) ⊤ (physicalVolume (ψ '' Ball) d₀) ≤ ENNReal.ofReal M :=
    ⟨(hSource j p).1.mono_measure hMeasure,
      (eLpNorm_mono_measure (fun z => ξ₀ j z p) hMeasure).trans (hSource j p).2⟩
  have hIntegrable : Integrable eStage (volume : Measure E4) := by
    have hTranslated : Integrable (fun x => e j (x₀ + x)) (volume : Measure E4) :=
      (measurePreserving_add_left volume x₀).integrable_comp_of_integrable (he j).1
    exact (hTranslated.comp_smul (hrPos n).ne').const_mul _
  let coreMass : ℝ := ∫ x in P, eStage x
  obtain ⟨Ain, F, v, gauge, a, a₄, hAin, hJin, hF, hEnergy, hWeakMatrix,
    hGaugeMeas, hGaugeValue, hGaugeDeck, hGaugeDifferential, hNormal, hCoulomb,
    hA₄, hδ₄, _, hEstimate, hCovariance, hForcing, hForcingRead, hDensityEq, _, hW16⟩ :=
    hStageGauge ν ell K₀ O P x₀ x₀ t coreMass M d g₀ g G normal
      (A j) (J j) (e j) (ξ₀ j) hK₀ hO hOK (hBallImage.trans hUO)
      hPB (hrPos n) hn.2.1 hM hSmooth (fun x hx => (hSame x hx).2.1) hRows hd₀
      (fun x hx => ⟨hOriginalMetric x hx, hDensity x hx⟩)
      hInvBound hGBound
      (fun x hx i l k => (hGDeriv x hx i l k).trans (min_le_left _ _))
      (fun x hx => (hSame x hx).2.2.2)
      (fun x hx i l k => by
        rw [Real.norm_eq_abs]
        exact (hGDeriv x (Metric.ball_subset_closedBall hx) i l k).trans (min_le_right _ _))
      (hIntertwining n) hGDeck (hWeak j)
      (fun k i => (hOriginalADeck j k i).filter_mono
        (ae_mono (Measure.restrict_mono hBallImage le_rfl)))
      ((he j).2.filter_mono (ae_mono (Measure.restrict_mono hBallImage le_rfl)))
      hIntegrable rfl (hn.2.2 j) (Filter.Eventually.of_forall fun _ _ => rfl)
      hSourceRestricted
  exact ⟨Ain, F, v, gauge, a, a₄, hAin, hJin, hF, hEnergy, hWeakMatrix,
    hGaugeMeas, hGaugeValue, hGaugeDeck, hGaugeDifferential, hNormal, hCoulomb,
    hA₄, hδ₄, hEstimate, hCovariance, hForcing, hForcingRead, hDensityEq, hW16⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedDeckBallGaugesAllWeakConnectionsWithoutACoreMassFloor
