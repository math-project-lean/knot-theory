import KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsHaveTheirActualCoulombStages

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

def ExpectedActualSmallPhysicalDeckChartsHaveTheirSameCoulombStages : Prop :=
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
    ∀ (y : ℕ → E4) (r : ℕ → ℝ) (β : ℝ),
      let ψ := fun n (x : E4) => y n + r n • x
      let eLoc := fun n x => (r n)^4 * e n (ψ n x)
      let ξ := fun n x p => (r n)^2 • ξ₀ n (ψ n x) p
      let K := Metric.closedBall (0 : E4) (3 / 16)
      let P := Metric.closedBall (0 : E4) (1 / 8)
      Tendsto y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      (∀ n (k : ℤ), integerDeck ν k (y n - x₀) = y n - x₀) →
      0 < β →
      (∀ᶠ n in atTop, β ≤ (∫ x in P, eLoc n x) ∧ (∫ x in Ball, eLoc n x) < ε^2) →
    ∃ (s : ℕ → ℕ) (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      StrictMono s ∧ (∀ n, 0 < r (s n) ∧ r (s n) ≤ 1 ∧ ψ (s n) '' ClosedBall ⊆ U) ∧
      (∀ n (k : ℤ) x, ψ (s n) (integerDeck ν k x) = centered k (ψ (s n) x)) ∧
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
      (∀ n (k : ℤ), (fun x : E4 => aGauge n (integerDeck ν k x)) =ᵐ[μ]
        fun x => integerLift ν ell k * aGauge n x * (integerLift ν ell k)⁻¹) ∧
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
      (∀ n, f n =ᵐ[μ] eLoc (s n))

set_option Elab.async false
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalProtectedAffineStageHasItsActualSmallEnergyCoulombGauge
  (the_same_actual_protected_affine_stage_has_its_coulomb_gauge)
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

theorem the_same_actual_small_physical_deck_charts_have_their_coulomb_stages :
    ExpectedActualSmallPhysicalDeckChartsHaveTheirSameCoulombStages := by
  intro m basisColor
  obtain ⟨X, tr, η, ηNear, δ, _, ε, _, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hη, hηNear, hδ, _, hε, _, hE, hQ, hC₃, hC₆, hCsec, hStageGauge⟩ :=
    the_same_actual_protected_affine_stage_has_its_coulomb_gauge m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPositive hgDeck hWeak hOriginalADeck
    he hM hSource y r β ψ eLoc ξ K P hy hr hrPos hFixed hβ hMass
  obtain ⟨rot, hSpatial, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let rep (k : ℤ) : DeckGroup ν := Multiplicative.ofAdd (k : ZMod ν)
  have hDeckCoord (k : ℤ) (x : E4) : rot (rep k) x = integerDeck ν k x := hSpatial k x
  have hEntry (k : ℤ) (i j : Fin 4) :
      rotationEntry (rot (rep k)) i j = integerRotationEntry ν k i j := by
    unfold rotationEntry integerRotationEntry
    rw [hDeckCoord]
  have hRotFixed (n : ℕ) (γ : DeckGroup ν) : rot γ (y n - x₀) = y n - x₀ := by
    obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
    exact (hDeckCoord k _).trans (hFixed n k)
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
      ψ n (integerDeck ν k x) = centered k (ψ n x) := by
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
  obtain ⟨W, gm₀, Γ₀, _, _, _, hWU, hgm₀, hInv₀, hΓ₀, hRead, hCompact, hStageMetric⟩ :=
    the_same_actual_moving_rescaling_has_its_physical_stage_margins
      (DeckGroup ν) rot U x₀ g₀ hU hx₀ hgSmooth hgPositive hgAt hOriginalMetricDeck
      y r hy hr hrPos hRotFixed m ζ M hM
      (fun n c p => (hColor n c p).1) (fun n c p => (hColor n c p).2)
  have hScaleOne : ∀ᶠ n in atTop, r n ≤ 1 :=
    (hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  have hReady := (hStageMetric ηNear hηNear η hη (min η 1) (lt_min hη zero_lt_one)).and
    (hScaleOne.and hMass)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hReady
  let s (n : ℕ) := n + N
  have hs : Tendsto s atTop atTop := tendsto_add_atTop_nat N
  have hTailReady (n : ℕ) := hN (s n) (Nat.le_add_left N n)
  let gm (n : ℕ) := gm₀ (s n)
  let Γ (n : ℕ) := Γ₀ (s n)
  choose q G d normal hSmooth hRows hSame _ hChristoffel hInvBound hGBound
    hGDeriv hDensity _ hMetricDeck using fun n => (hTailReady n).1
  have hClosedImage (n : ℕ) : ψ (s n) '' ClosedBall ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact hWU (hSame n x hx).1
  have hBallImage (n : ℕ) : ψ (s n) '' Ball ⊆ U :=
    (Set.image_mono Metric.ball_subset_closedBall).trans (hClosedImage n)
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hKClosed : K ⊆ ClosedBall := Metric.closedBall_subset_closedBall (by norm_num)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hOriginalMetric (n : ℕ) (x : E4) (hx : x ∈ ClosedBall) :
      q n x = g₀ (ψ (s n) x) := (hSame n x hx).2.2.1.trans (hRead (s n) x (hSame n x hx).1).1
  have hGDeck (n : ℕ) (k : ℤ) (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      G n (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q' : Fin 4,
        integerRotationEntry ν k i p * G n x p q' * integerRotationEntry ν k j q' := by
    simpa only [hDeckCoord, hEntry] using (hMetricDeck n (rep k) x hx).2.2 i j
  have hSourceRestricted (n : ℕ) (p : Fin 6) :
      MemLp (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ (s n) '' Ball) d₀) ∧
      eLpNorm (fun z => ξ₀ (s n) z p) ⊤ (physicalVolume (ψ (s n) '' Ball) d₀) ≤
        ENNReal.ofReal M := by
    have hMeasure : physicalVolume (ψ (s n) '' Ball) d₀ ≤ physicalVolume U d₀ := by
      unfold physicalVolume
      rw [← restrict_withDensity' _ _, ← restrict_withDensity' _ _]
      exact Measure.restrict_mono (hBallImage n) le_rfl
    exact ⟨(hSource (s n) p).1.mono_measure hMeasure,
      (eLpNorm_mono_measure (fun z => ξ₀ (s n) z p) hMeasure).trans (hSource (s n) p).2⟩
  have hIntegrable (n : ℕ) : Integrable (eLoc (s n)) (volume : Measure E4) := by
    have hTranslated : Integrable (fun x => e (s n) (y (s n) + x)) (volume : Measure E4) :=
      (measurePreserving_add_left volume (y (s n))).integrable_comp_of_integrable (he (s n)).1
    exact (hTranslated.comp_smul (hrPos (s n)).ne').const_mul _
  let coreMass (n : ℕ) : ℝ := ∫ x in P, eLoc (s n) x
  have hCore (n : ℕ) : β ≤ coreMass n := (hTailReady n).2.2.1
  have hGauged (n : ℕ) :=
    hStageGauge ν ell K₀ O P x₀ (y (s n)) (r (s n)) (coreMass n) M (d n) g₀ (q n) (G n)
      (normal n) (A (s n)) (J (s n)) (e (s n)) (ξ₀ (s n)) hK₀ hO hOK ((hBallImage n).trans hUO)
      hPB (hrPos (s n)) (hTailReady n).2.1 (hβ.trans_le (hCore n)) hM (hSmooth n)
      (fun x hx => (hSame n x hx).2.1) (hRows n) hd₀
      (fun x hx => ⟨hOriginalMetric n x hx, hDensity n x hx⟩)
      (hInvBound n) (hGBound n)
      (fun x hx i j k => (hGDeriv n x hx i j k).trans (min_le_left _ _))
      (fun x hx => (hSame n x hx).2.2.2)
      (fun x hx i j k => by
        rw [Real.norm_eq_abs]
        exact (hGDeriv n x (Metric.ball_subset_closedBall hx) i j k).trans (min_le_right _ _))
      (hIntertwining (s n)) (hGDeck n) (hWeak (s n))
      (fun k i => (hOriginalADeck (s n) k i).filter_mono
        (ae_mono (Measure.restrict_mono (hBallImage n) le_rfl)))
      ((he (s n)).2.filter_mono (ae_mono (Measure.restrict_mono (hBallImage n) le_rfl)))
      (hIntegrable n) rfl (hTailReady n).2.2.2 (Filter.Eventually.of_forall fun _ _ => rfl)
      (hSourceRestricted n)
  choose Ain F v aGauge a a₄ hAin hJin hF _ hWeakMatrix hGaugeMeas hGaugeValue
    hGaugeDeck hGaugeDifferential hNormal hCoulomb hA₄ hδ₄ _ _ hCovariance hForcing
    hForcingRead hDensityEq _ hW16 using hGauged
  obtain ⟨hMetricLimit, hInverseLimit, hChristoffelLimit, _, _, _⟩ := hCompact K hK
  refine ⟨s, q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄,
    strictMono_id.add_const N, fun n => ⟨hrPos (s n), (hTailReady n).2.1, hClosedImage n⟩,
    fun n => hIntertwining (s n), hSmooth, ?_, hRows,
    fun n => hgm₀ (s n), fun n => hInv₀ (s n), fun n => hΓ₀ (s n), ?_,
    fun ε' hε' => hs.eventually (hMetricLimit ε' hε'),
    fun ε' hε' => hs.eventually (hInverseLimit ε' hε'),
    fun ε' hε' => hs.eventually (hChristoffelLimit ε' hε'),
    hAin, hJin, hF, fun n => ⟨hWeakMatrix n, hGaugeMeas n, hGaugeValue n⟩,
    hGaugeDeck, hGaugeDifferential, fun n => ⟨(hδ₄ n).le, hNormal n, hCoulomb n, hW16 n⟩,
    hA₄, hCovariance, hForcing, hForcingRead, fun n => ⟨hIntegrable n, hCore n⟩, hDensityEq⟩
  · intro n x hx
    exact ⟨(hSame n x hx).2.1, hOriginalMetric n x hx, (hSame n x hx).2.2.1,
      hDensity n x hx⟩
  · intro n x j i k hx
    exact (hChristoffel n x (hKClosed hx) j i k).symm

end KnotHolonomy.ProofExecution20261113.OriginalSmallPhysicalDeckChartsHaveTheirActualCoulombStages
