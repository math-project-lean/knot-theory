import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail
import KnotHolonomy.ProofExecution20261113.OriginalCountableObservedRescaleHasItsActualDeckSaturatedCoulombStages

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead B2895NativeRetainedChildParameters)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalSmallAxisChartsDetectTheirActualPlateauMass
  (the_actual_small_full_charts_have_a_finite_protected_core_cover)
open private setIntegral_finset_biUnion_le_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

set_option maxHeartbeats 2500000 in
theorem the_same_retained_child_has_its_compact_cutoff_mass
    {x₀ p : E4} {Kwin U : Set E4} {δ : ℝ} {j : ℕ → ℕ}
    {Y : ℕ → E4} {s : ℕ → ℝ} {raw : ℕ → E4 → ℝ}
    {pad : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4}
    (w : B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad)
    (e : ℕ → E4 → ℝ)
    (hEI : ∀ n, Integrable (e n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e n x)
    (hRead : ∀ n, EqOn (e n) (raw (w.parameter.physicalRow j n)) U) :
    let c := w.parameter
    let eBase := fun n x => (c.scale s n)^4 * e n (c.chart Y s n x)
    0 < c.retainedMass ∧ c.retainedMass < δ ∧
    (∀ n, Integrable (eBase n) (volume : Measure E4)) ∧
    (∀ n x, 0 ≤ eBase n x) ∧
    (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8), eBase n x) = c.retainedMass) ∧
    ∀ (Cpt : Set E4), IsCompact Cpt →
      ∀ᶠ n in atTop, ∀ z ∈ Cpt, ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 →
      c.chart Y s n '' Metric.closedBall z t ⊆ U ∧
      (∫ x in Metric.closedBall z t, eBase n x) =
        (∫ x in c.chart Y s n '' Metric.closedBall z t, raw (c.physicalRow j n) x) ∧
      (∫ x in Metric.closedBall z t, eBase n x) ≤ c.retainedMass := by
  intro c eBase
  have hPos (n : ℕ) : 0 < c.scale s n := (w.exact_scale_chart n).2.1
  have hIntegrable (n : ℕ) : Integrable (eBase n) (volume : Measure E4) :=
    (the_actual_affine_quartic_mass_uses_its_own_image
      (e n) (c.center Y s n) (c.scale s n) (hPos n) (hEI n)).1
  have hNonneg (n : ℕ) (x : E4) : 0 ≤ eBase n x :=
    mul_nonneg (pow_nonneg (hPos n).le 4) (hNN n (c.chart Y s n x))
  have hTransfer (n : ℕ) (B : Set E4) (hB : MeasurableSet B)
      (hBU : c.chart Y s n '' B ⊆ U) :
      (∫ x in B, eBase n x) = (∫ x in B, c.density Y s j raw n x) :=
    setIntegral_congr_fun hB (fun x hx =>
      congrArg (fun a : ℝ => (c.scale s n)^4 * a) (hRead n (hBU ⟨x,hx,rfl⟩)))
  let P := Metric.closedBall (0 : E4) (1/8)
  let B := Metric.ball (0 : E4) 1
  have hP : P ⊆ B :=
    Metric.closedBall_subset_ball (by norm_num : (1/8 : ℝ) < 1)
  have hImage (n : ℕ) (D : Set E4) (hD : D ⊆ Metric.closedBall (0 : E4) 1) :
      c.chart Y s n '' D ⊆ U :=
    (Set.image_mono hD).trans (w.original_protected_read n).2.1
  have hInner (n : ℕ) : (∫ x in P, eBase n x) = c.retainedMass :=
    (hTransfer n P measurableSet_closedBall (hImage n P (hP.trans Metric.ball_subset_closedBall))).trans
      (w.original_protected_read n).2.2.2.2.1
  have hOuter (n : ℕ) : (∫ x in B, eBase n x) < δ :=
    (hTransfer n B Metric.isOpen_ball.measurableSet (hImage n B Metric.ball_subset_closedBall)).trans_lt
      (w.original_protected_read n).2.2.2.2.2.2
  have hStrict : c.retainedMass < δ := calc
    c.retainedMass = (∫ x in P, eBase 0 x) := (hInner 0).symm
    _ ≤ (∫ x in B, eBase 0 x) :=
      setIntegral_mono_set (hIntegrable 0).integrableOn
        (Eventually.of_forall (hNonneg 0)) (Eventually.of_forall hP)
    _ < δ := hOuter 0
  refine ⟨w.positive_mass,hStrict,hIntegrable,hNonneg,hInner,?_⟩
  intro Cpt hCpt
  filter_upwards [w.exact_compact_ball_energy Cpt hCpt] with n hn
  intro z hz t ht hle
  obtain ⟨_,hU,hRaw,hMass⟩ := hn z hz t ht hle
  have hs := (hTransfer n (Metric.closedBall z t) measurableSet_closedBall hU).trans hRaw
  exact ⟨hU,hs,hs.trans_le hMass⟩

set_option maxHeartbeats 1200000 in
theorem the_actual_compact_cover_sums_its_same_child_masses
    (eBase : ℕ → E4 → ℝ) (α : ℝ)
    (hEI : ∀ n, Integrable (eBase n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ eBase n x)
    (Cpt : Set E4) (radius : E4 → ℝ)
    (hCpt : IsCompact Cpt)
    (hRadius : ∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1/8)
    (hMass : ∀ᶠ n in atTop, ∀ c ∈ Cpt,
      (∫ x in Metric.closedBall c (radius c), eBase n x) ≤ α) :
    ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      ∀ᶠ n in atTop, (∫ x in Cpt, eBase n x) ≤ (centers.card : ℝ) * α := by
  obtain ⟨centers,hCenters,hRad,hCover⟩ :=
    the_actual_small_full_charts_have_a_finite_protected_core_cover Cpt radius (1/8) hCpt hRadius
  refine ⟨centers,hCenters,hCover,?_⟩
  filter_upwards [hMass] with n hn
  let core := fun c => Metric.ball c (radius c / 8)
  have hCoreLe (c : E4) (hc : c ∈ centers) :
      (∫ x in core c, eBase n x) ≤ ∫ x in Metric.closedBall c (radius c), eBase n x := by
    have hrad : radius c / 8 ≤ radius c := by linarith only [(hRad c hc).1]
    exact setIntegral_mono_set (hEI n).integrableOn (Eventually.of_forall (hNN n))
      (Eventually.of_forall (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrad)))
  calc
    (∫ x in Cpt, eBase n x) ≤ ∫ x in ⋃ c ∈ centers, core c, eBase n x :=
      setIntegral_mono_set (hEI n).integrableOn (Eventually.of_forall (hNN n))
        (Eventually.of_forall hCover)
    _ ≤ ∑ c ∈ centers, ∫ x in core c, eBase n x :=
      setIntegral_finset_biUnion_le_sum (eBase n) (hEI n) (hNN n) core
        (fun _ => Metric.isOpen_ball.measurableSet) centers
    _ ≤ ∑ _c ∈ centers, α := Finset.sum_le_sum fun c hc => (hCoreLe c hc).trans (hn c (hCenters hc))
    _ = (centers.card : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]


example : ∀
    {x₀ p : E4} {Kwin U : Set E4} {δ : ℝ} {j : ℕ → ℕ}
    {Y : ℕ → E4} {s : ℕ → ℝ} {raw : ℕ → E4 → ℝ}
    {pad : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4}
    (w : B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad)
    (e : ℕ → E4 → ℝ)
    (hEI : ∀ n, Integrable (e n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e n x)
    (hRead : ∀ n, EqOn (e n) (raw (w.parameter.physicalRow j n)) U),
    let c := w.parameter
    let eBase := fun n x => (c.scale s n)^4 * e n (c.chart Y s n x)
    0 < c.retainedMass ∧ c.retainedMass < δ ∧
    (∀ n, Integrable (eBase n) (volume : Measure E4)) ∧
    (∀ n x, 0 ≤ eBase n x) ∧
    (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8), eBase n x) = c.retainedMass) ∧
    ∀ (Cpt : Set E4), IsCompact Cpt →
      ∀ᶠ n in atTop, ∀ z ∈ Cpt, ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 →
      c.chart Y s n '' Metric.closedBall z t ⊆ U ∧
      (∫ x in Metric.closedBall z t, eBase n x) =
        (∫ x in c.chart Y s n '' Metric.closedBall z t, raw (c.physicalRow j n) x) ∧
      (∫ x in Metric.closedBall z t, eBase n x) ≤ c.retainedMass := @the_same_retained_child_has_its_compact_cutoff_mass
#print axioms the_same_retained_child_has_its_compact_cutoff_mass

example : ∀
    (eBase : ℕ → E4 → ℝ) (α : ℝ)
    (hEI : ∀ n, Integrable (eBase n) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ eBase n x)
    (Cpt : Set E4) (radius : E4 → ℝ)
    (hCpt : IsCompact Cpt)
    (hRadius : ∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1/8)
    (hMass : ∀ᶠ n in atTop, ∀ c ∈ Cpt,
      (∫ x in Metric.closedBall c (radius c), eBase n x) ≤ α),
    ∃ centers : Finset E4, (centers : Set E4) ⊆ Cpt ∧
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      ∀ᶠ n in atTop, (∫ x in Cpt, eBase n x) ≤ (centers.card : ℝ) * α := @the_actual_compact_cover_sums_its_same_child_masses
#print axioms the_actual_compact_cover_sums_its_same_child_masses

end KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall Sphere μ σ)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (actualOriginalOneSheetChildSuppliesItsNativeDeckRows
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    the_given_original_retained_atom_selects_its_same_coulomb_child_record)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalCountableObservedRescaleHasItsActualDeckSaturatedCoulombStages
  (the_actual_countable_observed_rescale_has_its_same_deck_saturated_coulomb_stages)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : NeZero (1 : ℕ) := ⟨by decide⟩

/-- An original compact-window slot, at order one on the physical cover.
Its field and all its data refer to one absolute child-row tail. -/
def B2903SameChildChartSlot
    {m : ℕ} (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (XAtlas : Submodule ℝ (Jet 2)) (trAtlas : BoundaryTrace 2 XAtlas)
    (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas M : ℝ)
    (x₀ : E4) (U : Set E4) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (baseIndex : ℕ → ℕ)
    (y : ℕ → E4) (ρ : ℕ → ℝ) (c : E4) (rad : ℝ) (N : ℕ)
    (st : ℕ → NativeCoulombStage XAtlas) (fAux : ℕ → E4 → ℝ) : Prop :=
  let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
  let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
  let base := fun (z : E4) n => y n + ρ n • z
  let l := fun n => ρ n * rad
  let ψ := fun n (x : E4) => base c n + l n • x
  let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
  let tail := fun n : ℕ => n + N
    ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
      (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
      (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
      (Ain a : ℕ → Fin 4 → XAtlas) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let fixed := ∀ n (k : ℤ), integerDeck 1 k (base c n - x₀) = base c n - x₀
      (∀ n, st n =
        { a := a n
          a₄ := a₄ n
          aGauge := aGauge n
          rawCurvature := fun i j x => F n i j x
          ξ := fun x p => (l (tail n))^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) x) p
          q := q n
          G := G n
          gm := gm n
          d := d n
          normal := normal n
          scale := l (tail n)
          Γ := Γ n
          e := eChart (tail n) }) ∧
      (fixed → localOrder = 1) ∧ (¬ fixed → localOrder = 1) ∧
      (∀ n k x, ψ (tail n) (integerDeck localOrder k x) =
        x₀ + integerDeck localOrder k (ψ (tail n) x - x₀)) ∧
      (∀ n, 0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) x) ∧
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
        l (tail n) • A (baseIndex (tail n)) i (ψ (tail n) x)) ∧
      (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
        (l (tail n))^2 • J (baseIndex (tail n)) j i (ψ (tail n) x)) ∧
      (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
        (l (tail n))^2 • F₀ (baseIndex (tail n)) (ψ (tail n) x) i j) ∧
      (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
        ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
      (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
        fun x => integerLift localOrder 0 k * aGauge n x * (integerLift localOrder 0 k)⁻¹) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
        (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
          matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
      (∀ n, ‖a₄ n‖ ≤ δAtlas ∧ traceNormal trAtlas (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
        metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
        SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) EAtlas 8 QAtlas C₃Atlas C₆Atlas C_secAtlas M) ∧
      (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
      (∀ n p, MemLp (fun x => (l (tail n))^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) x) p)
        ⊤ (physicalVolume Ball (d n)) ∧
        eLpNorm (fun x => (l (tail n))^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) x) p)
          ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n))^2 * M)) ∧
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        let ξ := (l (tail n))^2 • ξ₀ (baseIndex (tail n)) (ψ (tail n) x) p
        ‖ξ‖ ≤ (l (tail n))^2 * M ∧
          positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
      (∀ n, f n =ᵐ[μ] eChart (tail n)) ∧
      (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
        (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
      (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
        (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) x)) ∧
      (∀ n (B : Set E4), MeasurableSet B →
        (∫ x in B, eChart (tail n) x) =
          (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x)) ∧
      (∀ n x, fAux n x = f n x)

/-- Literally the original finite-cover window premise restricted to the
identity deck on the physical cover; only the reference to each slot is factored out. -/
def B2903SameChildCompactWindows
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (baseIndex : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  let base := fun n (x : E4) => y n + ρ n • x
  let baseEnergy := fun n x => (ρ n)^4 * e (baseIndex n) (base n x)
  ∀ (Cpt : Set E4) (radius : E4 → ℝ), IsCompact Cpt →
    (∀ c ∈ Cpt, 0 < radius c ∧ radius c ≤ 1 / 8) →
    ∃ (centers : Finset E4) (N : ℕ) (fAtlas : ℕ → E4 → E4 → ℝ)
      (sAtlas : (↑centers : Set E4) → ℕ → NativeCoulombStage X),
      let tail := fun n : ℕ => n + N
      (centers : Set E4) ⊆ Cpt ∧
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      StrictMono tail ∧ (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
      ∀ c (hc : c ∈ centers),
        B2903SameChildChartSlot b X tr ε δ E Q C₃ C₆ Csec M x₀ U g
          A J e baseIndex y ρ c (radius c) N (sAtlas ⟨c,hc⟩) (fun n => fAtlas n c)

/-- This is the exact original countable native return, not a new abstract atlas. -/
def B2903ActualCountableChildStages
    {m : ℕ} (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (XAtlas : Submodule ℝ (Jet 2))
    (εAtlas δAtlas EAtlas QAtlas C₃Atlas C₆Atlas C_secAtlas M : ℝ)
    (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (baseIndex : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
  let baseMap := fun n (x : E4) => y n + ρ n • x
  ∀ (r : ℝ), 0 < r → r ≤ 1 / 8 →
    let I := ℕ × DeckGroup 1
    let K := Metric.closedBall (0 : E4) (3 / 16)
    let P := Metric.closedBall (0 : E4) (1 / 8)
    ∃ (Odeck : DeckGroup 1 → E4 ≃ₗᵢ[ℝ] E4) (z : I → E4)
      (N localOrder : I → ℕ) (_ : ∀ i, NeZero (localOrder i))
      (s : I → ℕ → NativeCoulombStage XAtlas) (v : I → ℕ → GaugeSecondJet)
      (Ain : I → ℕ → Fin 4 → XAtlas) (f : I → ℕ → E4 → ℝ),
      (∀ (k : ℤ) x, Odeck (Multiplicative.ofAdd (k : ZMod 1)) x = integerDeck 1 k x) ∧
      (∀ x : E4, Odeck 1 x = x) ∧
      (∀ γ δ x, Odeck (γ * δ) x = Odeck γ (Odeck δ x)) ∧
      (∀ n γ δ, z (n, γ * δ) = Odeck γ (z (n, δ))) ∧
      (∀ x : E4, ∃ i : I, x ∈ Metric.ball (z i) (r / 8)) ∧
      ∀ c : I,
        let l := fun n => ρ n * r
        let ψ := fun n (x : E4) => baseMap n (z c) + l n • x
        let eChart := fun n x => (l n)^4 * e (baseIndex n) (ψ n x)
        let fixed := ∀ n (k : ℤ), integerDeck 1 k (baseMap n (z c) - x₀) = baseMap n (z c) - x₀
        let tail := fun n : ℕ => n + N c
        NativeCoulombStageBounds basisColor K EAtlas 8 QAtlas C₃Atlas C₆Atlas
          C_secAtlas δAtlas M (s c) ∧
        (fixed → localOrder c = 1) ∧ (¬ fixed → localOrder c = 1) ∧
        (∀ n, (s c n).scale = l (tail n) ∧ (s c n).e = eChart (tail n) ∧
          0 < l (tail n) ∧ l (tail n) ≤ 1 ∧ ψ (tail n) '' ClosedBall ⊆ U) ∧
        (∀ n x, x ∈ ClosedBall → (s c n).q x = g (ψ (tail n) x)) ∧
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
          fun x => integerLift (localOrder c) 0 k * (s c n).aGauge x * (integerLift (localOrder c) 0 k)⁻¹) ∧
        (∀ n, ∀ᵐ x ∂μ, ∀ i, (v c n).2.1 i x =
          ((s c n).aGauge x : Matrix2) * matrixRead ((Ain c n i).val.1 x) -
            matrixRead (((s c n).a i).val.1 x) * ((s c n).aGauge x : Matrix2)) ∧
        (∀ n x, stageEnergy (s c n) x = f c n x) ∧
        (∀ n, Integrable (eChart (tail n)) (volume : Measure E4) ∧
          (∫ x in Ball, eChart (tail n) x) < εAtlas^2) ∧
        (∀ n, (∫ x in P, f c n x) = (∫ x in P, eChart (tail n) x)) ∧
        (∀ n (B : Set E4), MeasurableSet B →
          (∫ x in B, eChart (tail n) x) = (∫ x in ψ (tail n) '' B, e (baseIndex (tail n)) x))

theorem the_actual_countable_consumer_uses_these_same_compact_windows
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (baseIndex : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hWin : B2903SameChildCompactWindows b X tr ε δ E Q C₃ C₆ Csec M α
      x₀ U g A J e baseIndex y ρ) :
    B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M
      x₀ U g A J e baseIndex y ρ :=
  the_actual_countable_observed_rescale_has_its_same_deck_saturated_coulomb_stages
    m b 1 0 X tr ε δ E Q C₃ C₆ Csec M α x₀ U g A J e baseIndex y ρ hρ hWin

private theorem actualAlignedTail (cut N n : ℕ) (hc : cut ≤ N) :
    (n + (N - cut)) + cut = n + N := by
  rw [Nat.add_assoc, Nat.sub_add_cancel hc]


example : ∀
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (baseIndex : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hWin : B2903SameChildCompactWindows b X tr ε δ E Q C₃ C₆ Csec M α
      x₀ U g A J e baseIndex y ρ),
    B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M
      x₀ U g A J e baseIndex y ρ := @the_actual_countable_consumer_uses_these_same_compact_windows
#print axioms the_actual_countable_consumer_uses_these_same_compact_windows

end KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead B2895NativeRetainedChildParameters)
open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (actualOriginalOneSheetChildSuppliesItsNativeDeckRows
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    the_given_original_retained_atom_selects_its_same_coulomb_child_record)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalCountableObservedRescaleHasItsActualDeckSaturatedCoulombStages
  (the_actual_countable_observed_rescale_has_its_same_deck_saturated_coulomb_stages)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

local instance b2903H3FactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2903H3FactFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2903H3OrderOne : NeZero (1 : ℕ) := ⟨by decide⟩


/- One choice of the original Coulomb threshold precedes every retained child.
The supplied child must have been selected at the displayed half-square. -/
set_option maxHeartbeats 12500000 in
theorem the_same_original_threshold_child_has_its_native_compact_and_countable_windows
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) :
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      ∀ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M
          x₀ U g A J e row y ρ := by
  classical
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,hMove⟩ :=
    the_same_actual_good_physical_deck_windows_use_their_true_shift m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth
    hgPos hWeak hLp hM hSource w c row y ρ
  let eSample := fun n => e (row n)
  let eBase := fun n x => (ρ n)^4 * eSample n (c.chart Y s n x)
  obtain ⟨hERead,hCutEq,hENonneg,_⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J row
      hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  obtain ⟨hα,hαδ,hBI,hBNN,hInner,hBalls⟩ :=
    the_same_retained_child_has_its_compact_cutoff_mass w eSample
      (fun n => (hERead n).1) hENonneg hCutEq
  have hαε : c.retainedMass < εg^2 :=
    hαδ.trans (half_lt_self (pow_pos hε 2))
  have hρPos (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hWindows : B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
      x₀ U g A J e row y ρ := by
    intro Cpt radius hCpt hRad
    let base := fun n (x : E4) => y n + ρ n • x
    have hMass : ∀ᶠ n in atTop, ∀ z ∈ Cpt,
        (∫ x in Metric.closedBall z (radius z), eBase n x) ≤ c.retainedMass :=
      (hBalls Cpt hCpt).mono fun n hn z hz =>
        (hn z hz (radius z) (hRad z hz).1.le (hRad z hz).2).2.2
    obtain ⟨centers,hCenters,hCover,hSum⟩ :=
      the_actual_compact_cover_sums_its_same_child_masses eBase c.retainedMass hBI hBNN
        Cpt radius hCpt hRad hMass
    obtain ⟨coverCut,hCoverTail⟩ := eventually_atTop.1 hSum
    let l := fun n (z : E4) => ρ n * radius z
    let ψ := fun n z (x : E4) => base n z + l n z • x
    let eChart := fun n z x => (l n z)^4 * e (row n) (ψ n z x)
    have hScale (n : ℕ) (z : E4) (hz : z ∈ Cpt) : 0 < l n z :=
      mul_pos (hρPos n) (hRad z hz).1
    have hNested (n : ℕ) (z : E4) (hz : z ∈ Cpt) :=
      the_actual_nested_affine_chart_keeps_its_own_energy (y n) z (ρ n)
        (radius z) (e (row n)) (hρPos n) (hRad z hz).1 (hERead n).1
    have hSmall (z : E4) (hz : z ∈ Cpt) :
        ∀ᶠ n in atTop, (∫ x in Ball, eChart n z x) < εg^2 := by
      filter_upwards [hMass] with n hn
      obtain ⟨_,_,hBall,hInt⟩ := hNested n z hz
      have hImage : (fun x : E4 => z + radius z • x) '' Ball ⊆ Metric.closedBall z (radius z) :=
        (Set.image_mono Metric.ball_subset_closedBall).trans
          (by simpa only [mul_one] using (hBall 1).subset)
      calc
        (∫ x in Ball, eChart n z x) =
            ∫ x in (fun x : E4 => z + radius z • x) '' Ball, eBase n x :=
          (hInt Ball Metric.isOpen_ball.measurableSet).1
        _ ≤ ∫ x in Metric.closedBall z (radius z), eBase n x :=
          setIntegral_mono_set (hBI n).integrableOn (Eventually.of_forall (hBNN n))
            (Eventually.of_forall hImage)
        _ ≤ c.retainedMass := hn z hz
        _ < εg^2 := hαε
    let C := {z // z ∈ centers}
    have hLocal := fun (z : C) =>
      have hz : (z : E4) ∈ Cpt := hCenters z.property
      let hOne := actualOriginalOneSheetChildSuppliesItsNativeDeckRows x₀ U g (A ∘ row)
        (fun n => base n z)
      have hY : Tendsto (fun n => base n z) atTop (𝓝 x₀) := by
        simpa only [base,zero_smul,add_zero] using w.center_limit.add (w.scale_limit.smul_const (z : E4))
      have hR : Tendsto (fun n => l n z) atTop (𝓝 0) := by
        simpa only [l,zero_mul] using w.scale_limit.mul_const (radius z)
      hMove 1 0 K₀ O U x₀ g (A ∘ row) (J ∘ row) eSample M
        hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth (fun x hx => hgPos x (hOK (hUO hx)))
        hOne.1 (fun n => hWeak (row n)) hOne.2.1 hERead hM (fun n j => hSource (row n) j)
        (fun n => base n z) (fun n => l n z) hY hR (fun n => hScale n z hz)
        hOne.2.2 (hSmall z hz)
    let localCut (z : C) := (hLocal z).choose
    let N := max coverCut (centers.attach.sup localCut)
    have hLocalCut (z : C) : localCut z ≤ N :=
      (Finset.le_sup (s := centers.attach) (f := localCut) (Finset.mem_attach centers z)).trans
        (le_max_right _ _)
    have hEach (z : C) : ∃ (st : ℕ → NativeCoulombStage X) (f : ℕ → E4 → ℝ),
        B2903SameChildChartSlot b X tr εg δg E Q C₃ C₆ Csec M x₀ U g
          A J e row y ρ z (radius z) N st f := by
      obtain ⟨q,G,gm,d,normal,Γ,F,aGauge,v,Ain,a,a₄,
        _,hWindow,hIntertwining,hSmooth,hMetric,hRows,hgm,hInvMeas,hΓMeas,hΓActual,
        hGram,hInv,hΓ,hAin,hJin,hF,hGauge,hGaugeDeck,hGaugeDerivative,hCoulomb,
        hRead₄,hCovariance,hForcing,hForcingRead,hEnergy,hDensity,hPlateau⟩ :=
        (hLocal z).choose_spec
      let shift (n : ℕ) := n + (N - localCut z)
      have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat _
      have hStage (n : ℕ) : shift n + (hLocal z).choose = n + N :=
        actualAlignedTail (localCut z) N n (hLocalCut z)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g x) (nativePairRead (F₀ n x))
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let st : ℕ → NativeCoulombStage X := fun n =>
        { a := a (shift n), a₄ := a₄ (shift n), aGauge := aGauge (shift n),
          rawCurvature := fun i j x => F (shift n) i j x,
          ξ := fun x p => (l (n+N) z)^2 • ξ₀ (row (n+N)) (ψ (n+N) z x) p,
          q := q (shift n), G := G (shift n), gm := gm (shift n), d := d (shift n),
          normal := normal (shift n), scale := l (n+N) z, Γ := Γ (shift n), e := eChart (n+N) z }
      refine ⟨st,f ∘ shift,1,inferInstance,
        q ∘ shift,G ∘ shift,gm ∘ shift,d ∘ shift,normal ∘ shift,Γ ∘ shift,
        F ∘ shift,aGauge ∘ shift,v ∘ shift,Ain ∘ shift,a ∘ shift,a₄ ∘ shift,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,
        fun n => hSmooth (shift n),?_,fun n => hRows (shift n),
        fun n => hgm (shift n),fun n => hInvMeas (shift n),fun n => hΓMeas (shift n),
        fun n => hΓActual (shift n),
        fun τ hτ => hShift.eventually (hGram τ hτ),
        fun τ hτ => hShift.eventually (hInv τ hτ),?_,?_,?_,?_,
        fun n => hGauge (shift n),fun n => hGaugeDeck (shift n),
        fun n => hGaugeDerivative (shift n),fun n => hCoulomb (shift n),
        fun n => hRead₄ (shift n),fun n => hCovariance (shift n),?_,?_,?_,?_,?_,?_,fun _ _ => rfl⟩
      · intro n k x
        simpa only [hStage n] using hIntertwining (shift n) k x
      · intro n
        simpa only [hStage n] using hWindow (shift n)
      · intro n x hx
        simpa only [hStage n,Function.comp_apply] using hMetric (shift n) x hx
      · intro τ hτ
        exact (hShift.eventually (hΓ τ hτ)).mono (fun _ h x hx i j k => h x hx j i k)
      · intro n i
        simpa only [hStage n,Function.comp_apply] using hAin (shift n) i
      · intro n j i
        simpa only [hStage n,Function.comp_apply] using hJin (shift n) j i
      · intro n i j
        simpa only [hStage n,Function.comp_apply] using hF (shift n) i j
      · intro n p
        simpa only [hStage n,Function.comp_apply] using hForcing (shift n) p
      · intro n
        simpa only [hStage n,Function.comp_apply] using hForcingRead (shift n)
      · intro n
        simpa only [hStage n,Function.comp_apply] using hDensity (shift n)
      · intro n
        simpa only [hStage n] using hEnergy (shift n)
      · intro n
        simpa only [hStage n,Function.comp_apply] using hPlateau (shift n)
      · intro n D hD
        exact ((hNested (n+N) z (hCenters z.property)).2.2.2 D hD).2
    choose st f hst using hEach
    let fAtlas := fun n z => if hz : z ∈ centers then f ⟨z,hz⟩ n else fun _ => 0
    refine ⟨centers,N,fAtlas,st,hCenters,hCover,fun _ _ h => Nat.add_lt_add_right h N,?_,?_⟩
    · intro n
      exact hCoverTail (n+N) ((le_max_left coverCut (centers.attach.sup localCut)).trans (by omega))
    · intro z hz
      have hF : (fun n => fAtlas n z) = f ⟨z,hz⟩ := by
        funext n
        simp only [fAtlas, dif_pos hz]
      rw [hF]
      exact hst ⟨z,hz⟩
  exact ⟨hα,hαδ,hInner,hWindows,
    the_actual_countable_consumer_uses_these_same_compact_windows b X tr εg δg E Q C₃ C₆ Csec M
      c.retainedMass x₀ U g A J e row y ρ w.scale_limit hWindows⟩


example : ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      ∀ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M
          x₀ U g A J e row y ρ := @the_same_original_threshold_child_has_its_native_compact_and_countable_windows
#print axioms the_same_original_threshold_child_has_its_native_compact_and_countable_windows

end KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead B2895NativeRetainedChildParameters)
open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (actualOriginalOneSheetChildSuppliesItsNativeDeckRows
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    the_given_original_retained_atom_selects_its_same_coulomb_child_record)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalCountableObservedRescaleHasItsActualDeckSaturatedCoulombStages
  (the_actual_countable_observed_rescale_has_its_same_deck_saturated_coulomb_stages)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

local instance b2903H4FactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2903H4FactFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2903H4OrderOne : NeZero (1 : ℕ) := ⟨by decide⟩


/- An actual threshold atom in the original padded weak limit chooses the
child at the very threshold obtained from the actual moving Coulomb result.
No new chart sequence is selected on passing to the countable consumer. -/
set_option maxHeartbeats 5500000 in
theorem the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) :
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M
          x₀ U g A J e row y ρ := by
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,hAtlas⟩ :=
    the_same_original_threshold_child_has_its_native_compact_and_countable_windows m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨hERead,hEq,hNN,_⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J source
      hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  obtain ⟨w⟩ := the_given_original_retained_atom_selects_its_same_coulomb_child_record
    x₀ p Kwin U (εg^2/2) d E₀ j Y s raw (e ∘ source) physical pad Lpad
    hKwin (half_pos (pow_pos hε 2)) hd hDisk hE₀ hj hY hs hsPos hAtom hPadWeak
    (fun n => (hERead n).1) hNN hCap hEq hPhys hPad hRead
  exact ⟨w,hAtlas x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce w⟩


example : ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M
          x₀ U g A J e row y ρ := @the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows
#print axioms the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows

end KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
