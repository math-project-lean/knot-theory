import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904LimitMass)
open OriginalThresholdChildHasItsActualNativeOverlap
  (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap B2907Transition)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open OriginalRetainedChildHasItsSameQuantizedSignedCharge
open OriginalThresholdChildHasItsSameInvertedPhysicalExterior
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod (actualInvertedPotential)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924PhysicalDomain B2924PhysicalPotential B2924PhysicalCurvature B2924PhysicalTransition B2924PhysicalEnergyDensity)
open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps (SameGoodSphereHasItsWeakActualPeriod)

/-- The record exposes the actual extraction, frame, action and charge together.
    The tests live on the very same rescaled physical row as that frame. -/
def RetainedQuantumOf
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M E₀ : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4) (p : E4) (margin : ℝ)
    (c : B2895NativeRetainedChildParameters) (t : ℕ → ℕ) (ν : Measure E4) (k : ℤ) : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let row := source ∘ c.physicalRow j
  let y := c.center Y s
  let ρ := c.scale s
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
  ∃ C : Finset B2904Index, C.Nonempty ∧
    B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
    ∃ (i j₁ : B2904Index) (x : E4) (η : ℝ)
      (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
      (G : B2904Index → NativeCoulombLimit B2904K m),
    let absolute := fun n => t (r (q n)) + C.sup d.N
    i ∈ C ∧ j₁ ≠ i ∧ d.z j₁ ≠ d.z i ∧ 0 < η ∧ Metric.closedBall x η ⊆ B2907Overlap d.z i j₁ ∧
        StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
        c.retainedMass/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
        B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G ∧
        ((fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
          (volume : Measure E4).restrict (B2907Overlap d.z i j₁)]
          fun p => coordinateTwoSquare
            (actualCommonLimitCurvature b (G j₁) (B2907Transition d.z i j₁ p))) ∧
  ∃ (a : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (DH : B2904Index × B2904Index → Fin 4 → E4 → Matrix2),
  StrictMono a ∧
  (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
  (∀ i n, d.N i ≤ absolute (a (startC i+n))) ∧
  (∀ i, NativeCoulombLimitOf B2904O B2904P b
    (fun n => B2907AbsoluteStage d.N absolute d.stage i (a (startC i+n))) (L i)) ∧
  (∀ i x, actualCommonLimitCurvature b (L i) x = actualCommonLimitCurvature b (G i) x) ∧
  (∀ i j k x, x ∈ B2907Overlap d.z i j → derivativeRow (H (i,j)) k x = DH (i,j) k x) ∧
  B2909CurvatureDescent b d.z G H ∧
  ν Set.univ ≤ ENNReal.ofReal E₀ ∧ ν Set.univ < ⊤ ∧
  ν (B2916ProtectedBaseSet (d.z i)) = ENNReal.ofReal (B2904LimitMass b (G i)) ∧
  0 < ν (B2916ProtectedBaseSet (d.z i)) ∧
  (∀ i, ν.restrict (B2916ProtectedBaseSet (d.z i)) =
    (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
  (∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
    Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (a n)) D)
      atTop (𝓝 (ν D))) ∧
  ∃ (indexAt : E4 → B2904Index) (Gu : B2904Index → E4 → SU2)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Uphys := B2924PhysicalDomain d.z
  let B := B2924PhysicalPotential b d.z L
  let F := B2924PhysicalCurvature b d.z L
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  let fE := fun p => coordinateTwoSquare (Fglobal p)
  (∀ p, p ∈ Uphys (indexAt p)) ∧ Gu (indexAt 0) 0 = 1 ∧
  (∀ i, ContDiffOn ℝ ∞ (fun p => (Gu i p : Matrix2)) (Uphys i)) ∧
  (∀ i j p, p ∈ Uphys i → p ∈ Uphys j →
    (Gu i p : Matrix2) = B2924PhysicalTransition d.z H i j p * (Gu j p : Matrix2)) ∧
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k,
    Am k p = (↑((Gu i p)⁻¹ : SU2) : Matrix2) *
      (B i k p * (Gu i p : Matrix2) + derivativeRow (fun q => (Gu i q : Matrix2)) k p)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k l, Fglobal p k l = actualAd ((Gu i p)⁻¹) (F i p k l)) ∧
  (∀ p, (∀ k l, matrixRead (Fglobal p k l) = Fm k l p ∧ Fglobal p k l = -Fglobal p l k) ∧
    ∀ q : Fin 6, Fglobal p (pairFirst q) (pairSecond q) +
      Fglobal p (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i p, p ∈ Uphys i → fE p = B2924PhysicalEnergyDensity b d.z L i p) ∧
  Continuous fE ∧ Integrable fE (volume : Measure E4) ∧
  ν = (volume : Measure E4).withDensity (fun p => ENNReal.ofReal (fE p)) ∧
  (∫ p, fE p) = (ν Set.univ).toReal ∧
  0 < (∫ p, fE p) ∧ (∫ p, fE p) ≤ E₀ ∧
  (∃ p ∈ Uphys i, ∃ k l, Fm k l p ≠ 0) ∧
  B2929ActualFixedInvertedFrame b d.z L H Gu Av Fglobal indexAt ν E₀ ∧
  B2932SameInvertedQuantizedCharge Av Fglobal ν E₀ ∧
  (∀ upper : ℝ, 0 < upper →
   ∃ r₀ r₁ η₀ η₁ C₀ : ℝ,
    0 < r₁ ∧ r₁ < r₀ ∧ r₀ < upper ∧
    0 < η₀ ∧ 0 < η₁ ∧ 0 < C₀ ∧ k < 0 ∧
    (ν Set.univ).toReal / (4 * Real.pi ^ 2) = -(k : ℝ) ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₀ (actualInvertedPotential Av) k η₀ C₀ ∧
    SameGoodSphereHasItsWeakActualPeriod 0 r₁ (actualInvertedPotential Av) k η₁ C₀ ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₀ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₀) ∧
    actualRoundCurvatureMass (actualNativePulledOneForm 0 r₁ (actualInvertedPotential Av)) ≤ ENNReal.ofReal (576 * η₁) ) ∧
  let seq := fun n => absolute (a n)
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (seq n)
  StrictMono seq ∧ StrictMono (c.physicalRow j ∘ seq) ∧
  Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Lpad) ∧
  ∀ I : Finset B2904Index,
    let B := ⋃ l ∈ I, B2916ProtectedBaseSet (d.z l)
    Tendsto (fun n => pre n B) atTop (𝓝 (ν B)) ∧
    ν B ≤ (Lpad : Measure E4) {p} ∧
    ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ margin →
      ∀ᶠ n in atTop,
        c.parentChart (seq n) '' B ⊆ Metric.closedBall p a₀ ∧
        pre n B ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀)

theorem every_borel_subset_of_a_finite_test
    (B : B2904Index → Set E4) (pre : ℕ → Measure E4) (ν : Measure E4)
    (hm : ∀ i, MeasurableSet (B i))
    (hlocal : ∀ i D, MeasurableSet D → D ⊆ B i →
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D))) (I : Finset B2904Index) :
    ∀ D, MeasurableSet D → D ⊆ ⋃ i ∈ I, B i →
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      intro D _ h
      have hd : D = ∅ := Set.eq_empty_of_subset_empty (by simpa using h)
      subst D
      simpa only [measure_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  | @insert i I _ ih =>
      intro D hD hSub
      have hd : D \ B i ⊆ ⋃ l ∈ I, B l := by
        intro x hx
        obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (hSub hx.1)
        obtain ⟨hlI,hxB⟩ := Set.mem_iUnion.mp hl
        rcases Finset.mem_insert.mp hlI with h | h
        · exact False.elim (hx.2 (h ▸ hxB))
        · exact Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨h,hxB⟩⟩
      have hun : (D ∩ B i) ∪ (D \ B i) = D := by
        ext x
        simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_diff]
        tauto
      have hdis : Disjoint (D ∩ B i) (D \ B i) :=
        Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
      have hsum (μ : Measure E4) : μ (D ∩ B i) + μ (D \ B i) = μ D := by
        rw [← measure_union hdis (hD.diff (hm i)), hun]
      have h := (hlocal i _ (hD.inter (hm i)) Set.inter_subset_right).add
        (ih _ (hD.diff (hm i)) hd)
      simpa only [hsum] using h

theorem finite_chart_images_shrink_to_parent
    (c : B2895NativeRetainedChildParameters) (z : B2904Index → E4)
    (I : Finset B2904Index) (p : E4) (r : ℝ)
    (hn : Tendsto c.inheritedCenters atTop (𝓝 p))
    (hs : Tendsto c.inheritedScales atTop (𝓝 0)) (hr : 0 < r) :
    ∀ᶠ n in atTop, c.parentChart n '' (⋃ i ∈ I, B2916ProtectedBaseSet (z i)) ⊆
      Metric.closedBall p r := by
  classical
  have hall : ∀ᶠ n in atTop, ∀ i ∈ I, ∀ y ∈ Metric.closedBall (z i) (1/64),
      c.parentChart n y ∈ Metric.closedBall p r := by
    refine (Filter.eventually_all_finset I).2 fun i _ => ?_
    have h₁ := hn.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p))
    have h₂ := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (8 : ℝ)) atTop (𝓝 8)).mul hs).norm
    have hlim : Tendsto (fun n => dist (c.inheritedCenters n) p +
        ‖8 * c.inheritedScales n‖ * (1/64 + ‖z i‖)) atTop (𝓝 0) := by
      simpa only [dist_self,mul_zero,norm_zero,zero_mul,zero_add] using
        h₁.add (h₂.mul_const (1/64 + ‖z i‖))
    filter_upwards [hlim.eventually (Iio_mem_nhds hr)] with n hn'
    intro y hy
    have hnorm : ‖y‖ ≤ 1/64 + ‖z i‖ := by
      have htri := dist_triangle y (z i) 0
      rw [dist_zero_right, dist_zero_right] at htri
      exact htri.trans (add_le_add (Metric.mem_closedBall.mp hy) le_rfl)
    apply Metric.mem_closedBall.mpr
    refine le_trans (dist_triangle _ (c.inheritedCenters n) _) ?_
    have he : dist (c.parentChart n y) (c.inheritedCenters n) =
        ‖8 * c.inheritedScales n‖ * ‖y‖ := by
      rw [dist_eq_norm,B2895NativeRetainedChildParameters.parentChart,
        add_sub_cancel_left,norm_smul]
    rw [he,add_comm]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
      (le_of_lt hn')
  filter_upwards [hall] with n hn'
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨hiI,hy'⟩ := Set.mem_iUnion.mp hi
  rw [the_actual_closed_native_test_chart_has_its_protected_base_ball] at hy'
  exact hn' i hiI y hy'

theorem actual_rescaled_mass_below_same_pad
    (c : B2895NativeRetainedChildParameters) (e : ℕ → E4 → ℝ) (source j : ℕ → ℕ)
    (Y : ℕ → E4) (s : ℕ → ℝ) (physical : ℕ → Measure E4)
    (pad : ℕ → FiniteMeasure E4) (Kwin : Set E4) (n : ℕ) (B : Set E4)
    (p : E4) (r : ℝ) (hB : MeasurableSet B) (hs : 0 < s (c.parentAt n))
    (hpos : 0 < c.scale s n)
    (hc : c.chart Y s n =
      (fun y : E4 => Y (c.parentAt n) + s (c.parentAt n) • y) ∘ c.parentChart n)
    (hPhys : physical (c.parentAt n) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source (j (c.parentAt n))) x)))
    (hPad : (pad (c.parentAt n) : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y (c.parentAt n)) (s (c.parentAt n)))
        (physical (c.parentAt n))).restrict Kwin)
    (hSub : c.parentChart n '' B ⊆ Metric.closedBall p r) (hK : Metric.closedBall p r ⊆ Kwin) :
    B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j) (c.center Y s)
      (c.scale s) n B ≤ (pad (c.parentAt n) : Measure E4) (Metric.closedBall p r) := by
  let f := actualLargeWeakLogInverseDilation (c.center Y s n) (c.scale s n)
  let g := actualLargeWeakLogInverseDilation (Y (c.parentAt n)) (s (c.parentAt n))
  have hm (z : E4) (a : ℝ) : Measurable (actualLargeWeakLogInverseDilation z a) := by
    change Measurable (fun x : E4 => a⁻¹ • (x-z))
    have ha : Continuous (fun _ : E4 => a⁻¹) := continuous_const
    have hz : Continuous (fun _ : E4 => z) := continuous_const
    exact (ha.smul (continuous_id.sub hz)).measurable
  have hleft : B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j)
      (c.center Y s) (c.scale s) n B = (Measure.map f (physical (c.parentAt n))) B := by
    rw [hPhys]
    rfl
  have hball : MeasurableSet (Metric.closedBall p r) := Metric.isClosed_closedBall.measurableSet
  rw [hleft,hPad,Measure.restrict_apply hball,Set.inter_eq_self_of_subset_left hK,
    Measure.map_apply (hm _ _) hB,Measure.map_apply (hm _ _) hball]
  apply measure_mono
  intro x hx
  have hx' : f x ∈ B := hx
  have h1 : c.chart Y s n (f x) = x := by
    change c.center Y s n + c.scale s n • ((c.scale s n)⁻¹ • (x - c.center Y s n)) = x
    rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    abel
  rw [hc] at h1
  have h2 : g x = c.parentChart n (f x) := by
    conv_lhs => rw [← h1]
    change (s (c.parentAt n))⁻¹ • (Y (c.parentAt n) +
      s (c.parentAt n) • c.parentChart n (f x) - Y (c.parentAt n)) = _
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  change g x ∈ Metric.closedBall p r
  rw [h2]
  exact hSub ⟨f x,hx',rfl⟩

theorem late_tests_are_charged_to_the_singleton
    (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4) (p : E4)
    (margin : ℝ) (H : ℕ → ℝ≥0∞) (b : ℝ≥0∞)
    (hm : 0 < margin) (hl : Tendsto pad atTop (𝓝 Lpad)) (hh : Tendsto H atTop (𝓝 b))
    (hu : ∀ r : ℝ, 0 < r → r ≤ margin →
      ∀ᶠ n in atTop, H n ≤ (pad n : Measure E4) (Metric.closedBall p r)) :
    b ≤ (Lpad : Measure E4) {p} := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := exists_between h
  obtain ⟨U,hpU,hOpen,hMass⟩ :=
    ({p} : Set E4).exists_isOpen_lt_of_lt (μ := (Lpad : Measure E4)) v hv
  obtain ⟨a,ha,hSub⟩ := Metric.isOpen_iff.mp hOpen p (hpU (Set.mem_singleton p))
  let r := min margin (a/2)
  have hr : 0 < r := lt_min hm (by positivity)
  have hra : r < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  have hball : Metric.closedBall p r ⊆ U :=
    (Metric.closedBall_subset_ball hra).trans hSub
  have hhigh : (Lpad : Measure E4) (Metric.closedBall p r) < v :=
    (measure_mono hball).trans_lt hMass
  obtain ⟨n,hn,hup,hn'⟩ := ((hh.eventually (Ioi_mem_nhds hv')).and
    ((hu r hr (min_le_left _ _)).and
      (d231_closed_eventual_upper hl Metric.isClosed_closedBall hhigh))).exists
  exact (not_lt_of_ge (hup.trans hn'.le)) hn

theorem the_full_mass_is_the_budget_of_the_same_finite_tests
    (B : B2904Index → Set E4) (ν : Measure E4) (cap : ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (B i)) (hc : ∀ x, ∃ i, x ∈ B i)
    (hBudget : ∀ I : Finset B2904Index, ν (⋃ i ∈ I, B i) ≤ cap) :
    ν Set.univ ≤ cap := by
  classical
  let ix (n : ℕ) : B2904Index := (n,1)
  have hix (i : B2904Index) : ix i.1 = i := Prod.ext rfl (Subsingleton.elim _ _)
  let A := fun n => B (ix n)
  have hCover : (⋃ n, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨i,hi⟩ := hc x
    exact ⟨i.1,by simpa only [A,hix i] using hi⟩
  let W := disjointed A
  have hW : ∀ n, MeasurableSet (W n) := MeasurableSet.disjointed (fun n => hm (ix n))
  have hDis : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed A
  have hUnion : (⋃ i, W i) = Set.univ := (iUnion_disjointed (f := A)).trans hCover
  rw [← hUnion, measure_iUnion hDis hW, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hd : (↑F : Set ℕ).PairwiseDisjoint W := fun i _ j _ hij => hDis hij
  rw [← measure_biUnion_finset (μ := ν) hd (fun i _ => hW i)]
  refine le_trans (measure_mono ?_) (hBudget (F.image ix))
  intro x hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hnF,hxW⟩ := Set.mem_iUnion.mp hn
  exact Set.mem_iUnion.mpr ⟨ix n,Set.mem_iUnion.mpr
    ⟨Finset.mem_image_of_mem ix hnF,disjointed_subset A n hxW⟩⟩

theorem bounded_finite_selections_exhaust_the_whole_set
    (P : Set E4) (K : ℝ)
    (hK : ∀ S : Finset E4, (∀ p ∈ S, p ∈ P) → (S.card : ℝ) ≤ K) :
    P.Finite := by
  classical
  by_contra h
  have hh (n : ℕ) : ∃ S : Finset E4, (∀ p ∈ S, p ∈ P) ∧ S.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
        obtain ⟨S,hS,hcard⟩ := ih
        have hadd : ∃ p ∈ P, p ∉ S := by
          by_contra! hsub
          exact h (S.finite_toSet.subset (fun p hp => hsub p hp))
        obtain ⟨p,hp,hout⟩ := hadd
        refine ⟨insert p S,?_,by rw [Finset.card_insert_of_notMem hout,hcard]⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with h | h
        · exact h.symm ▸ hp
        · exact hS y h
  obtain ⟨n,hn⟩ := exists_nat_gt K
  obtain ⟨S,hS,hcard⟩ := hh n
  have hbound := hK S hS
  rw [hcard] at hbound
  exact (not_lt_of_ge hbound) hn

def ExactRetainedChildChargeAtItsOriginalAtom : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀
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
      (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ ∧
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        ∀ t : ℕ → ℕ, StrictMono t →
        ∃ (ν : Measure E4) (k : ℤ),
          RetainedQuantumOf b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
            pad Lpad p d c t ν k ∧
          k < 0 ∧ 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal ∧
          4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
          ν Set.univ ≤ (Lpad : Measure E4) {p} ∧
          ((Lpad : Measure E4) {p}).toReal ≤ E₀

theorem each_original_retained_child_quantum_is_dominated_by_its_actual_parent_atom :
    ExactRetainedChildChargeAtItsOriginalAtom := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨hI,_,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J source hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hTot : (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ := by
    by_contra! hn
    obtain ⟨n,h⟩ := (d231_finite_open_eventual_lower hPadWeak isOpen_univ hn).exists
    have hb := the_original_rescaled_physical_measure_keeps_its_energy_cap e
      (source ∘ j) Y s n E₀ (hI (j n)).1 (hNN (j n)) (hCap (j n))
    rw [hPad n,hPhys n,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
    apply not_lt_of_ge hb
    exact lt_of_lt_of_le h (measure_mono (Set.subset_univ Kwin))
  obtain ⟨w,hα,hαδ,hInner,hCount,d₀,C,hC,hCover,hChoose⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  let c := w.parameter
  let row := source ∘ c.physicalRow j
  let y := c.center Y s
  let ρ := c.scale s
  refine ⟨hTot,w,hα,hαδ,hInner,hCount,?_⟩
  intro t ht
  obtain ⟨i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,hLower,hPos,hRelative,hScalar⟩ :=
    hChoose t ht
  let absolute := fun n => t (r (q n)) + C.sup d₀.N
  obtain ⟨a,L,H,DH,ν,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hQuant⟩ :=
    the_exact_retained_native_child_has_its_same_quantized_signed_charge
      b δg E Q C₃ C₆ Csec M E₀ U g A J e row y ρ d₀ absolute startC G i hRelative hPos
      (fun n => (w.exact_scale_chart n).2.1) (fun n => (hI (c.physicalRow j n)).1)
      (fun n => hNN (c.physicalRow j n)) (fun n => hCap (c.physicalRow j n))
  have hSave := hQuant
  obtain ⟨C₁,ρ₁,η₁,κ₁,k,hC₁,hρ₁,hη₁,hEach,hStable,_,_,hCharge,hNegative,hLowerQ,hTotalQ⟩ := hQuant
  let seq := fun n => absolute (a n)
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (seq n)
  let B := fun l => B2916ProtectedBaseSet (d₀.z l)
  have hseq : StrictMono seq := by
    intro u v huv
    exact Nat.add_lt_add_right (ht (hr (hq (ha huv)))) _
  have hl : Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Lpad) :=
    w.exact_same_pad_limit.comp hseq.tendsto_atTop
  have hBm (l : B2904Index) : MeasurableSet (B l) := by
    dsimp only [B]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hTests (I : Finset B2904Index) :
      let D := ⋃ l ∈ I, B l
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D)) ∧
      ν D ≤ (Lpad : Measure E4) {p} ∧
      ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ d →
        ∀ᶠ n in atTop, c.parentChart (seq n) '' D ⊆ Metric.closedBall p a₀ ∧
          pre n D ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀) := by
    let D := ⋃ l ∈ I, B l
    have hD : MeasurableSet D := MeasurableSet.biUnion I.countable_toSet (fun l _ => hBm l)
    have hlim := every_borel_subset_of_a_finite_test B pre ν hBm hTest I D hD (Set.Subset.rfl)
    have hup (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₀d : a₀ ≤ d) :
        ∀ᶠ n in atTop, c.parentChart (seq n) '' D ⊆ Metric.closedBall p a₀ ∧
          pre n D ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀) := by
      have hinside : Metric.closedBall p a₀ ⊆ Kwin :=
        (Metric.closedBall_subset_closedBall ha₀d).trans (hDisk.trans interior_subset)
      filter_upwards [hseq.tendsto_atTop.eventually
        (finite_chart_images_shrink_to_parent c d₀.z I p a₀
          w.parent_center_limit w.parent_scale_limit ha₀)] with n hn
      exact ⟨hn,actual_rescaled_mass_below_same_pad c e source j Y s physical pad Kwin
        (seq n) D p a₀ hD (hsPos _) (w.exact_scale_chart _).2.1
        (w.exact_scale_chart _).2.2.2 (hPhys _) (hPad _) hn hinside⟩
    refine ⟨hlim,?_,hup⟩
    exact late_tests_are_charged_to_the_singleton (pad ∘ c.parentAt ∘ seq) Lpad p d
      (fun n => pre n D) (ν D) hd hl hlim
      (fun a₀ ha₀ ha₀d => (hup a₀ ha₀ ha₀d).mono fun _ h => h.2)
  have hAll : ν Set.univ ≤ (Lpad : Measure E4) {p} := by
    refine the_full_mass_is_the_budget_of_the_same_finite_tests B ν _ hBm ?_
      (fun I => (hTests I).2.1)
    intro u
    obtain ⟨l,hl'⟩ := d₀.cover u
    refine ⟨l,?_⟩
    dsimp only [B]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hl'
  have hAtomCap : ((Lpad : Measure E4) {p}).toReal ≤ E₀ := by
    have hm : (Lpad : Measure E4) {p} ≤ ENNReal.ofReal E₀ :=
      (measure_mono (Set.subset_univ _)).trans hTot
    simpa only [ENNReal.toReal_ofReal hE₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hCharge' : 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal := by
    rw [mul_comm]
    exact ((div_eq_iff (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0)).mp hCharge).symm
  refine ⟨ν,k,?_,hNegative,hCharge',hLowerQ,hAll,hAtomCap⟩
  refine ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,?_,
    hseq,w.physical_strict.comp hseq,hl,hTests⟩
  intro upper hu
  obtain ⟨r₀,r₁,η₀,η₁',C₀,k',hr₁,hord,hu',he₀,he₁,hC₀,hk',heq,hsp₀,hsp₁,hcm₀,hcm₁⟩ :=
    the_same_negative_degree_is_read_on_two_distinct_later_native_spheres
      Av Fg ν E₀ hSave upper hu
  have hkr : (k' : ℝ) = (k : ℝ) := neg_injective (heq.symm.trans hCharge)
  have hkk : k' = k := by exact_mod_cast hkr
  subst k'
  exact ⟨r₀,r₁,η₀,η₁',C₀,hr₁,hord,hu',he₀,he₁,hC₀,hNegative,hCharge,hsp₀,hsp₁,hcm₀,hcm₁⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``each_original_retained_child_quantum_is_dominated_by_its_actual_parent_atom
  let some (.thmInfo info) := env.find? decl | throwError "B2971 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap.the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps, 2),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge.the_exact_retained_native_child_has_its_same_quantized_signed_charge, 30),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge.the_same_negative_degree_is_read_on_two_distinct_later_native_spheres, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature, 18),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_original_rescaled_physical_measure_keeps_its_energy_cap, 9),
    (``d231_finite_open_eventual_lower, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_actual_closed_native_test_chart_has_its_protected_base_ball, 1),
    (``every_borel_subset_of_a_finite_test, 9),
    (``finite_chart_images_shrink_to_parent, 8),
    (``actual_rescaled_mass_below_same_pad, 21),
    (``late_tests_are_charged_to_the_singleton, 10),
    (``the_full_mass_is_the_budget_of_the_same_finite_tests, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2971 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2971_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2971 unexpected axioms {decl} {axs}"
  logInfo m!"B2971_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``late_tests_are_charged_to_the_singleton
  let some (.thmInfo info) := env.find? decl | throwError "B2971 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``d231_closed_eventual_upper, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2971 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2971_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2971 unexpected axioms {decl} {axs}"
  logInfo m!"B2971_STD3 {decl} {axs}"

#print axioms each_original_retained_child_quantum_is_dominated_by_its_actual_parent_atom
end KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom
