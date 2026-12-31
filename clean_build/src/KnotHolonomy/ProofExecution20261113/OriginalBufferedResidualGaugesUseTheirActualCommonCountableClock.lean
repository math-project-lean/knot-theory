import KnotHolonomy.ProofExecution20261113.OriginalPuncturedD190AtlasHasItsActualCommonVariableRadiusClock
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover
import KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart
import KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
import KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction
  InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedResidualGaugesUseTheirActualCommonCountableClock

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace metricDelta traceNormal)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (positiveProjectedPair nativePairRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf
   the_actual_open_overlap_has_its_own_compact_exhaustion)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds stageEnergy NativeCoulombLimit
    NativeCoulombLimitOf the_same_actual_finite_coulomb_atlas_has_its_common_native_limit)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue actualStageNativeValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)

open OriginalPuncturedD190AtlasHasItsActualCommonVariableRadiusClock (OriginalSlot OriginalJoinedClock originalPoint originalTransfer originalOverlap
    OriginalPairJet the_same_original_punctured_D190_stages_have_one_variable_radius_clock)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904LimitMass the_native_chart_limit_retains_its_actual_strong_energy_mass)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)

open OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms
  (the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms)
open OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover
  (the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover)
open private d191_finite_open_eventual_lower d191_closed_eventual_upper from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
open private actual_native_positive_mass_is_not_flat from
  KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart

/-- D193 opened at its actual witnesses. The entire tail transport, mass
    bound and change-of-variables clause are retained at each level. -/
def FixedOriginalBuffer
    (residual Kwin : Set E4) (old : Finset E4) (oldRadius : E4 → ℝ)
    (limitMeasure : Measure E4) (stageMeasure : ℕ → Measure E4)
    (physicalMeasure : ℕ → Measure E4) (Y : ℕ → E4) (s : ℕ → ℝ)
    (δ ε : ℝ) (centers : Finset E4) (radius : E4 → ℝ)
    (parent : E4 → E4) (N : ℕ) : Prop :=
    let tail := fun n : ℕ => n + N
    let base := fun n (x : E4) => Y n + s n • x
    let unitMap := fun c (x : E4) => c + radius c • x
    let scale := fun n c => s n * radius c
    let ψ := fun n c (x : E4) => base n c + scale n c • x
    StrictMono tail ∧ residual ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
    (∀ c ∈ centers, c ∈ residual ∧ parent c ∈ old ∧ 0 < radius c ∧
      radius c < ε ∧ radius c ≤ 1 / 8 ∧
      Metric.closedBall c (radius c) ⊆ Metric.ball (parent c) (oldRadius (parent c)) ∧
      Metric.closedBall c (radius c) ⊆ interior Kwin ∧
      limitMeasure (Metric.closedBall c (radius c)) < ENNReal.ofReal δ) ∧
    (∀ n, stageMeasure (tail n) residual ≤ (centers.card : ℝ≥0∞) * ENNReal.ofReal δ) ∧
    (∀ n c, c ∈ centers → let n' := tail n
      0 < scale n' c ∧
      (∀ x, ψ n' c x = base n' (unitMap c x)) ∧
      (∀ t : ℝ, unitMap c '' Metric.closedBall 0 t = Metric.closedBall c (radius c * t) ∧
        ψ n' c '' Metric.closedBall 0 t = Metric.closedBall (base n' c) (scale n' c * t)) ∧
      (∀ B : Set E4, MeasurableSet B → B ⊆ Metric.closedBall 0 1 →
        stageMeasure n' (unitMap c '' B) = physicalMeasure n' (ψ n' c '' B)) ∧
      physicalMeasure n' (Metric.closedBall (base n' c) (scale n' c)) < ENNReal.ofReal δ) ∧
    ∀ e : ℕ → E4 → ℝ,
      (∀ n, Integrable (e n) (volume : Measure E4)) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, physicalMeasure n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e n x))) →
      ∀ n c, c ∈ centers → let n' := tail n
        let eChart := fun x => (scale n' c)^4 * e n' (ψ n' c x)
        Integrable eChart (volume : Measure E4) ∧
        (∀ B : Set E4, MeasurableSet B →
          (∫ x in B, eChart x) = (∫ x in ψ n' c '' B, e n' x)) ∧
        (∫ x in Metric.closedBall (0 : E4) 1, eChart x) < δ ∧
        (∫ x in Metric.ball (0 : E4) 1, eChart x) < δ

/-- This exact level is allowed to be empty; no dummy chart is added. -/
def ActualWindowLevel (μ : ℕ → Measure E4) (ι κ : ℕ → ℕ) (p : ℕ → E4) (s : ℕ → ℝ)
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (T : Finset E4) (δ ε : ℝ)
    (rAtom oldRadius : E4 → ℝ) (old centers : Finset E4) (radius : E4 → ℝ)
    (parent : E4 → E4) (N : ℕ) : Prop :=
    let c := Real.exp 1
    let H : Set E4 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
    let Kwin : Set E4 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
    let norm := fun n (z : E4) => (s n)⁻¹ • (z - p n)
    let aff := fun n (z : E4) => p n + s n • z
    let stage := fun n => (m (κ n) : Measure E4)
    let physical := fun n => μ (ι (κ n))
    let residual := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
    (∀ x ∈ T, 0 < rAtom x ∧ rAtom x < ε ∧ Metric.closedBall x (rAtom x) ⊆ interior Kwin ∧
      (L : Measure E4) {x} ≤ (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
      (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ≤
        (L : Measure E4) {x} + ENNReal.ofReal ε) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (Metric.closedBall x (rAtom x)) (Metric.closedBall y (rAtom y))) ∧
    (L : Measure E4) H = (L : Measure E4) residual +
      ∑ x ∈ T, (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
    IsCompact residual ∧
    (∀ y ∈ old, y ∈ residual ∧ 0 < oldRadius y ∧ oldRadius y < ε ∧
      Metric.closedBall y (oldRadius y) ⊆ interior Kwin ∧
      Disjoint (Metric.closedBall y (oldRadius y)) (↑T : Set E4) ∧
      (L : Measure E4) (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
    residual ⊆ ⋃ y ∈ old, Metric.ball y (oldRadius y) ∧
    (∀ᶠ n in atTop, ∀ y ∈ old, stage n (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
    (∀ n y, y ∈ old →
      0 < s (κ n) * oldRadius y ∧
      norm (κ n) ⁻¹' Metric.closedBall y (oldRadius y) =
        Metric.closedBall (aff (κ n) y) (s (κ n) * oldRadius y) ∧
      stage n (Metric.closedBall y (oldRadius y)) =
        physical n (Metric.closedBall (aff (κ n) y) (s (κ n) * oldRadius y))) ∧
    FixedOriginalBuffer residual Kwin old oldRadius (L : Measure E4)
      stage physical (p ∘ κ) (s ∘ κ) δ ε centers radius parent N

/-- A recorded mass comes from the same uncut chart, at its actual delay,
    and the weak inequalities distinguish open from closed balls. -/
def ActualCoreMass {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (w : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ)
    (Λ : FiniteMeasure E4) (z : E4) (r : ℝ) (N : ℕ)
    (stage : ℕ → NativeCoulombStage X) (g : ℕ → ℕ) (start : ℕ)
    (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m) : Prop :=
  let P := Metric.closedBall (0 : E4) (1/8)
  let k := fun n => g (start + n)
  let u := fun n => (w (κ (k n)) : Measure E4) (Metric.closedBall z (r / 8))
  let energy := fun n => ∫ x in P, (stage (k n - N)).e x
  (∀ n, u n = ENNReal.ofReal (energy n)) ∧
  Tendsto energy atTop (𝓝 (B2904LimitMass b L)) ∧
  Tendsto u atTop (𝓝 (ENNReal.ofReal (B2904LimitMass b L))) ∧
  (Λ : Measure E4) (Metric.ball z (r / 8)) ≤ ENNReal.ofReal (B2904LimitMass b L) ∧
  ENNReal.ofReal (B2904LimitMass b L) ≤ (Λ : Measure E4) (Metric.closedBall z (r / 8))

def NonflatActualCore {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m) : Prop :=
  0 < B2904LimitMass b L ∧
  ¬ (∀ᵐ x ∂((volume : Measure E4).restrict (Metric.closedBall (0 : E4) (1/8))),
      ∀ i j, actualCommonLimitCurvature b L x i j = 0)

/-- A punctured shell is not exhausted by finitely many atoms. This is
    what licenses an infinite chart type, not a padding convention. -/
theorem the_punctured_shell_is_not_empty (T : Finset E4) :
    let c := Real.exp 1
    ((Metric.closedBall (0 : E4) c \ Metric.ball 0 c⁻¹) \ (T : Set E4)).Nonempty := by
  classical
  intro c
  have hc : 1 < c := Real.one_lt_exp_iff.mpr (by norm_num)
  have hmany : Set.Infinite (Set.Ioo (1 : ℝ) c) := Set.Ioo_infinite hc
  obtain ⟨t,ht,hout⟩ := Set.not_subset.mp
    (show ¬ Set.Ioo (1 : ℝ) c ⊆ (↑(T.image (fun x => ‖x‖)) : Set ℝ) from
      fun hs => hmany ((T.image (fun x => ‖x‖)).finite_toSet.subset hs))
  let e : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have htpos : 0 < t := zero_lt_one.trans ht.1
  have hx : ‖t • e‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos htpos,he,mul_one]
  refine ⟨t • e, ⟨?_,?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,hx]
    exact ht.2.le
  · rw [Metric.mem_ball,dist_zero_right,hx]
    exact not_lt.mpr ((inv_lt_one_of_one_lt₀ hc).trans ht.1).le
  · intro h
    exact hout (Finset.mem_image.mpr ⟨t • e,h,hx⟩)

theorem the_actual_punctures_exhaust_without_nesting (H : Set E4) (T : Finset E4)
    (ρ : ℕ → ℝ) (cut : ℕ → E4 → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hcut : ∀ k x, x ∈ T → 0 < cut k x ∧ cut k x < ρ k) :
    let R := H \ (T : Set E4)
    let F := fun k => H \ ⋃ y ∈ T, Metric.ball y (cut k y)
    (∀ k, F k ⊆ R) ∧ ∀ x ∈ R, ∀ᶠ k in atTop, x ∈ F k := by
  intro R F
  constructor
  · intro k x hx
    exact ⟨hx.1,fun ht => hx.2 (Set.mem_iUnion.2 ⟨x,Set.mem_iUnion.2
      ⟨ht,Metric.mem_ball_self (hcut k x ht).1⟩⟩)⟩
  · intro x hx
    have hSep : ∀ᶠ k in atTop, ∀ y ∈ T, ρ k < dist x y := by
      refine (Filter.eventually_all_finset T).2 fun y hy =>
        hρ.eventually_lt_const (dist_pos.mpr ?_)
      intro h
      exact hx.2 (h.symm ▸ hy)
    filter_upwards [hSep] with k hk
    refine ⟨hx.1,?_⟩
    intro hu
    obtain ⟨y,hy⟩ := Set.mem_iUnion.1 hu
    obtain ⟨hT,hnear⟩ := Set.mem_iUnion.1 hy
    exact (not_lt.mpr ((hcut k y hT).2.trans (hk y hT)).le) (Metric.mem_ball.mp hnear)

theorem the_finite_band_splits_at_its_exact_points (Λ : FiniteMeasure E4)
    (H : Set E4) (T : Finset E4) (hTH : ∀ x ∈ T, x ∈ H) :
    (Λ : Measure E4) H = (Λ : Measure E4) (H \ (T : Set E4)) +
      ∑ x ∈ T, (Λ : Measure E4) {x} := by
  have hT : H ∩ (T : Set E4) = ⋃ x ∈ T, ({x} : Set E4) := by
    rw [Set.inter_eq_right.mpr (show (T : Set E4) ⊆ H from fun _ h => hTH _ h)]
    ext x
    simp
  have hdisj : Set.PairwiseDisjoint (T : Set E4) (fun x => ({x} : Set E4)) := by
    intro x hx y hy hxy
    exact Set.disjoint_singleton.mpr hxy
  have hp := (measure_sdiff_add_inter (μ := (Λ : Measure E4)) H T.finite_toSet.measurableSet).symm
  rw [hT,measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _)] at hp
  exact hp

theorem the_finite_band_controls_the_actual_residual_error (Λ : FiniteMeasure E4)
    (H F : Set E4) (T : Finset E4) (cut : E4 → ℝ) (ρ : ℝ)
    (hp : (Λ : Measure E4) H = (Λ : Measure E4) (H \ (T : Set E4)) +
      ∑ x ∈ T, (Λ : Measure E4) {x})
    (hF : (Λ : Measure E4) H = (Λ : Measure E4) F +
      ∑ x ∈ T, (Λ : Measure E4) (H ∩ Metric.ball x (cut x)))
    (hU : ∀ x ∈ T, (Λ : Measure E4) (H ∩ Metric.ball x (cut x)) ≤
      (Λ : Measure E4) {x} + ENNReal.ofReal ρ) :
    (Λ : Measure E4) (H \ (T : Set E4)) ≤
      (Λ : Measure E4) F + (T.card : ℝ≥0∞) * ENNReal.ofReal ρ := by
  let pts := ∑ x ∈ T, (Λ : Measure E4) {x}
  have hfin : pts ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top (Λ : Measure E4) H)
    (hp.symm ▸ (le_add_self : pts ≤ (Λ : Measure E4) (H \ (T : Set E4)) + pts))
  apply (ENNReal.add_le_add_iff_left hfin).mp
  have hbound := Finset.sum_le_sum hU
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hbound
  calc
    _ = (Λ : Measure E4) H := (add_comm _ _).trans hp.symm
    _ ≤ (Λ : Measure E4) F + (pts + (T.card : ℝ≥0∞) * ENNReal.ofReal ρ) :=
      hF.trans_le (add_le_add le_rfl hbound)
    _ = _ := by ac_rfl

/-- Every sufficiently late level is inhabited, since it covers a
    genuine shell point. Thus the sigma type has a bijection with ℕ,
    omitting all empty levels and repeating no level-center pair. -/
theorem the_real_buffered_slots_have_an_enumeration (centers : ℕ → Finset E4)
    (hne : ∀ᶠ k in atTop, (centers k).Nonempty) :
    ∃ (level : ℕ → ℕ) (z : ℕ → E4), (∀ i, z i ∈ centers (level i)) ∧
      ∀ k y, y ∈ centers k → ∃! i, level i = k ∧ z i = y := by
  classical
  let I := Σ k : ℕ, ↥(centers k)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hne
  have hev : ∀ i : ℕ, ∃ y, y ∈ centers (N+i) := fun i => hN _ (Nat.le_add_right _ _)
  choose y hy using hev
  let f : ℕ → I := fun i => ⟨N+i, y i, hy i⟩
  have hf : Function.Injective f := fun i j hij =>
    Nat.add_left_cancel (show N+i = N+j from congrArg (fun p : I => p.1) hij)
  letI : Infinite I := Infinite.of_injective f hf
  letI : Encodable I := Encodable.ofCountable I
  letI : Denumerable I := Denumerable.ofEncodableOfInfinite I
  let e : ℕ ≃ I := (Denumerable.eqv I).symm
  refine ⟨(fun i => (e i).1), (fun i => (e i).2.val), (fun i => (e i).2.property),?_⟩
  intro k x hx
  let j : I := ⟨k,x,hx⟩
  refine ⟨e.symm j, ?_, ?_⟩
  · exact ⟨congrArg (fun p : I => p.1) (e.apply_symm_apply j),
      congrArg (fun p : I => p.2.val) (e.apply_symm_apply j)⟩
  · rintro i ⟨h₁,h₂⟩
    apply e.injective
    rw [e.apply_symm_apply]
    change (e i).1 = k at h₁
    change (e i).2.val = x at h₂
    revert h₁ h₂
    generalize e i = p
    rcases p with ⟨k',x',hx'⟩
    change k' = k → x' = x → _
    rintro rfl rfl
    rfl

/-- Read exactly radius r/8 in the original w-row. No a.e. representative,
    time index, finite measure or physical parent is changed. -/
theorem one_original_chart_reads_the_same_core_mass {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (ι κ : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (e : ℕ → E4 → ℝ)
    (w : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4) (Kwin : Set E4)
    (z : E4) (r : ℝ) (N : ℕ) (stage : ℕ → NativeCoulombStage X)
    (g : ℕ → ℕ) (start : ℕ) (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (hs : ∀ n, 0 < s n) (he : ∀ n, Integrable (e n) (volume : Measure E4))
    (he₀ : ∀ n x, 0 ≤ e n x) (hr : 0 < r)
    (hK : Metric.closedBall z r ⊆ Kwin)
    (hw : Tendsto (w ∘ κ) atTop (𝓝 Λ))
    (hphys : ∀ n (B : Set E4), MeasurableSet B → B ⊆ Kwin →
      (w n : Measure E4) B = ((volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (ι n) x))) ((fun y : E4 => Y n + s n • y) '' B))
    (hg : StrictMono g) (hDelay : ∀ n, N ≤ g (start+n))
    (hL : NativeCoulombLimitOf (Metric.ball (0 : E4) (3/16))
      (Metric.closedBall 0 (1/8)) b (fun n => stage (g (start+n)-N)) L)
    (hInt : ∀ n, Integrable (stage n).e (volume : Measure E4))
    (hChange : ∀ n (B : Set E4), MeasurableSet B →
      (∫ x in B, (stage n).e x) =
        ∫ x in (fun y : E4 => (Y (κ (n+N)) + s (κ (n+N)) • z) +
          (s (κ (n+N)) * r) • y) '' B, e (ι (κ (n+N))) x) :
    ActualCoreMass b w κ Λ z r N stage g start L := by
  let P := Metric.closedBall (0 : E4) (1/8)
  let k := fun n => g (start+n)
  let B := Metric.closedBall z (r/8)
  let u := fun n => (w (κ (k n)) : Measure E4) B
  let energy := fun n => ∫ x in P, (stage (k n-N)).e x
  have hRead (n : ℕ) : u n = ENNReal.ofReal (energy n) := by
    let p := κ (k n)
    let base := Y p + s p • z
    let scale := s p * r
    let ψ := fun y : E4 => base + scale • y
    have hLeft : (fun y : E4 => Y p + s p • y) '' B =
        Metric.closedBall base (s p * (r/8)) := affine_image_closedBall (Y p) z (s p) (r/8) (hs p)
    have hRight : ψ '' P = Metric.closedBall base (s p * (r/8)) := by
      have hx := affine_image_closedBall base (0 : E4) scale (1/8) (mul_pos (hs p) hr)
      change ψ '' P = Metric.closedBall (base + scale • (0 : E4)) (scale * (1/8)) at hx
      rw [smul_zero, add_zero, show scale * (1/8) = s p * (r/8) by dsimp [scale]; ring] at hx
      exact hx
    have hB : B ⊆ Kwin :=
      (Metric.closedBall_subset_closedBall (by linarith : r/8 ≤ r)).trans hK
    have hEq : energy n = ∫ x in ψ '' P, e (ι p) x := by
      have hh := hChange (k n-N) P Metric.isClosed_closedBall.measurableSet
      rw [Nat.sub_add_cancel (show N ≤ k n from hDelay n)] at hh
      exact hh
    change (w p : Measure E4) B = _
    rw [hphys p B Metric.isClosed_closedBall.measurableSet hB, hLeft, hEq, hRight,
      withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (he (ι p)).integrableOn
        (Eventually.of_forall (he₀ (ι p)))]
  have hMass : Tendsto energy atTop (𝓝 (B2904LimitMass b L)) :=
    the_native_chart_limit_retains_its_actual_strong_energy_mass b
      (fun n => stage (k n-N)) L hL (fun n => (hInt _).integrableOn)
  have hU : Tendsto u atTop (𝓝 (ENNReal.ofReal (B2904LimitMass b L))) := by
    rw [show u = fun n => ENNReal.ofReal (energy n) from funext hRead]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hMass
  have hk : StrictMono k := fun _ _ hn => hg (Nat.add_lt_add_left hn _)
  have hw' : Tendsto (fun n => w (κ (k n))) atTop (𝓝 Λ) := hw.comp hk.tendsto_atTop
  refine ⟨hRead,hMass,hU,?_,?_⟩
  · by_contra! h
    obtain ⟨a,hma,ha⟩ := exists_between h
    have hLow := d191_finite_open_eventual_lower hw' Metric.isOpen_ball ha
    obtain ⟨n,hn,hun⟩ := (hLow.and (hU.eventually_lt_const hma)).exists
    exact (not_lt.mpr (measure_mono Metric.ball_subset_closedBall)) (hun.trans hn)
  · by_contra! h
    obtain ⟨a,ha,ham⟩ := exists_between h
    have hHigh := d191_closed_eventual_upper hw' Metric.isClosed_closedBall ha
    obtain ⟨n,hn,hun⟩ := (hHigh.and (hU.eventually_const_lt ham)).exists
    exact (not_lt.mpr hn.le) hun

theorem the_buffered_mass_dichotomy_is_realized {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (Λ : FiniteMeasure E4) (band R : Set E4)
    (η : ℝ) (pointMass : ℝ≥0∞) (z : ℕ → E4) (r : ℕ → ℝ)
    (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (hη : ENNReal.ofReal η ≤ (Λ : Measure E4) band)
    (hSplit : (Λ : Measure E4) band = (Λ : Measure E4) R + pointMass)
    (hCover : R ⊆ ⋃ i, Metric.ball (z i) (r i / 8))
    (hLower : ∀ i, (Λ : Measure E4) (Metric.ball (z i) (r i / 8)) ≤
      ENNReal.ofReal (B2904LimitMass b (L i))) :
    ((Λ : Measure E4) R = 0 ∧ (Λ : Measure E4) band = pointMass ∧
      ENNReal.ofReal η ≤ pointMass) ∨
    (0 < (Λ : Measure E4) R ∧ ∃ i, 0 < (Λ : Measure E4) (Metric.ball (z i) (r i / 8)) ∧
      NonflatActualCore b (L i)) := by
  by_cases hR : (Λ : Measure E4) R = 0
  · rw [hR,zero_add] at hSplit
    exact Or.inl ⟨hR,hSplit,hη.trans hSplit.le⟩
  right
  refine ⟨pos_iff_ne_zero.mpr hR,?_⟩
  have hPos : ∃ i, 0 < (Λ : Measure E4) (Metric.ball (z i) (r i / 8)) := by
    by_contra! h
    exact hR (measure_mono_null hCover
      (measure_iUnion_null fun i => le_antisymm (h i) bot_le))
  obtain ⟨i,hi⟩ := hPos
  have hL := ENNReal.ofReal_pos.mp (hi.trans_le (hLower i))
  exact ⟨i,hi,hL,actual_native_positive_mass_is_not_flat b (L i) hL⟩

def ExactOriginalCountableBufferedWindow : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec CH₁ : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧ 0 < CH₁ ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (total η : ℝ) (ρ : ℕ → ℝ),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let c := Real.exp 1
      let band : Set E4 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
      let Kwin : Set E4 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
      let std : Set E4 := Metric.ball 0 c \ Metric.ball 0 c⁻¹
      let norm := fun n (z : E4) => (s n)⁻¹ • (z - Y n)
      let aff := fun n (z : E4) => Y n + s n • z
      let raw := fun n => Measure.map (norm n) (observed (ι n))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      StrictMono ι → 0 ≤ total → 0 < η →
      (∀ n, observed (ι n) Set.univ ≤ ENNReal.ofReal total) →
      (∀ n, ENNReal.ofReal η ≤ raw n std) →
      (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) →
      ∃ (w : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (Λ : FiniteMeasure E4) (T : Finset E4)
        (cut oldRad : ℕ → E4 → ℝ) (old centers : ℕ → Finset E4)
        (rad : ℕ → E4 → ℝ) (parent : ℕ → E4 → E4) (delay : ℕ → ℕ)
        (level : ℕ → ℕ) (z : ℕ → E4) (radius : ℕ → ℝ),
        let R := band \ (T : Set E4)
        let residual := fun k => band \ ⋃ x ∈ T, Metric.ball x (cut k x)
        let pointMass := ∑ x ∈ T, (Λ : Measure E4) {x}
        StrictMono κ ∧ StrictMono (ι ∘ κ) ∧
        (∀ n, (w n : Measure E4) = (raw n).restrict Kwin) ∧
        Tendsto (w ∘ κ) atTop (𝓝 Λ) ∧
        (Λ : Measure E4) Kwinᶜ = 0 ∧ (Λ : Measure E4) Set.univ ≤ ENNReal.ofReal total ∧
        ENNReal.ofReal η ≤ (Λ : Measure E4) band ∧
        (∀ n (B : Set E4), MeasurableSet B → B ⊆ Kwin →
          norm n ⁻¹' B = aff n '' B ∧ (w n : Measure E4) B = observed (ι n) (aff n '' B)) ∧
        (∀ x, x ∈ T ↔ x ∈ band ∧ ENNReal.ofReal α ≤ (Λ : Measure E4) {x}) ∧
        (∀ k, ActualWindowLevel observed ι κ Y s w Λ T α (ρ k)
          (cut k) (oldRad k) (old k) (centers k) (rad k) (parent k) (delay k)) ∧
        (Λ : Measure E4) band = (Λ : Measure E4) R + pointMass ∧
        (∀ k, residual k ⊆ R ∧ (Λ : Measure E4) (residual k) ≤ (Λ : Measure E4) R ∧
          (Λ : Measure E4) R ≤ (Λ : Measure E4) (residual k) +
            (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k)) ∧
        (∀ x ∈ R, ∀ᶠ k in atTop, x ∈ residual k) ∧
        (∀ i, z i ∈ centers (level i) ∧ radius i = rad (level i) (z i)) ∧
        (∀ k y, y ∈ centers k → ∃! i, level i = k ∧ z i = y) ∧
        (∀ i, z i ∈ R ∧ 0 < radius i ∧ radius i < ρ (level i) ∧ radius i ≤ 1/8 ∧
          Metric.closedBall (z i) (radius i) ⊆ interior Kwin ∧
          Disjoint (Metric.closedBall (z i) (radius i)) (T : Set E4) ∧
          (Λ : Measure E4) (Metric.closedBall (z i) (radius i)) < ENNReal.ofReal α) ∧
        (∀ x ∈ R, ∀ᶠ k in atTop, ∃ i, level i = k ∧ x ∈ Metric.ball (z i) (radius i / 8)) ∧
        (∀ i, ∀ᶠ n in atTop, observed (ι (κ n))
          (Metric.closedBall (aff (κ n) (z i)) (s (κ n) * radius i)) < ENNReal.ofReal α) ∧
        ∃ (N order : ℕ → ℕ) (stage : ℕ → ℕ → NativeCoulombStage X)
          (v : ℕ → ℕ → GaugeSecondJet) (Ain : ℕ → ℕ → Fin 4 → X)
          (g start : ℕ → ℕ)
          (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
          (C : ℕ × ℕ → ℝ) (startH : ℕ × ℕ → ℕ)
          (H : ℕ × ℕ → E4 → Matrix2) (DH : ℕ × ℕ → Fin 4 → E4 → Matrix2),
          (∀ i, OriginalSlot basisColor tr ε δ E Q C₃ C₆ C_sec CH₁ M α ν ell x₀ U g₀
            A J e (ι ∘ κ) (Y ∘ κ) (s ∘ κ) (z i) (radius i) (N i) (order i) (stage i) (v i) (Ain i)) ∧
          StrictMono (ι ∘ κ ∘ g) ∧
          OriginalJoinedClock basisColor (Y ∘ κ) (s ∘ κ) z radius N stage g start L C startH H DH ∧
          (∀ i, ActualCoreMass basisColor w κ Λ (z i) (radius i) (N i) (stage i) g (start i) (L i)) ∧
          (((Λ : Measure E4) R = 0 ∧ (Λ : Measure E4) band = pointMass ∧
              ENNReal.ofReal η ≤ pointMass) ∨
           (0 < (Λ : Measure E4) R ∧ ∃ i,
              0 < (Λ : Measure E4) (Metric.ball (z i) (radius i / 8)) ∧
              NonflatActualCore basisColor (L i)))

/-- The atom threshold and the weak window are chosen before the entire
    family. The level index has no relationship to the physical row. -/
theorem the_actual_buffered_windows_have_one_original_countable_clock :
    ExactOriginalCountableBufferedWindow := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,hAtlas⟩ :=
    the_same_original_punctured_D190_stages_have_one_variable_radius_clock m b
  refine ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s total η ρ D d₀ F₀ ξ₀ observed
    c band Kwin std norm aff raw hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
    hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hι htotal hη hBound hPos hρ hρlim
  obtain ⟨w,κ,Λ,hκ,hικ,hRow,hLim,hSupp,hTotal,hηBand,hPhysical,hAtoms⟩ :=
    the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms
      observed ι Y s total η hι hsPos htotal hη hBound hPos
  obtain ⟨T,hT,hSmall,_⟩ := hAtoms α hα
  let R := band \ (T : Set E4)
  have hLevelData (k : ℕ) :
      ∃ (cut oldRad : E4 → ℝ) (old centers : Finset E4)
        (rad : E4 → ℝ) (parent : E4 → E4) (delay : ℕ),
        ActualWindowLevel observed ι κ Y s w Λ T α (ρ k) cut oldRad old centers rad parent delay := by
    obtain ⟨_,cut,oldRad,old,hAtom,hDisj,hSplit,hCompact,hOld,hOcover,hEvent,hOldMap,hBuffer⟩ :=
      the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover
        observed ι κ Y s w Λ T α (ρ k) hι hκ hsPos hα (hρ k) hRow hT hSmall
    obtain ⟨centers,rad,parent,delay,hRest⟩ := hBuffer
    exact ⟨cut,oldRad,old,centers,rad,parent,delay,hAtom,hDisj,hSplit,hCompact,
      hOld,hOcover,hEvent,hOldMap,hRest⟩
  choose cut oldRad old centers rad parent delay hLev using hLevelData
  let residual := fun k => band \ ⋃ x ∈ T, Metric.ball x (cut k x)
  have hLocal (k : ℕ) : FixedOriginalBuffer (residual k) Kwin (old k) (oldRad k)
      (Λ : Measure E4) (fun n => (w (κ n) : Measure E4)) (fun n => observed (ι (κ n)))
      (Y ∘ κ) (s ∘ κ) α (ρ k) (centers k) (rad k) (parent k) (delay k) :=
    (hLev k).2.2.2.2.2.2.2.2
  obtain ⟨hSub,hExhaust⟩ := the_actual_punctures_exhaust_without_nesting band T ρ cut hρlim
    (fun k x hx => ⟨((hLev k).1 x hx).1,((hLev k).1 x hx).2.1⟩)
  have hSplit := the_finite_band_splits_at_its_exact_points Λ band T
    (fun x hx => ((hT x).1 hx).1)
  have hError (k : ℕ) : residual k ⊆ R ∧ (Λ : Measure E4) (residual k) ≤ (Λ : Measure E4) R ∧
      (Λ : Measure E4) R ≤ (Λ : Measure E4) (residual k) + (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k) :=
    ⟨hSub k,measure_mono (hSub k), the_finite_band_controls_the_actual_residual_error Λ
      band (residual k) T (cut k) (ρ k) hSplit (hLev k).2.2.1
      (fun x hx => ((hLev k).1 x hx).2.2.2.2)⟩
  have hAround (x : E4) (hx : x ∈ R) : ∀ᶠ k in atTop,
      ∃ y ∈ centers k, x ∈ Metric.ball y (rad k y / 8) := by
    filter_upwards [hExhaust x hx] with k hk
    obtain ⟨y,hy⟩ := Set.mem_iUnion.1 ((hLocal k).2.1 hk)
    obtain ⟨hcy,hxy⟩ := Set.mem_iUnion.1 hy
    exact ⟨y,hcy,hxy⟩
  have hInhabited : ∀ᶠ k in atTop, (centers k).Nonempty := by
    obtain ⟨x,hx⟩ := the_punctured_shell_is_not_empty T
    filter_upwards [hAround x hx] with k hk
    obtain ⟨y,hy,_⟩ := hk
    exact ⟨y,hy⟩
  obtain ⟨level,z,hz,hBij⟩ := the_real_buffered_slots_have_an_enumeration centers hInhabited
  let r := fun i => rad (level i) (z i)
  have hChart (i : ℕ) : z i ∈ R ∧ 0 < r i ∧ r i < ρ (level i) ∧ r i ≤ 1/8 ∧
      Metric.closedBall (z i) (r i) ⊆ interior Kwin ∧
      Disjoint (Metric.closedBall (z i) (r i)) (T : Set E4) ∧
      (Λ : Measure E4) (Metric.closedBall (z i) (r i)) < ENNReal.ofReal α := by
    obtain ⟨hx,hp,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hLocal (level i)).2.2.1 (z i) (hz i)
    obtain ⟨_,_,_,_,hDisj,_⟩ := (hLev (level i)).2.2.2.2.1 _ hp
    exact ⟨hSub _ hx,h₁,h₂,h₃,h₅,hDisj.mono_left (h₄.trans Metric.ball_subset_closedBall),h₆⟩
  have hRefine (x : E4) (hx : x ∈ R) : ∀ᶠ k in atTop,
      ∃ i, level i = k ∧ x ∈ Metric.ball (z i) (r i / 8) := by
    filter_upwards [hAround x hx] with k hk
    obtain ⟨y,hy,hxy⟩ := hk
    obtain ⟨i,⟨hi,hiy⟩,_⟩ := hBij k y hy
    exact ⟨i,hi,by simpa only [r,hi,hiy] using hxy⟩
  have hCaps (i : ℕ) : ∀ᶠ n in atTop, observed (ι (κ n))
      (Metric.closedBall (aff (κ n) (z i)) (s (κ n) * r i)) < ENNReal.ofReal α := by
    let k := level i
    filter_upwards [eventually_ge_atTop (delay k)] with n hn
    have hb := ((hLocal k).2.2.2.2.1 (n-delay k) (z i) (hz i)).2.2.2.2
    dsimp only at hb
    rw [Nat.sub_add_cancel hn] at hb
    exact hb
  refine ⟨w,κ,Λ,T,cut,oldRad,old,centers,rad,parent,delay,level,z,r,hκ,hικ,hRow,hLim,
    hSupp,hTotal,hηBand,hPhysical,hT,hLev,hSplit,hError,hExhaust,(fun i => ⟨hz i,rfl⟩),
    hBij,hChart,hRefine,hCaps,?_⟩
  obtain ⟨N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex,hClock⟩ :=
    @hAtlas ν ell hν K₀ O U x₀ g₀ A J e M α (ι ∘ κ) (Y ∘ κ) (s ∘ κ) z r
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
      hWeak hDeck he heNonneg hM hSource hα hαε (hY.comp hκ.tendsto_atTop)
      (hs.comp hκ.tendsto_atTop) (fun n => hsPos (κ n))
      (fun i => ⟨(hChart i).2.1,(hChart i).2.2.2.1⟩) hCaps
  have hMass (i : ℕ) :
      ActualCoreMass b w κ Λ (z i) (r i) (N i) (stage i) g (start i) (L i) := by
    obtain ⟨_,_,_,_,hChange,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hInt,_⟩ := hSlot i
    exact one_original_chart_reads_the_same_core_mass b ι κ Y s e w Λ Kwin
      (z i) (r i) (N i) (stage i) g (start i) (L i) hsPos (fun n => (he n).1) heNonneg
      (hChart i).2.1 ((hChart i).2.2.2.2.1.trans interior_subset) hLim
      (fun n B hB hK => (hPhysical n B hB hK).2) hClock.1 (hClock.2.1 i) (hClock.2.2.1 i)
      (fun n => (hInt n).1) hChange
  refine ⟨N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex hικ,hClock,hMass,?_⟩
  refine the_buffered_mass_dichotomy_is_realized b Λ band R η _ z r L hηBand hSplit ?_
    (fun i => (hMass i).2.2.2.1)
  intro x hx
  obtain ⟨_,i,_,hi⟩ := (hRefine x hx).exists
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``one_original_chart_reads_the_same_core_mass
  let some (.thmInfo info) := env.find? decl | throwError "B2948 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``affine_image_closedBall, 5),
    (``KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart.the_native_chart_limit_retains_its_actual_strong_energy_mass, 7),
    (``d191_finite_open_eventual_lower, 7),
    (``d191_closed_eventual_upper, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2948 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2948_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2948 unexpected axioms {decl} {axs}"
  logInfo m!"B2948_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_buffered_mass_dichotomy_is_realized
  let some (.thmInfo info) := env.find? decl | throwError "B2948 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``actual_native_positive_mass_is_not_flat, 4)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2948 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2948_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2948 unexpected axioms {decl} {axs}"
  logInfo m!"B2948_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_actual_buffered_windows_have_one_original_countable_clock
  let some (.thmInfo info) := env.find? decl | throwError "B2948 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalPuncturedD190AtlasHasItsActualCommonVariableRadiusClock.the_same_original_punctured_D190_stages_have_one_variable_radius_clock, 2),
    (``KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms.the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms, 12),
    (``KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover.the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover, 18),
    (``the_punctured_shell_is_not_empty, 1),
    (``the_actual_punctures_exhaust_without_nesting, 6),
    (``the_finite_band_splits_at_its_exact_points, 4),
    (``the_finite_band_controls_the_actual_residual_error, 9),
    (``the_real_buffered_slots_have_an_enumeration, 2),
    (``one_original_chart_reads_the_same_core_mass, 27),
    (``the_buffered_mass_dichotomy_is_realized, 14)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2948 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2948_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2948 unexpected axioms {decl} {axs}"
  logInfo m!"B2948_STD3 {decl} {axs}"

#print axioms the_actual_buffered_windows_have_one_original_countable_clock
end KnotHolonomy.ProofExecution20261113.OriginalBufferedResidualGaugesUseTheirActualCommonCountableClock
