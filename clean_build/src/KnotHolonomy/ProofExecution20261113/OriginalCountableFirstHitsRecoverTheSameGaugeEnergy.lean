import KnotHolonomy.ProofExecution20261113.OriginalBufferedResidualGaugesUseTheirActualCommonCountableClock
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction
  InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableFirstHitsRecoverTheSameGaugeEnergy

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

open OriginalBufferedResidualGaugesUseTheirActualCommonCountableClock
  (ActualWindowLevel ActualCoreMass NonflatActualCore
    the_actual_buffered_windows_have_one_original_countable_clock
    the_finite_band_splits_at_its_exact_points)

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open private d200_affine d200_affine_embedding d200_coordinate_square_integrable
  d200_square_nonneg d200_density_apply d200_push d200_push_apply d200_assemble from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure
open private d231_measure_defect from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

def hitCell (R : Set E4) (z : ℕ → E4) (r : ℕ → ℝ) (i : ℕ) : Set E4 :=
  (R ∩ Metric.ball (z i) (r i / 8)) \ ⋃ j ∈ Finset.range i, Metric.ball (z j) (r j / 8)

def chartEnergy {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (z : E4) (r : ℝ) (B : Set E4) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ x in (fun u : E4 => z + r • u) ⁻¹' B,
    coordinateTwoSquare (actualCommonLimitCurvature b L x))

def firstHitEnergy {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : ℕ → NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (R : Set E4) (z : ℕ → E4) (r : ℕ → ℝ) (W : Set E4) (i : ℕ) : ℝ≥0∞ :=
  chartEnergy b (L i) (z i) (r i) (W ∩ hitCell R z r i)

/-- Use the actual local densities on a closed core. Only the open interior
    conclusion is passed from the weak ambient limit to arbitrary Borel tests. -/
theorem one_real_slot_reads_every_interior_borel_set {m : ℕ}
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
    (hNonneg : ∀ n x, 0 ≤ (stage n).e x)
    (hChange : ∀ n (B : Set E4), MeasurableSet B →
      (∫ x in B, (stage n).e x) =
        ∫ x in (fun y : E4 => (Y (κ (n+N)) + s (κ (n+N)) • z) +
          (s (κ (n+N)) * r) • y) '' B, e (ι (κ (n+N))) x) :
    ∀ B : Set E4, MeasurableSet B → B ⊆ Metric.ball z (r/8) →
      (Λ : Measure E4) B = chartEnergy b L z r B ∧
      Tendsto (fun n => (w (κ (g (start + n))) : Measure E4) B) atTop
        (𝓝 ((Λ : Measure E4) B)) := by
  classical
  let P := Metric.closedBall (0 : E4) (1/8)
  let Cpt := Metric.closedBall z (r/8)
  let T := fun x : E4 => z + r • x
  let k := fun n => g (start + n)
  let a := fun n => w (κ (k n))
  let ef := fun n => (stage (k n - N)).e
  let f := fun x => coordinateTwoSquare (actualCommonLimitCurvature b L x)
  obtain ⟨_,_,_,_,_,_,_,hF,_,_,hAbs⟩ := hL
  have hSq : IntegrableOn f P volume :=
    d200_coordinate_square_integrable (actualCommonLimitCurvature b L) hF
  have hT : MeasurableEmbedding T := d200_affine_embedding z r hr
  have hC : IsClosed Cpt := Metric.isClosed_closedBall
  have hCK : Cpt ⊆ Kwin :=
    (Metric.closedBall_subset_closedBall (by linarith : r/8 ≤ r)).trans hK
  have hPre : T ⁻¹' Cpt ⊆ P := by
    intro x hx
    change dist (z + r • x) z ≤ r/8 at hx
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hx
    change dist x 0 ≤ 1/8
    rw [dist_zero_right]
    apply (mul_le_mul_iff_right₀ hr).mp
    convert hx using 1
    ring
  have hEq (n : ℕ) :
      (a n : Measure E4).restrict Cpt = d200_push T Cpt (ef n) := by
    ext B hB
    rw [Measure.restrict_apply hB, d200_push_apply hT
      (show IntegrableOn (ef n) (T ⁻¹' Cpt) volume from (hInt _).integrableOn)
      (hNonneg _) hB]
    let S := T ⁻¹' (B ∩ Cpt)
    let p := κ (k n)
    let ψ := fun y : E4 => (Y p + s p • z) + (s p * r) • y
    have hS : MeasurableSet S := (hB.inter hC.measurableSet).preimage hT.measurable
    have hImage : T '' S = B ∩ Cpt :=
      Set.image_preimage_eq _ (d200_affine z r hr).surjective
    have hWorld : (fun u : E4 => Y p + s p • u) '' (B ∩ Cpt) = ψ '' S := by
      rw [← hImage,Set.image_image]
      have hFun : (fun y : E4 => Y p + s p • T y) = ψ := by
        funext y
        dsimp only [T,ψ]
        rw [smul_add,smul_smul,add_assoc]
      rw [hFun]
    have hM : MeasurableSet (ψ '' S) :=
      (d200_affine_embedding (Y p + s p • z) (s p * r)
        (mul_pos (hs p) hr)).measurableSet_image.mpr hS
    have hI : (∫ x in S, ef n x) = ∫ x in ψ '' S, e (ι p) x := by
      have hh := hChange (k n-N) S hS
      rw [Nat.sub_add_cancel (show N ≤ k n from hDelay n)] at hh
      exact hh
    change (w p : Measure E4) (B ∩ Cpt) = ENNReal.ofReal (∫ x in S, ef n x)
    rw [hphys p _ (hB.inter hC.measurableSet) (Set.inter_subset_right.trans hCK),
      hWorld,d200_density_apply (he _) (he₀ _) hM,hI]
  have hPair : Set.PairwiseDisjoint (↑({z} : Finset E4) : Set E4) (fun _ => Cpt) := by
    intro x hx y hy hxy
    have eqx : x = z := Finset.mem_singleton.mp hx
    have eqy : y = z := Finset.mem_singleton.mp hy
    exact False.elim (hxy (eqx.trans eqy.symm))
  obtain ⟨νres,hFin,hNull,_,_,_,_,_,hSet,_,hLocal⟩ :=
    d200_assemble {z} (fun _ => Cpt) Cpt P hC.measurableSet
      (fun _ => T) (fun _ => f) (fun n => (a n : Measure E4)) (fun _ => ef)
      (fun _ => ENNReal.ofReal (∫ x in T ⁻¹' Cpt, f x))
      (fun _ _ => ⟨hC.measurableSet,Set.Subset.rfl⟩) hPair (by simp)
      (fun _ _ => hT) (fun _ _ => hPre)
      (fun _ _ => ⟨hSq,fun x => d200_square_nonneg _⟩)
      (fun _ _ n => ⟨(hInt _).integrableOn,hNonneg _⟩)
      (fun _ _ => hEq) (fun _ _ => rfl) (fun _ _ => hAbs)
  letI : IsFiniteMeasure νres := hFin
  have hk : StrictMono k := fun _ _ hn => hg (Nat.add_lt_add_left hn _)
  have hWeak : Tendsto a atTop (𝓝 Λ) := hw.comp hk.tendsto_atTop
  obtain ⟨_,hInside,_⟩ :=
    d231_measure_defect Cpt hC (Λ : Measure E4) νres a hWeak hNull hSet
  intro B hB hSub
  have hBC : B ⊆ Cpt := hSub.trans Metric.ball_subset_closedBall
  have hBI : B ⊆ interior Cpt := hSub.trans
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hRead : νres B = (Λ : Measure E4) B := by
    have hh := congrArg (fun p : Measure E4 => p B) hInside
    change (νres.restrict (interior Cpt)) B = ((Λ : Measure E4).restrict (interior Cpt)) B at hh
    rw [Measure.restrict_apply hB,Measure.restrict_apply hB,Set.inter_eq_left.mpr hBI] at hh
    exact hh
  refine ⟨hRead.symm.trans (hLocal z (by simp) B hB hBC),?_⟩
  have hh := hSet B hB
  rw [Set.inter_eq_left.mpr hBC,hRead] at hh
  exact hh

/-- The least eligible index is in every prefix containing any eligible index. -/
theorem the_first_hit_occurs_no_later_than_any_candidate
    (R : Set E4) (z : ℕ → E4) (r : ℕ → ℝ) (x : E4) (hx : x ∈ R)
    (i : ℕ) (hi : x ∈ Metric.ball (z i) (r i / 8)) :
    ∃ j ≤ i, x ∈ hitCell R z r j := by
  classical
  have hex : ∃ j, x ∈ Metric.ball (z j) (r j / 8) := ⟨i,hi⟩
  refine ⟨Nat.find hex,Nat.find_min' hex hi,⟨hx,Nat.find_spec hex⟩,?_⟩
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 h
  obtain ⟨hl,hyes⟩ := Set.mem_iUnion.1 hj
  exact Nat.find_min hex (Finset.mem_range.mp hl) hyes

theorem original_hit_cells_partition (R : Set E4) (z : ℕ → E4) (r : ℕ → ℝ)
    (hR : MeasurableSet R)
    (hCov : ∀ x ∈ R, ∃ i, x ∈ Metric.ball (z i) (r i / 8)) :
    let cell := hitCell R z r
    (∀ i, MeasurableSet (cell i) ∧ cell i ⊆ R ∧
      cell i ⊆ Metric.ball (z i) (r i / 8)) ∧
    Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
    (⋃ i, cell i) = R := by
  intro cell
  have hMeas (i : ℕ) : MeasurableSet (cell i) :=
    (hR.inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.biUnion (Finset.range i).countable_toSet (fun _ _ => Metric.isOpen_ball.measurableSet))
  have hPrior (i j : ℕ) (h : i < j) : Disjoint (cell i) (cell j) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    exact hy.2 (Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨Finset.mem_range.mpr h,hx.1.2⟩⟩)
  refine ⟨fun i => ⟨hMeas i, fun _ h => h.1.1, fun _ h => h.1.2⟩,?_,?_⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with hl|hr
    · exact hPrior i j hl
    · exact (hPrior j i hr).symm
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun _ _ hx => hx.1.1
    · intro x hx
      obtain ⟨i,hi⟩ := hCov x hx
      obtain ⟨j,_,hj⟩ := the_first_hit_occurs_no_later_than_any_candidate R z r x hx i hi
      exact Set.mem_iUnion.2 ⟨j,hj⟩

/-- The threshold depends on the actual level, not on a test region.
    Empty levels are permitted without any auxiliary center. -/
theorem each_actual_level_has_a_finite_prefix (R F : Set E4)
    (level : ℕ → ℕ) (z : ℕ → E4) (r : ℕ → ℝ)
    (k : ℕ) (centers : Finset E4) (rad : E4 → ℝ)
    (hF : F ⊆ R) (hCover : F ⊆ ⋃ y ∈ centers, Metric.ball y (rad y / 8))
    (hSlot : ∀ i, level i = k → z i ∈ centers ∧ r i = rad (z i))
    (hBij : ∀ y ∈ centers, ∃! i, level i = k ∧ z i = y) :
    ∃ d : ℕ, (∀ i, level i = k → i < d) ∧
      F ⊆ ⋃ i ∈ Finset.range d, hitCell R z r i := by
  have hBound : ∀ᶠ d : ℕ in atTop, ∀ y ∈ centers, ∀ i, level i = k ∧ z i = y → i < d := by
    refine (Filter.eventually_all_finset centers).2 ?_
    intro y hy
    obtain ⟨i,_,hu⟩ := hBij y hy
    filter_upwards [eventually_gt_atTop i] with d hd
    intro j hj
    rw [hu j hj]
    exact hd
  obtain ⟨d,hd⟩ := hBound.exists
  have hUntil (i : ℕ) (hi : level i = k) := hd (z i) (hSlot i hi).1 i ⟨hi,rfl⟩
  refine ⟨d,hUntil,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.1 (hCover hx)
  obtain ⟨hc,hxball⟩ := Set.mem_iUnion.1 hy
  obtain ⟨i,⟨hil,hiz⟩,_⟩ := hBij y hc
  have hi : x ∈ Metric.ball (z i) (r i / 8) := by
    rw [(hSlot i hil).2,hiz]
    exact hxball
  obtain ⟨j,hji,hj⟩ := the_first_hit_occurs_no_later_than_any_candidate R z r x (hF hx) i hi
  exact Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2
    ⟨Finset.mem_range.mpr (hji.trans_lt (hUntil i hil)),hj⟩⟩

theorem the_borel_partition_recovers_its_series (Λ : FiniteMeasure E4)
    (R : Set E4) (cell : ℕ → Set E4) (hC : ∀ i, MeasurableSet (cell i))
    (hPair : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (hUnion : (⋃ i, cell i) = R)
    (W : Set E4) (hW : MeasurableSet W) (u : ℕ → ℝ≥0∞)
    (hU : ∀ i, (Λ : Measure E4) (W ∩ cell i) = u i) :
    (Λ : Measure E4) (W ∩ R) = ∑' i, u i := by
  have hDis : Pairwise (fun i j => Disjoint (W ∩ cell i) (W ∩ cell j)) :=
    fun _ _ hij => (hPair hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [← hUnion,Set.inter_iUnion,measure_iUnion hDis (fun i => hW.inter (hC i))]
  exact tsum_congr hU

theorem the_whole_band_test_recovers_its_points
    (Λ : FiniteMeasure E4) (H : Set E4) (T : Finset E4)
    (hT : ∀ x ∈ T, x ∈ H) (W : Set E4) (hW : MeasurableSet W) :
    (Λ : Measure E4) (W ∩ H) = (Λ : Measure E4) (W ∩ (H \ (T : Set E4))) +
      ∑ x ∈ T, (Λ : Measure E4) (W ∩ {x}) := by
  have hEq : W ∩ H ∩ (T : Set E4) = ⋃ x ∈ T, (W ∩ {x}) := by
    ext x
    simp only [Set.mem_inter_iff,Finset.mem_coe,Set.mem_iUnion,Set.mem_singleton_iff]
    constructor
    · exact fun h => ⟨x,h.2,h.1.1,rfl⟩
    · rintro ⟨t,ht,hx,rfl⟩
      exact ⟨⟨hx,hT _ ht⟩,ht⟩
  have hPair : Set.PairwiseDisjoint (T : Set E4) (fun x => W ∩ {x}) := by
    intro i _ j _ hij
    exact (Set.disjoint_singleton.mpr hij).mono Set.inter_subset_right Set.inter_subset_right
  have hD : (W ∩ H) \ (T : Set E4) = W ∩ (H \ (T : Set E4)) := by ext; simp [and_assoc]
  have hp := (measure_sdiff_add_inter (μ := (Λ : Measure E4))
    (W ∩ H) T.finite_toSet.measurableSet).symm
  have hM (x : E4) : MeasurableSet (W ∩ {x}) := hW.inter (measurableSet_singleton _)
  rw [hD,hEq,measure_biUnion_finset hPair (fun x _ => hM x)] at hp
  exact hp

/-- Only the mass lost by this level enters the tail estimate.
    The estimate is uniform over all Borel test sets. -/
theorem every_longer_prefix_inherits_the_level_error
    (Λ : FiniteMeasure E4) (R F : Set E4) (herr : ℝ≥0∞)
    (cell : ℕ → Set E4) (hC : ∀ i, MeasurableSet (cell i))
    (hSub : ∀ i, cell i ⊆ R) (hPair : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (d n : ℕ) (hd : F ⊆ ⋃ i ∈ Finset.range d, cell i)
    (hErr : (Λ : Measure E4) R ≤ (Λ : Measure E4) F + herr)
    (hn : d ≤ n) (W : Set E4) (hW : MeasurableSet W)
    (u : ℕ → ℝ≥0∞) (hU : ∀ i, (Λ : Measure E4) (W ∩ cell i) = u i) :
    (∑ i ∈ Finset.range n, u i) ≤ (Λ : Measure E4) (W ∩ R) ∧
    (Λ : Measure E4) (W ∩ R) ≤ (∑ i ∈ Finset.range n, u i) + herr := by
  let μ₀ := (Λ : Measure E4)
  let A := ⋃ i ∈ Finset.range n, cell i
  have hm : MeasurableSet A := MeasurableSet.biUnion (Finset.range n).countable_toSet (fun i _ => hC i)
  have hAR : A ⊆ R := Set.iUnion₂_subset fun i _ => hSub i
  have hFA : F ⊆ A := by
    refine hd.trans ?_
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hb,hx'⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hb).trans_le hn),hx'⟩⟩
  have hMass : μ₀ (R \ A) ≤ herr := by
    apply (ENNReal.add_le_add_iff_left (measure_ne_top μ₀ A)).mp
    have hSplit := measure_sdiff_add_inter (μ := μ₀) R hm
    rw [Set.inter_eq_right.mpr hAR] at hSplit
    calc
      _ = μ₀ R := (add_comm _ _).trans hSplit
      _ ≤ μ₀ F + herr := hErr
      _ ≤ μ₀ A + herr := add_le_add (measure_mono hFA) le_rfl
  have hDis : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i => W ∩ cell i) := by
    intro i _ j _ hij
    exact (hPair hij).mono Set.inter_subset_right Set.inter_subset_right
  have hSum : μ₀ (W ∩ A) = ∑ i ∈ Finset.range n, u i := by
    have hE : W ∩ A = ⋃ i ∈ Finset.range n, W ∩ cell i := by
      ext x
      simp only [A,Set.mem_inter_iff,Set.mem_iUnion]
      constructor
      · rintro ⟨hx,i,hi,hy⟩
        exact ⟨i,hi,hx,hy⟩
      · rintro ⟨i,hi,hx,hy⟩
        exact ⟨hx,i,hi,hy⟩
    rw [hE,measure_biUnion_finset hDis (fun i _ => hW.inter (hC i))]
    exact Finset.sum_congr rfl (fun i _ => hU i)
  rw [← hSum]
  refine ⟨measure_mono (show W ∩ A ⊆ W ∩ R from fun _ h => ⟨h.1,hAR h.2⟩),?_⟩
  · have hSplit := measure_sdiff_add_inter (μ := μ₀) (W ∩ R) hm
    have hI : (W ∩ R) ∩ A = W ∩ A := by rw [Set.inter_assoc,Set.inter_eq_right.mpr hAR]
    rw [hI] at hSplit
    have hD : (W ∩ R) \ A ⊆ R \ A := fun _ hx => ⟨hx.1.2,hx.2⟩
    exact hSplit.symm.trans_le ((add_comm _ _).trans_le
      (add_le_add le_rfl ((measure_mono hD).trans hMass)))

def ExactCountableFirstHitEnergy : Prop :=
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
              NonflatActualCore basisColor (L i))) ∧
          let cell := hitCell R z radius
          let readE := firstHitEnergy basisColor L R z radius
          (∀ i (B : Set E4), MeasurableSet B → B ⊆ Metric.ball (z i) (radius i / 8) →
            (Λ : Measure E4) B = chartEnergy basisColor (L i) (z i) (radius i) B ∧
            Tendsto (fun n => (w (κ (g (start i + n))) : Measure E4) B) atTop
              (𝓝 ((Λ : Measure E4) B))) ∧
          (∀ i, MeasurableSet (cell i) ∧ cell i ⊆ R ∧
            cell i ⊆ Metric.ball (z i) (radius i / 8)) ∧
          Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
          (⋃ i, cell i) = R ∧
          (∀ W : Set E4, MeasurableSet W →
            (∀ i, (Λ : Measure E4) (W ∩ cell i) = readE W i) ∧
            (Λ : Measure E4) (W ∩ R) = ∑' i, readE W i) ∧
          (∀ W : Set E4, MeasurableSet W →
            (Λ : Measure E4) (W ∩ band) = (∑' i, readE W i) +
              ∑ x ∈ T, (Λ : Measure E4) (W ∩ {x})) ∧
          ∃ d : ℕ → ℕ, (∀ k, (∀ i, level i = k → i < d k) ∧
            residual k ⊆ ⋃ i ∈ Finset.range (d k), cell i) ∧
          (∀ k n, d k ≤ n → ∀ W : Set E4, MeasurableSet W →
            (∑ i ∈ Finset.range n, readE W i) ≤ (Λ : Measure E4) (W ∩ R) ∧
            (Λ : Measure E4) (W ∩ R) ≤ (∑ i ∈ Finset.range n, readE W i) +
              (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k))

theorem the_original_countable_first_hit_cells_recover_all_borel_energy :
    ExactCountableFirstHitEnergy := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,hAtlas⟩ :=
    the_actual_buffered_windows_have_one_original_countable_clock m b
  refine ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s total η ρ D d₀ F₀ ξ₀ observed
    c band Kwin std norm aff raw hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
    hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hι htotal hη hBound hPos hρ hρlim
  obtain ⟨w,κ,Λ,T,cut,oldRad,old,centers,rad,parent,delay,level,z,r,hκ,hικ,hRow,hLim,
    hSupp,hTotal,hηBand,hPhysical,hT,hLev,hSplit,hError,hExhaust,hOriginal,hBij,hChart,
    hRefine,hCaps,N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex,hClock,hMass,hCases⟩ :=
    @hAtlas ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s total η ρ
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
      hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hι htotal hη hBound hPos hρ hρlim
  refine ⟨w,κ,Λ,T,cut,oldRad,old,centers,rad,parent,delay,level,z,r,hκ,hικ,hRow,hLim,
    hSupp,hTotal,hηBand,hPhysical,hT,hLev,hSplit,hError,hExhaust,hOriginal,hBij,hChart,
    hRefine,hCaps,N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex,hClock,hMass,
    hCases,?_⟩
  let R := band \ (T : Set E4)
  let residual := fun k => band \ ⋃ x ∈ T, Metric.ball x (cut k x)
  intro cell readE
  have hBorel : MeasurableSet R :=
    (Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet).diff
      T.finite_toSet.measurableSet
  have hRead (i : ℕ) (B : Set E4) (hb : MeasurableSet B)
      (hsub : B ⊆ Metric.ball (z i) (r i / 8)) :
      (Λ : Measure E4) B = chartEnergy b (L i) (z i) (r i) B ∧
      Tendsto (fun n => (w (κ (g (start i + n))) : Measure E4) B)
        atTop (𝓝 ((Λ : Measure E4) B)) := by
    obtain ⟨hg,hDelay,hLL,_⟩ := hClock
    obtain ⟨_,_,_,hScale,hChange,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hInt,_⟩ := hSlot i
    obtain ⟨_,hr,_,_,hK,_⟩ := hChart i
    have hn (n : ℕ) (x : E4) : 0 ≤ (stage i n).e x := by
      rw [(hScale n).2.1]
      exact mul_nonneg (by positivity) (heNonneg _ _)
    exact one_real_slot_reads_every_interior_borel_set b ι κ Y s e w Λ Kwin
      (z i) (r i) (N i) (stage i) g (start i) (L i)
      hsPos (fun n => (he n).1) heNonneg hr (hK.trans interior_subset) hLim
      (fun n V hV hVK => (hPhysical n V hV hVK).2)
      hg (hDelay i) (hLL i) (fun n => (hInt n).1) hn hChange B hb hsub
  obtain ⟨hCells,hPair,hCover⟩ := original_hit_cells_partition R z r hBorel (by
    intro x hx
    obtain ⟨k,i,_,hi⟩ := (hRefine x hx).exists
    exact ⟨i,hi⟩)
  have hOne (W : Set E4) (hW : MeasurableSet W) (i : ℕ) :
      (Λ : Measure E4) (W ∩ cell i) = readE W i :=
    (hRead i (W ∩ cell i) (hW.inter (hCells i).1)
      (Set.inter_subset_right.trans (hCells i).2.2)).1
  have hAll (W : Set E4) (hW : MeasurableSet W) :
      (Λ : Measure E4) (W ∩ R) = ∑' i, readE W i :=
    the_borel_partition_recovers_its_series Λ R cell (fun i => (hCells i).1)
      hPair hCover W hW (readE W) (hOne W hW)
  refine ⟨hRead,hCells,hPair,hCover,fun W hW => ⟨hOne W hW,hAll W hW⟩,?_,?_⟩
  · intro W hW
    have hh := the_whole_band_test_recovers_its_points Λ band T
      (fun x hx => ((hT x).mp hx).1) W hW
    exact hh.trans (congrArg (fun a => a + ∑ x ∈ T, (Λ : Measure E4) (W ∩ {x}))
      (hAll W hW))
  have hFinite (k : ℕ) : ∃ d : ℕ, (∀ i, level i = k → i < d) ∧
      residual k ⊆ ⋃ i ∈ Finset.range d, cell i := by
    obtain ⟨_,_,_,_,_,_,_,_,hBuffer⟩ := hLev k
    obtain ⟨_,hCoverK,_⟩ := hBuffer
    refine each_actual_level_has_a_finite_prefix R (residual k) level z r k (centers k)
      (rad k) (hError k).1 hCoverK ?_ (hBij k)
    intro i hi
    rw [← hi]
    exact hOriginal i
  choose d hd using hFinite
  refine ⟨d,hd,?_⟩
  intro k n hn W hW
  exact every_longer_prefix_inherits_the_level_error Λ R (residual k)
    ((T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k)) cell
    (fun i => (hCells i).1) (fun i => (hCells i).2.1) hPair
    (d k) n (hd k).2 (hError k).2.2 hn W hW (readE W) (hOne W hW)

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``one_real_slot_reads_every_interior_borel_set
  let some (.thmInfo info) := env.find? decl | throwError "B2952 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``d200_coordinate_square_integrable, 3),
    (``d200_affine_embedding, 3),
    (``d200_push_apply, 8),
    (``d200_density_apply, 6),
    (``d200_assemble, 20),
    (``d200_square_nonneg, 1),
    (``d231_measure_defect, 10)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2952 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2952_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2952 unexpected axioms {decl} {axs}"
  logInfo m!"B2952_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``original_hit_cells_partition
  let some (.thmInfo info) := env.find? decl | throwError "B2952 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_first_hit_occurs_no_later_than_any_candidate, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2952 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2952_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2952 unexpected axioms {decl} {axs}"
  logInfo m!"B2952_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``each_actual_level_has_a_finite_prefix
  let some (.thmInfo info) := env.find? decl | throwError "B2952 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_first_hit_occurs_no_later_than_any_candidate, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2952 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2952_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2952 unexpected axioms {decl} {axs}"
  logInfo m!"B2952_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_countable_first_hit_cells_recover_all_borel_energy
  let some (.thmInfo info) := env.find? decl | throwError "B2952 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalBufferedResidualGaugesUseTheirActualCommonCountableClock.the_actual_buffered_windows_have_one_original_countable_clock, 2),
    (``one_real_slot_reads_every_interior_borel_set, 34),
    (``original_hit_cells_partition, 5),
    (``the_borel_partition_recovers_its_series, 10),
    (``the_whole_band_test_recovers_its_points, 6),
    (``each_actual_level_has_a_finite_prefix, 12),
    (``every_longer_prefix_inherits_the_level_error, 17)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2952 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2952_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2952 unexpected axioms {decl} {axs}"
  logInfo m!"B2952_STD3 {decl} {axs}"

#print axioms the_original_countable_first_hit_cells_recover_all_borel_energy
end KnotHolonomy.ProofExecution20261113.OriginalCountableFirstHitsRecoverTheSameGaugeEnergy
