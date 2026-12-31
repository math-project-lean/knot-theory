import KnotHolonomy.ProofExecution20261113.OriginalCountableFirstHitsRecoverTheSameGaugeEnergy
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction
  InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal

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

open OriginalCountableFirstHitsRecoverTheSameGaugeEnergy
  (hitCell chartEnergy firstHitEnergy the_original_countable_first_hit_cells_recover_all_borel_energy
    the_whole_band_test_recovers_its_points)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open private d200_affine d200_affine_embedding d200_coordinate_square_integrable
  d200_square_nonneg d200_density_apply d200_push d200_push_apply d200_assemble from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRealizesItsSameResidualMeasure

def firstHitPrefix (cell : ℕ → Set E4) (n : ℕ) : Set E4 :=
  ⋃ i ∈ Finset.range n, cell i

def physicalPrefixError (T : Finset E4) (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((T.card : ℝ) + 1) * ρ k

/-- The bound is uniform over Borel sets, not a diagonalization over those sets. -/
theorem one_slot_is_uniform_on_all_borel_subsets {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (ι κ : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (e : ℕ → E4 → ℝ)
    (w : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4) (Kwin : Set E4)
    (z : E4) (r : ℝ) (N : ℕ) (stage : ℕ → NativeCoulombStage X)
    (g : ℕ → ℕ) (start : ℕ) (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (hs : ∀ n, 0 < s n) (he : ∀ n, Integrable (e n) (volume : Measure E4))
    (he₀ : ∀ n x, 0 ≤ e n x) (hr : 0 < r)
    (hK : Metric.closedBall z r ⊆ Kwin)
    (hphys : ∀ n (B : Set E4), MeasurableSet B → B ⊆ Kwin →
      (w n : Measure E4) B = ((volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (ι n) x))) ((fun y : E4 => Y n + s n • y) '' B))
    (hDelay : ∀ n, N ≤ g (start+n))
    (hL : NativeCoulombLimitOf (Metric.ball (0 : E4) (3/16))
      (Metric.closedBall 0 (1/8)) b (fun n => stage (g (start+n)-N)) L)
    (hInt : ∀ n, Integrable (stage n).e (volume : Measure E4))
    (hNonneg : ∀ n x, 0 ≤ (stage n).e x)
    (hChange : ∀ n (B : Set E4), MeasurableSet B →
      (∫ x in B, (stage n).e x) =
        ∫ x in (fun y : E4 => (Y (κ (n+N)) + s (κ (n+N)) • z) +
          (s (κ (n+N)) * r) • y) '' B, e (ι (κ (n+N))) x)
    (hRead : ∀ B : Set E4, MeasurableSet B → B ⊆ Metric.ball z (r/8) →
      (Λ : Measure E4) B = chartEnergy b L z r B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : Set E4, MeasurableSet B → B ⊆ Metric.ball z (r/8) →
      |((w (κ (g n)) : Measure E4) B).toReal - ((Λ : Measure E4) B).toReal| ≤ ε := by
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
  obtain ⟨νres,_,_,_,_,_,_,hUniform,_,_,hLocal⟩ :=
    d200_assemble {z} (fun _ => Cpt) Cpt P hC.measurableSet
      (fun _ => T) (fun _ => f) (fun n => (a n : Measure E4)) (fun _ => ef)
      (fun _ => ENNReal.ofReal (∫ x in T ⁻¹' Cpt, f x))
      (fun _ _ => ⟨hC.measurableSet,Set.Subset.rfl⟩) hPair (by simp)
      (fun _ _ => hT) (fun _ _ => hPre)
      (fun _ _ => ⟨hSq,fun x => d200_square_nonneg _⟩)
      (fun _ _ n => ⟨(hInt _).integrableOn,hNonneg _⟩)
      (fun _ _ => hEq) (fun _ _ => rfl) (fun _ _ => hAbs)
  have hSmall : ∀ᶠ n in atTop, (∫ x in P, ‖ef n x - f x‖) < ε :=
    hAbs.eventually (gt_mem_nhds hε)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hSmall
  filter_upwards [eventually_ge_atTop (start+n₀)] with n hn
  intro B hB hSub
  have hBC : B ⊆ Cpt := hSub.trans Metric.ball_subset_closedBall
  have hν : νres B = (Λ : Measure E4) B :=
    (hLocal z (by simp) B hB hBC).trans (hRead B hB hSub).symm
  have hE := hUniform (n-start) B hB
  rw [Set.inter_eq_left.mpr hBC,hν,Finset.sum_singleton,Real.norm_eq_abs] at hE
  have he' := hE.trans (hn₀ (n-start) (by omega)).le
  change |((w (κ (g (start + (n-start)))) : Measure E4) B).toReal - ((Λ : Measure E4) B).toReal| ≤ ε at he'
  rw [Nat.add_sub_of_le (by omega : start ≤ n)] at he'
  exact he'

/-- A physical atom cannot be hidden in a chart whose limit is a squared
    curvature density, even if the chart was only used on part of its core. -/
theorem chart_energy_has_zero_singleton {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit (Metric.closedBall (0 : E4) (3/16)) m)
    (z : E4) (r : ℝ) (hr : 0 < r) (x : E4) :
    chartEnergy b L z r {x} = 0 := by
  let T := d200_affine z r hr
  have hImg : (fun y : E4 => z + r • y) ⁻¹' ({x} : Set E4) = {T.symm x} := by
    ext y
    change T y = x ↔ y = T.symm x
    constructor
    · intro h
      exact (T.symm_apply_apply y).symm.trans (congrArg T.symm h)
    · intro h
      exact (congrArg T h).trans (T.apply_symm_apply x)
  have hzero : (volume : Measure E4).restrict ({T.symm x} : Set E4) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  rw [chartEnergy,hImg,hzero,integral_zero_measure,ENNReal.ofReal_zero]

theorem every_test_reads_the_actual_finite_prefix
    (μ₀ : Measure E4) (cell : ℕ → Set E4) (hC : ∀ i, MeasurableSet (cell i))
    (hPair : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (n : ℕ) (W : Set E4) (hW : MeasurableSet W) :
    μ₀ (W ∩ firstHitPrefix cell n) = ∑ i ∈ Finset.range n, μ₀ (W ∩ cell i) := by
  have hDis : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i => W ∩ cell i) := by
    intro i _ j _ hij
    exact (hPair hij).mono Set.inter_subset_right Set.inter_subset_right
  have hE : W ∩ firstHitPrefix cell n = ⋃ i ∈ Finset.range n, W ∩ cell i := by
    ext x
    simp only [firstHitPrefix,Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨hx,i,hi,hy⟩
      exact ⟨i,hi,hx,hy⟩
    · rintro ⟨i,hi,hx,hy⟩
      exact ⟨hx,i,hi,hy⟩
  rw [hE,measure_biUnion_finset hDis (fun i _ => hW.inter (hC i))]

/-- Finite induction combines the time thresholds *outside* the Borel quantifier.
    The empty prefix requires no choice of a focal point. -/
theorem the_shared_physical_time_controls_each_fixed_prefix
    (a : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (cell : ℕ → Set E4) (hC : ∀ i, MeasurableSet (cell i))
    (hPair : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (g N start : ℕ → ℕ) (hDelay : ∀ i n, N i ≤ g (start i+n))
    (hOne : ∀ i (ε : ℝ), 0 < ε → ∀ᶠ m in atTop,
      ∀ W : Set E4, MeasurableSet W →
        |((a m : Measure E4) (W ∩ cell i)).toReal -
          ((Λ : Measure E4) (W ∩ cell i)).toReal| ≤ ε)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      (∀ i < n, start i ≤ m ∧ N i ≤ g m) ∧
      ∀ W : Set E4, MeasurableSet W →
        |((a m : Measure E4) (W ∩ firstHitPrefix cell n)).toReal -
          ((Λ : Measure E4) (W ∩ firstHitPrefix cell n)).toReal| ≤ ε := by
  classical
  have hStep (μ₀ : FiniteMeasure E4) (i : ℕ) (W : Set E4) (hW : MeasurableSet W) :
      ((μ₀ : Measure E4) (W ∩ firstHitPrefix cell (i+1))).toReal =
        ((μ₀ : Measure E4) (W ∩ firstHitPrefix cell i)).toReal +
          ((μ₀ : Measure E4) (W ∩ cell i)).toReal := by
    rw [every_test_reads_the_actual_finite_prefix (μ₀ : Measure E4) cell hC hPair (i+1) W hW,
      Finset.sum_range_succ,
      ← every_test_reads_the_actual_finite_prefix (μ₀ : Measure E4) cell hC hPair i W hW,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  induction n generalizing ε with
  | zero =>
    filter_upwards with m
    refine ⟨fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩
    intro W hW
    simpa [firstHitPrefix] using hε.le
  | succ n ih =>
    filter_upwards [ih (ε/2) (half_pos hε),hOne n (ε/2) (half_pos hε),
      eventually_ge_atTop (start n)] with m hm hOneM hstart
    refine ⟨?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|heq
      · exact hm.1 i hi'
      · subst i
        have h := hDelay n (m-start n)
        rw [Nat.add_sub_of_le hstart] at h
        exact ⟨hstart,h⟩
    intro W hW
    rw [hStep (a m) n W hW,hStep Λ n W hW]
    have h₁ := abs_le.mp (hm.2 W hW)
    have h₂ := abs_le.mp (hOneM W hW)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Use the given d and tolerance; neither the cut radii nor d must be increasing. -/
theorem a_strict_physical_cutoff_works_for_all_later_times
    (p : ℕ → ℕ → Prop) (hp : ∀ k, ∀ᶠ m in atTop, p k m) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k m, τ k ≤ m → p k m := by
  choose b hb using fun k => eventually_atTop.1 (hp k)
  let τ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (b 0)
    (fun k prev => max (prev+1) (b (k+1)))
  refine ⟨τ,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro k
    change τ k < max (τ k + 1) (b (k+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · intro k m hm
    apply hb k m
    refine le_trans ?_ hm
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right (τ k + 1) (b (k+1))

theorem the_measured_prefix_and_the_limit_have_one_error_budget
    (Λ : FiniteMeasure E4) (R : Set E4) (T : Finset E4)
    (ρ : ℕ → ℝ) (k : ℕ) (hρ : 0 < ρ k)
    (cell : ℕ → Set E4) (hC : ∀ i, MeasurableSet (cell i))
    (hPair : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (n : ℕ) (W : Set E4) (hW : MeasurableSet W)
    (u : ℕ → ℝ≥0∞) (hU : ∀ i, (Λ : Measure E4) (W ∩ cell i) = u i)
    (hTail : (∑ i ∈ Finset.range n, u i) ≤ (Λ : Measure E4) (W ∩ R) ∧
      (Λ : Measure E4) (W ∩ R) ≤ (∑ i ∈ Finset.range n, u i) +
        (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k))
    (p : ℝ) (hp : |p - ((Λ : Measure E4) (W ∩ firstHitPrefix cell n)).toReal| ≤ ρ k) :
    |p - ((Λ : Measure E4) (W ∩ R)).toReal| ≤ physicalPrefixError T ρ k := by
  have hSum : (Λ : Measure E4) (W ∩ firstHitPrefix cell n) = ∑ i ∈ Finset.range n, u i := by
    rw [every_test_reads_the_actual_finite_prefix (Λ : Measure E4) cell hC hPair n W hW]
    exact Finset.sum_congr rfl (fun i _ => hU i)
  rw [← hSum] at hTail
  have hLo := ENNReal.toReal_mono (measure_ne_top _ _) hTail.1
  have hNe : (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k) ≠ ⊤ := by finiteness
  have hHi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,hNe⟩) hTail.2
  rw [ENNReal.toReal_add (measure_ne_top _ _) hNe,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal hρ.le] at hHi
  have hNN : 0 ≤ (T.card : ℝ) * ρ k := by positivity
  have hAbs := abs_le.mp hp
  unfold physicalPrefixError
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def ExactJointPhysicalFirstHitPrefix : Prop :=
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
              (T.card : ℝ≥0∞) * ENNReal.ofReal (ρ k)) ∧
          (∀ x ∈ R, (Λ : Measure E4) {x} = 0) ∧
          (∀ x, x ∈ T ↔ x ∈ band ∧ 0 < (Λ : Measure E4) {x}) ∧
          let initialCells := firstHitPrefix cell
          let mass := fun m (B : Set E4) => (w (κ (g m)) : Measure E4) B
          let phys := fun m (B : Set E4) =>
            observed (ι (κ (g m))) (aff (κ (g m)) '' B)
          let kept := fun k (W : Set E4) => W ∩ initialCells (d k)
          (∀ n (ε₀ : ℝ), 0 < ε₀ → ∀ᶠ m in atTop,
            (∀ i < n, start i ≤ m ∧ N i ≤ g m) ∧
            ∀ W : Set E4, MeasurableSet W →
              |(mass m (W ∩ initialCells n)).toReal -
                ((Λ : Measure E4) (W ∩ initialCells n)).toReal| ≤ ε₀) ∧
          ∃ τ : ℕ → ℕ, StrictMono τ ∧
            ∀ k m, τ k ≤ m →
              (∀ i < d k, start i ≤ m ∧ N i ≤ g m) ∧
              ∀ W : Set E4, MeasurableSet W →
                (mass m (kept k W) = phys m (kept k W)) ∧
                |(mass m (kept k W)).toReal -
                  ((Λ : Measure E4) (W ∩ R)).toReal| ≤ physicalPrefixError T ρ k

theorem the_original_physical_prefix_has_one_threshold_for_every_borel_test :
    ExactJointPhysicalFirstHitPrefix := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,hAtlas⟩ :=
    the_original_countable_first_hit_cells_recover_all_borel_energy m b
  refine ⟨X,tr,ε,δ,E,Q,C₃,C₆,Csec,CH₁,hTrace,hClosed,hComplete,
    hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hCH,?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s total η ρ D d₀ F₀ ξ₀ observed
    c band Kwin std norm aff raw hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
    hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hι htotal hη hBound hPos hρ hρlim
  obtain ⟨w,κ,Λ,T,cut,oldRad,old,centers,rad,parent,delay,level,z,r,hκ,hικ,hRow,hLim,
    hSupp,hTotal,hηBand,hPhysical,hT,hLev,hSplit,hError,hExhaust,hOriginal,hBij,hChart,
    hRefine,hCaps,N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex,hClock,hMass,hCases,
    hRead,hCells,hPair,hCover,hSeries,hBand,d,hd,hTail⟩ :=
    @hAtlas ν ell hν K₀ O U x₀ g₀ A J e M α ι Y s total η ρ
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hgDeck
      hWeak hDeck he heNonneg hM hSource hα hαε hY hs hsPos hι htotal hη hBound hPos hρ hρlim
  refine ⟨w,κ,Λ,T,cut,oldRad,old,centers,rad,parent,delay,level,z,r,hκ,hικ,hRow,hLim,
    hSupp,hTotal,hηBand,hPhysical,hT,hLev,hSplit,hError,hExhaust,hOriginal,hBij,hChart,
    hRefine,hCaps,N,order,stage,v,Ain,g,start,L,C,startH,H,DH,hSlot,hIndex,hClock,hMass,
    hCases,?_⟩
  let R := band \ (T : Set E4)
  let pointMass := ∑ x ∈ T, (Λ : Measure E4) {x}
  intro cell readE
  have hNull (x : E4) (hx : x ∈ R) : (Λ : Measure E4) {x} = 0 := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, cell i by rw [hCover]; exact hx)
    have hb : ({x} : Set E4) ⊆ Metric.ball (z i) (r i/8) :=
      Set.singleton_subset_iff.mpr ((hCells i).2.2 hi)
    exact (hRead i {x} (measurableSet_singleton x) hb).1.trans
      (chart_energy_has_zero_singleton b (L i) (z i) (r i) (hChart i).2.1 x)
  have hActual (x : E4) : x ∈ T ↔ x ∈ band ∧ 0 < (Λ : Measure E4) {x} := by
    constructor
    · intro hx
      obtain ⟨hBandx,hαx⟩ := (hT x).1 hx
      exact ⟨hBandx,(ENNReal.ofReal_pos.mpr hα).trans_le hαx⟩
    · rintro ⟨hx,hpos⟩
      by_contra hn
      exact hpos.ne' (hNull x ⟨hx,hn⟩)
  refine ⟨hRead,hCells,hPair,hCover,hSeries,hBand,d,hd,hTail,hNull,hActual,?_⟩
  intro initialCells mass phys kept
  obtain ⟨hg,hDelay,hLL,_⟩ := hClock
  let a := fun m => w (κ (g m))
  have hOne (i : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
      ∀ᶠ j in atTop, ∀ W : Set E4, MeasurableSet W →
        |((a j : Measure E4) (W ∩ cell i)).toReal -
          ((Λ : Measure E4) (W ∩ cell i)).toReal| ≤ ε₀ := by
    obtain ⟨_,_,_,hScale,hChange,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hInt,_⟩ := hSlot i
    obtain ⟨_,hr,_,_,hK,_⟩ := hChart i
    have hn (n : ℕ) (x : E4) : 0 ≤ (stage i n).e x := by
      rw [(hScale n).2.1]
      exact mul_nonneg (by positivity) (heNonneg _ _)
    have hh := one_slot_is_uniform_on_all_borel_subsets b ι κ Y s e w Λ Kwin
      (z i) (r i) (N i) (stage i) g (start i) (L i)
      hsPos (fun n => (he n).1) heNonneg hr (hK.trans interior_subset)
      (fun n V hV hVK => (hPhysical n V hV hVK).2)
      (hDelay i) (hLL i) (fun n => (hInt n).1) hn hChange
      (fun B hB hSub => (hRead i B hB hSub).1) ε₀ hε₀
    filter_upwards [hh] with j hj
    intro W hW
    exact hj (W ∩ cell i) (hW.inter (hCells i).1)
      (Set.inter_subset_right.trans (hCells i).2.2)
  have hMeasured := the_shared_physical_time_controls_each_fixed_prefix a Λ cell
    (fun i => (hCells i).1) hPair g N start hDelay hOne
  refine ⟨hMeasured,?_⟩
  let p := fun k j =>
    (∀ i < d k, start i ≤ j ∧ N i ≤ g j) ∧
      ∀ W : Set E4, MeasurableSet W →
        |(mass j (kept k W)).toReal - ((Λ : Measure E4) (kept k W)).toReal| ≤ ρ k
  obtain ⟨τ,hMono,hLater⟩ := a_strict_physical_cutoff_works_for_all_later_times p
    (fun k => hMeasured (d k) (ρ k) (hρ k))
  refine ⟨τ,hMono,?_⟩
  intro k j hj
  refine ⟨(hLater k j hj).1,?_⟩
  intro W hW
  have hK : kept k W ⊆ Kwin := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨_,hx'⟩ := Set.mem_iUnion.mp hi
    have hrad := (hChart i).2.1
    have hcore := (hCells i).2.2 hx'
    have hball : x ∈ Metric.closedBall (z i) (r i) :=
      (Metric.closedBall_subset_closedBall (by linarith : r i/8 ≤ r i))
        (Metric.ball_subset_closedBall hcore)
    exact interior_subset ((hChart i).2.2.2.2.1 hball)
  have hV : MeasurableSet (kept k W) :=
    hW.inter (MeasurableSet.biUnion (Finset.range (d k)).countable_toSet
      (fun i _ => (hCells i).1))
  refine ⟨(hPhysical (κ (g j)) (kept k W) hV hK).2,?_⟩
  exact the_measured_prefix_and_the_limit_have_one_error_budget Λ R T ρ k (hρ k)
    cell (fun i => (hCells i).1) hPair (d k) W hW (readE W) (hSeries W hW).1
    (hTail k (d k) le_rfl W hW) _ ((hLater k j hj).2 W hW)

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``one_slot_is_uniform_on_all_borel_subsets
  let some (.thmInfo info) := env.find? decl | throwError "B2955 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``d200_coordinate_square_integrable, 3),
    (``d200_affine_embedding, 3),
    (``d200_push_apply, 8),
    (``d200_density_apply, 6),
    (``d200_assemble, 20),
    (``d200_square_nonneg, 1)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2955 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2955_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2955 unexpected axioms {decl} {axs}"
  logInfo m!"B2955_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_shared_physical_time_controls_each_fixed_prefix
  let some (.thmInfo info) := env.find? decl | throwError "B2955 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``every_test_reads_the_actual_finite_prefix, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2955 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2955_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2955 unexpected axioms {decl} {axs}"
  logInfo m!"B2955_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_measured_prefix_and_the_limit_have_one_error_budget
  let some (.thmInfo info) := env.find? decl | throwError "B2955 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``every_test_reads_the_actual_finite_prefix, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2955 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2955_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2955 unexpected axioms {decl} {axs}"
  logInfo m!"B2955_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_physical_prefix_has_one_threshold_for_every_borel_test
  let some (.thmInfo info) := env.find? decl | throwError "B2955 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalCountableFirstHitsRecoverTheSameGaugeEnergy.the_original_countable_first_hit_cells_recover_all_borel_energy, 2),
    (``chart_energy_has_zero_singleton, 7),
    (``one_slot_is_uniform_on_all_borel_subsets, 32),
    (``the_shared_physical_time_controls_each_fixed_prefix, 10),
    (``a_strict_physical_cutoff_works_for_all_later_times, 2),
    (``the_measured_prefix_and_the_limit_have_one_error_budget, 17)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2955 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2955_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2955 unexpected axioms {decl} {axs}"
  logInfo m!"B2955_STD3 {decl} {axs}"

#print axioms the_original_physical_prefix_has_one_threshold_for_every_borel_test
end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal
