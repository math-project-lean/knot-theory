import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages
import KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
import KnotHolonomy.ProofExecution20261113.OriginalCountableThresholdChildHasItsActualPositiveNativeChart
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904Scale B2904PhysicalChart B2904SamePhysicalChartRow)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

def B2907Transition {I : Type*} (z : I → E4) (i j : I) (x : E4) : E4 :=
  (8 : ℝ) • (z i - z j) + x

def B2907Overlap {I : Type*} (z : I → E4) (i j : I) : Set E4 :=
  Metric.ball 0 (1/8) ∩ (B2907Transition z i j) ⁻¹' Metric.ball 0 (1/8)

theorem the_actual_fixed_overlap_contains_a_distinct_native_neighbour
    (z : B2904Index → E4) (hCover : ∀ x : E4, ∃ j, x ∈ Metric.ball (z j) (1/64))
    (i : B2904Index) :
    ∃ (j : B2904Index) (x : E4) (η : ℝ), j ≠ i ∧ 0 < η ∧
      Metric.closedBall x η ⊆ B2907Overlap z i j := by
  let b : E4 := S4StereographicMetric.basis 0
  have hb : ‖b‖ = 1 := by simp [b, S4StereographicMetric.basis, PiLp.norm_single]
  let p : E4 := z i + (1/64 : ℝ) • b
  have hp : dist p (z i) = 1/64 := by
    rw [dist_eq_norm, show p - z i = (1/64 : ℝ) • b by dsimp [p]; abel, norm_smul, hb]
    norm_num
  obtain ⟨j, hj⟩ := hCover p
  have hji : j ≠ i := by
    intro h
    have he := Metric.mem_ball.1 (h ▸ hj)
    rw [hp] at he
    exact lt_irrefl _ he
  have hnear : ‖z j-z i‖ < 1/32 := by
    rw [← dist_eq_norm]
    have h₁ := dist_triangle (z j) p (z i)
    have h₂ := Metric.mem_ball.1 hj
    rw [dist_comm p (z j)] at h₂
    linarith
  let x : E4 := (4 : ℝ) • (z j-z i)
  have hx : x ∈ Metric.ball (0 : E4) (1/8) := by
    rw [Metric.mem_ball, dist_zero_right, show ‖x‖ = 4 * ‖z j-z i‖ by
      simp [x, norm_smul]]
    linarith
  have hT : B2907Transition z i j x = -x := by
    dsimp [B2907Transition, x]
    have hrev : z i - z j = -(z j - z i) := by abel
    have hcoef : -(8 : ℝ) + 4 = -(4 : ℝ) := by norm_num
    calc
      (8 : ℝ) • (z i - z j) + (4 : ℝ) • (z j - z i)
          = (-(8 : ℝ)) • (z j - z i) + (4 : ℝ) • (z j - z i) := by
              rw [hrev, smul_neg, neg_smul]
      _ = (-(4 : ℝ)) • (z j - z i) := by rw [← add_smul, hcoef]
      _ = -((4 : ℝ) • (z j - z i)) := neg_smul _ _
  have hx' : B2907Transition z i j x ∈ Metric.ball (0 : E4) (1/8) := by
    rw [Metric.mem_ball, dist_zero_right, hT, norm_neg]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hOpen : IsOpen (B2907Overlap z i j) := by
    have hc : Continuous (B2907Transition z i j) := continuous_const.add continuous_id
    exact Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hc)
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hOpen x ⟨hx,hx'⟩
  exact ⟨j,x,ε/2,hji,by positivity,(Metric.closedBall_subset_ball (by linarith)).trans hεsub⟩

theorem the_actual_equal_radius_translation_reads_one_physical_child_point
    (y : ℕ → E4) (ρ : ℕ → ℝ) {I : Type*} (z : I → E4) (n : ℕ) (i j : I) (x : E4) :
    B2904PhysicalChart y ρ (z j) n (B2907Transition z i j x) =
      B2904PhysicalChart y ρ (z i) n x := by
  unfold B2907Transition B2904PhysicalChart B2904Scale
  have hscale : (ρ n * (1/8 : ℝ)) * 8 = ρ n := by ring
  rw [smul_add, smul_smul, hscale, smul_sub]
  abel

private theorem native_abs_integral_restrict_tendsTo_zero
    (P S : Set E4) (hSP : S ⊆ P) (f : ℕ → E4 → ℝ) (g : E4 → ℝ)
    (hf : ∀ n, Integrable (f n) ((volume : Measure E4).restrict P))
    (hg : Integrable g ((volume : Measure E4).restrict P))
    (h : Tendsto (fun n => ∫ x in P, ‖f n x-g x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in S, ‖f n x-g x‖) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact integral_nonneg fun _ => norm_nonneg _
  · intro n
    exact integral_mono_measure (Measure.restrict_mono hSP le_rfl)
      (Eventually.of_forall fun _ => norm_nonneg _) (((hf n).sub hg).norm)

private theorem native_abs_integral_unique (ν : Measure E4)
    (f : ℕ → E4 → ℝ) (g k : E4 → ℝ)
    (hf : ∀ n, Integrable (f n) ν) (hg : Integrable g ν) (hk : Integrable k ν)
    (h1 : Tendsto (fun n => ∫ x, ‖f n x-g x‖ ∂ν) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ x, ‖f n x-k x‖ ∂ν) atTop (𝓝 0)) :
    g =ᵐ[ν] k := by
  have ht := h1.add h2
  rw [zero_add] at ht
  have hb (n : ℕ) :
      (∫ x, ‖g x-k x‖ ∂ν) ≤ (∫ x, ‖f n x-g x‖ ∂ν) + ∫ x, ‖f n x-k x‖ ∂ν := by
    have hgk : Integrable (fun x => ‖g x-k x‖) ν := (hg.sub hk).norm
    have hfg : Integrable (fun x => ‖f n x-g x‖) ν := ((hf n).sub hg).norm
    have hfk : Integrable (fun x => ‖f n x-k x‖) ν := ((hf n).sub hk).norm
    calc
      _ ≤ ∫ x, (‖f n x-g x‖ + ‖f n x-k x‖) ∂ν := by
        refine integral_mono hgk (hfg.add hfk) ?_
        intro x
        calc
          ‖g x-k x‖ = ‖(-(f n x-g x))+(f n x-k x)‖ := by congr 1; ring
          _ ≤ ‖-(f n x-g x)‖+‖f n x-k x‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      _ = _ := integral_add hfg hfk
  have hzero : (∫ x, ‖g x-k x‖ ∂ν) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb)
      (integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => norm_nonneg _) (hg.sub hk).norm).mp hzero] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem the_actual_aligned_protected_native_curvature_squares_agree
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (U : Set E4) (g : MetricField) (z : B2904Index → E4) (i j : B2904Index)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (absolute : ℕ → ℕ) (s₁ s₂ : ℕ → NativeCoulombStage X) (a₁ a₂ : ℕ → Fin 4 → X)
    (L₁ L₂ : NativeCoulombLimit B2904K m)
    (hl₁ : NativeCoulombLimitOf B2904O B2904P b s₁ L₁)
    (hl₂ : NativeCoulombLimitOf B2904O B2904P b s₂ L₂)
    (hr₁ : ∀ n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (absolute n) (s₁ n) (a₁ n))
    (hr₂ : ∀ n, B2904SamePhysicalChartRow U g (z j) A J e row y ρ (absolute n) (s₂ n) (a₂ n)) :
    (fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₁ x)) =ᵐ[
      (volume : Measure E4).restrict (B2907Overlap z i j)]
    fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₂ (B2907Transition z i j x)) := by
  let T := B2907Transition z i j
  let W := B2907Overlap z i j
  let W' := T '' W
  let ν : Measure E4 := volume.restrict W
  let ν' : Measure E4 := volume.restrict W'
  let g₁ := fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₁ x)
  let g₂ := fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₂ x)
  have hc : Continuous T := continuous_const.add continuous_id
  have hW : IsOpen W := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hc)
  have hWP : W ⊆ B2904P := Set.inter_subset_left.trans Metric.ball_subset_closedBall
  have hW'P : W' ⊆ B2904P := by
    rintro _ ⟨x,hx,rfl⟩
    exact Metric.ball_subset_closedBall hx.2
  have ht : (fun x : E4 => (8 : ℝ) • (z i-z j) + (1 : ℝ) • x) = T := by
    funext x
    simp [T, B2907Transition]
  obtain ⟨hEmb,_,hMap,hIntegral⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor
      ((8 : ℝ) • (z i-z j)) 1 W (by norm_num) hW.measurableSet
  rw [ht] at hEmb hMap hIntegral
  have hMap₁ : Measure.map T ν = ν' := by
    simpa only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] using hMap
  have hEq (n : ℕ) (x : E4) : (s₁ n).e x = (s₂ n).e (T x) := by
    rw [(hr₁ n).1.2, (hr₂ n).1.2]
    exact congrArg (fun q => (B2904Scale ρ (absolute n))^4 * e (row (absolute n)) q)
      (the_actual_equal_radius_translation_reads_one_physical_child_point y ρ z (absolute n) i j x).symm
  obtain ⟨_,_,_,_,_,_,_,hF₁,_,_,hAbs₁⟩ := hl₁
  obtain ⟨_,_,_,_,_,_,_,hF₂,_,_,hAbs₂⟩ := hl₂
  have hI₁ : Integrable g₁ ((volume : Measure E4).restrict B2904P) :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (hF₁ i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1/2 : ℝ)
  have hI₂ : Integrable g₂ ((volume : Measure E4).restrict B2904P) :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (hF₂ i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1/2 : ℝ)
  have hE₁ (n : ℕ) : Integrable (s₁ n).e ((volume : Measure E4).restrict B2904P) :=
    (hr₁ n).2.2.2.2.2.2.1.restrict
  have hE₂ (n : ℕ) : Integrable (s₂ n).e ((volume : Measure E4).restrict B2904P) :=
    (hr₂ n).2.2.2.2.2.2.1.restrict
  have hR₁ := native_abs_integral_restrict_tendsTo_zero B2904P W hWP
    (fun n => (s₁ n).e) g₁ hE₁ hI₁ hAbs₁
  have hR₂ := native_abs_integral_restrict_tendsTo_zero B2904P W' hW'P
    (fun n => (s₂ n).e) g₂ hE₂ hI₂ hAbs₂
  have hInt₂ := hI₂.mono_measure (Measure.restrict_mono hW'P (le_refl _))
  have hLim₂ : Tendsto (fun n => ∫ x, ‖(s₁ n).e x - g₂ (T x)‖ ∂ν) atTop (𝓝 0) := by
    convert hR₂ using 1
    funext n
    calc
      (∫ x, ‖(s₁ n).e x - g₂ (T x)‖ ∂ν) =
          ∫ x, ‖(s₂ n).e (T x) - g₂ (T x)‖ ∂ν :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (fun a : ℝ => ‖a-g₂ (T x)‖) (hEq n x))
      _ = ∫ x in W', ‖(s₂ n).e x-g₂ x‖ := by
        have hp := (((hE₂ n).mono_measure (Measure.restrict_mono hW'P (le_refl _))).sub hInt₂).norm
        simpa only [one_pow, inv_one, one_mul] using hIntegral (fun x => ‖(s₂ n).e x-g₂ x‖) hp
  exact native_abs_integral_unique ν (fun n => (s₁ n).e) g₁ (g₂ ∘ T)
    (fun n => (hE₁ n).mono_measure (Measure.restrict_mono hWP le_rfl))
    (hI₁.mono_measure (Measure.restrict_mono hWP le_rfl))
    (hEmb.integrable_map_iff.mp (hMap₁.symm ▸ hInt₂)) hR₁ hLim₂

example : ∀ (z : B2904Index → E4) (hCover : ∀ x : E4, ∃ j, x ∈ Metric.ball (z j) (1/64))
    (i : B2904Index),
    ∃ (j : B2904Index) (x : E4) (η : ℝ), j ≠ i ∧ 0 < η ∧
      Metric.closedBall x η ⊆ B2907Overlap z i j := @the_actual_fixed_overlap_contains_a_distinct_native_neighbour

#print axioms the_actual_fixed_overlap_contains_a_distinct_native_neighbour

example : ∀ (y : ℕ → E4) (ρ : ℕ → ℝ) {I : Type*} (z : I → E4) (n : ℕ) (i j : I) (x : E4),
    B2904PhysicalChart y ρ (z j) n (B2907Transition z i j x) =
      B2904PhysicalChart y ρ (z i) n x := @the_actual_equal_radius_translation_reads_one_physical_child_point

#print axioms the_actual_equal_radius_translation_reads_one_physical_child_point

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (U : Set E4) (g : MetricField) (z : B2904Index → E4) (i j : B2904Index)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (absolute : ℕ → ℕ) (s₁ s₂ : ℕ → NativeCoulombStage X) (a₁ a₂ : ℕ → Fin 4 → X)
    (L₁ L₂ : NativeCoulombLimit B2904K m)
    (hl₁ : NativeCoulombLimitOf B2904O B2904P b s₁ L₁)
    (hl₂ : NativeCoulombLimitOf B2904O B2904P b s₂ L₂)
    (hr₁ : ∀ n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (absolute n) (s₁ n) (a₁ n))
    (hr₂ : ∀ n, B2904SamePhysicalChartRow U g (z j) A J e row y ρ (absolute n) (s₂ n) (a₂ n)),
    (fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₁ x)) =ᵐ[
      (volume : Measure E4).restrict (B2907Overlap z i j)]
    fun x => coordinateTwoSquare (actualCommonLimitCurvature b L₂ (B2907Transition z i j x)) := @the_actual_aligned_protected_native_curvature_squares_agree

#print axioms the_actual_aligned_protected_native_curvature_squares_agree

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904Scale B2904PhysicalChart B2904SamePhysicalChartRow)

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStageBounds stageEnergy)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904BaseEnergy B2904LimitMass
    the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover
    the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit
    the_actual_countable_diagonal_preserves_the_selected_positive_window)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (μ Ball ClosedBall)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalPositivePlateauFitsTheActualInnerGoodBall (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalGoodCoverHasItsCommonPhysicalChartTail (the_actual_nested_affine_chart_keeps_its_own_energy)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

structure B2907OriginalChildChartData
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) where
  z : B2904Index → E4
  N : B2904Index → ℕ
  stage : B2904Index → ℕ → NativeCoulombStage X
  v : B2904Index → ℕ → GaugeSecondJet
  ain : B2904Index → ℕ → Fin 4 → X
  cover : ∀ x : E4, ∃ i : B2904Index, x ∈ Metric.ball (z i) (1/64)
  bounds : ∀ i, NativeCoulombStageBounds b B2904K E 8 Q C₃ C₆ Csec δ M (stage i)
  physical : ∀ i n, B2904SamePhysicalChartRow U g (z i) A J e row y ρ (n+N i) (stage i n) (ain i n)
  gauge : ∀ i n, weakMatrixSecond (v i n) ∧
    ((fun x : E4 => (v i n).1 x) =ᵐ[μ] fun x => ((stage i n).aGauge x : Matrix2))
  gaugeSource : ∀ i n, ∀ᵐ x ∂μ, ∀ k,
    (v i n).2.1 k x =
      ((stage i n).aGauge x : Matrix2) *
        matrixRead (B2904Scale ρ (n+N i) • A (row (n+N i)) k (B2904PhysicalChart y ρ (z i) (n+N i) x)) -
      matrixRead (((stage i n).a k).val.1 x) * ((stage i n).aGauge x : Matrix2)

theorem the_same_original_child_rows_keep_the_true_gauge_before_limit_selection
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (ε δ E Q C₃ C₆ Csec M : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (h : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M x₀ U g A J e row y ρ) :
    Nonempty (B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ) := by
  have hpos : 0 < (1/8 : ℝ) := by norm_num
  obtain ⟨_,z,N,_,_,s,v,a,f,_,_,_,_,hCover,hStage⟩ := h (1/8) hpos le_rfl
  have hCover' : ∀ x : E4, ∃ i : B2904Index, x ∈ Metric.ball (z i) (1/64) := by
    simpa only [show (1/8 : ℝ) / 8 = 1/64 by norm_num] using hCover
  refine ⟨⟨z,N,s,v,a,hCover',(fun i => (hStage i).1),?_,?_,?_⟩⟩
  · intro i n
    obtain ⟨_,_,_,hS,hq,_,hA,hJ,hF,_,_,_,hf,hEnergy,hGaugeMass,hChange⟩ := hStage i
    obtain ⟨hScale,he,hpos,hle,himg⟩ := hS n
    refine ⟨⟨hScale,he⟩,⟨hpos,hle,himg⟩,hq n,hA n,hJ n,hF n,?_,?_,?_⟩
    · exact he.symm ▸ (hEnergy n).1
    · calc
        (∫ x in B2904P, stageEnergy (s i n) x) = ∫ x in B2904P, f i n x :=
          integral_congr_ae (Eventually.of_forall (hf n))
        _ = ∫ x in B2904P, (s i n).e x :=
          (hGaugeMass n).trans ((congrArg (fun d : E4 → ℝ => ∫ x in B2904P, d x) he).symm)
    · intro W hW
      exact (congrArg (fun d : E4 → ℝ => ∫ x in W, d x) he).trans (hChange n W hW)
  · intro i n
    obtain ⟨_,_,_,_,_,_,_,_,_,hv,_⟩ := hStage i
    exact hv n
  · intro i n
    obtain ⟨_,_,_,_,_,_,hA,_,_,_,_,hV,_⟩ := hStage i
    filter_upwards [hV n, Filter.eventually_all.mpr (hA n)] with x hx hxa
    intro k
    exact (hx k).trans (congrArg (fun a : V => ((s i n).aGauge x : Matrix2) * matrixRead a -
      matrixRead (((s i n).a k).val.1 x) * ((s i n).aGauge x : Matrix2)) (hxa k))

theorem the_fixed_original_gauge_atlas_selects_its_positive_anchor_on_the_same_rows
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α) :
    ∃ C : Finset B2904Index, C.Nonempty ∧
      B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (i : B2904Index) (r q : ℕ → ℕ) (start : B2904Index → ℕ)
          (G : B2904Index → NativeCoulombLimit B2904K m),
          let abs := fun n => t (r (q n)) + C.sup d.N
          i ∈ C ∧ StrictMono r ∧ StrictMono q ∧ start i = 0 ∧
          (∀ j n, d.N j ≤ abs (start j+n)) ∧
          (∀ j, NativeCoulombLimitOf B2904O B2904P b
            (fun n => d.stage j (abs (start j+n) - d.N j)) (G j)) ∧
          α/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) := by
  classical
  have hradius : 0 < (1/8 : ℝ) := by norm_num
  have hcover : ∀ x : E4, ∃ i : B2904Index, x ∈ Metric.ball (d.z i) ((1/8 : ℝ)/8) := by
    simpa only [show (1/8 : ℝ)/8 = 1/64 by norm_num] using d.cover
  have hBaseI (n : ℕ) : Integrable (B2904BaseEnergy e row y ρ n) (volume : Measure E4) :=
    (the_actual_affine_quartic_mass_uses_its_own_image
      (e (row n)) (y n) (ρ n) (hρ n) (hI n)).1
  have hBaseNN (n : ℕ) (x : E4) : 0 ≤ B2904BaseEnergy e row y ρ n x :=
    mul_nonneg (pow_nonneg (hρ n).le 4) (hNN n (y n + ρ n • x))
  obtain ⟨C,hC,hCC,hRowBound⟩ :=
    the_actual_child_protected_mass_is_bounded_by_one_fixed_finite_chart_cover
      d.z (1/8) hradius hcover (B2904BaseEnergy e row y ρ) α hα hBaseI hBaseNN hMass
  let T := C.sup d.N
  have hSum (n : ℕ) : α ≤ ∑ i ∈ C, ∫ x in B2904P, (d.stage i (n+(T-d.N i))).e x := by
    refine (hRowBound (n+T)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have hAligned : n + (T - d.N i) + d.N i = n+T := by
      rw [Nat.add_assoc, Nat.sub_add_cancel (Finset.le_sup hi)]
    have he := (d.physical i (n+(T-d.N i))).1.2
    rw [hAligned] at he
    have hn := the_actual_nested_affine_chart_keeps_its_own_energy
      (y (n+T)) (d.z i) (ρ (n+T)) (1/8) (e (row (n+T))) (hρ (n+T)) hradius (hI (n+T))
    exact le_of_eq (((hn.2.2.2 B2904P Metric.isClosed_closedBall.measurableSet).1).symm.trans
      (congrArg (fun a : E4 → ℝ => ∫ x in B2904P, a x) he).symm)
  have hStageI (i : B2904Index) (n : ℕ) : Integrable (d.stage i n).e (volume : Measure E4) :=
    (d.physical i n).2.2.2.2.2.2.1
  refine ⟨C,hC,?_,?_⟩
  · simpa only [show (1/8 : ℝ)/8 = 1/64 by norm_num] using hCC
  intro t ht
  obtain ⟨r,L,i,hr,hL,hLower,hPos,hOften,_⟩ :=
    the_fixed_aligned_original_atlas_has_its_actual_positive_common_native_limit b X tr
      δ E Q C₃ C₆ Csec M α hTrace hδ hE hQ hC₃ hC₆ hCsec hM hα C hC d.N d.stage
      d.bounds hStageI hSum t ht
  obtain ⟨q,start,G,hq,hStart,_,hN,hGL,hLo,hPo,_,_⟩ :=
    the_actual_countable_diagonal_preserves_the_selected_positive_window b X tr
      δ E Q C₃ C₆ Csec M α hTrace hδ hE hQ hC₃ hC₆ hCsec hM C d.N d.stage d.bounds i
      (L i) (t ∘ r) (ht.comp hr) (hL i) hLower hPos hOften
  exact ⟨i.val,r,q,start,G,i.property,hr,hq,hStart,hN,hGL,hLo,hPo⟩

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (ε δ E Q C₃ C₆ Csec M : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (h : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M x₀ U g A J e row y ρ),
    Nonempty (B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ) := @the_same_original_child_rows_keep_the_true_gauge_before_limit_selection

#print axioms the_same_original_child_rows_keep_the_true_gauge_before_limit_selection

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ E Q C₃ C₆ Csec M α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α),
    ∃ C : Finset B2904Index, C.Nonempty ∧
      B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (i : B2904Index) (r q : ℕ → ℕ) (start : B2904Index → ℕ)
          (G : B2904Index → NativeCoulombLimit B2904K m),
          let abs := fun n => t (r (q n)) + C.sup d.N
          i ∈ C ∧ StrictMono r ∧ StrictMono q ∧ start i = 0 ∧
          (∀ j n, d.N j ≤ abs (start j+n)) ∧
          (∀ j, NativeCoulombLimitOf B2904O B2904P b
            (fun n => d.stage j (abs (start j+n) - d.N j)) (G j)) ∧
          α/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) := @the_fixed_original_gauge_atlas_selects_its_positive_anchor_on_the_same_rows

#print axioms the_fixed_original_gauge_atlas_selects_its_positive_anchor_on_the_same_rows

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904PhysicalChart)
open OriginalH1GaugeHasItsActualWeakSecondJet (weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets
  (actualAtlasCoordinateTransition the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open private nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

private theorem native_equal_radius_affine_transition {I : Type*} (z : I → E4) (i j : I) :
    actualAtlasCoordinateTransition z (fun _ => 1/8) i j = B2907Transition z i j := by
  funext x
  have hr : 0 < (1/8 : ℝ) := by norm_num
  have ht := ((the_actual_affine_charts_identify_their_common_point (z i) (z j)
    (1/8) (1/8) hr hr).2.2.1 x).2
  change actualAtlasCoordinateTransition z (fun _ => 1/8) i j x =
    (1/8 : ℝ)⁻¹ • (z i-z j) + ((1/8 : ℝ)/(1/8)) • x at ht
  rw [ht]
  norm_num [B2907Transition]

def B2907AbsoluteStage {I : Type*} {X : Submodule ℝ (Jet 2)} (N : I → ℕ) (g : ℕ → ℕ)
    (s : I → ℕ → NativeCoulombStage X) (i : I) (n : ℕ) : NativeCoulombStage X :=
  s i (g n - N i)

def B2907Gauge {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (stage : I → ℕ → NativeCoulombStage X)
    (ij : I × I) (n : ℕ) : E4 → Matrix2 :=
  overlapGaugeValue (stage ij.1 n).aGauge ((stage ij.2 n).aGauge ∘ B2907Transition z ij.1 ij.2)

def B2907Value {I : Type*} {X : Submodule ℝ (Jet 2)}
    (s : I → ℕ → NativeCoulombStage X) (i : I) (n : ℕ) (k : Fin 4) (x : E4) : V :=
  (((s i n).a k).val.1 : E4 → V) x

def B2907Jet {I : Type*} {X : Submodule ℝ (Jet 2)}
    (s : I → ℕ → NativeCoulombStage X) (i : I) (n : ℕ) (l k : Fin 4) (x : E4) : V :=
  (((s i n).a k).val.2 l : E4 → V) x

def B2907First {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (s : I → ℕ → NativeCoulombStage X)
    (ij : I × I) (n : ℕ) : Fin 4 → E4 → Matrix2 :=
  overlapRelativeRow (B2907Gauge z s ij n) (B2907Value s ij.1 n)
    (fun k => B2907Value s ij.2 n k ∘ B2907Transition z ij.1 ij.2)

def B2907Second {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (s : I → ℕ → NativeCoulombStage X)
    (ij : I × I) (n : ℕ) : Fin 4 → Fin 4 → E4 → Matrix2 :=
  overlapRelativeSecondRow (B2907Gauge z s ij n) (B2907Value s ij.1 n)
    (fun k => B2907Value s ij.2 n k ∘ B2907Transition z ij.1 ij.2)
    (B2907Jet s ij.1 n) (fun l k => B2907Jet s ij.2 n l k ∘ B2907Transition z ij.1 ij.2)

def B2907ActualOverlapJetBound {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (stage : I → ℕ → NativeCoulombStage X) (ij : I × I) (C : ℝ) (n : ℕ) : Prop :=
  let W := B2907Overlap z ij.1 ij.2
  let ν := (volume : Measure E4).restrict W
  let h := B2907Gauge z stage ij n
  let D := B2907First z stage ij n
  let Q := B2907Second z stage ij n
  MatrixOverlapJet W h D Q ∧ (eLpNorm h 6 ν).toReal ≤ C ∧
    (∀ k, (eLpNorm (D k) 6 ν).toReal ≤ C) ∧
    ∀ l k, (eLpNorm (Q l k) 6 ν).toReal ≤ C

theorem the_same_absolute_child_pair_supplies_its_actual_coulomb_overlap_W26
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hρ : ∀ n, 0 < ρ n)
    (absolute : ℕ → ℕ) (start : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (start i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (start i+n)-d.N i)) (G i))
    (ij : B2904Index × B2904Index) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      B2907ActualOverlapJetBound d.z (B2907AbsoluteStage d.N absolute d.stage) ij C n := by
  let pick : Fin 2 → B2904Index := fun k => if k=0 then ij.1 else ij.2
  let bound := max (start ij.1) (start ij.2)
  let stage := B2907AbsoluteStage d.N absolute d.stage
  have hstart (k : Fin 2) : start (pick k) ≤ bound := by
    by_cases h : k=0
    · simpa [pick,h,bound] using (le_max_left (start ij.1) (start ij.2))
    · simpa [pick,h,bound] using (le_max_right (start ij.1) (start ij.2))
  let sh (i : Fin 2) (n : ℕ) := bound-start (pick i)+n
  have hsh (i : Fin 2) (n : ℕ) : start (pick i)+sh i n = bound+n := by
    have h := hstart i
    dsimp [sh]
    omega
  have hmono (i : Fin 2) : StrictMono (sh i) := by
    intro m n h
    exact Nat.add_lt_add_left h _
  let L (i : Fin 2) : NativeCoulombLimit B2904K m :=
    ⟨(G (pick i)).reps ∘ sh i, (G (pick i)).value, (G (pick i)).jet⟩
  have hlim (i : Fin 2) : NativeCoulombLimitOf B2904O B2904P b
      (fun n => stage (pick i) (bound+n)) (L i) := by
    simpa only [Function.comp_def, hsh, stage, B2907AbsoluteStage, L] using
      nativeLimit_subsequence (hL (pick i)) (hmono i)
  let gauge (i : Fin 2) (n : ℕ) := d.v (pick i) (absolute (bound+n)-d.N (pick i))
  have hAbs (i : Fin 2) (n : ℕ) : absolute (bound+n)-d.N (pick i)+d.N (pick i) = absolute (bound+n) := by
    have h := hN (pick i) (sh i n)
    rw [hsh] at h
    exact Nat.sub_add_cancel h
  have hW16 (n : ℕ) (i : Fin 2) :
      ‖(stage (pick i) (bound+n)).a₄‖ ≤ δ ∧
      SamePhysicalLocalW16 b (stage (pick i) (bound+n)).a (stage (pick i) (bound+n)).a₄
        (stage (pick i) (bound+n)).d E 8 Q C₃ C₆ Csec M := by
    have h := (d.bounds (pick i)).2.2.2.2 (absolute (bound+n)-d.N (pick i))
    exact ⟨h.2.1,h.2.2.1⟩
  have hG (n : ℕ) (i : Fin 2) : weakMatrixSecond (gauge i n) ∧
      ((fun x => (gauge i n).1 x) =ᵐ[μ] fun x => ((stage (pick i) (bound+n)).aGauge x : Matrix2)) :=
    d.gauge (pick i) (absolute (bound+n)-d.N (pick i))
  let ψ (n : ℕ) (i : Fin 2) := B2904PhysicalChart y ρ (d.z (pick i)) (absolute (bound+n))
  have hSource (n : ℕ) (i : Fin 2) : ∀ᵐ x ∂μ, ∀ k,
      (gauge i n).2.1 k x =
        ((stage (pick i) (bound+n)).aGauge x : Matrix2) *
          matrixRead ((ρ (absolute (bound+n))*(1/8)) • A (row (absolute (bound+n))) k (ψ n i x)) -
        matrixRead (((stage (pick i) (bound+n)).a k).val.1 x) *
          ((stage (pick i) (bound+n)).aGauge x : Matrix2) := by
    have h := d.gaugeSource (pick i) (absolute (bound+n)-d.N (pick i))
    rw [hAbs] at h
    exact h
  obtain ⟨_,_,_,_,C,hC,hBounds⟩ :=
    the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets
      (Fin 2) (d.z ∘ pick) (fun _ => 1/8)
      (fun n => y (absolute (bound+n))) (fun n => ρ (absolute (bound+n)))
      (fun n => row (absolute (bound+n))) A m b X
      (fun _ => by norm_num) (fun n => hρ _) (fun i n => stage (pick i) (bound+n))
      L gauge E 8 Q C₃ C₆ Csec δ M
      (le_trans (norm_nonneg _) (hW16 0 0).1) hQ hC₃ hC₆ hW16 hlim hG hSource
  refine ⟨C,hC, eventually_atTop.2 ⟨bound,?_⟩⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hR : (1/8 : ℝ)/(1/8) = 1 := by norm_num
  have hp0 : pick 0 = ij.1 := by simp [pick]
  have hp1 : pick 1 = ij.2 := by simp [pick]
  have hSameTransition : B2907Transition (d.z ∘ pick) 0 1 = B2907Transition d.z ij.1 ij.2 := by
    funext x
    simp only [B2907Transition, Function.comp_apply, hp0, hp1]
  have hCanonicalTransition :
      actualAtlasCoordinateTransition (d.z ∘ pick) (fun _ => 1/8) 0 1 =
        B2907Transition d.z ij.1 ij.2 :=
    (native_equal_radius_affine_transition (d.z ∘ pick) (0 : Fin 2) 1).trans hSameTransition
  let n := bound+k
  let T := B2907Transition d.z ij.1 ij.2
  have hVL : B2907Value stage ij.1 n = (fun l (x : E4) => ((stage ij.1 n).a l).val.1 x) := rfl
  have hVR : (fun l => B2907Value stage ij.2 n l ∘ T) =
      (fun l (x : E4) => ((stage ij.2 n).a l).val.1 (T x)) := rfl
  have hJL : B2907Jet stage ij.1 n =
      (fun l k (x : E4) => ((stage ij.1 n).a k).val.2 l x) := rfl
  have hJR : (fun l k => B2907Jet stage ij.2 n l k ∘ T) =
      (fun l k (x : E4) => ((stage ij.2 n).a k).val.2 l (T x)) := rfl
  have hNative := hBounds k 0 1
  simp only [overlapRelativeW26, hCanonicalTransition, hR, one_smul, one_pow,
    Function.comp_apply, hp0, hp1] at hNative
  change B2907ActualOverlapJetBound d.z stage ij C n
  unfold B2907ActualOverlapJetBound
  dsimp only [B2907Overlap, B2907Gauge, B2907First, B2907Second, MatrixOverlapJet]
  rw [hVL, hVR, hJL, hJR]
  exact hNative

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hρ : ∀ n, 0 < ρ n)
    (absolute : ℕ → ℕ) (start : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (start i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (start i+n)-d.N i)) (G i))
    (ij : B2904Index × B2904Index),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      B2907ActualOverlapJetBound d.z (B2907AbsoluteStage d.N absolute d.stage) ij C n := @the_same_absolute_child_pair_supplies_its_actual_coulomb_overlap_W26

#print axioms the_same_absolute_child_pair_supplies_its_actual_coulomb_overlap_W26

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904PhysicalChart B2904SamePhysicalChartRow B2904BaseEnergy B2904LimitMass)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open private nativeLimit_subsequence from KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf the_actual_open_overlap_has_its_own_compact_exhaustion)
open OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
  (the_actual_countable_coulomb_atlas_has_its_same_global_cocycle)
open OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages
  (the_actual_delayed_coulomb_atlas_gives_its_same_smooth_overlap_from_the_same_stages)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

private theorem nativeRelativeOverlap_open {I : Type*} (z : I → E4) (i j : I) :
    IsOpen (B2907Overlap z i j) := by
  have h : Continuous (B2907Transition z i j) := continuous_const.add continuous_id
  exact Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage h)

private theorem nativeRelativeTransition_diag {I : Type*} (z : I → E4) (i : I) (x : E4) :
    B2907Transition z i i x = x := by
  simp [B2907Transition]

private theorem nativeRelativeTransition_comp {I : Type*} (z : I → E4) (i j k : I) (x : E4) :
    B2907Transition z j k (B2907Transition z i j x) = B2907Transition z i k x := by
  unfold B2907Transition
  simp only [smul_sub]
  abel

private theorem nativeRelativeGauge_specialUnitary {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (s : I → ℕ → NativeCoulombStage X) (ij : I × I) (n : ℕ) (x : E4) :
    B2907Gauge z s ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ((s ij.1 n).aGauge x * ((s ij.2 n).aGauge (B2907Transition z ij.1 ij.2 x))⁻¹ : SU2).property

private theorem nativeRelativeGauge_diag {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (s : I → ℕ → NativeCoulombStage X) (i : I) (n : ℕ) (x : E4) :
    B2907Gauge z s (i,i) n x = 1 := by
  change (((s i n).aGauge x * ((s i n).aGauge (B2907Transition z i i x))⁻¹ : SU2) : Matrix2) = 1
  rw [nativeRelativeTransition_diag, mul_inv_cancel]
  rfl

private theorem nativeRelativeGauge_comp {I : Type*} {X : Submodule ℝ (Jet 2)}
    (z : I → E4) (s : I → ℕ → NativeCoulombStage X) (i j k : I) (n : ℕ) (x : E4) :
    B2907Gauge z s (i,j) n x * B2907Gauge z s (j,k) n (B2907Transition z i j x) =
      B2907Gauge z s (i,k) n x := by
  let a := (s i n).aGauge x
  let b := (s j n).aGauge (B2907Transition z i j x)
  have e : (a * b⁻¹) * (b *
        ((s k n).aGauge (B2907Transition z j k (B2907Transition z i j x)))⁻¹) =
      a * ((s k n).aGauge (B2907Transition z i k x))⁻¹ := by
    rw [nativeRelativeTransition_comp]
    group
  exact congrArg (fun u : SU2 => (u : Matrix2)) e

def B2907SameNativeRelativeLimit {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (z : B2904Index → E4) (N : B2904Index → ℕ)
    (absolute : ℕ → ℕ) (stage : B2904Index → ℕ → NativeCoulombStage X)
    (startC : B2904Index → ℕ) (G : B2904Index → NativeCoulombLimit B2904K m) : Prop :=
  let I := B2904Index
  let W := fun ij : I × I => B2907Overlap z ij.1 ij.2
  let s := B2907AbsoluteStage N absolute stage
  ∃ (r : ℕ → ℕ) (startH : I × I → ℕ) (Kex : I × I → ℕ → Set E4)
    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
    (H : I × I → E4 → Matrix2) (DH : I × I → Fin 4 → E4 → Matrix2)
    (L : I → NativeCoulombLimit B2904K m),
    StrictMono r ∧
    (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
    (∀ i n, N i ≤ absolute (r (startC i+n))) ∧
    (∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => s i (r (startC i+n))) (L i)) ∧
    (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij)) ∧
    (∀ ij, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, B2907ActualOverlapJetBound z s ij C n) ∧
    ExhaustedOverlapRowsOf W Kex
      (fun ij n => B2907Gauge z s ij (r (startH ij+n)))
      (fun ij n => B2907First z s ij (r (startH ij+n))) Lh H DH ∧
    (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
    (∀ i j k x, x ∈ W (i,j) → B2907Transition z i j x ∈ W (j,k) → x ∈ W (i,k) →
      H (i,j) x * H (j,k) (B2907Transition z i j x) = H (i,k) x) ∧
    (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
      ∀ k x, x ∈ W (i,j) →
        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j))
          (nativeLimitValue b (L i)) (fun k => nativeLimitValue b (L j) k ∘ B2907Transition z i j) k x)

theorem the_fixed_child_atlas_gives_one_actual_native_overlap_limit_and_cocycle
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hρ : ∀ n, 0 < ρ n)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (startC i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (startC i+n)-d.N i)) (G i)) :
    B2907SameNativeRelativeLimit b d.z d.N absolute d.stage startC G := by
  classical
  let I := B2904Index
  let W : I × I → Set E4 := fun ij => B2907Overlap d.z ij.1 ij.2
  let sh : I → I → E4 := fun i j => (8 : ℝ) • (d.z i-d.z j)
  let sc : I → I → ℝ := fun _ _ => 1
  let stage := B2907AbsoluteStage d.N absolute d.stage
  let Hn := B2907Gauge d.z stage
  let Dn := B2907First d.z stage
  let Qn := B2907Second d.z stage
  have hw (ij : I × I) : IsOpen (W ij) := nativeRelativeOverlap_open d.z ij.1 ij.2
  have hEx (ij : I × I) : ∃ K : ℕ → Set E4, IsActualOverlapCompactExhaustion (W ij) K :=
    the_actual_open_overlap_has_its_own_compact_exhaustion (W ij) (hw ij)
  choose Kex hKex using hEx
  have hBd (ij : I × I) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop,
      B2907ActualOverlapJetBound d.z stage ij c n :=
    the_same_absolute_child_pair_supplies_its_actual_coulomb_overlap_W26
      b X δ E Q C₃ C₆ Csec M U g A J e row y ρ d hQ hC₃ hC₆ hρ absolute startC G hN hL ij
  have hBd' := hBd
  choose C hC hRows using hBd
  have hSU (i j : I) : ∀ᶠ n in atTop, ∀ x, x ∈ W (i,j) →
      Hn (i,j) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Eventually.of_forall (fun n x _ => nativeRelativeGauge_specialUnitary d.z stage (i,j) n x)
  have hOne (i : I) : ∀ᶠ n in atTop, ∀ x, x ∈ W (i,i) → Hn (i,i) n x = 1 :=
    Eventually.of_forall (fun n x _ => nativeRelativeGauge_diag d.z stage i n x)
  have hComp (i j k : I) : ∀ᶠ n in atTop, ∀ x, x ∈ W (i,j) →
      sh i j + sc i j • x ∈ W (j,k) → x ∈ W (i,k) →
      Hn (i,j) n x * Hn (j,k) n (sh i j + sc i j • x) = Hn (i,k) n x := by
    apply Eventually.of_forall
    intro n x _ _ _
    simpa only [sh, sc, one_smul, B2907Transition] using nativeRelativeGauge_comp d.z stage i j k n x
  obtain ⟨r,startH,Lh,H,DH,hr,hOver,hValues,hId,hLaw⟩ :=
    the_actual_countable_coulomb_atlas_has_its_same_global_cocycle I W Kex sh sc
      (fun i j => ⟨hw (i,j),hKex (i,j)⟩) (fun _ _ => by change (0:ℝ)<1; norm_num)
      Hn Dn Qn C hC hRows hSU hOne hComp id strictMono_id
  have hOver' : ExhaustedOverlapRowsOf W Kex
      (fun ij n => Hn ij (r (startH ij+n)))
      (fun ij n => Dn ij (r (startH ij+n))) Lh H DH := hOver
  let jump (i : I) (n : ℕ) := r (startC i+n)-startC i
  have halign (i : I) (n : ℕ) : startC i+jump i n = r (startC i+n) :=
    add_tsub_cancel_of_le ((Nat.le_add_right (startC i) n).trans (hr.id_le _))
  have hjump (i : I) : StrictMono (jump i) := by
    intro a c hac
    have h := hr (Nat.add_lt_add_left hac (startC i))
    have h₁ := halign i a
    have h₂ := halign i c
    omega
  let L (i : I) : NativeCoulombLimit B2904K m := ⟨(G i).reps ∘ jump i, (G i).value, (G i).jet⟩
  have hL' (i : I) : NativeCoulombLimitOf B2904O B2904P b (fun n => stage i (r (startC i+n))) (L i) := by
    simpa only [stage, L, B2907AbsoluteStage, Function.comp_def, halign] using
      nativeLimit_subsequence (hL i) (hjump i)
  have hN' (i : I) (n : ℕ) : d.N i ≤ absolute (r (startC i+n)) := by
    rw [← halign i n]
    exact hN i (jump i n)
  have hJets (ij : I × I) : ∀ᶠ n in atTop, MatrixOverlapJet (W ij) (Hn ij n) (Dn ij n) (Qn ij n) :=
    (hRows ij).mono fun _ h => h.1
  let Bsmall : Set E4 := Metric.ball 0 (1/8)
  have hDom (i : I) : IsCompact B2904K ∧ IsOpen B2904O ∧ B2904O ⊆ B2904K ∧
      B2904O ⊆ Ball ∧ IsOpen Bsmall ∧ Bsmall ⊆ B2904O :=
    ⟨isCompact_closedBall _ _,Metric.isOpen_ball,Metric.ball_subset_closedBall,
      Metric.ball_subset_ball (by norm_num),Metric.isOpen_ball,Metric.ball_subset_ball (by norm_num)⟩
  have hSpos (i j : I) : 0 < sc i j := by change (0:ℝ)<1; norm_num
  let Ta (i j : I) : E4 → E4 := fun x => sh i j + sc i j • x
  let Wa (ij : I × I) : Set E4 := Bsmall ∩ Ta ij.1 ij.2 ⁻¹' Bsmall
  have hTa (i j : I) : Ta i j = B2907Transition d.z i j := by
    funext x
    simp only [Ta, sh, sc, B2907Transition, one_smul]
  have hWa (ij : I × I) : Wa ij = W ij := by
    change Bsmall ∩ Ta ij.1 ij.2 ⁻¹' Bsmall = W ij
    rw [hTa] <;> rfl
  have hWaeq : Wa = W := funext hWa
  let Va := fun (i : I) (n : ℕ) =>
    OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows.actualStageNativeValue (stage i) n
  let Ja := fun (i : I) (n : ℕ) (l k : Fin 4) (x : E4) => (((stage i n).a k).val.2 l : E4 → V) x
  let Aa := fun (i j : I) (n : ℕ) (k : Fin 4) (x : E4) => sc i j • Va j n k (Ta i j x)
  let Jb := fun (i j : I) (n : ℕ) (l k : Fin 4) (x : E4) => (sc i j)^2 • Ja j n l k (Ta i j x)
  let Ha := fun (ij : I × I) (n : ℕ) =>
    overlapGaugeValue (stage ij.1 n).aGauge ((stage ij.2 n).aGauge ∘ Ta ij.1 ij.2)
  let Da := fun (ij : I × I) (n : ℕ) =>
    overlapRelativeRow (Ha ij n) (Va ij.1 n) (Aa ij.1 ij.2 n)
  let Qa := fun (ij : I × I) (n : ℕ) =>
    overlapRelativeSecondRow (Ha ij n) (Va ij.1 n) (Aa ij.1 ij.2 n) (Ja ij.1 n) (Jb ij.1 ij.2 n)
  have hVa (i : I) (n : ℕ) : Va i n = B2907Value stage i n := rfl
  have hJa (i : I) (n : ℕ) : Ja i n = B2907Jet stage i n := rfl
  have hAa (i j : I) (n : ℕ) :
      Aa i j n = (fun k => B2907Value stage j n k ∘ B2907Transition d.z i j) := by
    funext k x
    change sc i j • Va j n k (Ta i j x) = B2907Value stage j n k (B2907Transition d.z i j x)
    simp only [sc, one_smul, hVa, hTa]
  have hJb (i j : I) (n : ℕ) :
      Jb i j n = (fun l k => B2907Jet stage j n l k ∘ B2907Transition d.z i j) := by
    funext l k x
    change (sc i j)^2 • Ja j n l k (Ta i j x) = B2907Jet stage j n l k (B2907Transition d.z i j x)
    simp only [sc, one_pow, one_smul, hJa, hTa]
  have hHa (ij : I × I) (n : ℕ) : Ha ij n = Hn ij n := by
    change overlapGaugeValue (stage ij.1 n).aGauge ((stage ij.2 n).aGauge ∘ Ta ij.1 ij.2) = Hn ij n
    rw [hTa] <;> rfl
  have hDa (ij : I × I) (n : ℕ) : Da ij n = Dn ij n := by
    change overlapRelativeRow (Ha ij n) (Va ij.1 n) (Aa ij.1 ij.2 n) = Dn ij n
    rw [hHa, hVa, hAa] <;> rfl
  have hQa (ij : I × I) (n : ℕ) : Qa ij n = Qn ij n := by
    change overlapRelativeSecondRow (Ha ij n) (Va ij.1 n) (Aa ij.1 ij.2 n) (Ja ij.1 n) (Jb ij.1 ij.2 n) = Qn ij n
    rw [hHa, hVa, hAa, hJa, hJb] <;> rfl
  have hOverlapAdapter : ExhaustedOverlapRowsOf Wa Kex
      (fun ij n => Ha ij (r (startH ij+n))) (fun ij n => Da ij (r (startH ij+n))) Lh H DH := by
    simpa only [hWaeq, hHa, hDa] using hOver'
  have hsmooth := the_actual_delayed_coulomb_atlas_gives_its_same_smooth_overlap_from_the_same_stages
    I (fun _ => B2904K) (fun _ => B2904O) (fun _ => B2904P) (fun _ => Bsmall) sh sc Kex hDom
    hSpos
    (by
      change ∀ ij, IsActualOverlapCompactExhaustion (Wa ij) (Kex ij)
      simpa only [hWaeq] using hKex)
    m b X stage L r startC startH Lh H DH hr hL'
    (by
      change ∀ ij, ∀ᶠ n in atTop, MatrixOverlapJet (Wa ij) (Ha ij n) (Da ij n) (Qa ij n)
      simpa only [hWa, hHa, hDa, hQa] using hJets)
    hOverlapAdapter
    (by
      change ∀ ij x, x ∈ Wa ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
      intro ⟨i,j⟩ x hx
      exact hValues i j x (hWa (i,j) ▸ hx))
  refine ⟨r,startH,Kex,Lh,H,DH,L,hr,fun _ => ⟨rfl,rfl⟩,hN',hL',hKex,hBd',hOver',
    fun ij => hValues ij.1 ij.2,hId,?_,?_⟩
  · simpa only [sh,sc,one_smul,B2907Transition] using hLaw
  · intro i j
    have hf := hsmooth.2 i j
    change ContDiffOn ℝ ∞ (H (i,j)) (Wa (i,j)) ∧
      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (Wa (i,j))) ∧
      ∀ k x, x ∈ Wa (i,j) →
        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j))
          (nativeLimitValue b (L i)) (fun k x => sc i j • nativeLimitValue b (L j) k (Ta i j x)) k x at hf
    have hF : (fun k x => sc i j • nativeLimitValue b (L j) k (Ta i j x)) =
        (fun k => nativeLimitValue b (L j) k ∘ B2907Transition d.z i j) := by
      funext k x
      simp only [sc, one_smul, hTa, Function.comp_apply]
    rw [hWa, hF] at hf
    exact hf

example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hρ : ∀ n, 0 < ρ n)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (startC i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (startC i+n)-d.N i)) (G i)),
    B2907SameNativeRelativeLimit b d.z d.N absolute d.stage startC G := @the_fixed_child_atlas_gives_one_actual_native_overlap_limit_and_cocycle

#print axioms the_fixed_child_atlas_gives_one_actual_native_overlap_limit_and_cocycle

/-- The adjacent index can be chosen with a genuinely distinct physical centre. -/
theorem the_actual_positive_window_has_a_noncoincident_protected_neighbour
    (z : B2904Index → E4) (hCover : ∀ x : E4, ∃ j, x ∈ Metric.ball (z j) (1/64))
    (i : B2904Index) :
    ∃ (j : B2904Index) (x : E4) (η : ℝ), j ≠ i ∧ z j ≠ z i ∧ 0 < η ∧
      Metric.closedBall x η ⊆ B2907Overlap z i j := by
  let b : E4 := S4StereographicMetric.basis 0
  have hb : ‖b‖ = 1 := by simp [b, S4StereographicMetric.basis, PiLp.norm_single]
  let p : E4 := z i + (1/64 : ℝ) • b
  have hp : dist p (z i) = 1/64 := by
    rw [dist_eq_norm, show p - z i = (1/64 : ℝ) • b by dsimp [p]; abel, norm_smul, hb]
    norm_num
  obtain ⟨j, hj⟩ := hCover p
  have hn : z j ≠ z i := by
    intro h
    have he := Metric.mem_ball.1 hj
    rw [h,hp] at he
    exact lt_irrefl _ he
  have hji : j ≠ i := by
    intro h
    exact hn (congrArg z h)
  have hnear : ‖z j-z i‖ < 1/32 := by
    rw [← dist_eq_norm]
    have h₁ := dist_triangle (z j) p (z i)
    have h₂ := Metric.mem_ball.1 hj
    rw [dist_comm p (z j)] at h₂
    linarith
  let x : E4 := (4 : ℝ) • (z j-z i)
  have hx : x ∈ Metric.ball (0 : E4) (1/8) := by
    rw [Metric.mem_ball, dist_zero_right, show ‖x‖ = 4 * ‖z j-z i‖ by
      simp [x, norm_smul]]
    linarith
  have hT : B2907Transition z i j x = -x := by
    dsimp [B2907Transition, x]
    have hrev : z i - z j = -(z j - z i) := by abel
    have hcoef : -(8 : ℝ) + 4 = -(4 : ℝ) := by norm_num
    calc
      (8 : ℝ) • (z i - z j) + (4 : ℝ) • (z j - z i)
          = (-(8 : ℝ)) • (z j - z i) + (4 : ℝ) • (z j - z i) := by
              rw [hrev, smul_neg, neg_smul]
      _ = (-(4 : ℝ)) • (z j - z i) := by rw [← add_smul, hcoef]
      _ = -((4 : ℝ) • (z j - z i)) := neg_smul _ _
  have hx' : B2907Transition z i j x ∈ Metric.ball (0 : E4) (1/8) := by
    rw [Metric.mem_ball, dist_zero_right, hT, norm_neg]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp (nativeRelativeOverlap_open z i j) x ⟨hx,hx'⟩
  exact ⟨j,x,ε/2,hji,hn,by positivity,(Metric.closedBall_subset_ball (by linarith)).trans hεsub⟩

def B2907SamePositiveChildOverlap
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
    ∃ C : Finset B2904Index, C.Nonempty ∧
    B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
    ∀ (t : ℕ → ℕ), StrictMono t →
      ∃ (i j : B2904Index) (x : E4) (η : ℝ)
        (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
        (G : B2904Index → NativeCoulombLimit B2904K m),
        let absolute := fun n => t (r (q n)) + C.sup d.N
        i ∈ C ∧ j ≠ i ∧ d.z j ≠ d.z i ∧ 0 < η ∧ Metric.closedBall x η ⊆ B2907Overlap d.z i j ∧
        StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
        α/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
        B2907SameNativeRelativeLimit b d.z d.N absolute d.stage startC G ∧
        (fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
          (volume : Measure E4).restrict (B2907Overlap d.z i j)]
          fun p => coordinateTwoSquare
            (actualCommonLimitCurvature b (G j) (B2907Transition d.z i j p))

theorem the_same_fixed_native_atlas_has_equal_measured_curvature_square_on_each_overlap
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (startC i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (startC i+n)-d.N i)) (G i)) :
    ∀ i j : B2904Index,
      (fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
        (volume : Measure E4).restrict (B2907Overlap d.z i j)]
        fun p => coordinateTwoSquare
          (actualCommonLimitCurvature b (G j) (B2907Transition d.z i j p)) := by
  intro i j
  let top := max (startC i) (startC j)
  let jump (v : B2904Index) (n : ℕ) := top-startC v+n
  have hm (v : B2904Index) : StrictMono (jump v) := fun _ _ h => Nat.add_lt_add_left h _
  have heq (v : B2904Index) (hv : startC v ≤ top) (n : ℕ) :
      startC v+jump v n = top+n := by dsimp [jump]; omega
  let aligned (v : B2904Index) (n : ℕ) := d.stage v (absolute (top+n)-d.N v)
  let L (v : B2904Index) : NativeCoulombLimit B2904K m :=
    ⟨(G v).reps ∘ jump v,(G v).value,(G v).jet⟩
  have hLim (v : B2904Index) (hv : startC v ≤ top) :
      NativeCoulombLimitOf B2904O B2904P b (aligned v) (L v) := by
    simpa only [Function.comp_def, heq v hv, aligned, L] using nativeLimit_subsequence (hL v) (hm v)
  let ina (v : B2904Index) (n : ℕ) := d.ain v (absolute (top+n)-d.N v)
  have hRead (v : B2904Index) (hv : startC v ≤ top) (n : ℕ) :
      B2904SamePhysicalChartRow U g (d.z v) A J e row y ρ (absolute (top+n))
        (aligned v n) (ina v n) := by
    have h := hN v (jump v n)
    rw [heq v hv] at h
    have e' := d.physical v (absolute (top+n)-d.N v)
    rw [Nat.sub_add_cancel h] at e'
    exact e'
  have hi' : startC i ≤ top := le_max_left _ _
  have hj' : startC j ≤ top := le_max_right _ _
  exact the_actual_aligned_protected_native_curvature_squares_agree b U g d.z i j A J e row y ρ
    (fun n => absolute (top+n)) (aligned i) (aligned j) (ina i) (ina j) (L i) (L j)
    (hLim i hi') (hLim j hj') (hRead i hi') (hRead j hj')


theorem the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (h : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M x₀ U g A J e row y ρ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α) :
    B2907SamePositiveChildOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ := by
  obtain ⟨d⟩ := the_same_original_child_rows_keep_the_true_gauge_before_limit_selection
    b X ε δ E Q C₃ C₆ Csec M x₀ U g A J e row y ρ h
  obtain ⟨C,hC,hCover,hChoose⟩ :=
    the_fixed_original_gauge_atlas_selects_its_positive_anchor_on_the_same_rows
      b X tr δ E Q C₃ C₆ Csec M α U g A J e row y ρ d
      hTrace hδ hE hQ hC₃ hC₆ hCsec hM hρ hα hI hNN hMass
  refine ⟨d,C,hC,hCover,?_⟩
  intro t ht
  obtain ⟨i,r,q,startC,G,hi,hr,hq,hStart,hN,hL,hLo,hPos⟩ := hChoose t ht
  let absolute : ℕ → ℕ := fun n => t (r (q n)) + C.sup d.N
  have hRel := the_fixed_child_atlas_gives_one_actual_native_overlap_limit_and_cocycle
    b X δ E Q C₃ C₆ Csec M U g A J e row y ρ d hQ hC₃ hC₆ hρ absolute startC G hN hL
  obtain ⟨j,x,η,hji,hz,hη,hBall⟩ := the_actual_positive_window_has_a_noncoincident_protected_neighbour d.z d.cover i
  refine ⟨i,j,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hStart,hLo,hPos,hRel,?_⟩
  exact the_same_fixed_native_atlas_has_equal_measured_curvature_square_on_each_overlap
    b X δ E Q C₃ C₆ Csec M U g A J e row y ρ d absolute startC G hN hL i j

example : ∀ (z : B2904Index → E4) (hCover : ∀ x : E4, ∃ j, x ∈ Metric.ball (z j) (1/64))
    (i : B2904Index),
    ∃ (j : B2904Index) (x : E4) (η : ℝ), j ≠ i ∧ z j ≠ z i ∧ 0 < η ∧
      Metric.closedBall x η ⊆ B2907Overlap z i j := @the_actual_positive_window_has_a_noncoincident_protected_neighbour

#print axioms the_actual_positive_window_has_a_noncoincident_protected_neighbour


example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (startC i+n))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => d.stage i (absolute (startC i+n)-d.N i)) (G i)),
    ∀ i j : B2904Index,
      (fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
        (volume : Measure E4).restrict (B2907Overlap d.z i j)]
        fun p => coordinateTwoSquare
          (actualCommonLimitCurvature b (G j) (B2907Transition d.z i j p)) := @the_same_fixed_native_atlas_has_equal_measured_curvature_square_on_each_overlap

#print axioms the_same_fixed_native_atlas_has_equal_measured_curvature_square_on_each_overlap


example : ∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (ε δ E Q C₃ C₆ Csec M α : ℝ) (x₀ : E4) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (h : B2903ActualCountableChildStages b X ε δ E Q C₃ C₆ Csec M x₀ U g A J e row y ρ)
    (hTrace : actualTraceGraph X tr) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hM : 0 ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hα : 0 < α)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hMass : ∀ n, (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α),
    B2907SamePositiveChildOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ := @the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps

#print axioms the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps

open KnotHolonomy.FullContracts20261013
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
  (B2903ActualCountableChildStages the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)

set_option maxHeartbeats 8500000 in
theorem the_original_threshold_atom_has_one_positive_chart_with_its_native_relative_cocycle :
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
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2907SamePositiveChildOverlap b X δg E Q C₃ C₆ Csec M c.retainedMass U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_given_original_threshold_atom_has_its_same_child_and_countable_native_windows m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,_,hCount⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨w,hα,hαδ,hInner,hCount,?_⟩
  let α := w.parameter.retainedMass
  let row := source ∘ w.parameter.physicalRow j
  let y := w.parameter.center Y s
  let ρ := w.parameter.scale s
  obtain ⟨hEI,_,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J row hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hInt (n : ℕ) : Integrable (e (row n)) (volume : Measure E4) := (hEI n).1
  have hPositiveScale (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hBase (n : ℕ) : (∫ x in B2904P, B2904BaseEnergy e row y ρ n x) = α := hInner n
  exact the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps
    b X tr εg δg E Q C₃ C₆ Csec M α x₀ U g A J e row y ρ hCount
    hGraph hδ.le hE.le hQ hC₃.le hC₆.le hCsec.le hM hPositiveScale hα hInt hNN hBase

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
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2907SamePositiveChildOverlap b X δg E Q C₃ C₆ Csec M c.retainedMass U g A J e row y ρ := @the_original_threshold_atom_has_one_positive_chart_with_its_native_relative_cocycle

#print axioms the_original_threshold_atom_has_one_positive_chart_with_its_native_relative_cocycle

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap
