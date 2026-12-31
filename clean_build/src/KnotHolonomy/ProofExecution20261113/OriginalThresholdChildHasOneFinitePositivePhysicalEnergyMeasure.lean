import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904Scale B2904PhysicalChart B2904SamePhysicalChartRow B2904LimitMass)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907Overlap B2907Transition)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap (B2909CurvatureDescent)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)

def B2916NormalizedProtectedChart (z : E4) (x : E4) : E4 :=
  z + (1/8 : ℝ) • x

theorem the_actual_normalized_protected_chart_has_its_true_cover_ball
    (z : E4) :
    B2916NormalizedProtectedChart z '' Metric.ball (0 : E4) (1/8) =
      Metric.ball z (1/64) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have heq : B2916NormalizedProtectedChart z x - z = (1/8 : ℝ) • x := by
      unfold B2916NormalizedProtectedChart
      abel
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1/8 : ℝ))]
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  · intro hp
    refine ⟨(8 : ℝ) • (p-z),?_ ,?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))]
      rw [Metric.mem_ball, dist_eq_norm] at hp
      linarith
    · unfold B2916NormalizedProtectedChart
      rw [smul_smul, show (1/8 : ℝ) * 8 = 1 by norm_num, one_smul]
      abel

theorem the_actual_native_child_chart_reads_its_same_base_and_inverse
    (y : ℕ → E4) (ρ : ℕ → ℝ) (z : E4) (n : ℕ) (x : E4)
    (hρ : 0 < ρ n) :
    B2904PhysicalChart y ρ z n x = y n + ρ n • B2916NormalizedProtectedChart z x ∧
    actualLargeWeakLogInverseDilation (y n) (ρ n) (B2904PhysicalChart y ρ z n x) =
      B2916NormalizedProtectedChart z x := by
  have hf : B2904PhysicalChart y ρ z n x = y n + ρ n • B2916NormalizedProtectedChart z x := by
    unfold B2904PhysicalChart B2904Scale B2916NormalizedProtectedChart
    rw [smul_add, smul_smul]
    abel
  refine ⟨hf,?_⟩
  unfold actualLargeWeakLogInverseDilation
  rw [hf]
  have e : y n + ρ n • B2916NormalizedProtectedChart z x - y n =
      ρ n • B2916NormalizedProtectedChart z x := by abel
  rw [e,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]

/-- The original matrix curvature covariance directly gives the same real
physical squared curvature on every native protected overlap. -/
theorem the_actual_B2909_matrix_curvatures_keep_their_real_measured_squares
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (G : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (hSU : ∀ ij x, x ∈ B2907Overlap z ij.1 ij.2 →
      H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hCov : B2909CurvatureDescent b z G H) :
    ∀ i j : B2904Index,
      (fun x => coordinateTwoSquare (actualCommonLimitCurvature b (G i) x)) =ᵐ[
        (volume : Measure E4).restrict (B2907Overlap z i j)]
      fun x => coordinateTwoSquare (actualCommonLimitCurvature b (G j) (B2907Transition z i j x)) := by
  intro i j
  have hCt : Continuous (B2907Transition z i j) := continuous_const.add continuous_id
  have hW : IsOpen (B2907Overlap z i j) :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hCt)
  filter_upwards [hCov i j, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet]
    with p hP hpW
  let u : SU2 := ⟨H (i,j) p, hSU (i,j) p hpW⟩
  have hR (a c : Fin 4) :
      actualCommonLimitCurvature b (G i) p a c =
        actualAd u (actualCommonLimitCurvature b (G j) (B2907Transition z i j p) a c) := by
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    exact (hP a c).trans
      (the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 u
        (actualCommonLimitCurvature b (G j) (B2907Transition z i j p) a c)).symm
  simp only [coordinateTwoSquare,hR,LinearIsometryEquiv.norm_map]

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage NativeCoulombLimitOf)

def B2916ChartPhysicalSquare {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (G : NativeCoulombLimit B2904K m) (x : E4) : ℝ :=
  coordinateTwoSquare (actualCommonLimitCurvature b G x)

theorem the_actual_chart_curvature_square_is_nonnegative
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (G : NativeCoulombLimit B2904K m)
    (x : E4) : 0 ≤ B2916ChartPhysicalSquare b G x := by
  unfold B2916ChartPhysicalSquare coordinateTwoSquare
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg _)))

/-- Use the genuine strong absolute energy field on the original closed
protected ball. Any smaller measurable test is legitimate on the same rows. -/
theorem the_actual_native_limit_gives_strong_energy_on_each_protected_test
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)}
    (a : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m)
    (hL : NativeCoulombLimitOf B2904O B2904P b a L)
    (hIa : ∀ n, Integrable (a n).e (volume : Measure E4))
    (D : Set E4) (hDP : D ⊆ B2904P) :
    Integrable (B2916ChartPhysicalSquare b L) ((volume : Measure E4).restrict B2904P) ∧
      Tendsto (fun n => ∫ x in D, (a n).e x) atTop
        (𝓝 (∫ x in D, B2916ChartPhysicalSquare b L x)) := by
  obtain ⟨_,_,_,_,_,_,_,hF,_,_,hAbs⟩ := hL
  have hI : Integrable (B2916ChartPhysicalSquare b L)
      ((volume : Measure E4).restrict B2904P) := by
    unfold B2916ChartPhysicalSquare coordinateTwoSquare
    exact (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ =>
        (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))).const_mul (1/2 : ℝ)
  refine ⟨hI,?_⟩
  have hle : (volume : Measure E4).restrict D ≤ volume.restrict B2904P :=
    Measure.restrict_mono hDP le_rfl
  have hID : Integrable (B2916ChartPhysicalSquare b L) ((volume : Measure E4).restrict D) :=
    hI.mono_measure hle
  have hAbsD : Tendsto
      (fun n => ∫ x in D, ‖(a n).e x-B2916ChartPhysicalSquare b L x‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAbs
    · intro n
      exact integral_nonneg fun _ => norm_nonneg _
    · intro n
      exact integral_mono_measure hle (Eventually.of_forall fun _ => norm_nonneg _)
        (((hIa n).integrableOn.sub hI).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAbsD
  · intro n
    exact norm_nonneg _
  · intro n
    change ‖(∫ x in D, (a n).e x) - (∫ x in D, B2916ChartPhysicalSquare b L x)‖ ≤
      ∫ x in D, ‖(a n).e x-B2916ChartPhysicalSquare b L x‖
    rw [← integral_sub (μ := (volume : Measure E4).restrict D) (hIa n).integrableOn hID]
    exact norm_integral_le_integral_norm _

/-- Finite native start offsets do not change the selected common subsequence limit. -/
theorem the_original_finite_native_start_offset_does_not_resample_the_limit
    {Y : Type*} [TopologicalSpace Y] (f : ℕ → Y) (y : Y) (start : ℕ)
    (h : Tendsto (fun n => f (start+n)) atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 y) := by
  refine tendsto_def.mpr (fun S hS => ?_)
  have hEvent := tendsto_def.mp h S hS
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hEvent
  refine eventually_atTop.mpr ⟨start+n₀,?_⟩
  intro n hn
  have hs : start ≤ n := by omega
  have hk : n₀ ≤ n-start := by omega
  have hh := hn₀ (n-start) hk
  change f (start+(n-start)) ∈ S at hh
  rw [Nat.add_comm start, Nat.sub_add_cancel hs] at hh
  exact hh

open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)

def B2916ProtectedBaseSet (z : E4) : Set E4 :=
  B2916NormalizedProtectedChart z '' B2904P

theorem the_actual_closed_native_test_chart_has_its_protected_base_ball
    (z : E4) : B2916ProtectedBaseSet z = Metric.closedBall z (1/64) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have heq : B2916NormalizedProtectedChart z x-z = (1/8 : ℝ) • x := by
      unfold B2916NormalizedProtectedChart
      abel
    rw [Metric.mem_closedBall, dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1/8 : ℝ))]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  · intro hp
    refine ⟨(8 : ℝ) • (p-z),?_,?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))]
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      linarith
    · unfold B2916NormalizedProtectedChart
      rw [smul_smul, show (1/8 : ℝ) * 8 = 1 by norm_num, one_smul]
      abel

private theorem the_actual_chart_affine_map_is_a_measurable_embedding (z : E4) :
    MeasurableEmbedding (B2916NormalizedProtectedChart z) :=
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor z (1/8) Set.univ
    (by norm_num) MeasurableSet.univ).1

def B2916OriginalRescaledPhysicalMeasure (e : ℕ → E4 → ℝ) (row : ℕ → ℕ)
    (y : ℕ → E4) (ρ : ℕ → ℝ) (n : ℕ) : Measure E4 :=
  Measure.map (actualLargeWeakLogInverseDilation (y n) (ρ n))
    ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (row n) x)))

def B2916ActualLimitChartMeasure {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : E4) (G : NativeCoulombLimit B2904K m) : Measure E4 :=
  Measure.map (B2916NormalizedProtectedChart z)
    (((volume : Measure E4).restrict B2904P).withDensity
      (fun x => ENNReal.ofReal (B2916ChartPhysicalSquare b G x)))

theorem the_same_native_stage_reads_the_original_rescaled_physical_measure
    {X : Submodule ℝ (Jet 2)} (U : Set E4) (g : MetricField) (z : E4)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) (n : ℕ)
    (s : NativeCoulombStage X) (ain : Fin 4 → X) (hρ : 0 < ρ n)
    (hI : Integrable (e (row n)) (volume : Measure E4)) (hNN : ∀ x, 0 ≤ e (row n) x)
    (hRead : B2904SamePhysicalChartRow U g z A J e row y ρ n s ain)
    (hChart : ∀ x, actualLargeWeakLogInverseDilation (y n) (ρ n)
      (B2904PhysicalChart y ρ z n x) = B2916NormalizedProtectedChart z x)
    (D : Set E4) (hD : MeasurableSet D) :
    B2916OriginalRescaledPhysicalMeasure e row y ρ n (B2916NormalizedProtectedChart z '' D) =
      ENNReal.ofReal (∫ x in D, s.e x) := by
  let G := actualLargeWeakLogInverseDilation (y n) (ρ n)
  let ψ := B2904PhysicalChart y ρ z n
  let φ := B2916NormalizedProtectedChart z
  have hGm : Measurable G := by
    change Measurable (fun x : E4 => (ρ n)⁻¹ • (x-y n))
    have hρc : Continuous (fun _ : E4 => (ρ n)⁻¹) := continuous_const
    have hyc : Continuous (fun _ : E4 => y n) := continuous_const
    have hxc : Continuous (fun x : E4 => x-y n) := continuous_id.sub hyc
    exact (hρc.smul hxc).measurable
  have hφ := the_actual_chart_affine_map_is_a_measurable_embedding z
  have hGinject : Function.Injective G := by
    intro p q hp
    have he := congrArg (fun w : E4 => ρ n • w) hp
    change ρ n • ((ρ n)⁻¹ • (p-y n)) = ρ n • ((ρ n)⁻¹ • (q-y n)) at he
    simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at he
    calc
      p = p-y n+y n := by abel
      _ = q-y n+y n := congrArg (fun w : E4 => w+y n) he
      _ = q := by abel
  have hEq (x : E4) : G (ψ x) = φ x := hChart x
  have hSet : G ⁻¹' (φ '' D) = ψ '' D := by
    ext p
    change G p ∈ φ '' D ↔ p ∈ ψ '' D
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,hGinject ((hEq x).trans he)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hEq x).symm⟩
  have hImage : MeasurableSet (φ '' D) := hφ.measurableSet_image' hD
  obtain ⟨_,_,_,_,_,_,_,_,hStage⟩ := hRead
  change (Measure.map G ((volume : Measure E4).withDensity
    (fun x => ENNReal.ofReal (e (row n) x)))) (φ '' D) = _
  calc
    _ = ∫⁻ x in ψ '' D, ENNReal.ofReal (e (row n) x) := by
      rw [Measure.map_apply hGm hImage, withDensity_apply _ (hImage.preimage hGm), hSet]
    _ = ENNReal.ofReal (∫ x in ψ '' D, e (row n) x) :=
      (ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall hNN)).symm
    _ = ENNReal.ofReal (∫ x in D, s.e x) :=
      congrArg ENNReal.ofReal (hStage D hD).symm

theorem the_original_rescaled_physical_measure_keeps_its_energy_cap
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) (n : ℕ)
    (E₀ : ℝ) (hI : Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ x, 0 ≤ e (row n) x) (hCap : (∫ x, e (row n) x) ≤ E₀) :
    B2916OriginalRescaledPhysicalMeasure e row y ρ n Set.univ ≤ ENNReal.ofReal E₀ := by
  let G := actualLargeWeakLogInverseDilation (y n) (ρ n)
  have hGm : Measurable G := by
    change Measurable (fun x : E4 => (ρ n)⁻¹ • (x-y n))
    have hρc : Continuous (fun _ : E4 => (ρ n)⁻¹) := continuous_const
    have hyc : Continuous (fun _ : E4 => y n) := continuous_const
    have hxc : Continuous (fun x : E4 => x-y n) := continuous_id.sub hyc
    exact (hρc.smul hxc).measurable
  change (Measure.map G ((volume : Measure E4).withDensity
    (fun x => ENNReal.ofReal (e (row n) x)))) Set.univ ≤ _
  calc
    _ = ∫⁻ x, ENNReal.ofReal (e (row n) x) := by
      rw [Measure.map_apply hGm MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ x, e (row n) x) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hNN)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hCap

theorem the_actual_limit_chart_measure_reads_its_native_protected_test
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (z : E4) (L : NativeCoulombLimit B2904K m)
    (hI : Integrable (B2916ChartPhysicalSquare b L) ((volume : Measure E4).restrict B2904P))
    (hNN : ∀ x, 0 ≤ B2916ChartPhysicalSquare b L x)
    (D : Set E4) (hD : MeasurableSet D) (hDP : D ⊆ B2904P) :
    B2916ActualLimitChartMeasure b z L (B2916NormalizedProtectedChart z '' D) =
      ENNReal.ofReal (∫ x in D, B2916ChartPhysicalSquare b L x) := by
  let φ := B2916NormalizedProtectedChart z
  have hφ := the_actual_chart_affine_map_is_a_measurable_embedding z
  have hInj : Function.Injective φ := hφ.injective
  have hPre : φ ⁻¹' (φ '' D) = D := by
    ext x
    change φ x ∈ φ '' D ↔ x ∈ D
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact (hInj hxy) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hm : MeasurableSet (φ '' D) := hφ.measurableSet_image' hD
  have hRest : ((volume : Measure E4).restrict B2904P).restrict D = volume.restrict D :=
    Measure.restrict_restrict_of_subset hDP
  change (Measure.map φ (((volume : Measure E4).restrict B2904P).withDensity
    (fun x => ENNReal.ofReal (B2916ChartPhysicalSquare b L x)))) (φ '' D) = _
  rw [Measure.map_apply hφ.measurable hm, withDensity_apply _ (hm.preimage hφ.measurable), hPre, hRest]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hI.mono_measure (Measure.restrict_mono hDP le_rfl)) (Eventually.of_forall hNN)).symm

open OriginalThresholdChildHasItsActualNativeOverlap (B2907OriginalChildChartData B2907AbsoluteStage)

theorem every_actual_native_chart_reads_the_same_original_measure_on_its_closed_tests
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute r : ℕ → ℕ) (startC : B2904Index → ℕ)
    (L : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (r (startC i+n)))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i))
    (hρ : ∀ n, 0 < ρ n)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x) :
    ∀ i,
      B2916ActualLimitChartMeasure b (d.z i) (L i) (B2916ProtectedBaseSet (d.z i)) =
        ENNReal.ofReal (B2904LimitMass b (L i)) ∧
      ∀ D : Set E4, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
        Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
          atTop (𝓝 (B2916ActualLimitChartMeasure b (d.z i) (L i) D)) := by
  intro i
  let T := fun n => absolute (r (startC i+n))
  let stage := fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))
  let inn := fun n => d.ain i (T n-d.N i)
  have hRead (n : ℕ) : B2904SamePhysicalChartRow U g (d.z i) A J e row y ρ (T n) (stage n) (inn n) := by
    have hN' : d.N i ≤ T n := hN i n
    have hR := d.physical i (T n-d.N i)
    rw [Nat.sub_add_cancel hN'] at hR
    exact hR
  have hStageI (n : ℕ) : Integrable (stage n).e (volume : Measure E4) := by
    obtain ⟨_,_,_,_,_,_,h,_,_⟩ := hRead n
    exact h
  have hLI := (the_actual_native_limit_gives_strong_energy_on_each_protected_test
    b stage (L i) (hL i) hStageI B2904P Subset.rfl).1
  have hLN := the_actual_chart_curvature_square_is_nonnegative b (L i)
  refine ⟨?_,?_⟩
  · change B2916ActualLimitChartMeasure b (d.z i) (L i)
      (B2916NormalizedProtectedChart (d.z i) '' B2904P) = _
    exact the_actual_limit_chart_measure_reads_its_native_protected_test b (d.z i) (L i)
      hLI hLN B2904P Metric.isClosed_closedBall.measurableSet Subset.rfl
  · intro D hD hSub
    let φ := B2916NormalizedProtectedChart (d.z i)
    let B := φ ⁻¹' D
    have hφ := the_actual_chart_affine_map_is_a_measurable_embedding (d.z i)
    have hBm : MeasurableSet B := hD.preimage hφ.measurable
    have hBeq : φ '' B = D := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hx
        obtain ⟨u,hu,rfl⟩ := hSub hx
        exact ⟨u,hx,rfl⟩
    have hBP : B ⊆ B2904P := by
      intro x hx
      change φ x ∈ D at hx
      obtain ⟨u,hu,he⟩ := hSub hx
      exact (hφ.injective he) ▸ hu
    have hVal := the_actual_limit_chart_measure_reads_its_native_protected_test b (d.z i) (L i) hLI hLN B hBm hBP
    change B2916ActualLimitChartMeasure b (d.z i) (L i) (φ '' B) = _ at hVal
    rw [hBeq] at hVal
    have ht := (the_actual_native_limit_gives_strong_energy_on_each_protected_test
      b stage (L i) (hL i) hStageI B hBP).2
    have hh (n : ℕ) :
        B2916OriginalRescaledPhysicalMeasure e row y ρ (T n) D =
          ENNReal.ofReal (∫ x in B, (stage n).e x) := by
      have hChart (x : E4) := (the_actual_native_child_chart_reads_its_same_base_and_inverse
        y ρ (d.z i) (T n) x (hρ (T n))).2
      have eS := the_same_native_stage_reads_the_original_rescaled_physical_measure
        U g (d.z i) A J e row y ρ (T n) (stage n) (inn n)
        (hρ (T n)) (hI (T n)) (hNN (T n)) (hRead n) hChart B hBm
      change B2916OriginalRescaledPhysicalMeasure e row y ρ (T n) (φ '' B) = _ at eS
      rw [hBeq] at eS
      exact eS
    apply the_original_finite_native_start_offset_does_not_resample_the_limit
      (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
      (B2916ActualLimitChartMeasure b (d.z i) (L i) D) (startC i)
    rw [hVal]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr (fun n => (hh n).symm)

/-- A disjoint sum of the actual local restrictions, with the budget witnessed
by the same prelimit on every finite collection of measured pieces. -/
theorem the_countable_same_read_measure_keeps_its_actual_local_values_and_budget
    {Y : Type*} [MeasurableSpace Y]
    (B : ℕ → Set Y) (chartMass pre : ℕ → Measure Y) (cap : ℝ≥0∞)
    (hB : ∀ i, MeasurableSet (B i)) (hCover : (⋃ i, B i) = Set.univ)
    (hBudget : ∀ n, pre n Set.univ ≤ cap)
    (hLocal : ∀ i (D : Set Y), MeasurableSet D → D ⊆ B i →
      Tendsto (fun n => pre n D) atTop (𝓝 (chartMass i D))) :
    ∃ μ : Measure Y, μ Set.univ ≤ cap ∧
      ∀ i, μ.restrict (B i) = (chartMass i).restrict (B i) := by
  classical
  let W := disjointed B
  have hW : ∀ n, MeasurableSet (W n) := MeasurableSet.disjointed hB
  have hWB (n : ℕ) : W n ⊆ B n := disjointed_subset B n
  have hDis : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed B
  have hUnion : (⋃ i, W i) = Set.univ := (iUnion_disjointed (f := B)).trans hCover
  let μ : Measure Y := Measure.sum (fun n => (chartMass n).restrict (W n))
  have hEval (D : Set Y) (hD : MeasurableSet D) :
      μ D = ∑' n, chartMass n (D ∩ W n) := by
    change (Measure.sum (fun n => (chartMass n).restrict (W n))) D = _
    rw [Measure.sum_apply _ hD]
    exact tsum_congr (fun i => Measure.restrict_apply hD)
  refine ⟨μ,?_,?_⟩
  · rw [hEval Set.univ MeasurableSet.univ]
    simp only [Set.univ_inter]
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    have hT : Tendsto (fun n => ∑ i ∈ F, pre n (W i)) atTop
        (𝓝 (∑ i ∈ F, chartMass i (W i))) := by
      induction F using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      | @insert i F hi hF =>
          simpa only [Finset.sum_insert hi] using (hLocal i (W i) (hW i) (hWB i)).add hF
    apply le_of_tendsto_of_tendsto' hT tendsto_const_nhds
    intro n
    have hd : (↑F : Set ℕ).PairwiseDisjoint W := fun i _ j _ hij => hDis hij
    calc
      ∑ i ∈ F, pre n (W i) = pre n (⋃ i ∈ F, W i) :=
        (measure_biUnion_finset (μ := pre n) hd (fun i _ => hW i)).symm
      _ ≤ pre n Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ cap := hBudget n
  · intro i
    ext D hD
    rw [Measure.restrict_apply hD,Measure.restrict_apply hD]
    let S := D ∩ B i
    have hS : MeasurableSet S := hD.inter (hB i)
    have hParts : (⋃ n, S ∩ W n) = S := by rw [← Set.inter_iUnion,hUnion,Set.inter_univ]
    have hPartDis : Pairwise (Function.onFun Disjoint (fun n => S ∩ W n)) :=
      fun a b h => (hDis h).mono Set.inter_subset_right Set.inter_subset_right
    change μ S = chartMass i S
    calc
      μ S = ∑' n, chartMass n (S ∩ W n) := hEval S hS
      _ = ∑' n, chartMass i (S ∩ W n) := by
        apply tsum_congr
        intro n
        have hTn := hLocal n (S ∩ W n) (hS.inter (hW n))
          (Set.inter_subset_right.trans (hWB n))
        have hTi := hLocal i (S ∩ W n) (hS.inter (hW n))
          (Set.inter_subset_left.trans Set.inter_subset_right)
        exact tendsto_nhds_unique hTn hTi
      _ = chartMass i (⋃ n, S ∩ W n) :=
        (measure_iUnion (μ := chartMass i) hPartDis (fun n => hS.inter (hW n))).symm
      _ = chartMass i S := congrArg (chartMass i) hParts

open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (B2909SameNativeRelativeCurvatureLimit B2909SamePositiveChildCurvatureOverlap)

def B2916NativeGlobalMeasureRead
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index) : Prop :=
  ∃ (r : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2) (μ : Measure E4),
    StrictMono r ∧
    (∀ i n, d.N i ≤ absolute (r (startC i+n))) ∧
    (∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i)) ∧
    (∀ i z, actualCommonLimitCurvature b (L i) z = actualCommonLimitCurvature b (G i) z) ∧
    (∀ ij x, x ∈ B2907Overlap d.z ij.1 ij.2 → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i j x, x ∈ B2907Overlap d.z i j →
      H (j,i) (B2907Transition d.z i j x) = (H (i,j) x)ᴴ) ∧
    (∀ i j k x, x ∈ B2907Overlap d.z i j → B2907Transition d.z i j x ∈ B2907Overlap d.z j k →
      x ∈ B2907Overlap d.z i k → H (i,j) x * H (j,k) (B2907Transition d.z i j x) = H (i,k) x) ∧
    B2909CurvatureDescent b d.z G H ∧
    (∀ i j : B2904Index,
      (fun x => B2916ChartPhysicalSquare b (G i) x) =ᵐ[
        (volume : Measure E4).restrict (B2907Overlap d.z i j)]
      fun x => B2916ChartPhysicalSquare b (G j) (B2907Transition d.z i j x)) ∧
    μ Set.univ ≤ ENNReal.ofReal cap ∧ μ Set.univ < ⊤ ∧
    μ (B2916ProtectedBaseSet (d.z anchor)) = ENNReal.ofReal (B2904LimitMass b (G anchor)) ∧
    0 < μ (B2916ProtectedBaseSet (d.z anchor)) ∧ 0 < μ Set.univ ∧
    (∀ i, μ.restrict (B2916ProtectedBaseSet (d.z i)) =
      (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
    ∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
      Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
        atTop (𝓝 (μ D))

theorem the_retained_native_relative_witness_has_one_finite_positive_physical_energy_measure
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index)
    (hNative : B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G)
    (hPos : 0 < B2904LimitMass b (G anchor))
    (hρ : ∀ n, 0 < ρ n)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hCap : ∀ n, (∫ x, e (row n) x) ≤ cap) :
    B2916NativeGlobalMeasureRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor := by
  obtain ⟨r,startH,Kex,Lh,H,DH,L,hr,hLG,hN,hL,hEx,hBound,hRows,hSU,hId,hLaw,hDiff,hOpp,hSame,hCov⟩ :=
    hNative
  have hSq := the_actual_B2909_matrix_curvatures_keep_their_real_measured_squares b d.z G H hSU hCov
  let Ptest (i : B2904Index) := B2916ProtectedBaseSet (d.z i)
  let pre (n : ℕ) := B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n))
  let loc (i : B2904Index) := B2916ActualLimitChartMeasure b (d.z i) (G i)
  let ix (n : ℕ) : B2904Index := (n,1)
  have hix (i : B2904Index) : ix i.1 = i := Prod.ext rfl (Subsingleton.elim _ _)
  have heLoc (i : B2904Index) : B2916ActualLimitChartMeasure b (d.z i) (L i) = loc i := by
    have he : (fun x => ENNReal.ofReal (B2916ChartPhysicalSquare b (L i) x)) =
        (fun x => ENNReal.ofReal (B2916ChartPhysicalSquare b (G i) x)) := by
      funext x
      simp only [B2916ChartPhysicalSquare,hSame]
    change B2916ActualLimitChartMeasure b (d.z i) (L i) =
      B2916ActualLimitChartMeasure b (d.z i) (G i)
    unfold B2916ActualLimitChartMeasure
    rw [he]
  have hMassSame (i : B2904Index) : B2904LimitMass b (L i) = B2904LimitMass b (G i) := by
    simp only [B2904LimitMass, hSame]
  have hRead := every_actual_native_chart_reads_the_same_original_measure_on_its_closed_tests
    b δ E Q C₃ C₆ Csec M U g A J e row y ρ d absolute r startC L hN hL hρ hI hNN
  have hMass (i : B2904Index) : loc i (Ptest i) = ENNReal.ofReal (B2904LimitMass b (G i)) := by
    have h := (hRead i).1
    rw [heLoc i,hMassSame i] at h
    exact h
  have hLimits (i : B2904Index) (D : Set E4) (hD : MeasurableSet D) (hSub : D ⊆ Ptest i) :
      Tendsto (fun n => pre n D) atTop (𝓝 (loc i D)) := by
    have h := (hRead i).2 D hD hSub
    rw [heLoc i] at h
    exact h
  have hPm (i : B2904Index) : MeasurableSet (Ptest i) := by
    change MeasurableSet (B2916ProtectedBaseSet (d.z i))
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hCover : (⋃ n, Ptest (ix n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i,hi⟩ := d.cover x
    refine ⟨i.1,?_⟩
    rw [hix i]
    change x ∈ B2916ProtectedBaseSet (d.z i)
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hi
  have hBudget (n : ℕ) : pre n Set.univ ≤ ENNReal.ofReal cap :=
    the_original_rescaled_physical_measure_keeps_its_energy_cap e row y ρ (absolute (r n))
      cap (hI _) (hNN _) (hCap _)
  obtain ⟨μ,hμCap,hμLocal⟩ :=
    the_countable_same_read_measure_keeps_its_actual_local_values_and_budget
      (fun n => Ptest (ix n)) (fun n => loc (ix n)) pre (ENNReal.ofReal cap)
      (fun n => hPm (ix n)) hCover hBudget (fun n => hLimits (ix n))
  have hμLocal' (i : B2904Index) : μ.restrict (Ptest i) = (loc i).restrict (Ptest i) := by
    simpa only [hix i] using hμLocal i.1
  have hTest (i : B2904Index) (D : Set E4) (hD : MeasurableSet D) (hSub : D ⊆ Ptest i) :
      μ D = loc i D := by
    have h := congrArg (fun ν : Measure E4 => ν D) (hμLocal' i)
    simpa only [Measure.restrict_apply hD, Set.inter_eq_left.mpr hSub] using h
  have hAnchor : μ (Ptest anchor) = ENNReal.ofReal (B2904LimitMass b (G anchor)) :=
    (hTest anchor (Ptest anchor) (hPm anchor) Subset.rfl).trans (hMass anchor)
  have hPos' : 0 < μ (Ptest anchor) := by
    rw [hAnchor]
    exact ENNReal.ofReal_pos.mpr hPos
  have hAllPos : 0 < μ Set.univ := hPos'.trans_le (measure_mono (Set.subset_univ _))
  have hF : μ Set.univ < ⊤ := hμCap.trans_lt ENNReal.ofReal_lt_top
  refine ⟨r,L,H,μ,hr,hN,hL,hSame,hSU,hOpp,hLaw,hCov,?_,hμCap,hF,hAnchor,hPos',hAllPos,hμLocal',?_⟩
  · simpa only [B2916ChartPhysicalSquare] using hSq
  · intro i D hD hSub
    rw [hTest i D hD hSub]
    exact hLimits i D hD hSub

def B2916SamePositiveChildGlobalEnergy
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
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
          i ∈ C ∧ j ≠ i ∧ d.z j ≠ d.z i ∧ 0 < η ∧
          Metric.closedBall x η ⊆ B2907Overlap d.z i j ∧
          StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
          α / (C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
          B2916NativeGlobalMeasureRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
            d absolute startC G i

theorem the_same_original_selected_child_gets_its_global_positive_finite_measure
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hOld : B2909SamePositiveChildCurvatureOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ)
    (hρ : ∀ n, 0 < ρ n)
    (hI : ∀ n, Integrable (e (row n)) (volume : Measure E4))
    (hNN : ∀ n x, 0 ≤ e (row n) x)
    (hCap : ∀ n, (∫ x, e (row n) x) ≤ cap) :
    B2916SamePositiveChildGlobalEnergy b X δ E Q C₃ C₆ Csec M α cap U g A J e row y ρ := by
  obtain ⟨d,C,hC,hCover,hChoices⟩ := hOld
  refine ⟨d,C,hC,hCover,?_⟩
  intro t ht
  obtain ⟨i,j,x,η,r,q,startC,G,hi,hij,hzij,hη,hBall,hr,hq,hStart,hSize,hPos,hNative,_⟩ := hChoices t ht
  refine ⟨i,j,x,η,r,q,startC,G,hi,hij,hzij,hη,hBall,hr,hq,hStart,hSize,hPos,?_⟩
  exact the_retained_native_relative_witness_has_one_finite_positive_physical_energy_measure
    b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d (fun n => t (r (q n)) + C.sup d.N)
    startC G i hNative hPos hρ hI hNN hCap

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps)

theorem the_original_threshold_child_has_its_same_global_positive_finite_physical_energy :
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
        B2916SamePositiveChildGlobalEnergy b X δg E Q C₃ C₆ Csec M c.retainedMass E₀ U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,hCount,hOld⟩ :=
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
  have hI (n : ℕ) : Integrable (e (row n)) (volume : Measure E4) := (hEI n).1
  have hPositiveScale (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hRowCap (n : ℕ) : (∫ x, e (row n) x) ≤ E₀ := hCap (w.parameter.physicalRow j n)
  exact the_same_original_selected_child_gets_its_global_positive_finite_measure
    b X δg E Q C₃ C₆ Csec M α E₀ U g A J e row y ρ hOld hPositiveScale hI hNN hRowCap

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
