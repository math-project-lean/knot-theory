import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction
  Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeW26 overlapRelativeRow overlapRelativeSecondRow)

set_option Elab.async false

universe u

open scoped BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (fieldColor derivativeColor the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalGoodBallCoulombHasItsSameHolderFields
  (innerBall the_same_actual_graph_six_keeps_its_local_ordered_rows
    the_actual_local_tests_are_the_same_whole_supported_tests)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative the_actual_weak_gauges_restrict_to_their_original_overlap)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private mulBoundConst mulBoundConst_pos norm_matrix_mul_le su2_norm_le_one
  direction_continuous direction_hasCompactSupport isFiniteMeasure_restrict_of_subset_ball from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private def d197_transition {I : Type u} (c : I → E4) (radius : I → ℝ)
    (i j : I) (x : E4) : E4 :=
  (radius j)⁻¹ • ((c i + radius i • x) - c j)

private def d197_recover {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (f : Fin m → E4 → ℝ) (x : E4) : V := ∑ c : Fin m, f c x • b c

private def d197_nativeWeak (K O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) : Prop :=
  let ν : Measure E4 := volume.restrict K
  (∀ i, MemLp (A i) 2 ν) ∧ (∀ j i, MemLp (J j i) 2 ν) ∧
  ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ j i, (∫ x, φ x • J j i x ∂ν) =
      -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) • A i x ∂ν)

private theorem d197_recover_memLp {ν : Measure E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (f : Fin m → E4 → ℝ)
    (hf : ∀ c, MemLp (f c) 2 ν) : MemLp (d197_recover b f) 2 ν := by
  unfold d197_recover
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)

private theorem integral_test_smul_d197_recover {K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (f : Fin m → E4 → ℝ) (φ : E4 → ℝ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : ∀ c, MemLp (f c) 2 (volume.restrict K)) :
    (∫ x, φ x • d197_recover b f x ∂(volume.restrict K)) =
      ∑ c : Fin m, (∫ x, φ x * f c x ∂(volume.restrict K)) • b c := by
  have hIntegrable (c : Fin m) : Integrable (fun x => φ x * f c x) (volume.restrict K) :=
    ((hf c).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hφc
  simp only [d197_recover, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum Finset.univ (fun c _ => (hIntegrable c).smul_const (b c))]
  exact Finset.sum_congr rfl fun c _ => integral_smul_const _ (b c)

private theorem d197_recover_weak :
  ∀ (K O : Set E4) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (u : Fin m → Fin 4 → E4 → ℝ) (D : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
    let ν : Measure E4 := volume.restrict K
    let A := fun i x => d197_recover b (fun c => u c i) x
    let J := fun j i x => d197_recover b (fun c => D c j i) x
    (∀ c i, MemLp (u c i) 2 ν) →
    (∀ c j i, MemLp (D c j i) 2 ν) →
    (∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ c j i, (∫ x, φ x * D c j i x ∂ν) =
        -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) * u c i x ∂ν)) →
    d197_nativeWeak K O A J := by
  intro K O m b u D ν A J hu hD hWeak
  refine ⟨fun i => d197_recover_memLp b _ (fun c => hu c i),
    fun j i => d197_recover_memLp b _ (fun c => hD c j i), ?_⟩
  intro φ hφ hCompact hSupport j i
  let ψ : E4 → ℝ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hψ : Continuous ψ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψCompact : HasCompactSupport ψ :=
    hCompact.fderiv_apply ℝ (S4StereographicMetric.basis j)
  change (∫ x, φ x • d197_recover b (fun c => D c j i) x ∂ν) =
    -(∫ x, ψ x • d197_recover b (fun c => u c i) x ∂ν)
  rw [integral_test_smul_d197_recover b _ φ hφ.continuous hCompact (fun c => hD c j i),
    integral_test_smul_d197_recover b _ ψ hψ hψCompact (fun c => hu c i)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    rw [hWeak φ hφ hCompact hSupport c j i, neg_smul]

private theorem lpSix_mono_measure {Y : Type*} [NormedAddCommGroup Y]
    {ν ν' : Measure E4} {f : E4 → Y} (hf : MemLp f 6 ν) (hle : ν' ≤ ν) :
    lpNorm f 6 ν' ≤ lpNorm f 6 ν :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hle)

private theorem lpSix_of_ae_le {Y : Type*} [NormedAddCommGroup Y]
    {ν : Measure E4} {f : E4 → Y} {g : E4 → ℝ}
    (hf : AEStronglyMeasurable f ν) (hg : MemLp g 6 ν) (hle : ∀ᵐ x ∂ν, ‖f x‖ ≤ g x) :
    lpNorm f 6 ν ≤ lpNorm g 6 ν :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf hle)

private theorem lpSix_const_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ν : Measure E4) (c : ℝ) (f : E4 → Y) :
    lpNorm (fun x => c • f x) 6 ν = ‖c‖ * lpNorm f 6 ν := by
  change lpNorm (c • f) 6 ν = _
  exact lpNorm_const_smul (p := 6) c f ν

private theorem lpSix_const_mul (ν : Measure E4) (c : ℝ) (f : E4 → ℝ) :
    lpNorm (fun x => c * f x) 6 ν = ‖c‖ * lpNorm f 6 ν :=
  lpSix_const_smul ν c f

private theorem same_color_sum_memLp {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {p : ℝ≥0∞} {ν : Measure E4} (f : Fin m → E4 → ℝ) (hf : ∀ c, MemLp (f c) p ν) :
    MemLp (d197_recover b f) p ν := by
  unfold d197_recover
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)

private theorem same_color_sum_lpSix {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {ν : Measure E4} (f : Fin m → E4 → ℝ) (hf : ∀ c, MemLp (f c) 6 ν)
    (D : ℝ) (hD : ∀ c, lpNorm (f c) 6 ν ≤ D) :
    lpNorm (d197_recover b f) 6 ν ≤ (m : ℝ) * D := by
  let F := fun c x => f c x • b c
  have hF (c : Fin m) : MemLp (F c) 6 ν :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)
  have hEq : d197_recover b f = ∑ c : Fin m, F c := by
    funext x
    simp [d197_recover, F, Finset.sum_apply]
  rw [hEq]
  refine (lpNorm_sum_le (fun c _ => hF c) (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans ?_
  calc
    _ ≤ ∑ _c : Fin m, D := Finset.sum_le_sum fun c _ =>
      (lpSix_of_ae_le (hF c).aestronglyMeasurable (hf c).norm
        (Eventually.of_forall fun x => by simp [F, norm_smul, b.norm_eq_one])).trans
          (by simpa only [lpNorm_norm (hf c).aestronglyMeasurable] using hD c)
    _ = _ := by simp

private theorem stage_color_graph_and_bound {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ) (d : E4 → ℝ)
    (E Z Q C₃ C₆ C_sec A₀ M : ℝ) (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆)
    (h₄ : ‖a₄‖ ≤ A₀) (hw : SamePhysicalLocalW16 b a a₄ d E Z Q C₃ C₆ C_sec M) :
    let ν := (volume : Measure E4).restrict innerBall
    let u := fieldColor b a
    let J := derivativeColor b a
    let R := C₃ * (2 * |M| + |1 + E + Z| * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀)))
    let D := C₆ * (2 * |M| + |1 + E + Z| * R + Q * R ^ 2)
    (∀ c i, MemLp (u c i) 6 ν) ∧
    (∀ c j i, MemLp (J c j i) 6 ν ∧ lpNorm (J c j i) 6 ν ≤ D) ∧
    ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
      ∀ c j i, OriginalPhysicalCoulombHasItsSameLocalW16.lebesgueWeakJet O (u c i) (J c j i) j := by
  intro ν u J R D
  let B := 1 + E + Z
  let U := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * ‖a₄‖)
  let R₃ := C₃ * (2 * M + B * U)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUle : U ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hR₃ : |R₃| ≤ R := by
    dsimp [R₃, R, B]
    rw [abs_mul, abs_of_nonneg hC₃]
    apply mul_le_mul_of_nonneg_left _ hC₃
    calc
      _ ≤ |2 * M| + |(1 + E + Z) * U| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hU, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hUle (abs_nonneg _))
  have hR₃le : R₃ ≤ R := (le_abs_self _).trans hR₃
  have hSq : R₃ ^ 2 ≤ R ^ 2 := by
    nlinarith [abs_nonneg R₃, (abs_nonneg R₃).trans hR₃, sq_abs R₃]
  have hD :
      C₆ * (2 * M + B * R₃ + Q * R₃ ^ 2) ≤ D := by
    dsimp [D]
    apply mul_le_mul_of_nonneg_left _ hC₆
    have hProd : B * R₃ ≤ |B| * R :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR₃ (abs_nonneg _))
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self M) (by norm_num)) hProd)
      (mul_le_mul_of_nonneg_left hSq hQ)
  obtain ⟨_, _, hu, hJ, _, _, _, hJn, _, _, _, _, _, v, _, _, _, hv, hvJ⟩ := hw
  refine ⟨hu, fun c j i => ⟨hJ c j i, ?_⟩, ?_⟩
  · exact ((Lp.norm_toLp _ (hJ c j i)).ge.trans (hJn c j i)).trans hD
  · intro O hO hSub c j i
    apply (the_actual_local_tests_are_the_same_whole_supported_tests O hO j (u c i) (J c j i)).mpr
    have hGraph := (the_same_actual_graph_six_keeps_its_local_ordered_rows
      (v c) (u c) (J c) ⟨hv c, hvJ c⟩ i j).2.2
    intro φ hφ hφc hφO
    exact hGraph φ hφ hφc (hφO.trans hSub)

private theorem stage_native_weak_rows {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (a : Fin 4 → X) (O : Set E4)
    (hOB : O ⊆ Ball)
    (hu : ∀ c i, MemLp (fieldColor b a c i) 6 (volume.restrict O))
    (hJ : ∀ c j i, MemLp (derivativeColor b a c j i) 6 (volume.restrict O))
    (hWeak : ∀ c j i, OriginalPhysicalCoulombHasItsSameLocalW16.lebesgueWeakJet
      O (fieldColor b a c i) (derivativeColor b a c j i) j) :
    d197_nativeWeak O O (fun i x => (a i).val.1 x)
      (fun j i x => (a i).val.2 j x) := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    isFiniteMeasure_restrict_of_subset_ball hOB
  have h := d197_recover_weak O O m b
    (fieldColor b a) (derivativeColor b a)
    (fun c i => (hu c i).mono_exponent (by norm_num))
    (fun c j i => (hJ c j i).mono_exponent (by norm_num)) (by
      intro φ hφ hφc hφO c j i
      simpa only [mul_comm, OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative]
        using (hWeak c j i φ hφ hφc hφO).2.2)
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  have ha : (fun i x => d197_recover b (fun c => fieldColor b a c i) x) =
      (fun i x => (a i).val.1 x) :=
    funext fun i => funext fun x => hReassemble _
  have hD : (fun j i x => d197_recover b (fun c => derivativeColor b a c j i) x) =
      (fun j i x => (a i).val.2 j x) :=
    funext fun j => funext fun i => funext fun x => hReassemble _
  simpa only [ha, hD] using h

private theorem read_native_weak_rows (read : V →L[ℝ] Matrix2)
    {O : Set E4} (hOB : O ⊆ Ball) {a : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (hWeak : d197_nativeWeak O O a J) (j i : Fin 4) :
    overlapWeakDerivative O (fun x => read (a i x)) (fun x => read (J j i x)) j := by
  let ν := (volume : Measure E4).restrict O
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  intro φ hφ hφc hφO
  have hLeft : Integrable (fun x => φ x • J j i x) ν :=
    ((hWeak.2.1 j i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  have hRight : Integrable (fun x => direction φ j x • a i x) ν :=
    ((hWeak.1 i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (direction_continuous hφ j) (direction_hasCompactSupport hφc j)
  have hReadLeft := read.integrable_comp hLeft
  have hReadRight := read.integrable_comp hRight
  refine ⟨hReadLeft.norm.congr (Eventually.of_forall fun x =>
    congrArg norm (map_smul read (φ x) (J j i x))),
    hReadRight.norm.congr (Eventually.of_forall fun x =>
      congrArg norm (map_smul read (direction φ j x) (a i x))), ?_⟩
  simp_rw [← map_smul]
  change (∫ x, read (φ x • J j i x) ∂ν) = -(∫ x, read (direction φ j x • a i x) ∂ν)
  have hEq := hWeak.2.2 φ hφ hφc hφO j i
  change (∫ x, φ x • J j i x ∂ν) = -(∫ x, direction φ j x • a i x ∂ν) at hEq
  calc
    _ = read (∫ x, φ x • J j i x ∂ν) := read.integral_comp_comm hLeft
    _ = -read (∫ x, direction φ j x • a i x ∂ν) := by rw [hEq, map_neg]
    _ = _ := congrArg Neg.neg (read.integral_comp_comm hRight).symm

private theorem stage_uniform_bound {m : ℕ} {K U : Set E4}
    (b : OrthonormalBasis (Fin m) ℝ V)
    (a : ℕ → Fin 4 → E4 → V)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ))
    (L : Fin m → Fin 4 → (K →ᵇ ℝ))
    (hU : MeasurableSet U) (hUK : U ⊆ K)
    (hReps : ∀ n c i, ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ hx : x ∈ K,
      v n c i ⟨x, hx⟩ = colorRead b c (a n i x))
    (hLimit : ∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i, ∀ᵐ x ∂((volume : Measure E4).restrict U), ‖a n i x‖ ≤ B := by
  classical
  have hBound (c : Fin m) (i : Fin 4) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖v n c i‖ ≤ C := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hLimit c i))
    exact ⟨max 0 C, le_max_left .., fun n => (hC _ ⟨n, rfl⟩).trans (le_max_right ..)⟩
  choose B hB₀ hB using hBound
  let C := ∑ c, ∑ i, B c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hB₀ c i
  have hCi (c : Fin m) (i : Fin 4) : B c i ≤ C :=
    (Finset.single_le_sum (fun i _ => hB₀ c i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun i _ => hB₀ c i)
        (Finset.mem_univ c))
  refine ⟨(m : ℝ) * C, by positivity, fun n i => ?_⟩
  have hEq (c : Fin m) := ae_mono (Measure.restrict_mono hUK le_rfl) (hReps n c i)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hU,
    Filter.eventually_all.mpr hEq] with x hx hEqx
  let val : V := a n i x
  have hSum : (∑ c : Fin m, colorRead b c val • b c) = val :=
    (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 val
  have hColor (c : Fin m) : ‖colorRead b c val‖ ≤ C := by
    rw [← hEqx c (hUK hx)]
    exact ((v n c i).norm_coe_le_norm _).trans ((hB c i n).trans (hCi c i))
  change ‖val‖ ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ c : Fin m, ‖colorRead b c val • b c‖ := norm_sum_le _ _
    _ ≤ ∑ _c : Fin m, C := Finset.sum_le_sum fun c _ => by
      simpa only [norm_smul, b.norm_eq_one, mul_one] using hColor c
    _ = _ := by simp

private theorem physical_transition_eq (c d y : E4) (r t ρ : ℝ)
    (hρ : 0 < ρ) (ht : 0 < t) :
    (fun x : E4 => (ρ * t)⁻¹ • (((y + ρ • c) + (ρ * r) • x) - (y + ρ • d))) =
      (fun x : E4 => t⁻¹ • ((c + r • x) - d)) := by
  funext x
  have hTranslate : (y + ρ • c) + (ρ * r) • x - (y + ρ • d) =
      ρ • ((c + r • x) - d) := by
    rw [smul_sub, smul_add, smul_smul]
    abel
  rw [hTranslate, smul_smul, show (ρ * t)⁻¹ * ρ = t⁻¹ by field_simp [hρ.ne', ht.ne']]

private theorem physical_ratio_eq (ρ r t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    (ρ * r) / (ρ * t) = r / t := by
  field_simp [hρ.ne', ht.ne']

private theorem affine_overlap_preserving {I : Type u} (c : I → E4) (radius : I → ℝ)
    (hRadius : ∀ i, 0 < radius i) (i j : I) (O : Set E4) (hO : MeasurableSet O) :
    let T := d197_transition c radius i j
    MeasurePreserving T ((volume : Measure E4).restrict O)
      (ENNReal.ofReal (((radius i / radius j) ^ 4)⁻¹) • (volume : Measure E4).restrict (T '' O)) := by
  intro T
  have hForm : T = fun x => (radius j)⁻¹ • (c i - c j) + (radius i / radius j) • x :=
    funext fun x =>
      (the_actual_affine_charts_identify_their_common_point (c i) (c j) (radius i) (radius j)
        (hRadius i) (hRadius j)).2.2.1 x |>.2
  rw [hForm]
  obtain ⟨hEmb, _, hMap, _⟩ := the_actual_affine_overlap_measure_has_its_fourth_power_factor
    ((radius j)⁻¹ • (c i - c j)) (radius i / radius j) O (div_pos (hRadius i) (hRadius j)) hO
  exact ⟨hEmb.measurable, hMap⟩

private theorem affine_lpSix {Y : Type*} [NormedAddCommGroup Y]
    {T : E4 → E4} {ν ν' : Measure E4} {δ : ℝ} (hδ : 0 < δ)
    (hMap : MeasurePreserving T ν (ENNReal.ofReal δ • ν'))
    {f : E4 → Y} (hf : MemLp f 6 ν') :
    MemLp (f ∘ T) 6 ν ∧ lpNorm (f ∘ T) 6 ν = (ENNReal.ofReal δ ^ (1 / (6 : ℝ≥0∞)).toReal).toReal *
      lpNorm f 6 ν' := by
  have hWeighted := hf.smul_measure (c := ENNReal.ofReal δ) ENNReal.ofReal_ne_top
  refine ⟨hWeighted.comp_measurePreserving hMap, ?_⟩
  simp only [← toReal_eLpNorm]
  rw [eLpNorm_comp_measurePreserving hWeighted.aestronglyMeasurable hMap,
    eLpNorm_smul_measure_of_ne_zero (by simp [hδ]) f 6 ν']
  exact ENNReal.toReal_mul



private theorem relative_first_pointwise (H : Matrix2) (A B : V) (op : ℝ) (hOp : 0 ≤ op)
    (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖) (a b : ℝ) (hH : ‖H‖ ≤ 1)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖H * matrixRead B - matrixRead A * H‖ ≤ mulBoundConst * op * (a + b) := by
  have hRA : ‖matrixRead A‖ ≤ op * a := by
    exact (hRead A).trans (mul_le_mul_of_nonneg_left hA hOp)
  have hRB : ‖matrixRead B‖ ≤ op * b := by
    exact (hRead B).trans (mul_le_mul_of_nonneg_left hB hOp)
  have hMul := mulBoundConst_pos.le
  have ha := (norm_nonneg A).trans hA
  have hb := (norm_nonneg B).trans hB
  calc
    _ ≤ ‖H * matrixRead B‖ + ‖matrixRead A * H‖ := norm_sub_le _ _
    _ ≤ mulBoundConst * ‖H‖ * ‖matrixRead B‖ +
        mulBoundConst * ‖matrixRead A‖ * ‖H‖ :=
      add_le_add (norm_matrix_mul_le ..) (norm_matrix_mul_le ..)
    _ ≤ mulBoundConst * 1 * (op * b) + mulBoundConst * (op * a) * 1 := by
      gcongr
    _ = _ := by ring

private theorem relative_second_pointwise (H G : Matrix2) (A B J K : V)
    (op : ℝ) (hOp : 0 ≤ op) (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖)
    (a b d : ℝ) (hH : ‖H‖ ≤ 1) (hG : ‖G‖ ≤ d)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖G * matrixRead B + H * matrixRead K - matrixRead J * H - matrixRead A * G‖ ≤
      mulBoundConst * op * d * (a + b) +
        (mulBoundConst * op) * ‖J‖ + (mulBoundConst * op) * ‖K‖ := by
  have hRA : ‖matrixRead A‖ ≤ op * a := by
    exact (hRead A).trans (mul_le_mul_of_nonneg_left hA hOp)
  have hRB : ‖matrixRead B‖ ≤ op * b := by
    exact (hRead B).trans (mul_le_mul_of_nonneg_left hB hOp)
  have hRJ : ‖matrixRead J‖ ≤ op * ‖J‖ := hRead J
  have hRK : ‖matrixRead K‖ ≤ op * ‖K‖ := hRead K
  have hMul := mulBoundConst_pos.le
  have ha := (norm_nonneg A).trans hA
  have hb := (norm_nonneg B).trans hB
  have hd := (norm_nonneg G).trans hG
  calc
    _ ≤ ‖G * matrixRead B‖ + ‖H * matrixRead K‖ + ‖matrixRead J * H‖ + ‖matrixRead A * G‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ mulBoundConst * ‖G‖ * ‖matrixRead B‖ + mulBoundConst * ‖H‖ * ‖matrixRead K‖ +
        mulBoundConst * ‖matrixRead J‖ * ‖H‖ + mulBoundConst * ‖matrixRead A‖ * ‖G‖ :=
      add_le_add (add_le_add (add_le_add (norm_matrix_mul_le ..) (norm_matrix_mul_le ..))
        (norm_matrix_mul_le ..)) (norm_matrix_mul_le ..)
    _ ≤ mulBoundConst * d * (op * b) + mulBoundConst * 1 * (op * ‖K‖) +
        mulBoundConst * (op * ‖J‖) * 1 + mulBoundConst * (op * a) * d := by
      gcongr
    _ = _ := by ring

private theorem relative_overlap_bounds (O : Set E4) (hOB : O ⊆ Ball)
    (op : ℝ) (hOp : 0 ≤ op) (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖)
    (h : E4 → Matrix2) (a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V)
    (A B D E : ℝ) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E)
    (hW : overlapRelativeW26 O h a b J K) (hH : ∀ x, ‖h x‖ ≤ 1)
    (hA : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖a i x‖ ≤ A)
    (hB : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖b i x‖ ≤ B)
    (hJ : ∀ j i, MemLp (J j i) 6 (volume.restrict O) ∧ lpNorm (J j i) 6 (volume.restrict O) ≤ D)
    (hK : ∀ j i, MemLp (K j i) 6 (volume.restrict O) ∧ lpNorm (K j i) 6 (volume.restrict O) ≤ E) :
    let ν := (volume : Measure E4).restrict O
    let W := lpNorm (fun _ : E4 => (1 : ℝ)) 6 ν
    let F := mulBoundConst * op
    let R := F * (A + B)
    let C := W + R * W + (F * R * (A + B)) * W + F * (D + E)
    0 ≤ C ∧ lpNorm h 6 ν ≤ C ∧
      (∀ i, lpNorm (overlapRelativeRow h a b i) 6 ν ≤ C) ∧
      ∀ j i, lpNorm (overlapRelativeSecondRow h a b J K j i) 6 ν ≤ C := by
  intro ν W F R C
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  have hF : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp
  have hR : 0 ≤ R := mul_nonneg hF (add_nonneg hA₀ hB₀)
  have hW₀ : 0 ≤ W := lpNorm_nonneg
  let S := F * R * (A + B)
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hF hR) (add_nonneg hA₀ hB₀)
  have hFirst (i : Fin 4) : ∀ᵐ x ∂ν, ‖overlapRelativeRow h a b i x‖ ≤ R := by
    filter_upwards [hA i, hB i] with x ha hb
    exact relative_first_pointwise (h x) (a i x) (b i x) op hOp hRead A B (hH x) ha hb
  have hSecond (j i : Fin 4) : ∀ᵐ x ∂ν,
      ‖overlapRelativeSecondRow h a b J K j i x‖ ≤ S + F * ‖J j i x‖ + F * ‖K j i x‖ := by
    filter_upwards [hA i, hB i, hFirst j] with x ha hb hg
    exact relative_second_pointwise (h x) (overlapRelativeRow h a b j x)
      (a i x) (b i x) (J j i x) (K j i x) op hOp hRead A B R (hH x) hg ha hb
  have hConst (t : ℝ) (ht : 0 ≤ t) : lpNorm (fun _ : E4 => t) 6 ν = t * W := by
    simpa only [mul_one, Real.norm_of_nonneg ht] using lpSix_const_mul ν t (fun _ => 1)
  have hJW (j i : Fin 4) :
      lpNorm (fun x => F * ‖J j i x‖) 6 ν ≤ F * D := by
    rw [lpSix_const_mul, Real.norm_of_nonneg hF, lpNorm_norm (hJ j i).1.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hJ j i).2 hF
  have hKW (j i : Fin 4) :
      lpNorm (fun x => F * ‖K j i x‖) 6 ν ≤ F * E := by
    rw [lpSix_const_mul, Real.norm_of_nonneg hF, lpNorm_norm (hK j i).1.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hK j i).2 hF
  have hJmem (j i : Fin 4) : MemLp (fun x => F * ‖J j i x‖) 6 ν :=
    (hJ j i).1.norm.const_smul F
  have hKmem (j i : Fin 4) : MemLp (fun x => F * ‖K j i x‖) 6 ν :=
    (hK j i).1.norm.const_smul F
  have hSmem : MemLp (fun _ : E4 => S) 6 ν := memLp_const _
  have hC₁ : W ≤ C := by
    change W ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hR hW₀, mul_nonneg hS hW₀, mul_nonneg hF (add_nonneg hD₀ hE₀)]
  have hC₂ : R * W ≤ C := by
    change R * W ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hS hW₀, mul_nonneg hF (add_nonneg hD₀ hE₀)]
  have hC₃ : S * W + F * D + F * E ≤ C := by
    change S * W + F * D + F * E ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hR hW₀]
  refine ⟨hW₀.trans hC₁, ?_, ?_, ?_⟩
  · exact (lpSix_of_ae_le hW.1.aestronglyMeasurable (memLp_const 1)
      (Eventually.of_forall hH)).trans hC₁
  · intro i
    exact ((lpSix_of_ae_le (hW.2.1 i).1.aestronglyMeasurable (memLp_const R) (hFirst i)).trans_eq
      (hConst R hR)).trans hC₂
  · intro j i
    let g : E4 → ℝ := fun x => F * ‖J j i x‖
    let k : E4 → ℝ := fun x => F * ‖K j i x‖
    let q : E4 → ℝ := fun _ => S
    have hDom : MemLp ((q + g) + k) 6 ν := (hSmem.add (hJmem j i)).add (hKmem j i)
    calc
      _ ≤ lpNorm ((q + g) + k) 6 ν := lpSix_of_ae_le
        (hW.2.2 j i).1.aestronglyMeasurable hDom (hSecond j i)
      _ ≤ lpNorm (q + g) 6 ν + lpNorm k 6 ν :=
        lpNorm_add_le (f := q + g) (g := k) (hSmem.add (hJmem j i)) (by norm_num)
      _ ≤ lpNorm q 6 ν + lpNorm g 6 ν + lpNorm k 6 ν :=
        add_le_add (lpNorm_add_le (f := q) (g := g) hSmem (by norm_num)) le_rfl
      _ ≤ S * W + F * D + F * E := by
        have hq : lpNorm q 6 ν = S * W := hConst S hS
        rw [hq]
        exact add_le_add (add_le_add le_rfl (hJW j i)) (hKW j i)
      _ ≤ C := hC₃

private theorem agy197_actualAd_mul (U Vg : SU2) (F : V) :
    actualAd (U * Vg) F = actualAd U (actualAd Vg F) := by
  obtain ⟨hInj, _, _, _, hRead⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hInj
  rw [hRead, hRead, hRead, _root_.mul_inv_rev]
  change (U.val * Vg.val) * matrixRead F * ((Vg⁻¹ : SU2).val * (U⁻¹ : SU2).val) =
    U.val * (Vg.val * matrixRead F * (Vg⁻¹ : SU2).val) * (U⁻¹ : SU2).val
  simp only [mul_assoc]

private theorem agy197_pull_ae {T : E4 → E4} {νL νR : Measure E4} {q : ℝ≥0∞}
    (hEmb : MeasurableEmbedding T) (hMap : Measure.map T νL = q • νR)
    {P : E4 → Prop} (h : ∀ᵐ x ∂νR, P x) : ∀ᵐ x ∂νL, P (T x) := by
  apply (hEmb.ae_map_iff (p := P)).mp
  rw [hMap]
  exact Measure.ae_smul_measure h _

theorem the_same_synchronized_separator_gauges_keep_their_measured_overlaps :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  letI : Fintype I := centers.finite_toSet.fintype
  have hOpenU : IsOpen U := Metric.isOpen_ball
  have hUK : U ⊆ Kchart :=
    (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 5 / 32)).trans
      Metric.ball_subset_closedBall
  have hUInner : U ⊆ innerBall := Metric.ball_subset_ball (by norm_num)
  have hUBall : U ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hSub (i j : I) : W i j ⊆ U := Set.inter_subset_left
  have hForm (i j : I) : T i j = fun x =>
      (radius j.val)⁻¹ • (i.val - j.val) + (radius i.val / radius j.val) • x := by
    funext x
    exact (the_actual_affine_charts_identify_their_common_point i.val j.val
      (radius i.val) (radius j.val) (hRadius i) (hRadius j)).2.2.1 x |>.2
  have hGeom (i j : I) : IsOpen (W i j) ∧ T i j '' W i j = W j i := by
    have hInv := the_actual_affine_charts_identify_their_common_point i.val j.val
      (radius i.val) (radius j.val) (hRadius i) (hRadius j)
    have hLeft : Function.LeftInverse (T j i) (T i j) := hInv.1
    have hRight : Function.RightInverse (T j i) (T i j) := hInv.2.1
    refine ⟨(the_actual_affine_overlap_domains_transport_their_same_open_sets i.val j.val
      (radius i.val) (radius j.val) U U (hRadius i) (hRadius j) hOpenU hOpenU).1, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.2, by change T j i (T i j z) ∈ U; rw [hLeft z]; exact hz.1⟩
    · intro hx
      refine ⟨T j i x, ⟨hx.2, ?_⟩, hRight x⟩
      change T i j (T j i x) ∈ U
      rw [hRight x]
      exact hx.1
  have hScale (n : ℕ) (i : I) : 0 < scale n i := mul_pos (hs (tail (τ n))) (hRadius i)
  let S := fun n (i j : I) (x : E4) => (scale n j)⁻¹ • (ψ n i x - center n j)
  have hS (n : ℕ) (i j : I) : S n i j = T i j :=
    physical_transition_eq i.val j.val (Y (tail (τ n))) (radius i.val) (radius j.val)
      (s (tail (τ n))) (hs (tail (τ n))) (hRadius j)
  have hRatio (n : ℕ) (i j : I) : scale n i / scale n j = radius i.val / radius j.val :=
    physical_ratio_eq (s (tail (τ n))) (radius i.val) (radius j.val)
      (hs (tail (τ n))) (hRadius j)
  have hPhysical (n : ℕ) (i j : I) (x : E4) : ψ n j (T i j x) = ψ n i x := by
    rw [← hS n i j]
    exact (the_actual_affine_charts_identify_their_common_point (center n i) (center n j)
      (scale n i) (scale n j) (hScale n i) (hScale n j)).2.2.1 x |>.1
  have hCocycle (n : ℕ) := the_actual_affine_triple_overlaps_keep_their_literal_gauge_cocycle
    I (fun i => i.val) (fun i => radius i.val) (fun i => aGauge i (τ n)) hRadius
  let σ := fun (i j : I) => radius i.val / radius j.val
  have hσ (i j : I) : 0 < σ i j := div_pos (hRadius i) (hRadius j)
  let jac := fun (i j : I) => ((σ i j)^4)⁻¹
  have hJac (i j : I) : 0 < jac i j := inv_pos.mpr (pow_pos (hσ i j) _)
  have hMap (i j : I) : MeasurePreserving (T i j) ((volume : Measure E4).restrict (W i j))
      (ENNReal.ofReal (jac i j) • (volume : Measure E4).restrict (W j i)) := by
    have hP := affine_overlap_preserving (fun i : I => i.val) (fun i => radius i.val)
      hRadius i j (W i j) (hGeom i j).1.measurableSet
    change MeasurePreserving (T i j) ((volume : Measure E4).restrict (W i j))
      (ENNReal.ofReal (jac i j) • (volume : Measure E4).restrict (T i j '' W i j)) at hP
    simpa only [(hGeom i j).2] using hP

  have hWμ (c a : I) : (volume : Measure E4).restrict (W c a) ≤ μ :=
    Measure.restrict_mono ((hSub c a).trans hUBall) le_rfl
  have hApplyAE (c a : I) {P : E4 → Prop}
      (hp : ∀ᵐ x ∂μ, P x) :
      ∀ᵐ x ∂((volume : Measure E4).restrict (W c a)), P (T c a x) := by
    rw [hForm c a]
    obtain ⟨hEmb, _, hMapW, _⟩ :=
      OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap.the_actual_affine_overlap_measure_has_its_fourth_power_factor
        ((radius a.val)⁻¹ • (c.val - a.val)) (radius c.val / radius a.val)
        (W c a) (div_pos (hRadius c) (hRadius a)) (hGeom c a).1.measurableSet
    have hImage : (fun x : E4 => (radius a.val)⁻¹ • (c.val - a.val) +
          (radius c.val / radius a.val) • x) '' W c a = W a c := by
      rw [← hForm c a, (hGeom c a).2]
    rw [hImage] at hMapW
    exact agy197_pull_ae hEmb hMapW (ae_mono (hWμ a c) hp)
  have hScaleEq (n : ℕ) (c a : I) :
      radius c.val / radius a.val * scale n a = scale n c := by
    rw [← hRatio n c a, div_mul_cancel₀ _ (hScale n a).ne']
  have hCurvature : ∀ n c a, ∀ᵐ x ∂((volume : Measure E4).restrict (W c a)), ∀ i j,
      Fg c n x i j = (radius c.val / radius a.val)^2 •
        actualAd (rel n c a x) (Fg a n (T c a x) i j) := by
    intro n c a
    filter_upwards [ae_mono (hWμ c a) (hConjugate c n),
      hApplyAE c a (hConjugate a n)] with x hL hR
    intro i j
    rw [hL i j, hR i j, hPhysical n c a x]
    simp only [map_smul, smul_smul, ← mul_pow, hScaleEq n c a]
    unfold rel
    rw [← agy197_actualAd_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hMass : ∀ n c a, ∀ᵐ x ∂((volume : Measure E4).restrict (W c a)),
      f c (τ n) x = (radius c.val / radius a.val)^4 * f a (τ n) (T c a x) := by
    intro n c a
    filter_upwards [ae_mono (hWμ c a) (hDensity c n),
      hApplyAE c a (hDensity a n)] with x hL hR
    rw [hL, hR]
    change (scale n c)^4 * e (k n) (ψ n c x) =
      (radius c.val / radius a.val)^4 * ((scale n a)^4 * e (k n) (ψ n a (T c a x)))
    rw [hPhysical n c a x, ← mul_assoc, ← mul_pow, hScaleEq n c a]
  have hIntegral : ∀ n c a B, MeasurableSet B → B ⊆ W c a →
      (∫ x in B, f c (τ n) x) = ∫ x in T c a '' B, f a (τ n) x := by
    intro n c a B hB hBW
    have hImage : T c a '' B ⊆ W a c := by
      rw [← (hGeom c a).2]
      exact Set.image_mono hBW
    have hRad : 0 < radius c.val / radius a.val := div_pos (hRadius c) (hRadius a)
    have hEqB : f a (τ n) =ᵐ[((volume : Measure E4).restrict (T c a '' B))] eChart n a :=
      ae_mono ((Measure.restrict_mono hImage le_rfl).trans (hWμ a c)) (hDensity a n)
    have hInt : Integrable (f a (τ n)) ((volume : Measure E4).restrict (T c a '' B)) :=
      (hIntegrable a n).restrict.congr (Filter.EventuallyEq.symm hEqB)
    obtain ⟨_, _, _, hPull⟩ :=
      OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap.the_actual_affine_overlap_measure_has_its_fourth_power_factor
        ((radius a.val)⁻¹ • (c.val - a.val)) (radius c.val / radius a.val) B hRad hB
    have hTransferred : (∫ x in B, f a (τ n) (T c a x)) =
        ((radius c.val / radius a.val)^4)⁻¹ * ∫ y in T c a '' B, f a (τ n) y := by
      rw [hForm c a] at hInt ⊢
      exact hPull (f a (τ n)) hInt
    calc
      (∫ x in B, f c (τ n) x) =
          ∫ x in B, (radius c.val / radius a.val)^4 * f a (τ n) (T c a x) :=
        integral_congr_ae (ae_mono (Measure.restrict_mono hBW le_rfl) (hMass n c a))
      _ = _ := by
        rw [integral_const_mul, hTransferred, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 4 hRad.ne'), one_mul]

  have hUbound (i : I) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n k,
      ∀ᵐ x ∂(volume.restrict U), ‖aRead i n k x‖ ≤ B :=
    stage_uniform_bound b (aRead i) (v i) (vLim i) hOpenU.measurableSet hUK (hReps i) (hLimit i)
  choose B hB₀ hB using hUbound
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨op, hOp, hOpBound⟩ := read.bound
  have hReadBound (z : V) : ‖matrixRead z‖ ≤ op * ‖z‖ := by
    rw [← hRead]
    exact hOpBound z
  let R := C₃ * (2 * |M| + |1 + E + 8| * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * δ)))
  let D := C₆ * (2 * |M| + |1 + E + 8| * R + Q * R ^ 2)
  let Dv := (m : ℝ) * D
  have hDv : 0 ≤ Dv := by dsimp [Dv, D]; positivity
  have hStage (n : ℕ) (i : I) (O : Set E4) (hO : IsOpen O) (hOU : O ⊆ U) :
      let ν := (volume : Measure E4).restrict O
      (∀ k, MemLp (aRead i n k) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖aRead i n k x‖ ≤ B i) ∧
      ∀ l k, MemLp (jRead i n l k) 6 ν ∧ lpNorm (jRead i n l k) 6 ν ≤ Dv ∧
        overlapWeakDerivative O (fun x => matrixRead (aRead i n k x))
          (fun x => matrixRead (jRead i n l k x)) l := by
    intro ν
    have hInner := hOU.trans hUInner
    have hOB := hOU.trans hUBall
    have hMeasInner : ν ≤ (volume : Measure E4).restrict innerBall :=
      Measure.restrict_mono hInner le_rfl
    obtain ⟨ha, hJ, hWeak⟩ := stage_color_graph_and_bound b (a i (τ n)) (a₄ i (τ n)) (dm i (τ n))
      E 8 Q C₃ C₆ C_sec δ M hQ hC₃ hC₆ (hW16 i n).1 (hW16 i n).2
    have hNative := stage_native_weak_rows b (a i (τ n)) O hOB
      (fun z k => (ha z k).mono_measure hMeasInner)
      (fun z l k => (hJ z l k).1.mono_measure hMeasInner)
      (hWeak O hO hInner)
    refine ⟨fun k => ?_, fun l k => ?_⟩
    · have hb : ∀ᵐ x ∂ν, ‖aRead i n k x‖ ≤ B i :=
        ae_mono (Measure.restrict_mono hOU le_rfl) (hB i n k)
      exact ⟨memLp_top_of_bound (hNative.1 k).aestronglyMeasurable (B i) hb, hb⟩
    · let G := fun z => derivativeColor b (a i (τ n)) z l k
      have hFullMem (z : Fin m) : MemLp (G z) 6 ((volume : Measure E4).restrict innerBall) :=
        (hJ z l k).1
      have hEq : d197_recover b G = jRead i n l k := funext fun x =>
        (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 _
      refine ⟨?_, ?_, ?_⟩
      · rw [← hEq]
        exact same_color_sum_memLp b G (fun z => (hFullMem z).mono_measure hMeasInner)
      · rw [← hEq]
        exact same_color_sum_lpSix b G (fun z => (hFullMem z).mono_measure hMeasInner) D
          (fun z => (lpSix_mono_measure (hFullMem z) hMeasInner).trans (hJ z l k).2)
      · simpa only [hRead] using read_native_weak_rows read hOB hNative l k
  let F := mulBoundConst * op
  let H := fun i j => lpNorm (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict (W i j))
  let Br := fun i j => σ i j * B j
  let Dr := fun i j => (σ i j) ^ 2 *
    ((ENNReal.ofReal (jac i j) ^ (1 / (6 : ℝ≥0∞)).toReal).toReal * Dv)
  let q := fun i j => F * (B i + Br i j)
  let budget := fun i j => H i j + q i j * H i j +
    (F * q i j * (B i + Br i j)) * H i j + F * (Dv + Dr i j)
  have hF₀ : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp.le
  have hBr (i j : I) : 0 ≤ Br i j := mul_nonneg (hσ i j).le (hB₀ j)
  have hDr (i j : I) : 0 ≤ Dr i j := by dsimp [Dr]; positivity
  have hBudget (i j : I) : 0 ≤ budget i j := by
    have hH : 0 ≤ H i j := lpNorm_nonneg
    have hq : 0 ≤ q i j := mul_nonneg hF₀ (add_nonneg (hB₀ i) (hBr i j))
    exact add_nonneg
      (add_nonneg (add_nonneg hH (mul_nonneg hq hH))
        (mul_nonneg (mul_nonneg (mul_nonneg hF₀ hq) (add_nonneg (hB₀ i) (hBr i j))) hH))
      (mul_nonneg hF₀ (add_nonneg hDv (hDr i j)))
  refine ⟨(fun hι => hι.comp (hTail.comp hτ)), (fun n i j x => ⟨hPhysical n i j x, hRatio n i j⟩),
    hGeom, (fun n i x => (hCocycle n).2.1 i x),
    (fun n i j l x => ⟨(hCocycle n).1 i j l x, (hCocycle n).2.2 i j l x⟩),
    hCurvature, hMass, hIntegral, ∑ i, ∑ j, budget i j,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hBudget i j)), ?_⟩
  intro n i j ν
  have hLe : ν ≤ μ := hWμ i j
  let ν' := (volume : Measure E4).restrict (W j i)
  have hLe' : ν' ≤ μ := hWμ j i
  obtain ⟨hLeftA, hLeftJ⟩ := hStage n i (W i j) (hGeom i j).1 (hSub i j)
  obtain ⟨hRightA, hRightJ⟩ := hStage n j (W j i) (hGeom j i).1 (hSub j i)
  obtain ⟨hLeftG, hLeftP⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
    (W i j) (g i (τ n)) (aGauge i (τ n)) (hGeom i j).1 ((hSub i j).trans hUBall)
      (hGauge i n).1 (hGauge i n).2
  obtain ⟨hRightG, hRightP⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
    (W j i) (g j (τ n)) (aGauge j (τ n)) (hGeom j i).1 ((hSub j i).trans hUBall)
      (hGauge j n).1 (hGauge j n).2
  let O' := S n i j '' W i j
  have hImage : O' = W j i := by
    change S n i j '' W i j = W j i
    rw [hS, (hGeom i j).2]
  have hRightOB : O' ⊆ Ball := by
    rw [hImage]
    exact (hSub j i).trans hUBall
  have hRightGauge : MemLp (fun x => (aGauge j (τ n) x : Matrix2)) ⊤ (volume.restrict O') := by
    rw [hImage]
    exact hRightG
  have hRightGaugeJet (i' : Fin 4) :
      MemLp (fun x => (g j (τ n)).2.1 i' x) 2 (volume.restrict O') ∧
      overlapWeakDerivative O' (fun x => (aGauge j (τ n) x : Matrix2))
        (fun x => (g j (τ n)).2.1 i' x) i' := by
    rw [hImage]
    exact hRightP i'
  have hRightSource : ∀ᵐ x ∂((volume : Measure E4).restrict O'), ∀ i',
      (g j (τ n)).2.1 i' x =
        (aGauge j (τ n) x : Matrix2) * matrixRead (scale n j • A (k n) i' (ψ n j x)) -
          matrixRead (aRead j n i' x) * (aGauge j (τ n) x : Matrix2) := by
    rw [hImage]
    exact ae_mono hLe' (hSource j n)
  have hRightField (i' : Fin 4) : MemLp (aRead j n i') ⊤ (volume.restrict O') := by
    rw [hImage]
    exact (hRightA i').1
  have hRightJet (l i' : Fin 4) :
      MemLp (jRead j n l i') 6 (volume.restrict O') ∧
      overlapWeakDerivative O' (fun x => matrixRead (aRead j n i' x))
        (fun x => matrixRead (jRead j n l i' x)) l := by
    rw [hImage]
    exact ⟨(hRightJ l i').1, (hRightJ l i').2.2⟩
  have hRelative : overlapRelativeW26 (W i j) (h n i j)
      (aRead i n) (aR i j n) (jRead i n) (jR i j n) := by
    have hLeftSource := ae_mono hLe (hSource i n)
    have hRel := the_same_actual_different_coulomb_charts_return_their_common_native_relative_w26
      (center n i) (center n j) (scale n i) (scale n j) (W i j)
      (aGauge i (τ n)) (aGauge j (τ n)) (A (k n)) (aRead i n) (aRead j n)
      (fun i' x => (g i (τ n)).2.1 i' x) (fun i' x => (g j (τ n)).2.1 i' x)
      (jRead i n) (jRead j n) (hScale n i) (hScale n j) (hGeom i j).1 ((hSub i j).trans hUBall)
      hRightOB hLeftG hRightGauge hLeftP hRightGaugeJet hLeftSource hRightSource
      (fun i' => ⟨(hLeftA i').1, hRightField i'⟩)
      (fun l i' => ⟨(hLeftJ l i').1, (hRightJet l i').1, (hLeftJ l i').2.2, (hRightJet l i').2⟩)
    change overlapRelativeW26 (W i j)
      (overlapGaugeValue (aGauge i (τ n)) (aGauge j (τ n) ∘ S n i j))
      (aRead i n) (fun i' x => (scale n i / scale n j) • aRead j n i' (S n i j x))
      (jRead i n) (fun l i' x => (scale n i / scale n j)^2 • jRead j n l i' (S n i j x))
      at hRel
    simpa only [hS n i j, hRatio n i j] using hRel
  have hPullA (i' : Fin 4) : ∀ᵐ x ∂ν, ‖aR i j n i' x‖ ≤ Br i j := by
    have hAe : ∀ᵐ x ∂(ENNReal.ofReal (jac i j) • ν'), ‖aRead j n i' x‖ ≤ B j :=
      Measure.ae_smul_measure (hRightA i').2 _
    filter_upwards [(hMap i j).quasiMeasurePreserving.tendsto_ae.eventually hAe] with x hx
    change ‖σ i j • aRead j n i' (T i j x)‖ ≤ Br i j
    rw [norm_smul, Real.norm_of_nonneg (hσ i j).le]
    exact mul_le_mul_of_nonneg_left hx (hσ i j).le
  have hPullJ (l i' : Fin 4) :
      MemLp (jR i j n l i') 6 ν ∧ lpNorm (jR i j n l i') 6 ν ≤ Dr i j := by
    obtain ⟨hMem, hEq⟩ := affine_lpSix (hJac i j) (hMap i j) (hRightJ l i').1
    refine ⟨hMem.const_smul ((σ i j)^2), ?_⟩
    change lpNorm (fun x => (σ i j)^2 • (jRead j n l i' ∘ T i j) x) 6 ν ≤ Dr i j
    rw [lpSix_const_smul, hEq, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hRightJ l i').2.1 ENNReal.toReal_nonneg) (sq_nonneg _)
  have hBounds := relative_overlap_bounds (W i j) ((hSub i j).trans hUBall) op hOp.le hReadBound
    (h n i j) (aRead i n) (aR i j n) (jRead i n) (jR i j n) (B i) (Br i j) Dv (Dr i j)
    (hB₀ i) (hBr i j) hDv (hDr i j) hRelative
    (fun x => su2_norm_le_one _) (fun i' => (hLeftA i').2) hPullA
    (fun l i' => ⟨(hLeftJ l i').1, (hLeftJ l i').2.1⟩) hPullJ
  have hLeBudget : budget i j ≤ ∑ i, ∑ j, budget i j :=
    (Finset.single_le_sum (fun j _ => hBudget i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hBudget i j)
        (Finset.mem_univ i))
  exact ⟨hRelative, hBounds.2.1.trans hLeBudget,
    (fun i' => (hBounds.2.2.1 i').trans hLeBudget),
    (fun l i' => (hBounds.2.2.2 l i').trans hLeBudget)⟩

#print axioms the_same_synchronized_separator_gauges_keep_their_measured_overlaps

end KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps
