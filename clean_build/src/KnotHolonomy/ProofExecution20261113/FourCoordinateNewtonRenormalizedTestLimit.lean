import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRenormalizedTestLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Filter Set
open scoped ContDiff MeasureTheory _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B303:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8baa73895622_B303_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B303" then
    IO.FS.withFile "B303_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev centeredBall (R : ℝ) : Set E4 := Metric.ball (0 : E4) R

private abbrev rightZero : Filter ℝ := 𝓝[Ioi (0 : ℝ)] (0 : ℝ)

private def singularKernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private def regularizedKernel (ε : ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
    (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3)

private def testProduct (φ : E4 → ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  singularKernel i j x * (φ x - φ 0)

private def regularizedTestProduct (φ : E4 → ℝ) (i j : Fin 4) (ε : ℝ) (x : E4) : ℝ :=
  regularizedKernel ε i j x * (φ x - φ 0)

private theorem singular_kernel_measurable (i j : Fin 4) :
    Measurable (singularKernel i j) := by
  have hi : Measurable (fun x : E4 => x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable
  have hj : Measurable (fun x : E4 => x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable
  unfold singularKernel
  fun_prop

private theorem testProduct_measurable (φ : E4 → ℝ) (hφ : Continuous φ) (i j : Fin 4) :
    Measurable (testProduct φ i j) :=
  (singular_kernel_measurable i j).mul (hφ.measurable.sub measurable_const)

private theorem smooth_test_sub_le (R : ℝ) (hR : 0 < R) (φ : E4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ centeredBall R, ‖φ x - φ 0‖ ≤ M * ‖x‖ := by
  have hContinuous : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨m, hm⟩ :=
    (isCompact_closedBall (0 : E4) R).bddAbove_image hContinuous.norm.continuousOn
  refine ⟨max m 0, le_max_right m 0, ?_⟩
  intro x hx
  have hBound (y : E4) (hy : y ∈ Metric.closedBall (0 : E4) R) :
      ‖fderiv ℝ φ y‖ ≤ max m 0 :=
    (hm ⟨y, hy, rfl⟩).trans (le_max_left m 0)
  have h := (convex_closedBall (0 : E4) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hφ.differentiable (by simp) y) hBound
    (Metric.mem_closedBall_self hR.le) (Metric.ball_subset_closedBall hx)
  simpa only [sub_zero] using h

private theorem inverse_cube_integrableOn (R : ℝ) :
    IntegrableOn (fun x : E4 => (‖x‖ ^ 3)⁻¹) (centeredBall R) volume := by
  apply (integrableOn_fun_norm_addHaar (volume : Measure E4)
    (f := fun r : ℝ => (r ^ 3)⁻¹)).2
  have hDimension : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  simp only [hDimension, Nat.reduceSub]
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 R) volume :=
    continuous_const.integrableOn_Icc
  refine (hOne.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro r hr
  change (1 : ℝ) = (r ^ 3 : ℝ) • (r ^ 3)⁻¹
  rw [smul_eq_mul, mul_inv_cancel₀ (pow_ne_zero 3 hr.1.ne')]

private theorem testProduct_integrableOn (R : ℝ) (hR : 0 < R) (φ : E4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i j : Fin 4) :
    IntegrableOn (testProduct φ i j) (centeredBall R) volume := by
  obtain ⟨M, _, hM⟩ := smooth_test_sub_le R hR φ hφ
  let C : ℝ := (5 / (2 * Real.pi ^ 2)) * M
  have hMajorant : IntegrableOn (fun x : E4 => C * (‖x‖ ^ 3)⁻¹) (centeredBall R) volume :=
    (inverse_cube_integrableOn R).const_mul C
  refine hMajorant.mono' (testProduct_measurable φ hφ.continuous i j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball :
    MeasurableSet (centeredBall R))] with x hx
  by_cases hx0 : x = 0
  · subst x
    simp [testProduct]
  have hK : ‖singularKernel i j x‖ ≤ (5 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 4 := by
    simpa only [Real.norm_eq_abs, singularKernel] using
      ((FourCoordinateNewtonHessianKernelBounds.newton_hessian_kernel_size_and_derivative_bounds
        i j).2 x hx0).1
  rw [testProduct, norm_mul]
  calc
    _ ≤ ((5 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 4) * (M * ‖x‖) :=
      mul_le_mul hK (hM x hx) (norm_nonneg _) (by positivity)
    _ = _ := by
      have hNorm := (norm_pos_iff.mpr hx0).ne'
      unfold C
      field_simp [hNorm, Real.pi_ne_zero]

run_cmd recordBoundary "B298_MEAN_VALUE_RADIAL_DOMINATION_END"

private def damping (ε : ℝ) (x : E4) : ℝ :=
  (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ^ 3

private theorem damping_bounds (ε : ℝ) (x : E4) :
    0 ≤ damping ε x ∧ damping ε x ≤ 1 := by
  have hNormSq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hDen : 0 ≤ ‖x‖ ^ 2 + ε ^ 2 := add_nonneg hNormSq (sq_nonneg _)
  have hRatio : 0 ≤ ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := div_nonneg hNormSq hDen
  exact ⟨pow_nonneg hRatio _, pow_le_one₀ hRatio
    (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg ε)) hDen)⟩

private theorem regularized_kernel_eq_damping (ε : ℝ) (i j : Fin 4) (x : E4) :
    regularizedKernel ε i j x = damping ε x * singularKernel i j x := by
  by_cases hx : x = 0
  · subst x
    simp [regularizedKernel, damping]
  have hNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hDen : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hNorm 2) (sq_nonneg ε)
  by_cases hij : i = j <;> simp only
    [regularizedKernel, damping, singularKernel, hij, ite_true, ite_false] <;>
    field_simp [hDen.ne', hNorm.ne', Real.pi_ne_zero]
  all_goals ring

private theorem regularized_test_eq_damping (φ : E4 → ℝ) (i j : Fin 4) (ε : ℝ) (x : E4) :
    regularizedTestProduct φ i j ε x = damping ε x * testProduct φ i j x := by
  unfold regularizedTestProduct testProduct
  rw [regularized_kernel_eq_damping ε i j x, mul_assoc]

private theorem regularized_test_norm_le (φ : E4 → ℝ) (i j : Fin 4) (ε : ℝ) (x : E4) :
    ‖regularizedTestProduct φ i j ε x‖ ≤ ‖testProduct φ i j x‖ := by
  obtain ⟨hNonneg, hLe⟩ := damping_bounds ε x
  rw [regularized_test_eq_damping, norm_mul, Real.norm_of_nonneg hNonneg]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hLe (norm_nonneg (testProduct φ i j x))

private theorem damping_measurable (ε : ℝ) : Measurable (damping ε) := by
  unfold damping
  fun_prop

private theorem regularized_test_measurable (φ : E4 → ℝ) (hφ : Continuous φ)
    (i j : Fin 4) (ε : ℝ) : Measurable (regularizedTestProduct φ i j ε) := by
  have hEq : regularizedTestProduct φ i j ε =
      fun x => damping ε x * testProduct φ i j x :=
    funext (regularized_test_eq_damping φ i j ε)
  rw [hEq]
  exact (damping_measurable ε).mul (testProduct_measurable φ hφ i j)

private theorem damping_tendsto {x : E4} (hx : x ≠ 0) :
    Tendsto (fun ε => damping ε x) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hNormSq : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hDen : Continuous (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hContinuous : Continuous (fun ε : ℝ => damping ε x) := by
    unfold damping
    exact (continuous_const.div hDen
      (fun ε => (add_pos_of_pos_of_nonneg hNormSq (sq_nonneg ε)).ne')).pow 3
  have hZero : damping 0 x = 1 := by simp [damping, hNormSq.ne']
  rw [← hZero]
  exact hContinuous.continuousAt

private theorem regularized_test_tendsto (φ : E4 → ℝ) (i j : Fin 4) (x : E4) :
    Tendsto (fun ε => regularizedTestProduct φ i j ε x) rightZero (𝓝 (testProduct φ i j x)) := by
  by_cases hx : x = 0
  · subst x
    simp [regularizedTestProduct, testProduct]
  simp_rw [regularized_test_eq_damping]
  simpa only [one_mul] using
    ((damping_tendsto hx).mono_left nhdsWithin_le_nhds).mul
      (tendsto_const_nhds (x := testProduct φ i j x))

private theorem regularized_test_integrals (R : ℝ) (φ : E4 → ℝ) (hφ : Continuous φ)
    (i j : Fin 4) (hTest : IntegrableOn (testProduct φ i j) (centeredBall R) volume) :
    (∀ ε : ℝ, 0 < ε → IntegrableOn (regularizedTestProduct φ i j ε) (centeredBall R) volume) ∧
    Tendsto (fun ε : ℝ => ∫ x : E4 in centeredBall R, regularizedTestProduct φ i j ε x)
      rightZero (𝓝 (∫ x : E4 in centeredBall R, testProduct φ i j x)) := by
  have hIntegrable (ε : ℝ) :
      IntegrableOn (regularizedTestProduct φ i j ε) (centeredBall R) volume :=
    hTest.norm.mono' (regularized_test_measurable φ hφ i j ε).aestronglyMeasurable
      (Eventually.of_forall (regularized_test_norm_le φ i j ε))
  refine ⟨fun ε _ => hIntegrable ε, ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun x : E4 => ‖testProduct φ i j x‖)
    (Eventually.of_forall (fun ε => (hIntegrable ε).aestronglyMeasurable))
    (Eventually.of_forall (fun ε => Eventually.of_forall (regularized_test_norm_le φ i j ε)))
    hTest.norm (Eventually.of_forall (regularized_test_tendsto φ i j))

run_cmd recordBoundary "REGULARIZED_TEST_INTEGRAL_LIMIT_END"

private def outsideRadius (ε : ℝ) : Set E4 := {x : E4 | ε < ‖x‖}

private theorem outside_radius_measurable (ε : ℝ) : MeasurableSet (outsideRadius ε) :=
  measurableSet_lt measurable_const continuous_norm.measurable

private theorem cutoff_integral_eq (R ε : ℝ) (f : E4 → ℝ) :
    (∫ x : E4 in centeredBall R, (outsideRadius ε).indicator f x) =
      ∫ x : E4 in {x : E4 | ε < ‖x‖ ∧ ‖x‖ < R}, f x := by
  have hSet : centeredBall R ∩ outsideRadius ε = {x : E4 | ε < ‖x‖ ∧ ‖x‖ < R} := by
    ext x
    simp [centeredBall, outsideRadius, Metric.mem_ball, dist_zero_right, and_comm]
  rw [setIntegral_indicator (outside_radius_measurable ε), hSet]

private theorem annulus_test_limit (R : ℝ) (φ : E4 → ℝ) (i j : Fin 4)
    (hTest : IntegrableOn (testProduct φ i j) (centeredBall R) volume) :
    Tendsto (fun ε : ℝ => ∫ x : E4 in {x : E4 | ε < ‖x‖ ∧ ‖x‖ < R}, testProduct φ i j x)
      rightZero (𝓝 (∫ x : E4 in centeredBall R, testProduct φ i j x)) := by
  simp_rw [← cutoff_integral_eq R]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : E4 => ‖testProduct φ i j x‖)
  · exact Eventually.of_forall fun ε =>
      hTest.aestronglyMeasurable.indicator (outside_radius_measurable ε)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self (s := outsideRadius ε) (testProduct φ i j) x
  · exact hTest.norm
  · apply Eventually.of_forall
    intro x
    by_cases hx : x = 0
    · subst x
      simp [testProduct, Set.indicator]
    have hSmall : ∀ᶠ ε : ℝ in rightZero, ε < ‖x‖ :=
      (eventually_lt_nhds (norm_pos_iff.mpr hx)).filter_mono nhdsWithin_le_nhds
    apply (tendsto_const_nhds (x := testProduct φ i j x)).congr'
    filter_upwards [hSmall] with ε hε
    exact (indicator_of_mem (show x ∈ outsideRadius ε from hε) (testProduct φ i j)).symm

run_cmd recordBoundary "ACTUAL_CUTOFF_TEST_LIMIT_END"

theorem original_hessian_renormalized_test_limits :
    ∀ (R : ℝ), 0 < R → ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ →
      let S := Metric.ball (0 : E4) R;
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      let L := fun (ε : ℝ) (i j : Fin 4) (x : E4) =>
        ((if i = j then ‖x‖ ^ 2 else 0) - 4 * x i * x j) /
           (2 * Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      ∀ i j : Fin 4,
        let f := fun x : E4 => K i j x * (φ x - φ 0);
        let fε := fun (ε : ℝ) (x : E4) => L ε i j x * (φ x - φ 0);
        IntegrableOn f S volume ∧
        (∀ ε : ℝ, 0 < ε → IntegrableOn (fε ε) S volume) ∧
        Tendsto (fun ε : ℝ => ∫ x : E4 in S, fε ε x) (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 (∫ x : E4 in S, f x)) ∧
        Tendsto (fun ε : ℝ => ∫ x : E4 in {x : E4 | ε < ‖x‖ ∧ ‖x‖ < R}, f x)
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (∫ x : E4 in S, f x)) := by
  intro R hR φ hφ
  dsimp only
  intro i j
  have hTest := testProduct_integrableOn R hR φ hφ i j
  obtain ⟨hRegularized, hRegularizedLimit⟩ := regularized_test_integrals R φ hφ.continuous i j hTest
  exact ⟨hTest, hRegularized, hRegularizedLimit, annulus_test_limit R φ i j hTest⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRenormalizedTestLimit
