import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set Filter MeasureTheory
open scoped _root_.Topology MeasureTheory

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B293:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_82992104a7fc_B293_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B293" then
    IO.FS.withFile "B293_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def radialPotential (r : ℝ) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (r ^ 2)⁻¹

private def potential (x : E4) : ℝ := radialPotential ‖x‖

private def regularizedPotential (ε : ℝ) (x : E4) : ℝ :=
  -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹

private theorem dimension_four : Module.finrank ℝ E4 = 4 :=
  finrank_euclideanSpace_fin

private theorem potential_local_integrability (R : ℝ) :
    IntegrableOn potential (Metric.ball (0 : E4) R) volume := by
  change IntegrableOn (fun x : E4 => radialPotential ‖x‖) (Metric.ball 0 R) volume
  apply (integrableOn_fun_norm_addHaar (volume : Measure E4)).2
  simp only [dimension_four, Nat.reduceSub]
  have hLinear : Continuous (fun r : ℝ => -(1 / (4 * Real.pi ^ 2)) * r) :=
    continuous_const.mul continuous_id
  have hCompact : IntegrableOn (fun r : ℝ => -(1 / (4 * Real.pi ^ 2)) * r)
      (Icc 0 R) volume := hLinear.integrableOn_Icc
  refine (hCompact.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro r hr
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  simp only [radialPotential]
  rw [smul_eq_mul]
  field_simp [hr0] <;> ring

run_cmd recordBoundary "NATIVE_BALL_LOCAL_INTEGRABILITY_END"

private theorem potential_measurable : Measurable potential :=
  measurable_const.mul (continuous_norm.pow 2).measurable.inv

private theorem potential_mul_test_integrable (φ : E4 → ℝ) (hφ : Continuous φ)
    (hφcompact : HasCompactSupport φ) :
    Integrable (fun x : E4 => potential x * φ x) volume := by
  obtain ⟨R, hR⟩ := hφcompact.isBounded.subset_ball (0 : E4)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) R).bddAbove_image hφ.norm.continuousOn
  have hSupport : Function.support (fun x : E4 => potential x * φ x) ⊆
      Metric.ball (0 : E4) R := by
    intro x hx
    apply hR
    apply subset_tsupport φ
    exact Function.mem_support.mpr (fun hzero => hx (by simp [hzero]))
  apply (integrableOn_iff_integrable_of_support_subset hSupport).mp
  change Integrable _ ((volume : Measure E4).restrict (Metric.ball 0 R))
  refine ((potential_local_integrability R).norm.const_mul M).mono'
    ((potential_measurable.mul hφ.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩)
    (norm_nonneg _)

private theorem regularized_potential_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (regularizedPotential ε) := by
  unfold regularizedPotential
  apply continuous_const.mul
  apply ((continuous_norm.pow 2).add continuous_const).inv₀
  intro x
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos hε _))

private theorem regularized_potential_mul_test_integrable (φ : E4 → ℝ) (hφ : Continuous φ)
    (hφcompact : HasCompactSupport φ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : E4 => regularizedPotential ε x * φ x) volume :=
  ((regularized_potential_continuous ε hε).mul hφ).integrable_of_hasCompactSupport
    hφcompact.mul_left

run_cmd recordBoundary "ORIGINAL_AND_REGULARIZED_TEST_PRODUCTS_END"

private theorem regularized_potential_norm_le (ε : ℝ) {x : E4} (hx : x ≠ 0) :
    ‖regularizedPotential ε x‖ ≤ ‖potential x‖ := by
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hDen : 0 ≤ ‖x‖ ^ 2 + ε ^ 2 := (add_pos_of_pos_of_nonneg hx2 hε2).le
  have hRecip : (‖x‖ ^ 2 + ε ^ 2)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ :=
    inv_anti₀ hx2 (le_add_of_nonneg_right hε2)
  simp only [regularizedPotential, potential, radialPotential, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hDen), abs_of_nonneg (inv_nonneg.mpr hx2.le)]
  exact mul_le_mul_of_nonneg_left hRecip (abs_nonneg _)

private theorem regularized_potential_tendsto {x : E4} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => regularizedPotential ε x) (𝓝 (0 : ℝ)) (𝓝 (potential x)) := by
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hDen : Continuous (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hAt : ContinuousAt (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2)⁻¹) (0 : ℝ) :=
    hDen.continuousAt.inv₀ (by simpa using hx2.ne')
  have hCont : ContinuousAt (fun ε : ℝ => regularizedPotential ε x) (0 : ℝ) :=
    continuousAt_const.mul hAt
  simpa only [regularizedPotential, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    potential, radialPotential] using hCont.tendsto

private theorem potential_test_limit (φ : E4 → ℝ) (hφ : Continuous φ)
    (hφcompact : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : E4, regularizedPotential ε x * φ x)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (∫ x : E4, potential x * φ x)) := by
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), ε ∈ Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : E4 => ‖potential x * φ x‖)
  · filter_upwards [hPositive] with ε hε
    exact (regularized_potential_mul_test_integrable φ hφ hφcompact ε hε).aestronglyMeasurable
  · apply Eventually.of_forall
    intro ε
    filter_upwards [(volume : Measure E4).ae_ne 0] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (regularized_potential_norm_le ε hx) (norm_nonneg _)
  · exact (potential_mul_test_integrable φ hφ hφcompact).norm
  · filter_upwards [(volume : Measure E4).ae_ne 0] with x hx
    exact ((regularized_potential_tendsto hx).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds

run_cmd recordBoundary "TEST_INTEGRAL_DOMINATED_CONVERGENCE_END"

theorem newton_potential_local_integrability_and_test_limit :
    let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
    let Φε := fun (ε : ℝ) (x : E4) => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2 + ε ^ 2)⁻¹;
    (∀ R : ℝ, IntegrableOn Φ (Metric.ball (0 : E4) R) volume) ∧
    ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable (fun x : E4 => Φ x * φ x) volume ∧
      (∀ ε : ℝ, 0 < ε → Integrable (fun x : E4 => Φε ε x * φ x) volume) ∧
      Tendsto (fun ε : ℝ => ∫ x : E4, Φε ε x * φ x) (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (∫ x : E4, Φ x * φ x)) := by
  refine ⟨potential_local_integrability, ?_⟩
  intro φ hφ hφcompact
  exact ⟨potential_mul_test_integrable φ hφ hφcompact,
    regularized_potential_mul_test_integrable φ hφ hφcompact,
    potential_test_limit φ hφ hφcompact⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
