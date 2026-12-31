import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff _root_.Topology MeasureTheory ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B265:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2cdcba068658_B265_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B265" then
    IO.FS.withFile "B265_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ : Measure E4 := volume
private abbrev H := Lp Coordinates 2 μ

private def unitBump : ContDiffBump (0 : E4) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private abbrev kernel : E4 → ℝ := unitBump.normed μ

private theorem kernel_smooth : ContDiff ℝ ∞ kernel := unitBump.contDiff_normed

private theorem kernel_support : tsupport kernel = Metric.closedBall (0 : E4) 1 :=
  unitBump.tsupport_normed_eq

private theorem kernel_compact : HasCompactSupport kernel := unitBump.hasCompactSupport_normed

private theorem kernel_nonneg (z : E4) : 0 ≤ kernel z := unitBump.nonneg_normed z

private theorem kernel_integral : (∫ z : E4, kernel z ∂μ) = 1 := unitBump.integral_normed

run_cmd recordBoundary "ACTUAL_NORMALIZED_UNIT_BALL_KERNEL_END"

private theorem translation_preserves (z : E4) :
    MeasurePreserving (fun x : E4 => x + -z) μ μ :=
  measurePreserving_add_right μ (-z)

private def translation (z : E4) : H →ₗᵢ[ℝ] H :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : E4 => x + -z) (translation_preserves z)

private def translationFamily : C(E4, C(E4, E4)) :=
  (ContinuousMap.mk (fun zx : E4 × E4 => zx.2 + -zx.1)
    (continuous_snd.add continuous_fst.neg)).curry

private theorem translation_ae (z : E4) (u : H) :
    (fun x : E4 => (translation z u) x) =ᵐ[μ] fun x : E4 => u (x - z) := by
  change (fun x : E4 => (Lp.compMeasurePreserving (fun y : E4 => y + -z)
    (translation_preserves z) u) x) =ᵐ[μ] fun x : E4 => u (x - z)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    Lp.coeFn_compMeasurePreserving u (translation_preserves z)

private theorem translation_continuous (u : H) : Continuous (fun z : E4 => translation z u) := by
  exact continuous_const.compMeasurePreservingLp translationFamily.continuous
    translation_preserves (by norm_num)

private theorem translation_zero (u : H) : translation 0 u = u := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae 0 u

run_cmd recordBoundary "ACTUAL_L2_TRANSLATION_VALUE_ISOMETRY_CONTINUITY_END"

private abbrev integrand (u : H) (ε : ℝ) (z : E4) : H :=
  kernel z • translation (ε • z) u

private theorem integrand_continuous (u : H) (ε : ℝ) :
    Continuous (integrand u ε) := by
  have hscale : Continuous (fun z : E4 => ε • z) := by fun_prop
  exact kernel_smooth.continuous.smul ((translation_continuous u).comp hscale)

private theorem integrand_integrable (u : H) (ε : ℝ) :
    Integrable (integrand u ε) μ := by
  apply (integrand_continuous u ε).integrable_of_hasCompactSupport
  exact kernel_compact.smul_right (f' := fun z : E4 => translation (ε • z) u)

private theorem integrand_norm (u : H) (ε : ℝ) (z : E4) :
    ‖integrand u ε z‖ = kernel z * ‖u‖ := by
  change ‖kernel z • translation (ε • z) u‖ = _
  rw [norm_smul, (translation (ε • z)).norm_map, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg z)]

private theorem average_contractive (u : H) (ε : ℝ) :
    ‖∫ z : E4, integrand u ε z ∂μ‖ ≤ ‖u‖ := calc
  ‖∫ z : E4, integrand u ε z ∂μ‖ ≤ ∫ z : E4, ‖integrand u ε z‖ ∂μ :=
    norm_integral_le_integral_norm _
  _ = ∫ z : E4, kernel z * ‖u‖ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (integrand_norm u ε))
  _ = ‖u‖ := by rw [integral_mul_const, kernel_integral, one_mul]

run_cmd recordBoundary "BOCHNER_NORMALIZED_CONTRACTIVE_AVERAGE_END"

private theorem average_tendsto (u : H) :
    Tendsto (fun ε : ℝ => ∫ z : E4, integrand u ε z ∂μ) (𝓝 (0 : ℝ)) (𝓝 u) := by
  have h : Tendsto (fun ε : ℝ => ∫ z : E4, integrand u ε z ∂μ) (𝓝 (0 : ℝ))
      (𝓝 (∫ z : E4, kernel z • u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : E4 => kernel z * ‖u‖)
    · exact Filter.Eventually.of_forall fun ε => (integrand_integrable u ε).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ε =>
        Filter.Eventually.of_forall fun z => (integrand_norm u ε z).le)
    · exact (unitBump.integrable_normed (μ := μ)).mul_const ‖u‖
    · apply Filter.Eventually.of_forall
      intro z
      have hscale : Continuous (fun ε : ℝ => ε • z) := continuous_id.smul continuous_const
      have hz : Continuous (fun ε : ℝ => integrand u ε z) :=
        (continuous_const (y := kernel z)).smul ((translation_continuous u).comp hscale)
      simpa only [integrand, zero_smul, translation_zero] using
        hz.continuousAt.tendsto (x := (0 : ℝ))
  simpa only [integral_smul_const, kernel_integral, one_smul] using h

run_cmd recordBoundary "ACTUAL_L2_STRONG_CONVERGENCE_END"

theorem exists_actual_four_coordinate_l2_mollification :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let H := Lp C 2 (volume : Measure E4);
  ∃ (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H),
    ContDiff ℝ ∞ k ∧
    tsupport k = Metric.closedBall (0 : E4) 1 ∧
    HasCompactSupport k ∧
    (∀ z : E4, 0 ≤ k z ∧ k (-z) = k z) ∧
    (∫ z : E4, k z ∂(volume : Measure E4)) = 1 ∧
    (∀ (z : E4) (u : H), (fun x : E4 => (T z u) x) =ᵐ[(volume : Measure E4)]
      fun x : E4 => u (x - z)) ∧
    (∀ u : H, Continuous (fun z : E4 => T z u)) ∧
    (∀ (u : H) (ε : ℝ), Integrable (fun z : E4 => k z • T (ε • z) u)
      (volume : Measure E4)) ∧
    (∀ (u : H) (ε : ℝ), ‖∫ z : E4, k z • T (ε • z) u ∂(volume : Measure E4)‖ ≤ ‖u‖) ∧
    (∀ u : H, Tendsto (fun ε : ℝ =>
      ∫ z : E4, k z • T (ε • z) u ∂(volume : Measure E4))
      (𝓝 (0 : ℝ)) (𝓝 u)) := by
  exact ⟨kernel, translation, kernel_smooth, kernel_support, kernel_compact,
    fun z => ⟨kernel_nonneg z, unitBump.normed_neg z⟩, kernel_integral,
    translation_ae, translation_continuous, integrand_integrable, average_contractive, average_tendsto⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier

set_option linter.ambiguousOpen false
