import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 750000
set_option linter.unusedTactic false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateActualHolderMollifierUniformLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped MeasureTheory _root_.Topology ContDiff ENNReal NNReal Pointwise BigOperators
open scoped BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B494:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7f8c728964d9_B494_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B494" then
    IO.FS.withFile "B494_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem weighted_integrable (μ : Measure E4) [IsFiniteMeasureOnCompacts μ]
    (k v : E4 → ℝ) (hk : Continuous k) (hv : Continuous v)
    (hkCompact : HasCompactSupport k) :
    Integrable (fun z : E4 => k z * v z) μ := by
  apply (hk.mul hv).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport k) hkCompact
  intro z hz
  apply subset_tsupport
  apply Function.mem_support.mpr
  intro hz₀
  exact (Function.mem_support.mp hz) (by simp [hz₀])

private theorem bound_tendsto_zero (A : ℝ) :
    Tendsto (fun ε : ℝ => A * |ε| ^ (1 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have habs0 : ContinuousAt (fun ε : ℝ => |ε|) (0 : ℝ) := continuous_abs.continuousAt
  have habs : Tendsto (fun ε : ℝ => |ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using habs0.tendsto.comp hid
  have hpow := habs.rpow_const_nhds_zero (by norm_num : 0 < (1 / 3 : ℝ))
  simpa only [mul_zero] using hpow.const_mul A

run_cmd recordBoundary "ACTUAL_INTEGRABILITY_AND_SCALAR_LIMIT"

theorem original_same_holder_field_mollifier_uniform_limit :
  let μ : Measure E4 := volume;
    ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
      (∀ z : E4, 0 ≤ k z) → (∫ z : E4, k z ∂μ) = 1 →
    ∀ (u : E4 → ℝ), Continuous u →
    ∀ (A : ℝ), 0 ≤ A →
      (∀ x y : E4, ‖u x - u y‖ ≤ A * (dist x y) ^ (1 / 3 : ℝ)) →
      let m := fun (ε : ℝ) (x : E4) => ∫ z : E4, k z • u (x - ε • z) ∂μ;
      (∀ (ε : ℝ) (x : E4), ‖m ε x - u x‖ ≤ A * |ε| ^ (1 / 3 : ℝ)) ∧
        TendstoUniformly m u (𝓝[>] (0 : ℝ)) := by
  dsimp only
  intro k hk hkSupport hkNonneg hMass u hu A hA hHolder
  let μ : Measure E4 := volume
  let m := fun (ε : ℝ) (x : E4) => ∫ z : E4, k z • u (x - ε • z) ∂μ
  have hkCompact : HasCompactSupport k :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset (isClosed_tsupport k) hkSupport
  have hkInt : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hkCompact
  have hEstimate (ε : ℝ) (x : E4) : ‖m ε x - u x‖ ≤ A * |ε| ^ (1 / 3 : ℝ) := by
    let v : E4 → ℝ := fun z => u (x - ε • z)
    let B : ℝ := A * |ε| ^ (1 / 3 : ℝ)
    have hv : Continuous v := hu.comp (continuous_const.sub (continuous_id.const_smul ε))
    have hkv : Integrable (fun z : E4 => k z * v z) μ :=
      weighted_integrable μ k v hk.continuous hv hkCompact
    have hkc : Integrable (fun z : E4 => k z * u x) μ := hkInt.mul_const (u x)
    have hCenter : m ε x - u x = ∫ z : E4, k z • (v z - u x) ∂μ := by
      change (∫ z : E4, k z * v z ∂μ) - u x = ∫ z : E4, k z * (v z - u x) ∂μ
      simp_rw [mul_sub]
      rw [integral_sub hkv hkc, integral_mul_const (u x) k, hMass, one_mul]
    have hPoint (z : E4) : ‖k z • (v z - u x)‖ ≤ B * k z := by
      by_cases hz : z ∈ Function.support k
      · have hBall : z ∈ Metric.closedBall (0 : E4) 1 := hkSupport (subset_tsupport k hz)
        have hzNorm : ‖z‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hBall
        have hDist : dist (x - ε • z) x ≤ |ε| := by
          calc
            dist (x - ε • z) x = |ε| * ‖z‖ := by
              rw [dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
            _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hzNorm (abs_nonneg _)
            _ = |ε| := mul_one _
        have hvBound : ‖v z - u x‖ ≤ B :=
          (hHolder (x - ε • z) x).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hDist (by norm_num)) hA)
        rw [norm_smul, Real.norm_of_nonneg (hkNonneg z)]
        exact (mul_le_mul_of_nonneg_left hvBound (hkNonneg z)).trans_eq (mul_comm _ _)
      · have hz₀ : k z = 0 := Function.notMem_support.mp hz
        simp [hz₀]
    have hMajor : Integrable (fun z : E4 => B * k z) μ := hkInt.const_mul B
    calc
      ‖m ε x - u x‖ = ‖∫ z : E4, k z • (v z - u x) ∂μ‖ := congrArg norm hCenter
      _ ≤ ∫ z : E4, B * k z ∂μ :=
        norm_integral_le_of_norm_le hMajor (Filter.Eventually.of_forall hPoint)
      _ = B := by rw [integral_const_mul, hMass, mul_one]
  run_tac do
    liftM (recordBoundary "SAME_FIELD_POINTWISE_ESTIMATE")
  refine ⟨hEstimate, ?_⟩
  change TendstoUniformly m u (𝓝[>] (0 : ℝ))
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A * |ε| ^ (1 / 3 : ℝ) < δ :=
    (bound_tendsto_zero A).eventually (gt_mem_nhds hδ)
  filter_upwards [hSmall] with ε hε
  intro x
  rw [dist_comm, dist_eq_norm]
  exact (hEstimate ε x).trans_lt hε

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateActualHolderMollifierUniformLimit
