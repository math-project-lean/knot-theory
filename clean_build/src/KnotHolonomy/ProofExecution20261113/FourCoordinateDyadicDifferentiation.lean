import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicDifferentiation

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B333:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cc1ed1d6c25c_B333_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B333" then
    IO.FS.withFile "B333_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume

private abbrev dyadicLength (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

private abbrev lowerEndpoint (n : ℕ) (k : Fin 4 → ℤ) (i : Fin 4) : ℝ :=
  (k i : ℝ) * dyadicLength n

private abbrev dyadicCube (n : ℕ) (k : Fin 4 → ℤ) : Set E4 :=
  {x | ∀ i : Fin 4, lowerEndpoint n k i ≤ x i ∧ x i < ((k i : ℝ) + 1) * dyadicLength n}

private abbrev dyadicCenter (n : ℕ) (k : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => lowerEndpoint n k i + dyadicLength n / 2)

private theorem length_pos (n : ℕ) : 0 < dyadicLength n := by
  unfold dyadicLength
  positivity

private theorem length_tendsto_right : Tendsto dyadicLength atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hPow : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hPow.congr fun n => ?_
    simp only [dyadicLength, zpow_neg, zpow_natCast, inv_pow]
  · exact Eventually.of_forall length_pos

private theorem cube_subset_closedBall (n : ℕ) (k : Fin 4 → ℤ) :
    dyadicCube n k ⊆ Metric.closedBall (dyadicCenter n k) (dyadicLength n) := by
  have hGeometry :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry.original_half_open_cube_volume_and_enlargement
      (lowerEndpoint n k) (dyadicLength n) (length_pos n)
  intro y hy
  apply hGeometry.2.2.2.2.1
  apply subset_closure
  intro i
  have h := hy i
  exact ⟨h.1, by simpa only [add_mul, one_mul, lowerEndpoint] using h.2⟩

run_cmd recordBoundary "B329_ACTUAL_CUBE_AND_SHRINKING_BALLS_END"

private abbrev unitMass : ℝ := μ.real (Metric.closedBall (0 : E4) 1)

private theorem ball_integral_div_pow (g : E4 → ℝ) (c : E4) (r : ℝ) (hr : 0 < r) :
    (∫ y in Metric.closedBall c r, g y ∂μ) / r ^ 4 =
      unitMass * (⨍ y in Metric.closedBall c r, g y ∂μ) := by
  have hFinite : μ (Metric.closedBall c r) < ⊤ := (isCompact_closedBall c r).measure_lt_top
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hVolume : μ.real (Metric.closedBall c r) = r ^ 4 * unitMass := by
    simpa only [hDim, unitMass] using Measure.addHaar_real_closedBall' μ c hr.le
  have hAverage : μ.real (Metric.closedBall c r) * (⨍ y in Metric.closedBall c r, g y ∂μ) =
      ∫ y in Metric.closedBall c r, g y ∂μ := by
    simpa only [smul_eq_mul] using
      (measure_smul_setAverage (μ := μ) (s := Metric.closedBall c r) g hFinite.ne)
  apply (div_eq_iff (pow_ne_zero 4 hr.ne')).2
  rw [← hAverage, hVolume]
  ring

private theorem cube_average_oscillation_le (f : E4 → ℝ) (hf : Integrable f μ)
    (x : E4) (n : ℕ) (k : Fin 4 → ℤ) :
    (∫ y in dyadicCube n k, |f y - f x| ∂μ) / (dyadicLength n) ^ 4 ≤
      unitMass * (⨍ y in Metric.closedBall (dyadicCenter n k) (dyadicLength n), |f y - f x| ∂μ) := by
  let B := Metric.closedBall (dyadicCenter n k) (dyadicLength n)
  have hFinite : μ B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hConst : IntegrableOn (fun _ : E4 => f x) B μ :=
    integrableOn_const hFinite.ne
  have hOscInt : IntegrableOn (fun y : E4 => |f y - f x|) B μ :=
    (hf.integrableOn.sub hConst).abs
  have hMono :
      (∫ y in dyadicCube n k, |f y - f x| ∂μ) ≤ ∫ y in B, |f y - f x| ∂μ :=
    setIntegral_mono_set hOscInt
      (Eventually.of_forall fun y => abs_nonneg (f y - f x))
      (Eventually.of_forall fun _ hy => cube_subset_closedBall n k hy)
  calc
    _ ≤ (∫ y in B, |f y - f x| ∂μ) / (dyadicLength n) ^ 4 :=
      div_le_div_of_nonneg_right hMono (pow_nonneg (length_pos n).le _)
    _ = _ := ball_integral_div_pow (fun y => |f y - f x|) _ _ (length_pos n)

run_cmd recordBoundary "ACTUAL_BALL_VOLUME_AND_NORMALIZED_CUBE_DOMINATION_END"

private theorem dyadic_differentiation (f : E4 → ℝ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ k : ℕ → Fin 4 → ℤ, (∀ n : ℕ, x ∈ dyadicCube n (k n)) →
      Tendsto (fun n : ℕ => (∫ y in dyadicCube n (k n), |f y - f x| ∂μ) /
        (dyadicLength n) ^ 4) atTop (𝓝 0) := by
  have hDifferentiation := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf.locallyIntegrable 1
  filter_upwards [hDifferentiation] with x hx
  intro k hk
  let c (n : ℕ) : E4 := dyadicCenter n (k n)
  have hContains : ∀ᶠ n : ℕ in atTop, x ∈ Metric.closedBall (c n) (1 * dyadicLength n) :=
    Eventually.of_forall fun n => by
      simpa only [c, one_mul] using cube_subset_closedBall n (k n) (hk n)
  have hAverage : Tendsto
      (fun n : ℕ => ⨍ y in Metric.closedBall (c n) (dyadicLength n), |f y - f x| ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using hx c dyadicLength length_tendsto_right hContains
  have hUpper : Tendsto
      (fun n : ℕ => unitMass * (⨍ y in Metric.closedBall (c n) (dyadicLength n), |f y - f x| ∂μ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hAverage.const_mul unitMass
  apply squeeze_zero _ (fun n => cube_average_oscillation_le f hf x n (k n)) hUpper
  intro n
  apply div_nonneg _ (pow_nonneg (length_pos n).le _)
  exact integral_nonneg fun y => abs_nonneg (f y - f x)

run_cmd recordBoundary "ACTUAL_AE_ALL_DYADIC_CONTAINING_SEQUENCES_END"

theorem original_dyadic_cube_lebesgue_point :
    let μ : Measure E4 := volume;
      let h := fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ));
      let Q := fun (n : ℕ) (k : Fin 4 → ℤ) =>
        {x : E4 | ∀ i : Fin 4, (k i : ℝ) * h n ≤ x i ∧ x i < ((k i : ℝ) + 1) * h n};
      ∀ f : E4 → ℝ, Integrable f μ →
        ∀ᵐ x ∂μ, ∀ k : ℕ → Fin 4 → ℤ, (∀ n : ℕ, x ∈ Q n (k n)) →
          Tendsto (fun n : ℕ => (∫ y in Q n (k n), |f y - f x| ∂μ) / (h n) ^ 4) atTop (𝓝 0) := by
  intro μ h Q f hf
  exact dyadic_differentiation f hf

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDyadicDifferentiation
