import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationMass

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set Filter MeasureTheory
open scoped _root_.Topology MeasureTheory ENNReal ContDiff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B289:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7890919fc9c6_B289_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B289" then
    IO.FS.withFile "B289_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem dimension_four : Module.finrank ℝ E4 = 4 :=
  finrank_euclideanSpace_fin

private theorem unit_ball_real_volume :
    (volume : Measure E4).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
  have hVolume : (volume : Measure E4) (Metric.ball 0 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    have h := InnerProductSpace.volume_ball_of_dim_even (k := 2)
      (show Module.finrank ℝ E4 = 2 * 2 from dimension_four) (0 : E4) (1 : ℝ)
    simpa [dimension_four, Nat.factorial] using h
  rw [measureReal_def, hVolume, ENNReal.toReal_ofReal (by positivity)]

run_cmd recordBoundary "ACTUAL_E4_BALL_MASS_END"

private def radialDensity (ε r : ℝ) : ℝ :=
  2 * ε ^ 2 / (Real.pi ^ 2 * (r ^ 2 + ε ^ 2) ^ 3)

private def density (ε : ℝ) (x : E4) : ℝ := radialDensity ε ‖x‖

private def massPrimitive (ε r : ℝ) : ℝ := r ^ 4 / (r ^ 2 + ε ^ 2) ^ 2

private def massDerivative (ε r : ℝ) : ℝ := 4 * ε ^ 2 * r ^ 3 / (r ^ 2 + ε ^ 2) ^ 3

private theorem radial_denominator_ne_zero (ε : ℝ) (hε : 0 < ε) (r : ℝ) :
    r ^ 2 + ε ^ 2 ≠ 0 := by
  positivity

private theorem density_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (density ε) := by
  have hq : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold density radialDensity
  apply ContDiff.div
  · exact contDiff_const
  · exact contDiff_const.mul ((hq.add contDiff_const).pow 3)
  · intro x
    exact mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero)
      (pow_ne_zero _ (radial_denominator_ne_zero ε hε ‖x‖))

private theorem primitive_hasDerivAt (ε : ℝ) (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (massPrimitive ε) (massDerivative ε r) r := by
  have hn : HasDerivAt (fun t : ℝ => t ^ 4) (4 * r ^ 3) r := by
    simpa using (hasDerivAt_id r).fun_pow 4
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).fun_pow 2).add_const (ε ^ 2)
  have h := hn.fun_div (hd.fun_pow 2) (pow_ne_zero 2 (radial_denominator_ne_zero ε hε r))
  change HasDerivAt (massPrimitive ε) _ r at h
  convert h using 1
  simp only [massDerivative, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [radial_denominator_ne_zero ε hε r] <;> ring

private theorem primitive_tendsto (ε : ℝ) (hε : 0 < ε) :
    Tendsto (massPrimitive ε) atTop (𝓝 1) := by
  have hInverse : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hSmall : Tendsto (fun r : ℝ => ε ^ 2 * (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := ε ^ 2)).mul (hInverse.pow 2)
  have hSum : Tendsto (fun r : ℝ => 1 + ε ^ 2 * (r⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hSmall
  have hRecip : Tendsto (fun r : ℝ => ((1 + ε ^ 2 * (r⁻¹) ^ 2) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [one_pow, inv_one] using (hSum.pow 2).inv₀ (by norm_num)
  apply hRecip.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hUnit : 1 + ε ^ 2 * (r⁻¹) ^ 2 ≠ 0 := by positivity
  unfold massPrimitive
  field_simp [hr.ne', hUnit, radial_denominator_ne_zero ε hε r]

private theorem derivative_mass (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (massDerivative ε) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), massDerivative ε r) = 1 := by
  have hDeriv (r : ℝ) (_ : r ∈ Ici 0) : HasDerivAt (massPrimitive ε) (massDerivative ε r) r :=
    primitive_hasDerivAt ε hε r
  have hNonnegative (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ massDerivative ε r := by
    have hPos : 0 < r := hr
    unfold massDerivative
    positivity
  have hLim := primitive_tendsto ε hε
  have hOrigin : massPrimitive ε 0 = 0 := by simp [massPrimitive]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hDeriv hNonnegative hLim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hDeriv hNonnegative hLim, hOrigin, sub_zero]

run_cmd recordBoundary "ACTUAL_POSITIVE_RADIAL_IMPROPER_INTEGRAL_END"

private theorem density_integrable_mass (ε : ℝ) (hε : 0 < ε) :
    Integrable (density ε) volume ∧ (∫ x : E4, density ε x) = 1 := by
  obtain ⟨hDerivativeInt, hDerivativeMass⟩ := derivative_mass ε hε
  have hScale (r : ℝ) :
      r ^ 3 • radialDensity ε r = (1 / (2 * Real.pi ^ 2)) * massDerivative ε r := by
    unfold radialDensity massDerivative
    rw [smul_eq_mul]
    field_simp [Real.pi_ne_zero, radial_denominator_ne_zero ε hε r] <;> ring
  have hRadialInt : IntegrableOn (fun r : ℝ => r ^ 3 • radialDensity ε r) (Ioi 0) := by
    simp_rw [hScale]
    exact Integrable.const_mul hDerivativeInt _
  have hRadialMass :
      (∫ r in Ioi (0 : ℝ), r ^ 3 • radialDensity ε r) = 1 / (2 * Real.pi ^ 2) := by
    simp_rw [hScale]
    rw [integral_const_mul, hDerivativeMass, mul_one]
  constructor
  · change Integrable (fun x : E4 => radialDensity ε ‖x‖) volume
    apply (integrable_fun_norm_addHaar (volume : Measure E4)).2
    simpa only [dimension_four, Nat.reduceSub] using hRadialInt
  · change (∫ x : E4, radialDensity ε ‖x‖) = 1
    rw [integral_fun_norm_addHaar (volume : Measure E4) (radialDensity ε)]
    simp only [dimension_four, Nat.reduceSub, unit_ball_real_volume]
    rw [hRadialMass]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    field_simp [Real.pi_ne_zero] <;> ring

run_cmd recordBoundary "ACTUAL_LEBESGUE_MASS_ONE_END"

private theorem density_scaling (ε : ℝ) (hε : 0 < ε) (x : E4) :
    density ε x = (ε ^ 4)⁻¹ * density 1 (ε⁻¹ • x) := by
  have hNorm : ‖ε⁻¹ • x‖ = ε⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hOriginal := radial_denominator_ne_zero ε hε ‖x‖
  have hRescaled : (ε⁻¹ * ‖x‖) ^ 2 + 1 ≠ 0 := by positivity
  unfold density radialDensity
  rw [hNorm]
  simp only [one_pow, mul_one]
  field_simp [Real.pi_ne_zero, hε.ne', hOriginal, hRescaled]

theorem newton_regularization_density_exact_mass_and_scaling :
    ∀ ε : ℝ, 0 < ε →
      let ρ := fun x : E4 => 2 * ε ^ 2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ 3);
      let ρ₁ := fun x : E4 => 2 / (Real.pi ^ 2 * (‖x‖ ^ 2 + 1) ^ 3);
      (∀ x : E4, 0 ≤ ρ x) ∧ Integrable ρ volume ∧ (∫ x : E4, ρ x) = 1 ∧
      ∀ x : E4, ρ x = (ε ^ 4)⁻¹ * ρ₁ (ε⁻¹ • x) := by
  intro ε hε ρ ρ₁
  obtain ⟨hInt, hMass⟩ := density_integrable_mass ε hε
  refine ⟨?_, hInt, hMass, ?_⟩
  · intro x
    change 0 ≤ density ε x
    unfold density radialDensity
    positivity
  · intro x
    simpa only [density, radialDensity, one_pow, mul_one] using density_scaling ε hε x

run_cmd recordBoundary "EXACT_NEWTON_REGULARIZATION_DENSITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonRegularizationMass

