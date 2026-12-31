import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Scalar radial and planar normalization for the blow-up form calculation

This file only proves ordinary real/complex Lebesgue integrals. Its value is
not identified with an intrinsic sphere or four-manifold integral here.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupRadialPrimitive (r : ℝ) : ℝ := -(1 + r ^ 2)⁻¹ / 2

def blowupRadialKernel (r : ℝ) : ℝ := r / (1 + r ^ 2) ^ 2

theorem blowupRadialPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt blowupRadialPrimitive (blowupRadialKernel r) r := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_id r).pow 2).const_add 1).inv hd).neg.div_const 2
  convert! h using 1
  simp [blowupRadialKernel]
  ring

theorem blowupRadialPrimitive_tendsto : Tendsto blowupRadialPrimitive atTop (𝓝 0) := by
  have hd : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun r => by linarith) (tendsto_pow_atTop (n := 2) (by decide))
  change Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) atTop (𝓝 0)
  simpa only [Function.comp_def, neg_zero, zero_div] using (tendsto_inv_atTop_zero.comp hd).neg.div_const 2

theorem blowupRadialKernel_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ blowupRadialKernel r :=
  div_nonneg hr (sq_nonneg _)

theorem blowupRadialKernel_integrable : IntegrableOn blowupRadialKernel (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => blowupRadialPrimitive_hasDerivAt r)
    (fun _ hr => blowupRadialKernel_nonneg hr.le) blowupRadialPrimitive_tendsto

theorem blowupRadialKernel_integral : (∫ r in Ioi (0 : ℝ), blowupRadialKernel r) = 1 / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => blowupRadialPrimitive_hasDerivAt r)
    (fun _ hr => blowupRadialKernel_nonneg hr.le) blowupRadialPrimitive_tendsto
  norm_num [blowupRadialPrimitive] at h
  exact h

theorem blowupPlanarKernel_integrable :
    Integrable (fun z : ℂ => 1 / (1 + Complex.normSq z) ^ 2) := by
  have hi := blowupRadialKernel_integrable
  change IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 2) (Ioi 0) at hi
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => 1 / (1 + r ^ 2) ^ 2)).mpr
      (by simpa [Complex.finrank_real_complex, smul_eq_mul, div_eq_mul_inv] using hi)
  simpa only [Complex.sq_norm] using h

theorem blowupComplex_unitBall_volume : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
  simp [measureReal_def, Complex.volume_ball]

theorem blowupPlanarKernel_integral :
    (∫ z : ℂ, 1 / (1 + Complex.normSq z) ^ 2) = Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => 1 / (1 + r ^ 2) ^ 2)
  have hr : (∫ r in Ioi (0 : ℝ), r * (1 / (1 + r ^ 2) ^ 2)) = 1 / 2 := by
    simpa [blowupRadialKernel, div_eq_mul_inv] using blowupRadialKernel_integral
  simp only [Complex.sq_norm, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at h
  rw [blowupComplex_unitBall_volume, hr] at h
  nlinarith

def blowupNormalizedPlanarDensity (z : ℂ) : ℝ := 1 / (Real.pi * (1 + Complex.normSq z) ^ 2)

theorem blowupNormalizedPlanarDensity_eq (z : ℂ) :
    blowupNormalizedPlanarDensity z = Real.pi⁻¹ * (1 / (1 + Complex.normSq z) ^ 2) := by
  simp only [blowupNormalizedPlanarDensity, one_div, mul_inv_rev]
  ring

theorem blowupNormalizedPlanarDensity_integrable : Integrable blowupNormalizedPlanarDensity := by
  have he : blowupNormalizedPlanarDensity =
      (fun z : ℂ => Real.pi⁻¹ * (1 / (1 + Complex.normSq z) ^ 2)) :=
    funext blowupNormalizedPlanarDensity_eq
  rw [he]
  exact blowupPlanarKernel_integrable.const_mul Real.pi⁻¹

theorem blowupNormalizedPlanarDensity_integral : (∫ z : ℂ, blowupNormalizedPlanarDensity z) = 1 := by
  simp_rw [blowupNormalizedPlanarDensity_eq]
  rw [integral_const_mul, blowupPlanarKernel_integral, inv_mul_cancel₀ Real.pi_ne_zero]

end KnotHolonomy.Dots.Development.ImmersedCobordism
