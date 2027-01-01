import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Knot036.ShortIndex

theorem lp_velocity {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure α) (v : ℝ → Lp V 2 μ) (w : Lp V 2 μ) (f d : ℝ → α → V)
    (t : ℝ) (U : Set ℝ) (hu : IsOpen U) (ht : t ∈ U) (hc : Convex ℝ U)
    (hv : ∀ s ∈ U, (v s : α → V) =ᵐ[μ] f s)
    (hw : (w : α → V) =ᵐ[μ] d t)
    (g : α → ℝ) (hg : MemLp g 2 μ)
    (hd : ∀ᵐ z ∂μ, ∀ s ∈ U, HasDerivAt (fun r => f r z) (d s z) s ∧ ‖d s z‖ ≤ g z) :
    HasDerivAt v w t := by
  let P : ℝ → Lp V 2 μ := slope v t
  let Q (s : ℝ) (z : α) : V := slope (fun r => f r z) t s
  let err (s : ℝ) (z : α) : V := Q s z - d t z
  let F (s : ℝ) (z : α) : ℝ := ‖err s z‖ ^ 2
  let B (z : α) : ℝ := (2 * ‖g z‖) ^ 2
  have hNear : ∀ᶠ s in 𝓝[≠] t, s ∈ U := nhdsWithin_le_nhds (hu.mem_nhds ht)
  have hNe : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  have hCoe (s : ℝ) (hs : s ∈ U) : (P s : α → V) =ᵐ[μ] Q s := by
    change (⇑((s - t)⁻¹ • (v s - v t)) : α → V) =ᵐ[μ] Q s
    filter_upwards [Lp.coeFn_smul (s - t)⁻¹ (v s - v t), Lp.coeFn_sub (v s) (v t),
      hv s hs, hv t ht] with z hmul hsub hz ht'
    calc
      _ = (s - t)⁻¹ • ((v s - v t) z) := hmul
      _ = (s - t)⁻¹ • (f s z - f t z) :=
        congrArg (fun a : V => (s - t)⁻¹ • a) (hsub.trans (congrArg₂ Sub.sub hz ht'))
      _ = Q s z := rfl
  have hErr (s : ℝ) (hs : s ∈ U) : (⇑(P s - w) : α → V) =ᵐ[μ] err s := by
    filter_upwards [Lp.coeFn_sub (P s) w, hCoe s hs, hw] with z hsub hz ht'
    exact hsub.trans (congrArg₂ Sub.sub hz ht')
  have hMem (s : ℝ) (hs : s ∈ U) : MemLp (err s) 2 μ :=
    (memLp_congr_ae (hErr s hs)).mp (Lp.memLp (P s - w))
  have hFMeas : ∀ᶠ s in 𝓝[≠] t, AEStronglyMeasurable (F s) μ :=
    hNear.mono (fun s hs => ((hMem s hs).integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable)
  have hBInt : Integrable B μ := by
    have h := (hg.integrable_norm_pow (p := 2) (by decide)).const_mul 4
    simpa only [B, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hBound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ z ∂μ, ‖F s z‖ ≤ B z := by
    filter_upwards [hNear, hNe] with s hs hst
    filter_upwards [hd] with z hz
    have hSec : ‖f s z - f t z‖ ≤ g z * ‖s - t‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun r => f r z) (f':=fun r => d r z)
        (fun r hr => (hz r hr).1.hasDerivWithinAt) (fun r hr => (hz r hr).2) hc ht hs
    have hNonzero : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst)
    have hQ : ‖Q s z‖ ≤ g z := by
      change ‖(s - t)⁻¹ • (f s z - f t z)‖ ≤ g z
      rw [norm_smul, norm_inv]
      calc
        _ ≤ ‖s - t‖⁻¹ * (g z * ‖s - t‖) :=
          mul_le_mul_of_nonneg_left hSec (inv_nonneg.mpr (norm_nonneg _))
        _ = g z := by rw [mul_left_comm, inv_mul_cancel₀ hNonzero, mul_one]
    have hgAbs : g z ≤ ‖g z‖ := le_abs_self _
    have hE : ‖err s z‖ ≤ 2 * ‖g z‖ :=
      (norm_sub_le (Q s z) (d t z)).trans (by linarith only [hQ, (hz t ht).2, hgAbs])
    change ‖‖err s z‖ ^ 2‖ ≤ (2 * ‖g z‖) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hE 2
  have hPointwise : ∀ᵐ z ∂μ, Tendsto (fun s => F s z) (𝓝[≠] t) (𝓝 ((fun _ : α => (0 : ℝ)) z)) := by
    filter_upwards [hd] with z hz
    have hQ : Tendsto (fun s => Q s z) (𝓝[≠] t) (𝓝 (d t z)) := (hz t ht).1.tendsto_slope
    have hD : Tendsto (fun _ : ℝ => d t z) (𝓝[≠] t) (𝓝 (d t z)) := tendsto_const_nhds
    simpa only [F, err, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hQ.sub hD).norm.pow 2)
  have hInt : Tendsto (fun s => ∫ z, F s z ∂μ) (𝓝[≠] t) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence B hFMeas hBound hBInt hPointwise
  have hNorm (s : ℝ) (hs : s ∈ U) : ‖P s - w‖ = Real.sqrt (∫ z, F s z ∂μ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hErr s hs)]
    change lpNorm (err s) 2 μ = Real.sqrt (∫ z, F s z ∂μ)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hMem s hs).aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [hTwo, Real.rpow_two, one_div, F]
  have hSqrt : Tendsto (fun s => Real.sqrt (∫ z, F s z ∂μ)) (𝓝[≠] t) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hInt
  refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_iff_dist_tendsto_zero.mpr ?_)
  apply hSqrt.congr'
  filter_upwards [hNear] with s hs
  exact (hNorm s hs).symm.trans (dist_eq_norm (P s) w).symm

#print axioms lp_velocity

end Knot036.ShortIndex
end
