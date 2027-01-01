import KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit

/-! Positive regularizations of a scalar norm, multiplied by that SAME
norm, converge to its actual integer power. Fatou preserves every uniform
integral bound, including on the original infinite-volume manifold. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeRegularizedPowerLimit
open NativeRegularizedNormLimit

theorem nativeRegularizedScalarPower_tendsto (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (Real.sqrt ((1 / ((n : ℝ)+1))^2+r^2)-1 / ((n : ℝ)+1))^m * r)
        atTop (𝓝 (r^(m+1))) := by
  simpa only [pow_succ] using ((actualRegularizedScalarNorm_tendsto r hr).pow m).mul_const r

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem nativeRegularizedScalarPower_lintegral_le_of_uniform
    (N : X → ℝ) (hN : AEStronglyMeasurable N mu) (hNn : ∀ x, 0 ≤ N x)
    (m k : ℕ) (C : ℝ≥0∞)
    (hbound : ∀ epsilon : ℝ, 0 < epsilon →
      (∫⁻ x, ‖(Real.sqrt (epsilon^2+(N x)^2)-epsilon)^m * N x‖ₑ^k ∂mu) ≤ C) :
    (∫⁻ x, ‖N x‖ₑ^((m+1)*k) ∂mu) ≤ C := by
  let f : ℕ → X → ℝ≥0∞ := fun n x =>
    ‖(Real.sqrt ((1 / ((n : ℝ)+1))^2+(N x)^2)-1 / ((n : ℝ)+1))^m * N x‖ₑ^k
  have hf : ∀ n, AEMeasurable (f n) mu := by
    intro n
    have hc : Continuous (fun r : ℝ =>
        (Real.sqrt ((1 / ((n : ℝ)+1))^2+r^2)-1 / ((n : ℝ)+1))^m * r) := by
      fun_prop
    exact (hc.comp_aestronglyMeasurable hN).aemeasurable.enorm.pow_const k
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (‖N x‖ₑ^((m+1)*k))) := by
    intro x
    have h := ((ENNReal.continuous_pow k).tendsto ‖(N x)^(m+1)‖ₑ).comp
      (nativeRegularizedScalarPower_tendsto (N x) (hNn x) m).enorm
    simpa only [f,Function.comp_def,enorm_pow,← pow_mul] using h
  calc
    _ = ∫⁻ x, atTop.liminf (fun n => f n x) ∂mu :=
      lintegral_congr_ae (Eventually.of_forall (fun x => (hlim x).liminf_eq.symm))
    _ ≤ atTop.liminf (fun n => ∫⁻ x, f n x ∂mu) := lintegral_liminf_le' hf
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall
      (fun n => hbound (1 / ((n : ℝ)+1)) (by positivity)))

end KnotHolonomy.ContractRevision20261020.NativeRegularizedPowerLimit
