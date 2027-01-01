import KnotHolonomy.ContractRevision20261020.NativeTubeAxisMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Absolute continuity of the SAME L2 coefficient on the literal original
three-dimensional tube. The shrinking set uses its actual normal plane. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Dots.Development.SphereIntegration

/-- Absolute continuity of the SAME original scalar L2 mass; there is
no bounded-scalar premise and no replacement representative. -/
theorem nativeTubeAxisRadiusTube_lintegral_sq_tendsto_zero
    (Q : Set (R3)) (hQ : IsCompact Q)
    (f : R3 → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in nativeTubeAxisRadiusTube (r n), ‖f z‖ₑ^2
      ∂volume.restrict Q) atTop (𝓝 0) := by
  have he : (eLpNorm f 2 (volume.restrict Q))^2 =
      ∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      hf.aestronglyMeasurable
  have hfinite : (∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ)) ≠ ⊤ := by
    rw [← he]
    finiteness
  exact tendsto_setLIntegral_zero hfinite
    (nativeTubeAxisRadiusTube_compact_measure_tendsto_zero Q hQ r hlim)

/-- The actual restricted L2 seminorm tends to zero on the shrinking
tube. This is the factor paired with the uniformly bounded cutoff
derivative in Cauchy--Schwarz. -/
theorem nativeTubeAxisRadiusTube_eLpNorm_tendsto_zero
    (Q : Set (R3)) (hQ : IsCompact Q)
    (f : R3 → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm f 2
      ((volume.restrict Q).restrict (nativeTubeAxisRadiusTube (r n)))) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm f 2
      ((volume.restrict Q).restrict (nativeTubeAxisRadiusTube (r n))) =
      (∫⁻ z in nativeTubeAxisRadiusTube (r n), ‖f z‖ₑ^(2 : ℕ)
        ∂volume.restrict Q) ^ (1/2 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable.restrict
  simp_rw [he]
  simpa using (nativeTubeAxisRadiusTube_lintegral_sq_tendsto_zero Q hQ f hf r hlim).ennrpow_const (1/2 : ℝ)

end KnotHolonomy.ContractRevision20261020.NativeFredholm
