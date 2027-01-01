import KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoffMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
The SAME L2 function has vanishing mass in the shrinking original normal
tube. This is the absolute-continuity ingredient for removing the actual
codimension-two axis from compact-test weak derivative identities.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisL2Mass
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalAxisCutoffMeasure

def nativeNormalAxisRadiusTube (r : ℝ) : Set (Model 4) :=
  {z | ‖ASDGeometry.normalProjection z‖ ≤ 2*r}

theorem nativeNormalAxisRadiusTube_measurable (r : ℝ) :
    MeasurableSet (nativeNormalAxisRadiusTube r) :=
  (isClosed_le ASDGeometry.normalProjection.continuous.norm continuous_const).measurableSet

/-- Literal radius-squared volume tends to zero, with the fixed original
tangential factor retained. -/
theorem nativeNormalAxisTube_volume_tendsto_zero
    (R : ℝ) (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => volume (nativeNormalAxisTube R (2*r n))) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => ENNReal.ofReal (2*r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hlim :
          Tendsto (fun n => (2 : ℝ)*r n) atTop (𝓝 ((2 : ℝ)*0)))
  have hp : Tendsto (fun n => (ENNReal.ofReal (2*r n))^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hr
  have hpi := ENNReal.Tendsto.mul_const hp (Or.inr ENNReal.ofReal_ne_top)
    (b := ENNReal.ofReal Real.pi)
  have hfull := ENNReal.Tendsto.const_mul hpi
    (a := (ENNReal.ofReal R)^2*ENNReal.ofReal Real.pi)
    (Or.inr (by finiteness))
  simpa only [nativeNormalAxisTube_volume,zero_mul,mul_zero] using hfull

/-- On a fixed compact patch the actual tube measure vanishes. The
patch is bounded only in its original tangential coordinates. -/
theorem nativeNormalAxisRadiusTube_compact_measure_tendsto_zero
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (volume.restrict Q) (nativeNormalAxisRadiusTube (r n)))
      atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hQ.exists_bound_of_continuousOn
    nativeNormalAxis_baseCoordinates_continuous.continuousOn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (nativeNormalAxisTube_volume_tendsto_zero R r hlim) (fun _ => bot_le)
  intro n
  change (volume.restrict Q) (nativeNormalAxisRadiusTube (r n)) ≤
    volume (nativeNormalAxisTube R (2*r n))
  rw [Measure.restrict_apply (nativeNormalAxisRadiusTube_measurable (r n))]
  apply measure_mono
  intro z hz
  exact ⟨hR z hz.2,hz.1⟩

/-- Absolute continuity of the SAME original scalar L2 mass; there is
no bounded-scalar premise and no replacement representative. -/
theorem nativeNormalAxisRadiusTube_lintegral_sq_tendsto_zero
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (f : Model 4 → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in nativeNormalAxisRadiusTube (r n), ‖f z‖ₑ^2
      ∂volume.restrict Q) atTop (𝓝 0) := by
  have he : (eLpNorm f 2 (volume.restrict Q))^2 =
      ∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      hf.aestronglyMeasurable
  have hfinite : (∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ)) ≠ ⊤ := by
    rw [← he]
    finiteness
  exact tendsto_setLIntegral_zero hfinite
    (nativeNormalAxisRadiusTube_compact_measure_tendsto_zero Q hQ r hlim)

/-- The actual restricted L2 seminorm tends to zero on the shrinking
tube. This is the factor paired with the uniformly bounded cutoff
derivative in Cauchy--Schwarz. -/
theorem nativeNormalAxisRadiusTube_eLpNorm_tendsto_zero
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (f : Model 4 → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (r : ℕ → ℝ) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm f 2
      ((volume.restrict Q).restrict (nativeNormalAxisRadiusTube (r n)))) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm f 2
      ((volume.restrict Q).restrict (nativeNormalAxisRadiusTube (r n))) =
      (∫⁻ z in nativeNormalAxisRadiusTube (r n), ‖f z‖ₑ^(2 : ℕ)
        ∂volume.restrict Q) ^ (1/2 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable.restrict
  simp_rw [he]
  simpa using (nativeNormalAxisRadiusTube_lintegral_sq_tendsto_zero Q hQ f hf r hlim).ennrpow_const (1/2 : ℝ)

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisL2Mass
