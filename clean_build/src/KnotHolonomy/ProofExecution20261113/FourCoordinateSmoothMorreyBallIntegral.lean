import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyBallIntegral

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped MeasureTheory
open scoped Topology
open scoped ContDiff
open scoped ENNReal
open scoped Interval
open scoped NNReal

set_option maxHeartbeats 800000

private def ray (x : E4) (t : ℝ) (y : E4) : E4 := x + t • (y - x)

private theorem continuous_ray (x : E4) (t : ℝ) : Continuous (ray x t) := by
  unfold ray
  fun_prop

private theorem continuous_ray_time (x y : E4) : Continuous (fun t : ℝ => ray x t y) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem map_ray (x : E4) {t : ℝ} (ht : 0 < t) :
    Measure.map (ray x t) volume = ENNReal.ofReal ((t ^ 4)⁻¹) • volume := by
  let before : E4 → E4 := fun y => y + -x
  let scale : E4 → E4 := fun y => t • y
  let after : E4 → E4 := fun y => x + y
  have hBefore : MeasurePreserving before volume volume := measurePreserving_add_right volume (-x)
  have hAfter : MeasurePreserving after volume volume := measurePreserving_add_left volume x
  have hScale : Continuous scale := by
    dsimp only [scale]
    fun_prop
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hScaleMap : Measure.map scale volume = ENNReal.ofReal ((t ^ 4)⁻¹) • volume := by
    simpa only [scale, hDim, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 4))]
      using (Measure.map_addHaar_smul (volume : Measure E4) ht.ne')
  have hComp : ray x t = after ∘ (scale ∘ before) := by
    funext y
    simp [ray, after, scale, before, sub_eq_add_neg]
  rw [hComp, ← Measure.map_map hAfter.measurable (hScale.measurable.comp hBefore.measurable),
    ← Measure.map_map hScale.measurable hBefore.measurable, hBefore.map_eq, hScaleMap,
    Measure.map_smul _ hAfter.measurable.aemeasurable, hAfter.map_eq]

run_cmd Lean.logInfo "B421_RAY_DILATION"

private theorem slice_bound (F : E4 → (E4 →L[ℝ] ℝ)) (hF : Continuous F)
    (hLp : MemLp F 6 volume) (x : E4) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in Metric.ball x R, ‖F (ray x t y)‖) ≤
      (volume (Metric.ball x R)).toReal ^ (5 / 6 : ℝ) * (eLpNorm F 6 volume).toReal *
        t ^ (-2 / 3 : ℝ) := by
  let μ : Measure E4 := volume
  let B := Metric.ball x R
  let ν := μ.restrict B
  let g := F ∘ ray x t
  let c := ENNReal.ofReal ((t ^ 4)⁻¹)
  have hg : Continuous g := hF.comp (continuous_ray x t)
  have hMap : eLpNorm g 6 μ = c ^ (1 / 6 : ℝ) * eLpNorm F 6 μ := by
    rw [← eLpNorm_map_measure hF.aestronglyMeasurable (continuous_ray x t).measurable.aemeasurable,
      map_ray x ht, eLpNorm_smul_measure_of_ne_top (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)
        F c hF.aestronglyMeasurable]
    norm_num [μ, smul_eq_mul]
  have hNat : t ^ (4 : ℕ) = t ^ (4 : ℝ) := by exact (Real.rpow_natCast t 4).symm
  have hc : c.toReal = (t ^ 4)⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ht.le _))
  have hInv : (t ^ (4 : ℝ))⁻¹ = (t ^ (4 : ℝ)) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
  have hPower : c.toReal ^ (1 / 6 : ℝ) = t ^ (-2 / 3 : ℝ) := by
    rw [hc, hNat, hInv, ← Real.rpow_mul (Real.rpow_nonneg ht.le (4 : ℝ)), ← Real.rpow_mul ht.le]
    norm_num
  have hBallFin : μ (Metric.closedBall x R) < ⊤ := (isCompact_closedBall x R).measure_lt_top
  have hVolume : μ B ≠ ⊤ := ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt hBallFin)
  have hLower : eLpNorm g 1 ν ≤ (c ^ (1 / 6 : ℝ) * eLpNorm F 6 μ) * μ B ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ eLpNorm g 6 ν * ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg.aestronglyMeasurable
      _ ≤ _ := by
        rw [show ν Set.univ = μ B by exact Measure.restrict_apply_univ B, ← hMap]
        norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
        gcongr <;> exact Measure.restrict_le_self
  have hFinite : (c ^ (1 / 6 : ℝ) * eLpNorm F 6 μ) * μ B ^ (5 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hLp.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVolume)
  have hReal := ENNReal.toReal_mono hFinite hLower
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    hPower] at hReal
  change (∫ y, ‖g y‖ ∂ν) ≤ _
  rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  convert hReal using 1 <;> ring

run_cmd Lean.logInfo "B421_SLICE_L6"

private theorem segment_bound (u : E4 → ℝ) (hu : ContDiff ℝ 1 u)
    (x y : E4) (R : ℝ) (hy : y ∈ Metric.ball x R) :
    ‖u y - u x‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, R * ‖fderiv ℝ u (ray x t y)‖ := by
  let p := fun t : ℝ => ray x t y
  let F := fderiv ℝ u
  have hF : Continuous F := hu.continuous_fderiv (by norm_num)
  have hp : Continuous p := continuous_ray_time x y
  have hp' (t : ℝ) : HasDerivAt p (y - x) t := by
    simpa only [p, ray, one_smul, id_eq] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hu' (t : ℝ) : HasDerivAt (u ∘ p) (F (p t) (y - x)) t :=
    ((hu.differentiable (by norm_num) (p t)).hasFDerivAt).comp_hasDerivAt t (hp' t)
  have hInt : Continuous (fun t => F (p t) (y - x)) := (hF.comp hp).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hu' t) (hInt.intervalIntegrable 0 1)
  have hEndpoints : (u ∘ p) 1 - (u ∘ p) 0 = u y - u x := by
    simp [p, ray]
  rw [hEndpoints] at hFTC
  rw [← hFTC]
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hyR : ‖y - x‖ ≤ R := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  calc
    ‖∫ t in (0 : ℝ)..1, F (p t) (y - x)‖ ≤ ∫ t in (0 : ℝ)..1, ‖F (p t) (y - x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm h01
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, R * ‖F (p t)‖ := by
      rw [← intervalIntegral.integral_of_le h01]
      apply intervalIntegral.integral_mono_on h01 (hInt.norm.intervalIntegrable 0 1)
        ((continuous_const.mul (hF.comp hp).norm).intervalIntegrable 0 1)
      intro t _
      calc
        _ ≤ ‖F (p t)‖ * ‖y - x‖ := (F (p t)).le_opNorm _
        _ ≤ R * ‖F (p t)‖ := by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hyR (norm_nonneg _)

run_cmd Lean.logInfo "B421_SEGMENT_FTC"

theorem original_smooth_morrey_factor_on_ball :
    let μ : Measure E4 := volume;
      ∀ (u : E4 → ℝ), ContDiff ℝ 1 u →
        (∀ (x : E4) (R : ℝ), 0 < R →
          Integrable (fun y : E4 => ‖u y - u x‖) (μ.restrict (Metric.ball x R))) ∧
      ∀ (hDu : MemLp (fderiv ℝ u) 6 μ) (x : E4) (R : ℝ), 0 < R →
        (∫ y in Metric.ball x R, ‖u y - u x‖ ∂μ) ≤
          3 * R * (μ (Metric.ball x R)).toReal ^ (5 / 6 : ℝ) *
            (eLpNorm (fderiv ℝ u) 6 μ).toReal := by
  dsimp only
  intro u hu
  have hDiff (x : E4) (R : ℝ) :
      Integrable (fun y => ‖u y - u x‖) (volume.restrict (Metric.ball x R)) := by
    have hc : Continuous (fun y : E4 => ‖u y - u x‖) := (hu.continuous.sub continuous_const).norm
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      Metric.ball_subset_closedBall
  refine ⟨fun x R _ => hDiff x R, ?_⟩
  intro hDu x R hR
  let μ : Measure E4 := volume
  let B := Metric.ball x R
  let ν := μ.restrict B
  let ξ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let F := fderiv ℝ u
  let G := fun z : E4 × ℝ => R * ‖F (ray x z.2 z.1)‖
  let A := R * (μ B).toReal ^ (5 / 6 : ℝ) * (eLpNorm F 6 μ).toReal
  have hF : Continuous F := hu.continuous_fderiv (by norm_num)
  have hRay : Continuous (fun z : E4 × ℝ => ray x z.2 z.1) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hG : Continuous G := continuous_const.mul (hF.comp hRay).norm
  have hProd : Integrable G (ν.prod ξ) := by
    change Integrable G ((μ.restrict B).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact
      ((isCompact_closedBall x R).prod (isCompact_Icc (α := ℝ) (a := 0) (b := 1)))).mono_set
        (Set.prod_mono Metric.ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have hLeft : (∫ y, ‖u y - u x‖ ∂ν) ≤ ∫ y, (∫ t, G (y, t) ∂ξ) ∂ν := by
    apply integral_mono_ae (hDiff x R) hProd.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := μ) Metric.isOpen_ball.measurableSet] with y hy
    exact segment_bound u hu x y R hy
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have htPow : -1 < (-2 / 3 : ℝ) := by norm_num
  have hTime : IntervalIntegrable (fun t : ℝ => t ^ (-2 / 3 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' htPow
  have hTimeValue : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-2 / 3 : ℝ)) = 3 := by
    rw [← intervalIntegral.integral_of_le h01, integral_rpow (Or.inl htPow),
      Real.one_rpow, Real.zero_rpow (by norm_num : (-2 / 3 : ℝ) + 1 ≠ 0)]
    norm_num
  have hRight : (∫ t, (∫ y, G (y,t) ∂ν) ∂ξ) ≤ ∫ t, A * t ^ (-2 / 3 : ℝ) ∂ξ := by
    apply integral_mono_ae hProd.integral_prod_right (hTime.1.const_mul A)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hSlice := slice_bound F hF hDu x R ht.1
    change (∫ y, R * ‖F (ray x t y)‖ ∂ν) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ R * ((μ B).toReal ^ (5 / 6 : ℝ) * (eLpNorm F 6 μ).toReal * t ^ (-2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSlice hR.le
      _ = _ := by unfold A; ring
  change (∫ y, ‖u y - u x‖ ∂ν) ≤ 3 * R * (μ B).toReal ^ (5 / 6 : ℝ) * (eLpNorm F 6 μ).toReal
  calc
    _ ≤ ∫ y, (∫ t, G (y,t) ∂ξ) ∂ν := hLeft
    _ = ∫ t, (∫ y, G (y,t) ∂ν) ∂ξ := integral_integral_swap hProd
    _ ≤ ∫ t, A * t ^ (-2 / 3 : ℝ) ∂ξ := hRight
    _ = _ := by rw [integral_const_mul, show (∫ t, t ^ (-2 / 3 : ℝ) ∂ξ) = 3 from hTimeValue]; unfold A; ring

end KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyBallIntegral

run_cmd Lean.logInfo "B421_SOURCE_EOF"
