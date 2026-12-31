import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyBallIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyHolder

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

private theorem ball_volume_lt_top (x : E4) (r : ℝ) :
    volume (Metric.ball x r) < (⊤ : ℝ≥0∞) := by
  have hClosed : volume (Metric.closedBall x r) < (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall x r).measure_lt_top
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt hClosed

private noncomputable def unitVolume : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal

private theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E4) zero_lt_one).ne'
    (ball_volume_lt_top 0 1).ne

private theorem ball_volume_scaling (x : E4) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal = r ^ 4 * unitVolume := by
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  rw [Measure.addHaar_ball_of_pos volume x hr, hDim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), unitVolume]

private theorem morrey_ball_scaling (x : E4) {r : ℝ} (hr : 0 < r) :
    r * (volume (Metric.ball x r)).toReal ^ (5 / 6 : ℝ) =
      r ^ 4 * r ^ (1 / 3 : ℝ) * unitVolume ^ (5 / 6 : ℝ) := by
  rw [ball_volume_scaling x hr, Real.mul_rpow (pow_nonneg hr.le _) unitVolume_pos.le]
  have hNat : r ^ (4 : ℕ) = r ^ (4 : ℝ) := (Real.rpow_natCast r 4).symm
  have hFive : (r ^ (4 : ℕ)) ^ (5 / 6 : ℝ) = r ^ (10 / 3 : ℝ) := by
    rw [hNat, ← Real.rpow_mul hr.le]
    norm_num
  have hFactor : r * r ^ (10 / 3 : ℝ) = r ^ 4 * r ^ (1 / 3 : ℝ) := by
    calc
      _ = r ^ (1 + 10 / 3 : ℝ) := by rw [Real.rpow_add hr, Real.rpow_one]
      _ = r ^ (4 + 1 / 3 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hr, ← hNat]
  rw [hFive, ← mul_assoc, hFactor]

run_cmd Lean.logInfo "B422_BALL_VOLUME_SCALING"

private theorem integral_norm_ball_l6 (u : E4 → ℝ) (hu : Continuous u)
    (hLp : MemLp u 6 volume) (x : E4) (r : ℝ) :
    (∫ z in Metric.ball x r, ‖u z‖) ≤
      (volume (Metric.ball x r)).toReal ^ (5 / 6 : ℝ) * (eLpNorm u 6 volume).toReal := by
  let μ : Measure E4 := volume
  let s := Metric.ball x r
  let ν := μ.restrict s
  have hLower : eLpNorm u 1 ν ≤ eLpNorm u 6 μ * μ s ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ eLpNorm u 6 ν * ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hu.aestronglyMeasurable
      _ ≤ _ := by
        rw [show ν Set.univ = μ s from Measure.restrict_apply_univ s]
        norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
        gcongr
        exact Measure.restrict_le_self
  have hFinite : eLpNorm u 6 μ * μ s ^ (5 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hLp.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ball_volume_lt_top x r).ne)
  have hReal := ENNReal.toReal_mono hFinite hLower
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hReal
  change (∫ z, ‖u z‖ ∂ν) ≤ _
  rw [integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable]
  exact hReal.trans_eq (mul_comm _ _)

private theorem integral_constant_le_sum (x : E4) (r : ℝ) (a : ℝ) (f g : E4 → ℝ)
    (hf : IntegrableOn f (Metric.ball x r) volume) (hg : IntegrableOn g (Metric.ball x r) volume)
    (h : ∀ z, a ≤ f z + g z) :
    (volume (Metric.ball x r)).toReal * a ≤
      (∫ z in Metric.ball x r, f z) + (∫ z in Metric.ball x r, g z) := by
  have hc : IntegrableOn (fun _ : E4 => a) (Metric.ball x r) volume :=
    integrableOn_const (ball_volume_lt_top x r).ne
  have hInt : (∫ z in Metric.ball x r, a) ≤ ∫ z in Metric.ball x r, f z + g z :=
    integral_mono hc (hf.add hg) h
  rwa [integral_add hf hg, setIntegral_const, measureReal_def, smul_eq_mul] at hInt

private theorem ball_subset_double {x y : E4} :
    Metric.ball x (dist x y) ⊆ Metric.ball y (2 * dist x y) := by
  intro z hz
  have hzx := Metric.mem_ball.mp hz
  apply Metric.mem_ball.mpr
  linarith [dist_triangle z x y]

run_cmd Lean.logInfo "B422_BALL_AVERAGE"

theorem original_smooth_global_holder_one_third_from_w16 :
    let μ : Measure E4 := volume;
      ∃ C : ℝ, 0 < C ∧
      ∀ (u : E4 → ℝ), ContDiff ℝ 1 u → MemLp u 6 μ → MemLp (fderiv ℝ u) 6 μ →
        (∀ x : E4, ‖u x‖ ≤
          C * ((eLpNorm u 6 μ).toReal + (eLpNorm (fderiv ℝ u) 6 μ).toReal)) ∧
        (∀ x y : E4, ‖u x - u y‖ ≤
          C * (eLpNorm (fderiv ℝ u) 6 μ).toReal * (dist x y) ^ (1 / 3 : ℝ)) := by
  dsimp only
  let V := unitVolume
  let A := V ^ (5 / 6 : ℝ)
  let k := (2 : ℝ) ^ (1 / 3 : ℝ)
  let H := 3 + 48 * k
  let C := H * (A / V)
  have hV : 0 < V := unitVolume_pos
  have hA : 0 < A := Real.rpow_pos_of_pos hV _
  have hk : 0 ≤ k := Real.rpow_nonneg (by norm_num) _
  have hH : 3 ≤ H := by dsimp only [H]; linarith
  have hC : 0 < C := mul_pos (by linarith) (div_pos hA hV)
  have hCV : V * C = H * A := by
    calc
      _ = H * ((A / V) * V) := by dsimp only [C]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hV.ne']
  refine ⟨C, hC, ?_⟩
  intro u hu hU hDu
  let U := (eLpNorm u 6 volume).toReal
  let D := (eLpNorm (fderiv ℝ u) 6 volume).toReal
  have hUn : 0 ≤ U := ENNReal.toReal_nonneg
  have hDn : 0 ≤ D := ENNReal.toReal_nonneg
  obtain ⟨hDiff, hMorrey⟩ :=
    FourCoordinateSmoothMorreyBallIntegral.original_smooth_morrey_factor_on_ball u hu
  constructor
  · intro x
    have hkBall : (volume (Metric.ball x 1)).toReal = V := by
      rw [ball_volume_scaling x zero_lt_one, one_pow, one_mul]
    have hUOn : IntegrableOn (fun z => ‖u z‖) (Metric.ball x 1) volume :=
      (hu.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set
        Metric.ball_subset_closedBall
    have hPoint (z : E4) : ‖u x‖ ≤ ‖u z‖ + ‖u z - u x‖ := by
      calc
        ‖u x‖ = ‖u z + (u x - u z)‖ := by congr 1; ring
        _ ≤ ‖u z‖ + ‖u x - u z‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev (u x) (u z)]
    have hAverage := integral_constant_le_sum x 1 ‖u x‖ (fun z => ‖u z‖)
      (fun z => ‖u z - u x‖) hUOn (hDiff x 1 zero_lt_one) hPoint
    rw [hkBall] at hAverage
    have hIntegralU := integral_norm_ball_l6 u hu.continuous hU x 1
    rw [hkBall] at hIntegralU
    have hIntegralD := hMorrey hDu x 1 zero_lt_one
    rw [hkBall] at hIntegralD
    simp only [mul_one] at hIntegralD
    have hNum : U + 3 * D ≤ H * (U + D) := by
      calc
        _ ≤ 3 * (U + D) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hH (add_nonneg hUn hDn)
    change ‖u x‖ ≤ C * (U + D)
    apply le_of_mul_le_mul_left _ hV
    calc
      V * ‖u x‖ ≤ (∫ z in Metric.ball x 1, ‖u z‖) + (∫ z in Metric.ball x 1, ‖u z - u x‖) := hAverage
      _ ≤ A * U + 3 * A * D := add_le_add hIntegralU hIntegralD
      _ = A * (U + 3 * D) := by ring
      _ ≤ A * (H * (U + D)) := mul_le_mul_of_nonneg_left hNum hA.le
      _ = V * (C * (U + D)) := by rw [← mul_assoc V C, hCV]; ring
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp
    let r := dist x y
    have hr : 0 < r := dist_pos.mpr hxy
    have hr2 : 0 < 2 * r := by positivity
    have hSmall := hDiff x r hr
    have hLarge := hDiff y (2 * r) hr2
    have hSubset : Metric.ball x r ⊆ Metric.ball y (2 * r) := ball_subset_double
    have hOther : IntegrableOn (fun z => ‖u z - u y‖) (Metric.ball x r) volume :=
      IntegrableOn.mono_set hLarge hSubset
    have hPoint (z : E4) : ‖u x - u y‖ ≤ ‖u z - u x‖ + ‖u z - u y‖ := by
      calc
        ‖u x - u y‖ = ‖(u x - u z) + (u z - u y)‖ := by congr 1; ring
        _ ≤ ‖u x - u z‖ + ‖u z - u y‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev (u x) (u z)]
    have hAverage := integral_constant_le_sum x r ‖u x - u y‖ (fun z => ‖u z - u x‖)
      (fun z => ‖u z - u y‖) hSmall hOther hPoint
    have hVolume : (volume (Metric.ball x r)).toReal = r ^ 4 * V := ball_volume_scaling x hr
    rw [hVolume] at hAverage
    have hOtherIntegral : (∫ z in Metric.ball x r, ‖u z - u y‖) ≤
        ∫ z in Metric.ball y (2 * r), ‖u z - u y‖ :=
      setIntegral_mono_set hLarge (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (Filter.Eventually.of_forall (fun z hz => hSubset hz))
    have hX : (∫ z in Metric.ball x r, ‖u z - u x‖) ≤
        3 * (r ^ 4 * r ^ (1 / 3 : ℝ) * A) * D := by
      calc
        _ ≤ 3 * r * (volume (Metric.ball x r)).toReal ^ (5 / 6 : ℝ) * D := hMorrey hDu x r hr
        _ = _ := by rw [mul_assoc 3 r, morrey_ball_scaling x hr]
    have hY : (∫ z in Metric.ball y (2 * r), ‖u z - u y‖) ≤
        3 * ((2 * r) ^ 4 * (2 * r) ^ (1 / 3 : ℝ) * A) * D := by
      calc
        _ ≤ 3 * (2 * r) * (volume (Metric.ball y (2 * r))).toReal ^ (5 / 6 : ℝ) * D := hMorrey hDu y (2 * r) hr2
        _ = _ := by rw [mul_assoc 3 (2 * r), morrey_ball_scaling y hr2]
    have hRV : 0 < r ^ 4 * V := mul_pos (pow_pos hr _) hV
    change ‖u x - u y‖ ≤ C * D * r ^ (1 / 3 : ℝ)
    apply le_of_mul_le_mul_left _ hRV
    calc
      (r ^ 4 * V) * ‖u x - u y‖ ≤ (∫ z in Metric.ball x r, ‖u z - u x‖) +
          (∫ z in Metric.ball x r, ‖u z - u y‖) := hAverage
      _ ≤ 3 * (r ^ 4 * r ^ (1 / 3 : ℝ) * A) * D +
          3 * ((2 * r) ^ 4 * (2 * r) ^ (1 / 3 : ℝ) * A) * D :=
        add_le_add hX (hOtherIntegral.trans hY)
      _ = r ^ 4 * (H * A) * D * r ^ (1 / 3 : ℝ) := by
        rw [mul_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
        change 3 * (r ^ 4 * r ^ (1 / 3 : ℝ) * A) * D +
          3 * (2 ^ 4 * r ^ 4 * (k * r ^ (1 / 3 : ℝ)) * A) * D = _
        dsimp only [H]
        ring
      _ = (r ^ 4 * V) * (C * D * r ^ (1 / 3 : ℝ)) := by rw [← hCV]; ring

end KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyHolder

run_cmd Lean.logInfo "B422_SOURCE_EOF"
