import ObservationBound
import ObservationLimit
import RowEvolution
import GaussianPanel
import PrimalAverage

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1350000

open Set
open Filter
open Topology
open MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace Knot036.Chart

variable {σ H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {u : σ → H} {r : σ → Plane → Fibre} {S : LocalL2 →L[ℝ] H} {D : Reading}
  {U K : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R : Kernel}

private theorem push_sq_bound (h : Confined K F) (S : LocalL2 →L[ℝ] H) (hS : ‖S‖ ≤ 1)
    (t : ℝ) (ht : 0 < t) (m : ℝ) (hm : 0 ≤ m) (hb : ∀ y, ‖bin (F t y)‖ ≤ m) :
    (∫ y, ‖(h.push S).val t y‖ ^ 2) ≤ (m * Real.sqrt ((volume : Measure Plane).real K)) ^ 2 := by
  let q (y : Plane) := ‖(h.push S).val t y‖ ^ 2
  have hLp := (h.push S).mem t ht
  have hInt : Integrable q volume :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hK : MeasurableSet K := h.compact.isClosed.measurableSet
  have hVol : 0 ≤ (volume : Measure Plane).real K := ENNReal.toReal_nonneg
  have hConst : IntegrableOn (fun _ : Plane => m ^ 2) K volume :=
    integrableOn_const (h.compact.measure_lt_top (μ := (volume : Measure Plane))).ne
  have hOff (y : Plane) (hy : y ∉ K) : q y = 0 := by
    change ‖S (bin (F t y))‖ ^ 2 = 0
    simp only [h.bin_off t ht y hy, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hPoint (y : Plane) : q y ≤ m ^ 2 := by
    have hNorm : ‖S (bin (F t y))‖ ≤ m := by
      calc
        _ ≤ ‖S‖ * ‖bin (F t y)‖ := S.le_opNorm _
        _ ≤ 1 * ‖bin (F t y)‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ ≤ m := (one_mul _).le.trans (hb y)
    exact (sq_le_sq₀ (norm_nonneg _) hm).mpr hNorm
  calc
    _ = ∫ y in K, q y := (setIntegral_eq_integral_of_forall_compl_eq_zero hOff).symm
    _ ≤ ∫ _y in K, m ^ 2 := setIntegral_mono_on hInt.integrableOn hConst hK (fun y _ => hPoint y)
    _ = (m * Real.sqrt ((volume : Measure Plane).real K)) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_pow, Real.sq_sqrt hVol, mul_comm]


theorem GaussianPanel.evolve (h : GaussianPanel U K b k F C L R)
    (o : Observation U u S r D) (T : LocalL2 →L[ℝ] G) (hT : ‖T‖ ≤ 1) :
    ∃ M : ℝ, RowEvolution u (rowRead r b k) (h.value.push S) (h.laplace.push S)
      (h.remainder.push S) (h.cross.push T) M := by
  obtain ⟨Mv, hMv, hv⟩ := h.base_bounds
  obtain ⟨Mc, hMc, hc⟩ := h.first_bounds
  obtain ⟨Mr, hMr, hr⟩ := h.residual_bounds
  let W := Real.sqrt ((volume : Measure Plane).real K)
  let M := Mv + Mc + Mv * W + Mr * W
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hVW : 0 ≤ Mv * W := mul_nonneg hMv hW
  have hRW : 0 ≤ Mr * W := mul_nonneg hMr hW
  have hMvM : Mv ≤ M := by dsimp only [M]; linarith only [hMc, hVW, hRW]
  have hMcM : Mc ≤ M := by dsimp only [M]; linarith only [hMv, hVW, hRW]
  have hMvWM : Mv * W ≤ M := by dsimp only [M]; linarith only [hMv, hMc, hRW]
  have hMrWM : Mr * W ≤ M := by dsimp only [M]; linarith only [hMv, hMc, hVW]
  have hTime {t : ℝ} (ht : t ∈ Ioc 0 (1 / 2 : ℝ)) : t ∈ Ioc 0 (1 : ℝ) :=
    ⟨ht.1, ht.2.trans (by norm_num)⟩
  refine ⟨M, {
    positive := hMv.trans hMvM
    norm := ?_
    cross := ?_
    size := ?_
    residual := ?_
    derivative := ?_
    majorL := h.laplace.push_regular S
    majorR := h.remainder.push_regular S
    regular := h.cross.push_regular T
    initial := ?_ }⟩
  · intro t ht
    exact (h.value.push_norm S o.norm t).trans ((hv t (hTime ht)).1.trans hMvM)
  · intro t ht
    exact (h.cross.push_norm T hT t).trans
      ((hc t (hTime ht)).trans (div_le_div_of_nonneg_right hMcM (Real.sqrt_nonneg _)))
  · intro t ht
    have hLocal := push_sq_bound h.value S o.norm t ht.1 (Mv / t) (div_nonneg hMv ht.1.le)
      (fun y => ((hv t (hTime ht)).2 y).1)
    refine hLocal.trans (pow_le_pow_left₀ (mul_nonneg (div_nonneg hMv ht.1.le) hW) ?_ 2)
    change (Mv / t) * W ≤ M / t
    calc
      _ = (Mv * W) / t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hMvWM ht.1.le
  · intro t ht
    have hLocal := push_sq_bound h.remainder S o.norm t ht.1 (Mr * t) (mul_nonneg hMr ht.1.le)
      (fun y => (hr t (hTime ht) y).1)
    refine hLocal.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hMr ht.1.le) hW) ?_ 2)
    change (Mr * t) * W ≤ M * t
    calc
      _ = (Mr * W) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMrWM ht.1.le
  · intro y t ht
    exact kernel_push_velocity h.value h.remainder h.laplace h.derivative S t ht y
  · intro i
    obtain ⟨B, hB, hTest⟩ := o.test_bound h.value.compact h.inside i
    let G₀ := K.indicator (fun _ : Plane => B * Mv)
    have hGi : MemLp G₀ 2 (volume : Measure Plane) :=
      memLp_indicator_const 2 h.value.compact.isClosed.measurableSet _ (Or.inr
        (h.value.compact.measure_lt_top (μ := (volume : Measure Plane))).ne)
    refine ⟨G₀, hGi, ?_, ?_⟩
    · intro t ht y
      change |inner ℝ (S (bin (F t y))) (u i)| ≤ G₀ y
      by_cases hy : y ∈ K
      · rw [real_inner_comm (u i) (S (bin (F t y))), show G₀ y = B * Mv from indicator_of_mem hy _]
        exact (hTest (F t y) (h.test t y) (h.value.supported t ht.1 y)).trans
          (mul_le_mul_of_nonneg_left ((hv t (hTime ht)).2 y).2.1 hB)
      · rw [h.value.bin_off t ht.1 y hy, map_zero, inner_zero_left, abs_zero,
          show G₀ y = 0 from indicator_of_notMem hy _]
    · intro y
      refine (h.initial y (r i) (o.smooth i)).congr' (Eventually.of_forall (fun t => ?_))
      exact (o.test i (F t y) (h.test t y)).symm.trans (real_inner_comm _ _)

#print axioms GaussianPanel.evolve
end Knot036.Chart
