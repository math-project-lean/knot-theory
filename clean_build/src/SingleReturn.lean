import ObservationBound
import ObservationLimit
import GaussianPanel
import JoinReturn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9200

open Filter
open Topology
open Set
open MeasureTheory
open scoped InnerProductSpace

namespace Knot036.Chart

open Knot036.ShortIndex

variable {σ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {u : σ → H} {r : σ → Plane → Fibre} {S : LocalL2 →L[ℝ] H} {D : Reading}
  {U K : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R : Kernel}


theorem GaussianPanel.return_value (h : GaussianPanel U K b k F C L R)
    (o : Observation U u S r D) (ha : DenseRange u) :
    Nonempty (ReturnValue (h.value.push S) (h.remainder.push S) (1 / 2) (rowTrace D b k F)) := by
  obtain ⟨M, hM, hBase⟩ := h.base_bounds
  obtain ⟨N, hN, hResidual⟩ := h.residual_bounds
  obtain ⟨A, hA, hEstimate⟩ := o.estimate h.value.compact h.inside
  let v := h.value.push S
  let w := h.remainder.push S
  let d := rowTrace D b k F
  have hNear (t : ℝ) (ht : 0 < t) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t :=
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht))
  have hInitialNorm (y : Plane) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖S (bin (F s y))‖ ≤ M / s := by
    filter_upwards [hNear 1 zero_lt_one] with s hs
    exact ((S.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right o.norm (norm_nonneg _)).trans_eq (one_mul _))).trans
      ((hBase s ⟨hs.1, hs.2.le⟩).2 y).1
  have hLimit (t : ℝ) (ht : 0 < t) (y : Plane) :
      Tendsto (fun s => inner ℝ (v.val s y) (v.val (2 * t - s) y))
        (𝓝[>] (0 : ℝ)) (𝓝 (d (2 * t) y)) := by
    have hTime : 0 < 2 * t := mul_pos (by norm_num) ht
    have hDeriv := (kernel_push_velocity h.value h.remainder h.laplace h.derivative
      S (2 * t) hTime y).differentiableAt
    exact o.return_at ha y k (b y) (h.foot y) (fun s => F s y) (fun s _ => h.test s y)
      (fun x => h.initial y (r x) (o.smooth x)) M hM (hInitialNorm y) (2 * t) hTime hDeriv
  have hTimes (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (s : ℝ) (hs : s ∈ Ioo 0 t) :
      s ∈ Ioc (0 : ℝ) 1 ∧ 2 * t - s ∈ Ioc (0 : ℝ) 1 ∧ t ≤ 2 * t - s := by
    have hs₁ := hs.1
    have hs₂ := hs.2
    have ht₂ := ht.2
    exact ⟨⟨hs₁, by linarith only [hs₂, ht₂]⟩,
      ⟨by linarith only [ht.1, hs₂], by linarith only [hs₁, ht₂]⟩, by linarith only [hs₂]⟩
  have hPair (s t : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (y : Plane) :
      |inner ℝ (w.val s y) (v.val t y)| ≤ A * N * M :=
    (hEstimate (R s y) (F t y) (h.residual s hs.1 y) (h.test t y)
      (h.value.supported t ht.1 y) N hN (hResidual s hs y).2).trans
      (mul_le_mul_of_nonneg_left ((hBase t ht).2 y).2.1 (mul_nonneg hA hN))
  have hIntegrableIndicator (c : ℝ) :
      Integrable (K.indicator (fun _ => c)) (volume : Measure Plane) :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 h.value.compact.isClosed.measurableSet c
      (Or.inr h.value.compact.measure_lt_top.ne))
  let g : Plane → ℝ := K.indicator (fun _ => A * N * M)

  refine ⟨⟨g, hIntegrableIndicator _, ?_, ?_⟩⟩
  · intro t ht
    have hMeas := trace_measurable v t ht.1 (d (2 * t)) (ae_of_all _ (hLimit t ht.1))
    let B := A * (M / t ^ 2) * M
    have hMt : 0 ≤ M / t ^ 2 := div_nonneg hM (sq_nonneg t)
    refine (hIntegrableIndicator B).mono' hMeas (ae_of_all _ (fun y => ?_))
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      apply le_of_tendsto (hLimit t ht.1 y).norm
      filter_upwards [hNear t ht.1] with s hs
      obtain ⟨hs', hτ, hτt⟩ := hTimes t ht s hs
      have hLate (z : Plane) : ‖F (2 * t - s) y z‖ ≤ M / t ^ 2 :=
        (((hBase (2 * t - s) hτ).2 y).2.2 z).trans
          (div_le_div_of_nonneg_left hM (pow_pos ht.1 2) (pow_le_pow_left₀ ht.1.le hτt 2))
      have hBound := hEstimate (F (2 * t - s) y) (F s y) (h.test (2 * t - s) y) (h.test s y)
        (h.value.supported s hs'.1 y) (M / t ^ 2) hMt hLate
      rw [Real.norm_eq_abs, ← real_inner_comm (v.val s y)]
      exact hBound.trans (mul_le_mul_of_nonneg_left ((hBase s hs').2 y).2.1 (mul_nonneg hA hMt))
    · have hZero : Tendsto (fun s => inner ℝ (v.val s y) (v.val (2 * t - s) y))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [hNear t ht.1] with s hs
        change 0 = inner ℝ (S (bin (F s y))) (S (bin (F (2 * t - s) y)))
        rw [h.value.bin_off s hs.1 y hy, map_zero, inner_zero_left]
      change ‖d (2*t) y‖ ≤ K.indicator (fun _ => B) y
      rw [indicator_of_notMem hy, tendsto_nhds_unique (hLimit t ht.1 y) hZero, norm_zero]
  · intro t ht
    refine ae_of_all _ (fun y => ⟨?_, ?_, hLimit t ht.1 y⟩)
    · change 0 ≤ K.indicator (fun _ => A * N * M) y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
        exact mul_nonneg (mul_nonneg hA hN) hM
      · rw [indicator_of_notMem hy]
    · intro s hs
      obtain ⟨hs', hτ, _⟩ := hTimes t ht s hs
      by_cases hy : y ∈ K
      · have hLeft := hPair s (2 * t - s) hs' hτ y
        have hRight := hPair (2 * t - s) s hτ hs' y
        change |inner ℝ (w.val s y) (v.val (2 * t - s) y)| ≤ K.indicator (fun _ => A * N * M) y ∧
          |inner ℝ (v.val s y) (w.val (2 * t - s) y)| ≤ K.indicator (fun _ => A * N * M) y
        rw [indicator_of_mem hy, ← real_inner_comm (v.val s y)]
        exact ⟨hLeft, hRight⟩
      · change |inner ℝ (S (bin (R s y))) (S (bin (F (2 * t - s) y)))| ≤
            K.indicator (fun _ => A * N * M) y ∧
          |inner ℝ (S (bin (F s y))) (S (bin (R (2 * t - s) y)))| ≤ K.indicator (fun _ => A * N * M) y
        simp only [indicator_of_notMem hy, h.value.bin_off s hs'.1 y hy,
          h.value.bin_off (2 * t - s) hτ.1 y hy, map_zero, inner_zero_left, inner_zero_right, abs_zero, le_refl,
          and_self]

#print axioms GaussianPanel.return_value


end Knot036.Chart
end
