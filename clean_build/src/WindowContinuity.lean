import Confined
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1720000
set_option maxRecDepth 8500

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace Knot036.Chart
namespace Confined

open private l2_norm_sq_integral from ColumnMap

variable {K : Set Plane} {F : Kernel} (h : Confined K F)

include h

theorem bin_off (t : ℝ) (ht : 0 < t) (y : Plane) (hy : y ∉ K) :
    bin (F t y) = 0 := by
  have hZero : F t y = (0 : Plane → Fibre) := funext (h.left t ht y hy)
  have hm : MemLp (0 : Plane → Fibre) 2 (volume : Measure Plane) := MemLp.zero
  rw [hZero]
  simp only [bin, dif_pos hm, MemLp.toLp_zero]

private theorem indicator_mem (p : ℝ≥0∞) (c : ℝ) :
    MemLp (K.indicator (fun _ => c)) p (volume : Measure Plane) :=
  memLp_indicator_const p h.compact.isClosed.measurableSet c
    (Or.inr (h.compact.measure_lt_top (μ := (volume : Measure Plane))).ne)

private theorem section_sub_sq (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    ‖bin (F s x) - bin (F t y)‖ ^ 2 = ∫ z, ‖F s x z - F t y z‖ ^ 2 := by
  rw [l2_norm_sq_integral (bin (F s x) - bin (F t y))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (bin (F s x)) (bin (F t y)), h.section_rep s hs x,
    h.section_rep t ht y] with z hz hsz htz
  rw [hz, Pi.sub_apply, hsz, htz]

private theorem point_at (p : ℝ × Plane) (ht : 0 < p.1) (z : Plane) :
    ContinuousAt (fun q : ℝ × Plane => F q.1 q.2 z) p := by
  let f : ℝ × Plane → ℝ × Plane × Plane := fun q => (q.1, q.2, z)
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane))) := isOpen_Ioi.prod isOpen_univ
  exact (h.jointly.continuousAt (ho.mem_nhds (show f p ∈ Ioi 0 ×ˢ univ from ⟨ht, trivial⟩))).comp
    hf.continuousAt

private theorem joint_bin_at (p : ℝ × Plane) (ht : 0 < p.1) :
    ContinuousAt (fun q : ℝ × Plane => bin (F q.1 q.2)) p := by
  have hp : p.1 ∈ Ioo (p.1 / 2) (2 * p.1) :=
    ⟨half_lt_self ht, by rw [two_mul]; exact lt_add_of_pos_right p.1 ht⟩
  have hNear : ∀ᶠ q : ℝ × Plane in 𝓝 p, q.1 ∈ Ioo (p.1 / 2) (2 * p.1) :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  obtain ⟨C, hC₀, hC⟩ := h.bound p.1 ht
  let J (q : ℝ × Plane) (z : Plane) : ℝ := ‖F q.1 q.2 z - F p.1 p.2 z‖ ^ 2
  let G : Plane → ℝ := K.indicator (fun _ => (2 * C) ^ 2)
  have hGi : Integrable G volume := memLp_one_iff_integrable.mp (h.indicator_mem 1 ((2 * C) ^ 2))
  have hJm : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (J q) volume := by
    filter_upwards [hNear] with q hq
    have hq₀ : 0 < q.1 := (half_pos ht).trans hq.1
    exact (((h.centre q.1 hq₀ q.2).sub (h.centre p.1 ht p.2)).norm.pow 2).aestronglyMeasurable
  have hDom : ∀ᶠ q in 𝓝 p, ∀ᵐ z ∂(volume : Measure Plane), ‖J q z‖ ≤ G z := by
    filter_upwards [hNear] with q hq
    have hq₀ : 0 < q.1 := (half_pos ht).trans hq.1
    refine ae_of_all _ (fun z => ?_)
    by_cases hz : z ∈ K
    · have hNorm : ‖F q.1 q.2 z - F p.1 p.2 z‖ ≤ 2 * C := by
        calc
          _ ≤ ‖F q.1 q.2 z‖ + ‖F p.1 p.2 z‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC q.1 ⟨hq.1.le, hq.2.le⟩ q.2 z)
            (hC p.1 ⟨hp.1.le, hp.2.le⟩ p.2 z)
          _ = 2 * C := (two_mul C).symm
      rw [show G z = (2 * C) ^ 2 from indicator_of_mem hz _, Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hC₀)).mpr hNorm
    · simp only [J, G, indicator_of_notMem hz, h.right q.1 hq₀ q.2 z hz,
        h.right p.1 ht p.2 z hz, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
  have hLimit : ∀ᵐ z ∂(volume : Measure Plane), Tendsto (fun q => J q z) (𝓝 p) (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ (fun z => ?_)
    have hP : ContinuousAt (fun q : ℝ × Plane => ‖F q.1 q.2 z - F p.1 p.2 z‖ ^ 2) p :=
      ((h.point_at p ht z).sub continuousAt_const).norm.pow 2
    simpa only [J, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hP.tendsto
  have hIntegral : Tendsto (fun q => ∫ z, J q z) (𝓝 p) (𝓝 (∫ _ : Plane, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence G hJm hDom hGi hLimit
  rw [integral_zero] at hIntegral
  have hSq : Tendsto (fun q => ‖bin (F q.1 q.2) - bin (F p.1 p.2)‖ ^ 2) (𝓝 p) (𝓝 0) :=
    hIntegral.congr' (hNear.mono (fun q hq =>
      (h.section_sub_sq q.1 p.1 ((half_pos ht).trans hq.1) ht q.2 p.2).symm))
  have hSqrt : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt
  have hNorm : Tendsto (fun q => ‖bin (F q.1 q.2) - bin (F p.1 p.2)‖) (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSqrt.comp hSq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hNorm ε hε] with q hq
  simpa only [dist_eq_norm, sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using hq

theorem joint_bin :
    ContinuousOn (fun p : ℝ × Plane => bin (F p.1 p.2)) (Ioi 0 ×ˢ univ) := by
  intro p hp
  exact (h.joint_bin_at p hp.1).continuousWithinAt

theorem columns_mem (t : ℝ) (ht : 0 < t) : MemLp (fun y => bin (F t y)) 2 volume := by
  have hc : Continuous (fun y => bin (F t y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h.joint_bin_at (t, y) ht).comp (continuous_const.prodMk continuous_id).continuousAt
  have hs : tsupport (fun y => bin (F t y)) ⊆ K := by
    apply closure_minimal _ h.compact.isClosed
    intro y hy
    exact Classical.byContradiction (fun hn => hy (h.bin_off t ht y hn))
  exact hc.memLp_of_hasCompactSupport (h.compact.of_isClosed_subset (isClosed_tsupport _) hs)

def columns : Knot036.ShortIndex.TimeFamily (volume : Measure Plane) LocalL2 where
  val t y := bin (F t y)
  mem := h.columns_mem

theorem regular : h.columns.Regular := by
  constructor
  · refine ae_of_all _ (fun y t ht => ?_)
    have hmap : ContinuousAt (fun r : ℝ => (r,y)) t := (continuous_id.prodMk continuous_const).continuousAt
    have hh := (h.joint_bin_at (t,y) ht).tendsto.comp hmap.tendsto
    exact hh
  · intro t ht
    let I := Icc (t / 2) (2 * t)
    have hSub : I ×ˢ K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) := fun p hp =>
      ⟨(half_pos ht).trans_le hp.1.1, trivial⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod h.compact).exists_bound_of_continuousOn (h.joint_bin.mono hSub)
    refine ⟨K.indicator (fun _ => max C 0), h.indicator_mem 2 (max C 0), ae_of_all _ (fun y s hs => ?_)⟩
    change ‖bin (F s y)‖ ≤ K.indicator (fun _ => max C 0) y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact (hC (s, y) ⟨⟨hs.1.le, hs.2.le⟩, hy⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, h.bin_off s ((half_pos ht).trans hs.1) y hy, norm_zero]

#print axioms bin_off
#print axioms joint_bin
#print axioms columns_mem
#print axioms columns
#print axioms regular

end Confined
end Knot036.Chart
end
