import GaussianPanel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9000

open Filter Topology Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Knot036.Chart

private theorem memLp_compact_piece {D : Set Plane} (hD : IsCompact D)
    (f : Plane → Fibre) (hf : ContinuousOn f D) (hOff : ∀ w ∉ D, f w = 0) :
    MemLp f 2 volume := by
  classical
  have hm : MeasurableSet D := hD.isClosed.measurableSet
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict D) :=
    isFiniteMeasure_restrict.mpr (hD.measure_lt_top (μ := (volume : Measure Plane))).ne
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hf
  have hc : MemLp f 2 ((volume : Measure Plane).restrict D) :=
    MemLp.of_bound (hf.aestronglyMeasurable hm) C (ae_restrict_of_forall_mem hm hC)
  have hId : D.indicator f = f := by
    funext w
    by_cases hw : w ∈ D
    · exact indicator_of_mem hw f
    · rw [indicator_of_notMem hw, hOff w hw]
  rw [← hId]
  exact (memLp_indicator_iff_restrict hm).mpr hc

private theorem bin_rep_mem {f : Plane → Fibre} (hf : MemLp f 2 volume) :
    (bin f : Plane → Fibre) =ᵐ[volume] f := by
  rw [bin, dite_eq_left hf]
  exact hf.coeFn_toLp

private theorem bin_inner_mem {f g : Plane → Fibre}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (bin f) (bin g) = ∫ w, inner ℝ (f w) (g w) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bin_rep_mem hf, bin_rep_mem hg] with w hw hw'
  rw [hw, hw']

theorem mixed_return {U K D : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R G : Kernel}
    (h : GaussianPanel U K b k F C L R) (hg : Confined D G)
    (T : ZeroMatrix) (hT : ContDiffOn ℝ ∞ T U) (hTc : ContinuousOn T D)
    (y z : Plane) (t : ℝ) (ht : 0 < t) (hG : ContDiffOn ℝ ∞ (G t z) U) :
    Tendsto (fun s => inner ℝ (bin (F s y)) (bin (fun w => T w (G (t - s) z w))))
      (𝓝[>] (0 : ℝ)) (𝓝 (b y * T y (G t z y) k)) := by
  let q (r : ℝ) (w : Plane) := T w (G r z w)
  let fixed (s : ℝ) := inner ℝ (bin (F s y)) (bin (q t))
  let moving (s : ℝ) := inner ℝ (bin (F s y)) (bin (q (t - s)))
  have hOff (r : ℝ) (hr : 0 < r) (w : Plane) (hw : w ∉ D) : q r w = 0 := by
    change T w (G r z w) = 0
    rw [hg.right r hr z w hw, map_zero]
  have hMem (r : ℝ) (hr : 0 < r) : MemLp (q r) 2 volume :=
    memLp_compact_piece hg.compact (q r) (hTc.clm_apply (hg.centre r hr z).continuousOn)
      (hOff r hr)
  have hFixed : Tendsto fixed (𝓝[>] (0 : ℝ)) (𝓝 (b y * q t y k)) := by
    apply (h.initial y (q t) (hT.clm_apply hG)).congr'
    refine Eventually.of_forall (fun s => ?_)
    calc
      _ = ∫ w, inner ℝ (q t w) (F s y w) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
          have hZero : F s y w = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hIn => hw ((h.test s y).2.2 hIn))
          rw [hZero, inner_zero_right])
      _ = ∫ w, inner ℝ (F s y w) (q t w) :=
        integral_congr_ae (Eventually.of_forall (fun w => real_inner_comm _ _))
      _ = fixed s := (bin_inner_mem (h.test s y).mem (hMem t ht)).symm
  have hPairDiff (s : ℝ) (hs : 0 < t - s) :
      moving s - fixed s = ∫ w, inner ℝ (F s y w) (q (t - s) w - q t w) := by
    change inner ℝ (bin (F s y)) (bin (q (t - s))) - inner ℝ (bin (F s y)) (bin (q t)) = _
    rw [← inner_sub_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h.test s y).rep, Lp.coeFn_sub (bin (q (t - s))) (bin (q t)),
      bin_rep_mem (hMem (t - s) hs), bin_rep_mem (hMem t ht)] with w hF hd h1 h2
    rw [hF, hd, Pi.sub_apply, h1, h2]
  let W := Icc (t / 2) t ×ˢ D
  have hW : IsCompact W := isCompact_Icc.prod hg.compact
  have hGOn : ContinuousOn (fun p : ℝ × Plane => G p.1 z p.2) W := by
    let J : ℝ × Plane → ℝ × Plane × Plane := fun p => (p.1, z, p.2)
    have hJ : Continuous J := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hMaps : MapsTo J W (Ioi 0 ×ˢ (univ : Set (Plane × Plane))) := fun p hp =>
      ⟨(half_pos ht).trans_le hp.1.1, trivial⟩
    exact hg.jointly.comp hJ.continuousOn hMaps
  have hTOn : ContinuousOn (fun p : ℝ × Plane => T p.2) W :=
    hTc.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hUniform : UniformContinuousOn (fun p : ℝ × Plane => q p.1 p.2) W :=
    hW.uniformContinuousOn_of_continuous (hTOn.clm_apply hGOn)
  obtain ⟨M, hM, hBase⟩ := h.base_bounds
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hUnit : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hHalf : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht))
  have hError : Tendsto (fun s => moving s - fixed s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hDen : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
    let η := ε / (M + 1)
    have hη : 0 < η := div_pos hε hDen
    obtain ⟨δ, hδ, hDiff⟩ := Metric.uniformContinuousOn_iff.mp hUniform η hη
    have hSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    filter_upwards [hPos, hUnit, hHalf, hSmall] with s hs hs1 hst hsδ
    have hTs : t - s ∈ Icc (t / 2) t := ⟨by linarith only [hst], by linarith only [hs]⟩
    have hs' : 0 < t - s := (half_pos ht).trans_le hTs.1
    have ht' : t ∈ Icc (t / 2) t := ⟨(half_lt_self ht).le, le_rfl⟩
    have hPoint (w : Plane) :
        ‖inner ℝ (F s y w) (q (t - s) w - q t w)‖ ≤ η * ‖F s y w‖ := by
      by_cases hw : w ∈ D
      · have hDist : dist ((t - s, w) : ℝ × Plane) (t, w) = s := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            show t - s - t = -s by ring, abs_neg, abs_of_pos hs]
        have hClose : ‖q (t - s) w - q t w‖ ≤ η := by
          have hLt := hDiff (t - s, w) ⟨hTs, hw⟩ (t, w) ⟨ht', hw⟩ (hDist.symm ▸ hsδ)
          exact (by simpa only [dist_eq_norm] using hLt.le)
        calc
          _ ≤ ‖F s y w‖ * ‖q (t - s) w - q t w‖ := by
            rw [Real.norm_eq_abs]
            exact abs_real_inner_le_norm _ _
          _ ≤ ‖F s y w‖ * η := mul_le_mul_of_nonneg_left hClose (norm_nonneg _)
          _ = _ := mul_comm _ _
      · rw [hOff (t - s) hs' w hw, hOff t ht w hw, sub_zero, inner_zero_right, norm_zero]
        exact mul_nonneg hη.le (norm_nonneg _)
    have hInt : Integrable (fun w => ‖F s y w‖) (volume : Measure Plane) :=
      ((h.test s y).1.continuous.integrable_of_hasCompactSupport (h.test s y).2.1).norm
    rw [dist_zero_right, hPairDiff s hs']
    calc
      _ ≤ ∫ w, η * ‖F s y w‖ := norm_integral_le_of_norm_le (hInt.const_mul η)
        (Eventually.of_forall hPoint)
      _ = η * (∫ w, ‖F s y w‖) := integral_const_mul _ _
      _ ≤ η * M := mul_le_mul_of_nonneg_left ((hBase s ⟨hs, hs1.le⟩).2 y).2.1 hη.le
      _ < η * (M + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right M zero_lt_one) hη
      _ = ε := div_mul_cancel₀ _ hDen.ne'
  simpa only [moving, fixed, q, sub_add_cancel, zero_add] using hError.add hFixed

#print axioms mixed_return

end Knot036.Chart
