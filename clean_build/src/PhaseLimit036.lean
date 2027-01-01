import Phase036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set Filter Topology MeasureTheory

namespace Knot036.Chart

theorem attenuation_le {t : ℝ} (ht : 0 < t) (u : Axis2) :
    0 ≤ attenuation t u ∧ attenuation t u ≤ 1 := by
  have hn : 0 ≤ normTwo u := by rw [normTwo_sq]; exact sq_nonneg _
  have hd := normTwo_denom ht u
  unfold attenuation
  refine ⟨div_nonneg hn hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_left (sq_nonneg t)

private theorem attenuation_tendsto (u : Axis2) (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => attenuation t u) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hN : 0 < normTwo u := by
    rw [normTwo_sq]
    exact pow_pos (norm_pos_iff.mpr hu) 2
  have hDen : ContinuousAt (fun t : ℝ => t ^ 2 + normTwo u) 0 :=
    ((continuous_id.pow 2).add continuous_const).continuousAt
  have hCont : ContinuousAt (fun t : ℝ => attenuation t u) 0 := by
    unfold attenuation
    apply continuousAt_const.div hDen
    simpa using hN.ne'
  have hValue : attenuation 0 u = 1 := by simp [attenuation, hN.ne']
  simpa only [hValue] using hCont.tendsto.mono_left nhdsWithin_le_nhds

theorem attenuated_integral {f : Axis2 → Axis2} {F : Axis2 → ℝ} (hF : Integrable F volume)
    (hm : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (fun x => attenuation t (f x) * F x) volume)
    (hz : ∀ᵐ x ∂volume, F x ≠ 0 → f x ≠ 0) :
    Tendsto (fun t => ∫ x, attenuation t (f x) * F x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, F x)) := by
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hMeas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => attenuation t (f x) * F x) volume := hPos.mono hm
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume,
      ‖attenuation t (f x) * F x‖ ≤ ‖F x‖ := by
    filter_upwards [hPos] with t ht
    refine ae_of_all _ fun x => ?_
    have h := attenuation_le ht (f x)
    rw [norm_mul, Real.norm_of_nonneg h.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2 (norm_nonneg (F x))
  have hPoint : ∀ᵐ x ∂volume,
      Tendsto (fun t : ℝ => attenuation t (f x) * F x) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) := by
    filter_upwards [hz] with x hx
    by_cases h : F x = 0
    · simpa only [h, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    · simpa only [one_mul] using (attenuation_tendsto (f x) (hx h)).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => F x) (𝓝[>] (0 : ℝ)) (𝓝 (F x)))
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x : Axis2 => ‖F x‖) hMeas hDom hF.norm hPoint

theorem scaled_vortex_limit (hV : Integrable (vortex 1) volume)
    (hmass : (∫ x, vortex 1 x) = 2 * Real.pi)
    {b : Axis2 → ℝ} (hb : ContinuousAt b 0) (hbd : ∃ M, ∀ x, ‖b x‖ ≤ M) (hbm : Measurable b) :
    Tendsto (fun t : ℝ => ∫ y, b (t • y) * vortex 1 y) (𝓝[>] (0 : ℝ))
      (𝓝 (b 0 * (2 * Real.pi))) := by
  obtain ⟨M, hM⟩ := hbd
  have hInt : Integrable (fun y => M * ‖vortex 1 y‖) volume := hV.norm.const_mul M
  have hMeas (t : ℝ) : AEStronglyMeasurable (fun y => b (t • y) * vortex 1 y) volume := by
    have ht : Measurable (fun y : Axis2 => t • y) := (continuous_const_smul t).measurable
    exact (hbm.comp ht).aestronglyMeasurable.mul hV.aestronglyMeasurable
  have hDom (t : ℝ) : ∀ᵐ y ∂volume, ‖b (t • y) * vortex 1 y‖ ≤ M * ‖vortex 1 y‖ := by
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (t • y)) (norm_nonneg (vortex 1 y))
  have hPoint : ∀ᵐ y ∂volume, Tendsto (fun t : ℝ => b (t • y) * vortex 1 y)
      (𝓝[>] (0 : ℝ)) (𝓝 (b 0 * vortex 1 y)) := by
    refine ae_of_all _ fun y => ?_
    have hCurve : ContinuousAt (fun t : ℝ => t • y) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hToZero : Tendsto (fun t : ℝ => t • y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Axis2)) := by
      simpa only [zero_smul] using hCurve.tendsto.mono_left nhdsWithin_le_nhds
    exact (hb.tendsto.comp hToZero).mul tendsto_const_nhds
  have hLimit := tendsto_integral_filter_of_dominated_convergence
    (fun y => M * ‖vortex 1 y‖) (Eventually.of_forall hMeas) (Eventually.of_forall hDom) hInt hPoint
  rwa [integral_const_mul, hmass] at hLimit

#print axioms attenuation_le
#print axioms attenuated_integral
#print axioms scaled_vortex_limit

end Knot036.Chart
