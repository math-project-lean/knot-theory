import Phase036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.Chart

def vortexRow (f : Axis2 → Axis2) (b : Axis2 → ℝ) (t : ℝ) (x : Axis2) : ℝ :=
  b x * (vortex t (f x) * (fderiv ℝ f x).det)

private theorem vortex_supported_integrable {b g : Axis2 → ℝ}
    (hb : Continuous b) (hk : HasCompactSupport b)
    (hg : ∀ x ∈ tsupport b, ContinuousAt g x) :
    Integrable (fun x => b x * g x) volume := by
  have hCont : Continuous (fun x => b x * g x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport b
    · exact hb.continuousAt.mul (hg x hx)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change b y * g y = 0
      rw [show b y = 0 from hy, zero_mul]
  exact hCont.integrable_of_hasCompactSupport
    (hk.mono' (fun x hx => by
      by_contra hn
      exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])))

private theorem vortex_det_continuous {f : Axis2 → Axis2} {x : Axis2}
    (hf : ContDiffAt ℝ ∞ f x) : ContinuousAt (fun y => (fderiv ℝ f y).det) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp (x := x) (hf.continuousAt_fderiv (by simp))

private theorem vortex_norm_continuous {f : Axis2 → Axis2} {x : Axis2} (hf : ContinuousAt f x) :
    ContinuousAt (fun y => normTwo (f y)) x := by
  simp only [normTwo_sq]
  exact hf.norm.pow 2

private theorem vortex_norm_pos {u : Axis2} (hu : u ≠ 0) : 0 < normTwo u := by
  rw [normTwo_sq]
  exact pow_pos (norm_pos_iff.mpr hu) 2

theorem vortex_row_integrable {U : Set Axis2} {f : Axis2 → Axis2} {b : Axis2 → ℝ}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hb : Continuous b) (hk : HasCompactSupport b)
    (hK : tsupport b ⊆ U) {t : ℝ} (ht : 0 < t) : Integrable (vortexRow f b t) volume := by
  apply vortex_supported_integrable hb hk
  intro x hx
  have hAt : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hu.mem_nhds (hK hx))
  have hd : ContinuousAt (fun y => (t ^ 2 + normTwo (f y)) ^ 2) x :=
    (continuousAt_const.add (vortex_norm_continuous hAt.continuousAt)).pow 2
  exact ((continuousAt_const (y := 2 * t ^ 2)).div hd
    (pow_pos (normTwo_denom ht (f x)) 2).ne').mul (vortex_det_continuous hAt)

private theorem vortex_bounded {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {u : Axis2}
    (hu : 0 < normTwo u) : vortex t u ≤ 2 / normTwo u ^ 2 := by
  have hSq : t ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht.le ht₁ 2
  have hDen : normTwo u ^ 2 ≤ (t ^ 2 + normTwo u) ^ 2 :=
    pow_le_pow_left₀ hu.le (le_add_of_nonneg_left (sq_nonneg t)) 2
  calc
    vortex t u = 2 * t ^ 2 / (t ^ 2 + normTwo u) ^ 2 := rfl
    _ ≤ 2 / (t ^ 2 + normTwo u) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hu 2) hDen

theorem vortex_away {U : Set Axis2} {f : Axis2 → Axis2} {b : Axis2 → ℝ}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hb : Continuous b) (hk : HasCompactSupport b)
    (hK : tsupport b ⊆ U) (hz : ∀ x ∈ tsupport b, f x ≠ 0) :
    Tendsto (fun t => ∫ x, vortexRow f b t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let G : Axis2 → ℝ := fun x => b x * ((2 / normTwo (f x) ^ 2) * (fderiv ℝ f x).det)
  have hG : Integrable G volume := by
    apply vortex_supported_integrable hb hk
    intro x hx
    have hAt : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hu.mem_nhds (hK hx))
    have hNorm := vortex_norm_continuous hAt.continuousAt
    exact ((continuousAt_const (y := (2 : ℝ))).div (hNorm.pow 2)
      (pow_pos (vortex_norm_pos (hz x hx)) 2).ne').mul (vortex_det_continuous hAt)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hMeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (vortexRow f b t) volume :=
    hPos.mono fun t ht => (vortex_row_integrable hu hf hb hk hK ht).aestronglyMeasurable
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, ‖vortexRow f b t x‖ ≤ ‖G x‖ := by
    filter_upwards [hPos, hSmall] with t ht ht₁
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport b
    · have hV : 0 ≤ vortex t (f x) := by unfold vortex; positivity
      have hB : 0 ≤ (2 : ℝ) / normTwo (f x) ^ 2 := by positivity
      simp only [vortexRow, G, norm_mul, Real.norm_of_nonneg hV, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (vortex_bounded ht ht₁.le (vortex_norm_pos (hz x hx)))
          (norm_nonneg (fderiv ℝ f x).det)) (norm_nonneg (b x))
    · simp [vortexRow, G, image_eq_zero_of_notMem_tsupport hx]
  have hPoint : ∀ᵐ x ∂volume, Tendsto (fun t => vortexRow f b t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport b
    · have hN := vortex_norm_pos (hz x hx)
      have hD : ContinuousAt (fun t : ℝ => (t ^ 2 + normTwo (f x)) ^ 2) 0 :=
        (((continuous_id.pow 2).add continuous_const).pow 2).continuousAt
      have hV : ContinuousAt (fun t => vortex t (f x)) 0 := by
        unfold vortex
        exact (((continuous_const.mul (continuous_id.pow 2))).continuousAt).div hD
          (by simpa using (pow_pos hN 2).ne')
      have hCont : ContinuousAt (fun t => vortexRow f b t x) 0 :=
        continuousAt_const.mul (hV.mul continuousAt_const)
      have hVal : vortexRow f b 0 x = 0 := by simp [vortexRow, vortex]
      simpa only [hVal] using hCont.tendsto.mono_left nhdsWithin_le_nhds
    · simpa only [vortexRow, image_eq_zero_of_notMem_tsupport hx, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hLimit := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖G x‖) hMeas hDom hG.norm hPoint
  rwa [integral_zero] at hLimit

#print axioms vortexRow
#print axioms vortex_row_integrable
#print axioms vortex_away

end Knot036.Chart
