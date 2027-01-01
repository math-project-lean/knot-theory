import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section

open Set Filter Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem remainder_deriv (f g : ℝ → ℝ) (x : ℝ) (hf : HasDerivAt f (g x) x) :
    HasDerivAt (fun t => f t - f 0 - t * g 0) (g x - g 0) x := by
  have hLine : HasDerivAt (fun t : ℝ => t * g 0) (g 0) x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const (g 0)
  exact (hf.sub_const (f 0)).fun_sub hLine

private theorem sq_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one] using hasDerivAt_pow 2 x

theorem second_limit036 (f g : ℝ → ℝ) (a : ℝ)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hg : HasDerivAt g a 0) :
    Tendsto (fun t => (f t - f 0 - t * g 0) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (a / 2)) := by
  let F : ℝ → ℝ := fun t => f t - f 0 - t * g 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (g t - g 0) t :=
    hf.mono (fun t ht => remainder_deriv f g t ht)
  obtain ⟨δ, hδ, hDer⟩ := Metric.eventually_nhds_iff.mp hFd
  have hSlope : Tendsto (fun s => s⁻¹ * (g s - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa only [zero_add, smul_eq_mul] using hg.tendsto_slope_zero_right
  have hRatio : Tendsto (fun s => (g s - g 0) / (2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 (a / 2)) := by
    refine (hSlope.div_const (2 : ℝ)).congr' (Eventually.of_forall (fun s => ?_))
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hNear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hRatio ε hε
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro t ht htd
  have ht0 : 0 < t := ht
  have htMin : t < min δ η := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht0.le] using htd
  have htδ : t < δ := htMin.trans_le (min_le_left _ _)
  have htη : t < η := htMin.trans_le (min_le_right _ _)
  have hLocal (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (g s - g 0) s := by
    apply hDer
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htδ
  obtain ⟨s, hs, hM⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun s => g s - g 0) ht0
    (fun s hs => (hLocal s hs).continuousAt.continuousWithinAt)
    (fun s hs => hLocal s ⟨hs.1.le, hs.2.le⟩) (fun s : ℝ => s ^ 2) (fun s => 2 * s)
    (continuous_id.pow 2).continuousOn (fun s _ => sq_deriv s)
  have he : t ^ 2 * (g s - g 0) = F t * (2 * s) := by
    simpa only [hF0, zero_pow (by decide : 2 ≠ 0), sub_zero] using hM
  have hEq : F t / t ^ 2 = (g s - g 0) / (2 * s) := by
    apply (div_eq_div_iff (pow_ne_zero 2 ht0.ne') (mul_ne_zero two_ne_zero hs.1.ne')).2
    exact he.symm.trans (mul_comm _ _)
  change dist (F t / t ^ 2) (a / 2) < ε
  rw [hEq]
  apply hNear (show s ∈ Ioi (0 : ℝ) from hs.1)
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hs.1] using hs.2.trans htη

theorem second_bound036 (f g : ℝ → ℝ) (t B : ℝ) (ht : 0 < t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc 0 t, ∃ d, HasDerivAt g d x ∧ |d| ≤ B) :
    |f t - f 0 - t * g 0| ≤ B * t ^ 2 := by
  let F : ℝ → ℝ := fun x => f x - f 0 - x * g 0
  have hF0 : F 0 = 0 := by simp [F]
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hEnd : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have hB : 0 ≤ B := by
    obtain ⟨d, _, hBd⟩ := hg 0 h0
    exact (abs_nonneg d).trans hBd
  have hGDiff (s : ℝ) (hs : s ∈ Icc 0 t) : DifferentiableAt ℝ g s := by
    obtain ⟨_, h, _⟩ := hg s hs
    exact h.differentiableAt
  have hGBound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖deriv g s‖ ≤ B := by
    obtain ⟨d, h, hb⟩ := hg s hs
    simpa only [h.deriv, Real.norm_eq_abs] using hb
  have hGChange (s : ℝ) (hs : s ∈ Icc 0 t) : |g s - g 0| ≤ B * s := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hGDiff hGBound (convex_Icc (0 : ℝ) t) h0 hs
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using h
  have hFDer (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (g s - g 0) s :=
    remainder_deriv f g s (hf s hs)
  have hFBound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖deriv F s‖ ≤ B * t := by
    rw [(hFDer s hs).deriv, Real.norm_eq_abs]
    exact (hGChange s hs).trans (mul_le_mul_of_nonneg_left hs.2 hB)
  have hBound := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hFDer s hs).differentiableAt) hFBound (convex_Icc (0 : ℝ) t) h0 hEnd
  have hOut : |F t| ≤ (B * t) * t := by
    simpa only [Real.norm_eq_abs, hF0, sub_zero, abs_of_pos ht] using hBound
  simpa only [F, pow_two, mul_assoc] using hOut

#print axioms second_limit036
#print axioms second_bound036

end Knot036.Chart
end
