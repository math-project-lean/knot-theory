import Phase036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter Topology MeasureTheory

namespace Knot036.Chart

private theorem vortex_radial_mass :
    IntegrableOn (fun r : ℝ => r * (2 / (1 + r ^ 2) ^ 2)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r * (2 / (1 + r ^ 2) ^ 2)) = 1 := by
  let F (r : ℝ) : ℝ := -(1 + r ^ 2)⁻¹
  let D (r : ℝ) : ℝ := r * (2 / (1 + r ^ 2) ^ 2)
  have hDeriv (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) : HasDerivAt F (D r) r := by
    have hBase : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    have h : 1 + r ^ 2 ≠ 0 := by positivity
    have hI := (hBase.inv h).neg
    convert hI using 1
    dsimp only [D]
    ring
  have hPos (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 ≤ D r := by
    have hr' : 0 < r := hr
    dsimp only [D]
    positivity
  have hPow : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hGrow : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun r : ℝ =>
      (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) : r ^ 2 ≤ 1 + r ^ 2)) hPow
  have hLim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp hGrow).neg
  have hInt : IntegrableOn D (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hDeriv hPos hLim
  refine ⟨hInt, ?_⟩
  simpa [F, D] using integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv hInt hLim

theorem vortex_mass : Integrable (vortex 1) volume ∧ (∫ x, vortex 1 x) = 2 * Real.pi := by
  let ρ (r : ℝ) : ℝ := 2 / (1 + r ^ 2) ^ 2
  have hRead : vortex 1 = fun z : Axis2 => ρ ‖z‖ := by
    funext z
    simp [vortex, normTwo_sq, ρ]
  have hBall : (volume : Measure Axis2).real (Metric.ball 0 1) = Real.pi := by
    change ((volume : Measure Axis2) (Metric.ball 0 1)).toReal = Real.pi
    rw [EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  obtain ⟨hInt, hMass⟩ := vortex_radial_mass
  rw [hRead]
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure Axis2) (f := ρ)).2
    simpa [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ρ] using hInt
  · calc
      (∫ z : Axis2, ρ ‖z‖) = 2 * Real.pi *
          (∫ r in Ioi (0 : ℝ), r * ρ r) := by
        simpa [finrank_euclideanSpace, Fintype.card_fin, hBall, smul_eq_mul, nsmul_eq_mul,
          mul_assoc] using integral_fun_norm_addHaar (volume : Measure Axis2) ρ
      _ = _ := by
        rw [show (∫ r in Ioi (0 : ℝ), r * ρ r) = 1 from hMass, mul_one]

private theorem vortex_dilate (t : ℝ) (ht : 0 < t) (x : Axis2) :
    vortex t (t • x) = (t ^ 2)⁻¹ * vortex 1 x := by
  simp only [vortex, normTwo_sq, norm_smul, Real.norm_of_nonneg ht.le, one_pow, mul_one, mul_pow]
  rw [show t ^ 2 + t ^ 2 * ‖x‖ ^ 2 = t ^ 2 * (1 + ‖x‖ ^ 2) by ring]
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp [ht.ne', h] <;> ring

theorem vortex_scale (t : ℝ) (ht : 0 < t) (b : Axis2 → ℝ) :
    (∫ x, b x * vortex t x) = ∫ y, b (t • y) * vortex 1 y := by
  let f (x : Axis2) := b x * vortex t x
  have hScale : (∫ x, f (t • x)) = (t ^ 2)⁻¹ * ∫ x, f x := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure Axis2) f t (hR := ht.le)
  have hRead : (fun x : Axis2 => f (t • x)) =
      fun x => (t ^ 2)⁻¹ * (b (t • x) * vortex 1 x) := by
    funext x
    dsimp only [f]
    rw [vortex_dilate t ht x]
    ring
  rw [hRead, integral_const_mul] at hScale
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 ht.ne')) hScale.symm

#print axioms vortex_mass
#print axioms vortex_scale

end Knot036.Chart
