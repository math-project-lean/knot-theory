import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCutoffSign

/-! # Genuine improper radial normalization for the actual square coefficient -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupSquareRadialPrimitive (b D r : ℝ) : ℝ := -(blowupRadialCutoff b (D * r ^ 2)) ^ 2

def blowupSquareRadialKernel (b D r : ℝ) : ℝ :=
  4 * D * r * (-(blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2)))

theorem blowupSquareRadialPrimitive_hasDerivAt (b D r : ℝ) :
    HasDerivAt (blowupSquareRadialPrimitive b D) (blowupSquareRadialKernel b D r) r := by
  have hρ := ((blowupRadialCutoff_smooth b).differentiable (by simp) (D * r ^ 2)).hasDerivAt
  have h := ((hρ.comp r (((hasDerivAt_id r).pow 2).const_mul D)).pow 2).neg
  convert! h using 1
  change 4 * D * r * (-(blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2))) =
    -(2 * blowupRadialCutoff b (D * r ^ 2) ^ 1 *
      (deriv (blowupRadialCutoff b) (D * r ^ 2) * (D * (2 * r ^ 1 * 1))))
  ring

theorem blowupSquareRadialKernel_nonneg (b D : ℝ) (hb : 0 < b) (hD : 0 < D) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ blowupSquareRadialKernel b D r := by
  unfold blowupSquareRadialKernel
  exact mul_nonneg (by positivity) (neg_nonneg.mpr (blowupCutoff_product_nonpos b hb _))

theorem blowupSquareRadialPrimitive_tendsto (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    Tendsto (blowupSquareRadialPrimitive b D) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => D * r ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).const_mul_atTop hD
  have he : blowupSquareRadialPrimitive b D =ᶠ[atTop] (fun _ : ℝ => 0) := by
    filter_upwards [ht.eventually_ge_atTop b] with r hr
    rw [blowupSquareRadialPrimitive, blowupRadialCutoff_outside b _ hb hr]
    norm_num
  exact tendsto_const_nhds.congr' he.symm

theorem blowupSquareRadialKernel_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    IntegrableOn (blowupSquareRadialKernel b D) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => blowupSquareRadialPrimitive_hasDerivAt b D r)
    (fun r hr => blowupSquareRadialKernel_nonneg b D hb hD r hr.le)
    (blowupSquareRadialPrimitive_tendsto b D hb hD)

theorem blowupSquareRadialKernel_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ r in Ioi (0 : ℝ), blowupSquareRadialKernel b D r) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => blowupSquareRadialPrimitive_hasDerivAt b D r)
    (fun r hr => blowupSquareRadialKernel_nonneg b D hb hD r hr.le)
    (blowupSquareRadialPrimitive_tendsto b D hb hD)
  have hρ : blowupRadialCutoff b 0 = -1 := blowupRadialCutoff_near_zero b 0 hb (half_pos hb).le
  simpa [blowupSquareRadialPrimitive, hρ] using h

theorem blowupSquareRadialProduct_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    IntegrableOn (fun r : ℝ => r * (blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2)))
      (Ioi 0) := by
  have h := (blowupSquareRadialKernel_integrable b D hb hD).const_mul (-(4 * D)⁻¹)
  apply h.congr
  filter_upwards [] with r
  unfold blowupSquareRadialKernel
  field_simp [hD.ne']

theorem blowupSquareRadialProduct_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ r in Ioi (0 : ℝ), r * (blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2))) =
      -(4 * D)⁻¹ := by
  have he : (fun r : ℝ => r * (blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2))) =
      fun r => -(4 * D)⁻¹ * blowupSquareRadialKernel b D r := by
    funext r
    unfold blowupSquareRadialKernel
    field_simp [hD.ne']
  rw [he, integral_const_mul, blowupSquareRadialKernel_integral b D hb hD, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
