import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFiberFormCoefficient

/-! # Genuine improper radial normalization for each actual complex fiber -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupFiberRadialPrimitive (b D r : ℝ) : ℝ := blowupRadialCutoff b (D * r ^ 2)

def blowupFiberRadialKernel (b D r : ℝ) : ℝ := 2 * D * r * deriv (blowupRadialCutoff b) (D * r ^ 2)

theorem blowupFiberRadialPrimitive_hasDerivAt (b D r : ℝ) :
    HasDerivAt (blowupFiberRadialPrimitive b D) (blowupFiberRadialKernel b D r) r := by
  have hρ := ((blowupRadialCutoff_smooth b).differentiable (by simp) (D * r ^ 2)).hasDerivAt
  have h := hρ.comp r (((hasDerivAt_id r).pow 2).const_mul D)
  convert! h using 1
  change 2 * D * r * deriv (blowupRadialCutoff b) (D * r ^ 2) =
    deriv (blowupRadialCutoff b) (D * r ^ 2) * (D * (2 * r ^ 1 * 1))
  ring

theorem blowupFiberRadialKernel_nonneg (b D : ℝ) (hb : 0 < b) (hD : 0 < D) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ blowupFiberRadialKernel b D r := by
  unfold blowupFiberRadialKernel
  exact mul_nonneg (by positivity) (blowupRadialCutoff_deriv_nonneg b hb _)

theorem blowupFiberRadialPrimitive_tendsto (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    Tendsto (blowupFiberRadialPrimitive b D) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => D * r ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).const_mul_atTop hD
  have he : blowupFiberRadialPrimitive b D =ᶠ[atTop] (fun _ : ℝ => 0) := by
    filter_upwards [ht.eventually_ge_atTop b] with r hr
    exact blowupRadialCutoff_outside b _ hb hr
  exact tendsto_const_nhds.congr' he.symm

theorem blowupFiberRadialKernel_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    IntegrableOn (blowupFiberRadialKernel b D) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => blowupFiberRadialPrimitive_hasDerivAt b D r)
    (fun r hr => blowupFiberRadialKernel_nonneg b D hb hD r hr.le) (blowupFiberRadialPrimitive_tendsto b D hb hD)

theorem blowupFiberRadialKernel_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ r in Ioi (0 : ℝ), blowupFiberRadialKernel b D r) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => blowupFiberRadialPrimitive_hasDerivAt b D r)
    (fun r hr => blowupFiberRadialKernel_nonneg b D hb hD r hr.le) (blowupFiberRadialPrimitive_tendsto b D hb hD)
  have hρ : blowupRadialCutoff b 0 = -1 := blowupRadialCutoff_near_zero b 0 hb (half_pos hb).le
  simpa [blowupFiberRadialPrimitive, hρ] using h

theorem blowupFiberRadialDerivative_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    IntegrableOn (fun r : ℝ => r * deriv (blowupRadialCutoff b) (D * r ^ 2)) (Ioi 0) := by
  have h := (blowupFiberRadialKernel_integrable b D hb hD).const_mul (2 * D)⁻¹
  apply h.congr
  filter_upwards [] with r
  unfold blowupFiberRadialKernel
  field_simp [hD.ne']

theorem blowupFiberRadialDerivative_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ r in Ioi (0 : ℝ), r * deriv (blowupRadialCutoff b) (D * r ^ 2)) = (2 * D)⁻¹ := by
  have he : (fun r : ℝ => r * deriv (blowupRadialCutoff b) (D * r ^ 2)) =
      fun r => (2 * D)⁻¹ * blowupFiberRadialKernel b D r := by
    funext r
    unfold blowupFiberRadialKernel
    field_simp [hD.ne']
  rw [he, integral_const_mul, blowupFiberRadialKernel_integral b D hb hD, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
