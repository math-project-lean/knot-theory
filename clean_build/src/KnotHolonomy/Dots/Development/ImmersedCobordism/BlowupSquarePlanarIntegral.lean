import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSquareRadialIntegral

/-! # Genuine complex-fiber integrability and normalization of the actual radial square product -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupSquarePlanarProduct (b D : ℝ) (u : ℂ) : ℝ :=
  blowupRadialCutoff b (D * Complex.normSq u) * deriv (blowupRadialCutoff b) (D * Complex.normSq u)

theorem blowupSquarePlanarProduct_nonpos (b D : ℝ) (hb : 0 < b) (u : ℂ) :
    blowupSquarePlanarProduct b D u ≤ 0 := blowupCutoff_product_nonpos b hb _

theorem blowupSquarePlanarProduct_integrable (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    Integrable (blowupSquarePlanarProduct b D) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2))).mpr
      (by simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using
        blowupSquareRadialProduct_integrable b D hb hD)
  change Integrable (fun u : ℂ => blowupRadialCutoff b (D * Complex.normSq u) *
    deriv (blowupRadialCutoff b) (D * Complex.normSq u))
  simpa only [Complex.sq_norm] using h

theorem blowupSquarePlanarProduct_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ u : ℂ, blowupSquarePlanarProduct b D u) = -Real.pi / (2 * D) := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => blowupRadialCutoff b (D * r ^ 2) * deriv (blowupRadialCutoff b) (D * r ^ 2))
  simp only [Complex.sq_norm, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at h
  rw [blowupComplex_unitBall_volume, blowupSquareRadialProduct_integral b D hb hD] at h
  change (∫ u : ℂ, blowupSquarePlanarProduct b D u) = _ at h
  rw [h]
  field_simp [hD.ne']
  ring

theorem blowupSquarePlanarProduct_norm_integral (b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    (∫ u : ℂ, ‖blowupSquarePlanarProduct b D u‖) = Real.pi / (2 * D) := by
  have he : (fun u : ℂ => ‖blowupSquarePlanarProduct b D u‖) = fun u => -blowupSquarePlanarProduct b D u := by
    funext u
    rw [Real.norm_eq_abs, abs_of_nonpos (blowupSquarePlanarProduct_nonpos b D hb u)]
  rw [he, integral_neg, blowupSquarePlanarProduct_integral b D hb hD]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
