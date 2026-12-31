import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def rescaledKernel (ε : ℝ) (k : Spatial → ℂ) : Spatial → ℂ :=
 fun x => (ε ^ 3)⁻¹ • k (ε⁻¹ • x)

theorem rescaledKernel_contDiff (ε : ℝ) (k : 𝓢(Spatial, ℂ)) :
 ContDiff ℝ (⊤ : ℕ∞) (rescaledKernel ε k) := by
 unfold rescaledKernel
 exact (k.smooth ⊤).comp ((contDiff_id.const_smul (ε⁻¹ : ℝ))) |>.const_smul ((ε ^ 3)⁻¹ : ℝ)

theorem rescaledKernel_compact (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) : HasCompactSupport (rescaledKernel ε k) := by
 have hc : HasCompactSupport (fun x : Spatial => k (ε⁻¹ • x)) :=
  hk.comp_smul (inv_ne_zero (ne_of_gt hε))
 exact hc.smul_left (f := fun _ : Spatial => (ε ^ 3)⁻¹)

def rescaledSchwartz (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) : 𝓢(Spatial, ℂ) :=
 (rescaledKernel_compact ε hε k hk).toSchwartzMap (rescaledKernel_contDiff ε k)

@[simp] theorem rescaledSchwartz_apply (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (x : Spatial) :
 rescaledSchwartz ε hε k hk x = (ε ^ 3)⁻¹ • k (ε⁻¹ • x) := rfl

theorem rescaledKernel_integrable (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) : Integrable (rescaledKernel ε k) :=
 (rescaledKernel_contDiff ε k).continuous.integrable_of_hasCompactSupport
  (rescaledKernel_compact ε hε k hk)

theorem rescaledKernel_norm_mass (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ)) :
 (∫ x : Spatial, ‖rescaledKernel ε k x‖) = ∫ x : Spatial, ‖k x‖ := by
 simp only [rescaledKernel, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hε]
 rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Spatial => ‖k x‖) hε.le]
 simp [Spatial, smul_eq_mul, ne_of_gt hε]

theorem rescaledKernel_fderiv (ε : ℝ) (hε : 0 < ε) (k : 𝓢(Spatial, ℂ))
 (x v : Spatial) :
 fderiv ℝ (rescaledKernel ε k) x v =
 (ε ^ 4)⁻¹ • fderiv ℝ k (ε⁻¹ • x) v := by
 have hc : HasFDerivAt (fun y : Spatial => ε⁻¹ • y)
   (ε⁻¹ • ContinuousLinearMap.id ℝ Spatial) x :=
  (hasFDerivAt_id x).const_smul (ε⁻¹ : ℝ)
 have h := (k.differentiableAt.hasFDerivAt.comp x hc).const_smul ((ε ^ 3)⁻¹ : ℝ)
 change HasFDerivAt (rescaledKernel ε k)
  ((ε ^ 3)⁻¹ • (fderiv ℝ k (ε⁻¹ • x)).comp
   (ε⁻¹ • ContinuousLinearMap.id ℝ Spatial)) x at h
 rw [h.fderiv]
 simp only [smul_apply, ContinuousLinearMap.comp_apply,
  ContinuousLinearMap.id_apply, map_smul, smul_smul]
 congr 1
 field_simp

theorem rescaledKernel_derivative_moment (ε : ℝ) (hε : 0 < ε)
 (k : 𝓢(Spatial, ℂ)) (v : Spatial) :
 (∫ x : Spatial, ‖fderiv ℝ (rescaledKernel ε k) x v‖ * ‖x‖) =
 ∫ x : Spatial, ‖fderiv ℝ k x v‖ * ‖x‖ := by
 have he : (fun x : Spatial => ‖fderiv ℝ (rescaledKernel ε k) x v‖ * ‖x‖) =
   fun x => (ε ^ 3)⁻¹ * (‖fderiv ℝ k (ε⁻¹ • x) v‖ * ‖ε⁻¹ • x‖) := by
  funext x
  rw [rescaledKernel_fderiv ε hε]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hε]
  field_simp
 rw [he, integral_const_mul,
  Measure.integral_comp_inv_smul_of_nonneg volume
   (fun x : Spatial => ‖fderiv ℝ k x v‖ * ‖x‖) hε.le]
 simp [Spatial, smul_eq_mul, ne_of_gt hε]

theorem schwartz_derivative_moment_integrable (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (v : Spatial) :
 Integrable (fun x : Spatial => ‖fderiv ℝ k x v‖ * ‖x‖) := by
 have hc : Continuous (fun x : Spatial => fderiv ℝ k x v) := ((k.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
 exact (hc.norm.mul continuous_norm).integrable_of_hasCompactSupport
  ((hk.fderiv_apply ℝ v).norm.mul_right)

theorem rescaledSchwartz_derivative_moment_integrable (ε : ℝ) (hε : 0 < ε)
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) :
 Integrable (fun x : Spatial => ‖fderiv ℝ (rescaledKernel ε k) x v‖ * ‖x‖) :=
 schwartz_derivative_moment_integrable (rescaledSchwartz ε hε k hk)
  (rescaledKernel_compact ε hε k hk) v

theorem rescaledSchwartz_lineDeriv_moment (ε : ℝ) (hε : 0 < ε)
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) :
 (∫ x : Spatial, ‖(∂_{v} (rescaledSchwartz ε hε k hk) : 𝓢(Spatial, ℂ)) x‖ * ‖x‖) =
 ∫ x : Spatial, ‖(∂_{v} k : 𝓢(Spatial, ℂ)) x‖ * ‖x‖ := by
 simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
 exact rescaledKernel_derivative_moment ε hε k v
end KnotHolonomy.Dots.Development.EuclideanDirac
