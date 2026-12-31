import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule

/-! Actual real and complex scalar Schwartz test conversion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian EuclideanDirac

theorem spatialRealSchwartz_derivative (psi : 𝓢(Spatial, ℝ)) (v : Spatial) :
    (∂_{v} (realSchwartz psi) : 𝓢(Spatial, ℂ)) = realSchwartz (∂_{v} psi) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, realSchwartz_apply]
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x psi.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

theorem spatialRealSchwartz_product (chi psi : 𝓢(Spatial, ℝ)) :
    SchwartzMap.smulLeftCLM ℂ (fun x : Spatial => (chi x : ℂ)) (realSchwartz psi) =
      realSchwartz (SchwartzMap.smulLeftCLM ℝ chi psi) := by
  ext x
  simp only [realSchwartz_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  change (chi x : ℂ) • (psi x : ℂ) = ↑((SchwartzMap.smulLeftCLM ℝ chi psi) x)
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul, Complex.ofReal_mul]

/-- Every actual complex scalar Schwartz test is the sum of its genuine real and imaginary tests. -/
theorem spatialSchwartz_real_imag (phi : 𝓢(Spatial, ℂ)) :
    phi = realSchwartz (SchwartzMap.postcompCLM Complex.reCLM phi) +
      Complex.I • realSchwartz (SchwartzMap.postcompCLM Complex.imCLM phi) := by
  ext x
  change phi x = (phi x).re + Complex.I * (phi x).im
  simpa only [mul_comm] using (Complex.re_add_im (phi x)).symm

/-- Equality on all real scalar Schwartz tests determines the unchanged complex distribution. -/
theorem spatialDistribution_ext_real (T S : 𝓢'(Spatial, ComplexForm))
    (h : ∀ psi : 𝓢(Spatial, ℝ), T (realSchwartz psi) = S (realSchwartz psi)) : T = S := by
  ext phi : 1
  rw [spatialSchwartz_real_imag phi]
  simp only [map_add, map_smul, h]

end KnotHolonomy.Dots.Development.SphereIntegration
