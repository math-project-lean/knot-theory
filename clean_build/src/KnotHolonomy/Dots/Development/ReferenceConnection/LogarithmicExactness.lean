import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local exactness of the actual angular differential

A rotated logarithm gives a smooth local real potential for Im(z⁻¹ dz).
Its ordinary derivative is proved explicitly. The zero-curvature consequence
uses the existing matrix curvature and its already proved pullback law.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- A real local argument potential, rotated so its center lies at 1 in the slit plane. -/
def rotatedArgument (z₀ z : ℂ) : ℝ := (Complex.log (z₀⁻¹ * z)).im

theorem rotatedArgument_contDiffAt (z₀ z : ℂ)
    (hz : z₀⁻¹ * z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (rotatedArgument z₀) z := by
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z
      ((ContinuousLinearMap.mul ℝ ℂ z₀⁻¹).contDiff.contDiffAt))

/-- The rotated potential has exactly the actual angular differential. -/
theorem rotatedArgument_hasFDerivAt (z₀ z : ℂ) (h₀ : z₀ ≠ 0)
    (hz : z₀⁻¹ * z ∈ Complex.slitPlane) :
    HasFDerivAt (rotatedArgument z₀)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)) z := by
  have h := Complex.imCLM.hasFDerivAt.comp z
    ((Complex.hasStrictFDerivAt_log_real hz).hasFDerivAt.comp z
      (ContinuousLinearMap.mul ℝ ℂ z₀⁻¹).hasFDerivAt)
  change HasFDerivAt (rotatedArgument z₀) _ z at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self, ContinuousLinearMap.mul_apply', smul_eq_mul]
  congr 1
  field_simp [h₀]

/-- Every nonzero center admits this genuine smooth local argument. -/
theorem rotatedArgument_contDiffAt_center (z₀ : ℂ) (h₀ : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (rotatedArgument z₀) z₀ := by
  apply rotatedArgument_contDiffAt
  simpa only [inv_mul_cancel₀ h₀] using Complex.one_mem_slitPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the local scalar potential composed with an actual complex coordinate. -/
theorem rotatedArgument_comp_fderiv (z : E → ℂ) (z₀ : ℂ) (h₀ : z₀ ≠ 0)
    {p : E} (hz : DifferentiableAt ℝ z p) (hs : z₀⁻¹ * z p ∈ Complex.slitPlane) :
    fderiv ℝ (rotatedArgument z₀ ∘ z) p =
      Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (z p)⁻¹).comp (fderiv ℝ z p)) := by
  exact ((rotatedArgument_hasFDerivAt z₀ (z p) h₀ hs).comp p hz.hasFDerivAt).fderiv

/-- An exact scalar differential times a fixed matrix has zero existing curvature.
The second derivatives cancel by the previously proved genuine pullback theorem. -/
theorem matrixFormCurvature_exact_scalar (θ : E → ℝ) (X : Matrix2) (p u w : E)
    (hθ : ContDiffAt ℝ 2 θ p) :
    matrixFormCurvature (fun q => (fderiv ℝ θ q).smulRight X) p u w = 0 := by
  let A : ℝ → ℝ →L[ℝ] Matrix2 := fun _ => (ContinuousLinearMap.id ℝ ℝ).smulRight X
  have he : (fun q => (fderiv ℝ θ q).smulRight X) = pullbackForm θ A := by
    funext q
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he, matrixFormCurvature_pullback θ A p u w (differentiableAt_const _) hθ]
  simp only [matrixFormCurvature, A,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm]
  simp [sub_self]

end KnotHolonomy.Dots.Development.ReferenceConnection
