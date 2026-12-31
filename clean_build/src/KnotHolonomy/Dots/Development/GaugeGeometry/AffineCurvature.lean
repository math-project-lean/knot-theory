import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointExterior

/-!
# Exact quadratic curvature of an actual affine connection variation

The existing coordinate curvature and covariant exterior derivative are reused.
All field derivatives are actual Frechet derivatives under pointwise hypotheses.
The quadratic coefficient is one literal commutator, so its second parameter
variation has factor two. No wedge-normalization convention is hidden.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact actual curvature polynomial for an affine form variation. The
linear term is d_A B and the quadratic term is the single matrix commutator. -/
theorem matrixFormCurvature_add_const_smul (A B : E → E →L[ℝ] Matrix2)
    (p u w : E) (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) (s : ℝ) :
    matrixFormCurvature (A + s • B) p u w =
      matrixFormCurvature A p u w + s • adjointExteriorDerivativeOne A B p u w +
        s ^ 2 • (B p u * B p w - B p w * B p u) := by
  have hd : fderiv ℝ (A + s • B) p = fderiv ℝ A p + s • fderiv ℝ B p := by
    exact (hA.hasFDerivAt.add (hB.hasFDerivAt.const_smul s)).fderiv
  simp only [matrixFormCurvature, adjointExteriorDerivativeOne, hd,
    Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_add, smul_sub]
  module

/-- The scalar derivative is the actual derivative of the original curvature
curve. Its quadratic contribution has the explicit factor 2*s. -/
theorem matrixFormCurvature_affine_hasDerivAt (A B : E → E →L[ℝ] Matrix2)
    (p u w : E) (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) (s : ℝ) :
    HasDerivAt (fun t : ℝ => matrixFormCurvature (A + t • B) p u w)
      (adjointExteriorDerivativeOne A B p u w +
        (2 * s) • (B p u * B p w - B p w * B p u)) s := by
  have he : (fun t : ℝ => matrixFormCurvature (A + t • B) p u w) =
      (fun t : ℝ => matrixFormCurvature A p u w + t • adjointExteriorDerivativeOne A B p u w +
        t ^ 2 • (B p u * B p w - B p w * B p u)) :=
    funext (fun t => matrixFormCurvature_add_const_smul A B p u w hA hB t)
  rw [he]
  have hd := ((hasDerivAt_const s (matrixFormCurvature A p u w)).add
    ((hasDerivAt_id s).smul_const (adjointExteriorDerivativeOne A B p u w))).add
      (((hasDerivAt_id s).pow 2).smul_const (B p u * B p w - B p w * B p u))
  convert hd using 1 <;> simp
  funext t
  rfl

end KnotHolonomy.Dots.Development.GaugeGeometry
