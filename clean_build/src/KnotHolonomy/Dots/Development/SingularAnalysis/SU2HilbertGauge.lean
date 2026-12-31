import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation

/-!
# The actual SU(2) adjoint action is an isometry for the trace Hilbert tag

This transports the existing adjointLinear, retaining its literal matrices and group
law. Norm preservation follows from the proved real trace formula. It is a pointwise
coefficient result, with no unproved assertion about variable-gauge Sobolev domains.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance hilbertgaugeModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- The existing actual adjoint representation transported to Hilbert coordinates. -/
def gaugeLinear (G : SU2) : HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
  toActual.symm.toLinearMap.comp ((adjointLinear G).comp toActual.toLinearMap)

@[simp] theorem gaugeLinear_apply (G : SU2) (p : HilbertSU2) :
    gaugeLinear G p = toActual.symm (adjointLinear G (toActual p)) := rfl

@[simp] theorem toMatrix_gaugeLinear (G : SU2) (p : HilbertSU2) :
    toMatrix (gaugeLinear G p) = (G : Matrix2) * toMatrix p * (G⁻¹ : SU2) := by
  rw [gaugeLinear_apply, toMatrix_symm, adjointLinear_apply, toActual_coe]

/-- Literal trace invariance, before using any norm consequence. -/
theorem gauge_trace_product (G : SU2) (p q : HilbertSU2) :
    Matrix.trace (toMatrix (gaugeLinear G p) * toMatrix (gaugeLinear G q)) =
      Matrix.trace (toMatrix p * toMatrix q) := by
  have hi : ((G⁻¹ : SU2) : Matrix2) * (G : Matrix2) = 1 := by
    change ((G⁻¹ * G : SU2) : Matrix2) = 1
    simp
  rw [toMatrix_gaugeLinear, toMatrix_gaugeLinear]
  have hm : ((G : Matrix2) * toMatrix p * (G⁻¹ : SU2)) *
      ((G : Matrix2) * toMatrix q * (G⁻¹ : SU2)) =
        (G : Matrix2) * (toMatrix p * toMatrix q) * (G⁻¹ : SU2) := by
    simp only [mul_assoc, ← mul_assoc ((G⁻¹ : SU2) : Matrix2) (G : Matrix2), hi, one_mul]
  rw [hm, Matrix.trace_mul_cycle, hi, one_mul]

theorem gauge_inner (G : SU2) (p q : HilbertSU2) :
    ⟪gaugeLinear G p, gaugeLinear G q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [inner_eq_neg_half_trace, inner_eq_neg_half_trace, gauge_trace_product]

theorem gauge_norm (G : SU2) (p : HilbertSU2) : ‖gaugeLinear G p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, gauge_inner]

@[simp] theorem gaugeLinear_one (p : HilbertSU2) : gaugeLinear 1 p = p := by
  simp [gaugeLinear_apply, adjointLinear_one]

theorem gaugeLinear_mul (G H : SU2) (p : HilbertSU2) :
    gaugeLinear (G * H) p = gaugeLinear G (gaugeLinear H p) := by
  simp only [gaugeLinear_apply, toActual.apply_symm_apply, adjointLinear_mul,
    Module.End.mul_apply]

/-- A genuine real linear isometry equivalence of the separately tagged Hilbert space. -/
def gaugeIsometry (G : SU2) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 where
  toLinearEquiv := {
    toLinearMap := gaugeLinear G
    invFun := gaugeLinear G⁻¹
    left_inv := fun p => by
      change gaugeLinear G⁻¹ (gaugeLinear G p) = p
      rw [← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one]
    right_inv := fun p => by
      change gaugeLinear G (gaugeLinear G⁻¹ p) = p
      rw [← gaugeLinear_mul, mul_inv_cancel, gaugeLinear_one] }
  norm_map' := gauge_norm G

@[simp] theorem gaugeIsometry_apply (G : SU2) (p : HilbertSU2) :
    gaugeIsometry G p = gaugeLinear G p := rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
