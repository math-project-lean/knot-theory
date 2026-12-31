import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupComplexCoordinates
import Mathlib.Analysis.Complex.OperatorNorm

/-! # The literal orientation-reversing second-plane conjugation

This is a real linear involution in the fixed E4 coordinate ordering. Its
Euclidean radius preservation and determinant are proved, not assumed.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Conjugate only the second complex plane. -/
def secondComplexConjugation : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE

@[simp] theorem secondComplexConjugation_apply (z : ℂ × ℂ) :
    secondComplexConjugation z = (z.1, conj z.2) := rfl

@[simp] theorem secondComplexConjugation_involutive (z : ℂ × ℂ) :
    secondComplexConjugation (secondComplexConjugation z) = z := by
  simp

/-- The same actual map in the literal ordered Euclidean coordinates. -/
def secondPlaneReflection : E4 ≃L[ℝ] E4 :=
  complexCoordinates.trans (secondComplexConjugation.trans complexFour)

@[simp] theorem secondPlaneReflection_complexFour (z : ℂ × ℂ) :
    secondPlaneReflection (complexFour z) = complexFour (z.1, conj z.2) := by
  change complexFour (secondComplexConjugation (complexCoordinates (complexFour z))) = _
  simp

@[simp] theorem secondPlaneReflection_involutive (v : E4) :
    secondPlaneReflection (secondPlaneReflection v) = v := by
  change complexFour (secondComplexConjugation (complexCoordinates
    (complexFour (secondComplexConjugation (complexCoordinates v))))) = v
  simp

theorem secondPlaneReflection_coordinates (v : E4) :
    secondPlaneReflection v = WithLp.toLp 2 ![v 0, v 1, v 2, -v 3] := by
  change complexFour (secondComplexConjugation (complexCoordinates v)) = _
  rw [complexCoordinates_apply, secondComplexConjugation_apply, complexFour_coordinates]
  ext i
  fin_cases i <;> simp

theorem secondComplexConjugation_det :
    LinearMap.det secondComplexConjugation.toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap
    Complex.conjLIE.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjLIE, one_mul]

/-- Actual real determinant -1, with no appeal to a presumed sign certificate. -/
theorem secondPlaneReflection_det :
    LinearMap.det secondPlaneReflection.toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det (complexFour.toLinearEquiv.toLinearMap ∘ₗ
    secondComplexConjugation.toLinearEquiv.toLinearMap ∘ₗ
    complexFour.toLinearEquiv.symm.toLinearMap) = -1
  rw [LinearMap.det_conj, secondComplexConjugation_det]

theorem secondPlaneReflection_fderiv_det (v : E4) :
    LinearMap.det (fderiv ℝ secondPlaneReflection v).toLinearMap = -1 := by
  change LinearMap.det (fderiv ℝ secondPlaneReflection.toContinuousLinearMap v).toLinearMap = -1
  rw [secondPlaneReflection.toContinuousLinearMap.fderiv]
  exact secondPlaneReflection_det

/-- This preserves the physical Euclidean radius, not just a product norm. -/
@[simp] theorem secondPlaneReflection_norm (v : E4) : ‖secondPlaneReflection v‖ = ‖v‖ := by
  have h : ‖secondPlaneReflection v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [secondPlaneReflection_coordinates, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
  nlinarith [norm_nonneg (secondPlaneReflection v), norm_nonneg v]

@[simp] theorem secondPlaneReflection_first_axis (u : ℂ) :
    secondPlaneReflection (complexFour (u, 0)) = complexFour (u, 0) := by simp

@[simp] theorem secondPlaneReflection_second_axis (u : ℂ) :
    secondPlaneReflection (complexFour (0, u)) = complexFour (0, conj u) := by simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
