import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection
import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation

/-!
# Zero center of the actual su2 Lie algebra

These are identities on the unchanged skew-Hermitian trace-zero matrix carrier.
They distinguish faithfulness of the infinitesimal bracket action from the
non-faithfulness of the SU2 group adjoint action, whose finite center is retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The existing literal conjugation action preserves the actual su2 bracket. -/
theorem adjointLinear_lie (U : SU2) (A B : su2) :
    adjointLinear U ⁅A, B⁆ = ⁅adjointLinear U A, adjointLinear U B⁆ := by
  have hinv : (((U⁻¹ : SU2) : Matrix2) * (U : Matrix2)) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have hm (X Y : Matrix2) :
      ((U : Matrix2) * X * (U⁻¹ : SU2)) * ((U : Matrix2) * Y * (U⁻¹ : SU2)) =
        (U : Matrix2) * (X * Y) * (U⁻¹ : SU2) := by
    calc
      _ = (U : Matrix2) * X * ((U⁻¹ : SU2) * (U : Matrix2)) * Y * (U⁻¹ : SU2) := by noncomm_ring
      _ = _ := by rw [hinv]; simp only [mul_one, mul_assoc]
  apply Subtype.ext
  change (U : Matrix2) * ((A : Matrix2) * B - (B : Matrix2) * A) * (U⁻¹ : SU2) =
    ((U : Matrix2) * A * (U⁻¹ : SU2)) * ((U : Matrix2) * B * (U⁻¹ : SU2)) -
      ((U : Matrix2) * B * (U⁻¹ : SU2)) * ((U : Matrix2) * A * (U⁻¹ : SU2))
  rw [hm, hm]
  noncomm_ring

/-- Commutation with the original diagonal generator and one original root
generator already forces an actual trace-zero su2 element to vanish. -/
theorem su2_eq_zero_of_two_commutators (A : su2)
    (hH : ⁅A, (⟨H, H_mem_su2⟩ : su2)⁆ = 0)
    (hX : ⁅A, (⟨X 1, X_mem_su2 1⟩ : su2)⁆ = 0) : A = 0 := by
  have hmH : (A : Matrix2) * H - H * (A : Matrix2) = 0 :=
    congrArg (fun Z : su2 => (Z : Matrix2)) hH
  have hmX : (A : Matrix2) * X 1 - X 1 * (A : Matrix2) = 0 :=
    congrArg (fun Z : su2 => (Z : Matrix2)) hX
  have h01 := congrArg (fun Z : Matrix2 => Z 0 1) hmH
  have h10 := congrArg (fun Z : Matrix2 => Z 1 0) hmH
  have hd := congrArg (fun Z : Matrix2 => Z 0 1) hmX
  simp [H, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01 h10
  simp [X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hd
  have ht : (A : Matrix2) 0 0 + (A : Matrix2) 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using A.property.2
  have h01f : ((2 : ℂ) * Complex.I) * (A : Matrix2) 0 1 = 0 := by
    linear_combination -h01
  have h10f : ((2 : ℂ) * Complex.I) * (A : Matrix2) 1 0 = 0 := by
    linear_combination h10
  have hfactor : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hz01 := (mul_eq_zero.mp h01f).resolve_left hfactor
  have hz10 := (mul_eq_zero.mp h10f).resolve_left hfactor
  have hz00 : (A : Matrix2) 0 0 = 0 := by
    linear_combination (1 / 2 : ℂ) * hd + (1 / 2 : ℂ) * ht
  have hz11 : (A : Matrix2) 1 1 = 0 := by
    linear_combination -(1 / 2 : ℂ) * hd + (1 / 2 : ℂ) * ht
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz00, hz01, hz10, hz11]

/-- The actual su2 Lie algebra has zero center. This is not a claim that the
original SU2 group has trivial center or faithful adjoint group representation. -/
theorem su2_central_eq_zero (A : su2) (hA : ∀ B : su2, ⁅A, B⁆ = 0) : A = 0 :=
  su2_eq_zero_of_two_commutators A (hA _) (hA _)

/-- Equality of actual infinitesimal bracket actions determines the actual
su2 coefficient itself. -/
theorem su2_lie_left_injective (A B : su2) (h : ∀ C : su2, ⁅A, C⁆ = ⁅B, C⁆) : A = B := by
  apply sub_eq_zero.mp
  apply su2_central_eq_zero
  intro C
  rw [sub_lie, h C, sub_self]

/-- Actual covariance of bracket actions determines literal SU2 conjugation
of their su2 coefficients, using only the proved zero infinitesimal center. -/
theorem su2_eq_adjoint_of_lie_covariance (U : SU2) (A B : su2)
    (h : ∀ C : su2, ⁅A, adjointLinear U C⁆ = adjointLinear U ⁅B, C⁆) :
    A = adjointLinear U B := by
  apply su2_lie_left_injective
  intro Y
  let C := adjointLinear U⁻¹ Y
  have hC : adjointLinear U C = Y := by
    change (adjointLinear U * adjointLinear U⁻¹) Y = Y
    rw [← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]
    rfl
  calc
    ⁅A, Y⁆ = ⁅A, adjointLinear U C⁆ := by rw [hC]
    _ = adjointLinear U ⁅B, C⁆ := h C
    _ = ⁅adjointLinear U B, Y⁆ := by rw [adjointLinear_lie, hC]

end KnotHolonomy.Dots.Development.GaugeGeometry
