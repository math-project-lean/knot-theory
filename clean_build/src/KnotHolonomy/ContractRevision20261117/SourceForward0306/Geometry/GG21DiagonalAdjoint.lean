import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open GG21Diagonal GG21AdjointConjugation GG21PhysicalTransport

theorem cartanDiagonal_basis (c : Circle) (j : Fin 2) :
    cartanDiagonal c (EuclideanSpace.basisFun (Fin 2) ℂ j) =
      diagonalWeight c j • EuclideanSpace.basisFun (Fin 2) ℂ j := by
  ext i
  by_cases h : j=i
  · subst i
    simp [cartanDiagonal]
  · simp [cartanDiagonal,h,Ne.symm h]

def cartanAdjoint (c : Circle) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  adjointConjugationIsometry (cartanDiagonalIsometry c)

theorem cartanAdjoint_matrix (c : Circle) (A : AdjointModel) (i j : Fin 2) :
    modelMatrix (cartanAdjoint c A) i j =
      diagonalWeight c i * (diagonalWeight c⁻¹ j * modelMatrix A i j) := by
  change (cartanDiagonal c ((AdjointFiber.toEnd SU2Model A)
    (cartanDiagonal c⁻¹ (EuclideanSpace.basisFun (Fin 2) ℂ j)))) i = _
  rw [cartanDiagonal_basis,map_smul]
  rfl

theorem cartanAdjoint_lower (c : Circle) (A : AdjointModel) :
    modelMatrix (cartanAdjoint c A) 1 0 = (c:ℂ)^2 * modelMatrix A 1 0 := by
  rw [cartanAdjoint_matrix]
  simp [diagonalWeight,pow_two,mul_assoc]

theorem cartanAdjoint_upper (c : Circle) (A : AdjointModel) :
    modelMatrix (cartanAdjoint c A) 0 1 = ((c:ℂ)⁻¹)^2 * modelMatrix A 0 1 := by
  rw [cartanAdjoint_matrix]
  simp [diagonalWeight,pow_two,mul_assoc]

theorem cartanAdjoint_diagonal (c : Circle) (A : AdjointModel) (i : Fin 2) :
    modelMatrix (cartanAdjoint c A) i i = modelMatrix A i i := by
  rw [cartanAdjoint_matrix]
  by_cases h : i=0 <;> simp [diagonalWeight,h,circle_coe_ne_zero c,← mul_assoc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint.cartanAdjoint_matrix
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint.cartanAdjoint_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint.cartanAdjoint_upper
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint.cartanAdjoint_diagonal
