import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DiagonalAdjoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open GG21AdjointConjugation GG21PhysicalTransport GG21Diagonal GG21DiagonalAdjoint
universe u v w
variable {V : Type u} {W : Type v} {X : Type w}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X]

theorem unitaryConjugate_trans (U : V ≃ₗᵢ[ℂ] W) (J : W ≃ₗᵢ[ℂ] X) (A : AdjointFiber V) :
    unitaryConjugate (U.trans J) A = unitaryConjugate J (unitaryConjugate U A) := by
  apply Subtype.ext
  change conjugatedOperator (U.trans J) A = conjugatedOperator J (unitaryConjugate U A)
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem unitaryConjugate_refl (A : AdjointFiber V) :
    unitaryConjugate (LinearIsometryEquiv.refl ℂ V) A = A := by
  apply Subtype.ext
  change conjugatedOperator (LinearIsometryEquiv.refl ℂ V) A = AdjointFiber.toEnd V A
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem cartanAdjoint_mul (c d : Circle) (A : AdjointModel) :
    cartanAdjoint (c*d) A = cartanAdjoint c (cartanAdjoint d A) := by
  have h : cartanDiagonalIsometry (c*d) = (cartanDiagonalIsometry d).trans (cartanDiagonalIsometry c) := by
    apply LinearIsometryEquiv.ext
    intro v
    exact cartanDiagonal_mul c d v
  change unitaryConjugate (cartanDiagonalIsometry (c*d)) A =
    unitaryConjugate (cartanDiagonalIsometry c) (unitaryConjugate (cartanDiagonalIsometry d) A)
  rw [h,unitaryConjugate_trans]

theorem cartanAdjoint_one (A : AdjointModel) : cartanAdjoint 1 A=A := by
  have h : cartanDiagonalIsometry 1 = LinearIsometryEquiv.refl ℂ SU2Model := by
    apply LinearIsometryEquiv.ext
    intro v
    exact cartanDiagonal_one v
  change unitaryConjugate (cartanDiagonalIsometry 1) A=A
  rw [h,unitaryConjugate_refl]

def cartanAdjointHom : Circle →* (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) where
  toFun := cartanAdjoint
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro A
    exact cartanAdjoint_one A
  map_mul' c d := by
    apply LinearIsometryEquiv.ext
    intro A
    exact cartanAdjoint_mul c d A
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor.unitaryConjugate_trans
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor.cartanAdjointHom
