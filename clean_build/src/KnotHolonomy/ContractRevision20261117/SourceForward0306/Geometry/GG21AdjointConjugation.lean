import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

def conjugatedOperator (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) : W →L[ℂ] W :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((AdjointFiber.toEnd V A).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

def unitaryConjugate (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) : AdjointFiber W := by
  refine ⟨conjugatedOperator U A,?_,?_⟩
  · have hA := A.property.1
    change (AdjointFiber.toEnd V A).adjoint = -(AdjointFiber.toEnd V A) at hA
    change (conjugatedOperator U A).adjoint = -(conjugatedOperator U A)
    unfold conjugatedOperator
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      U.adjoint_eq_symm,U.symm.adjoint_eq_symm,hA]
    ext x
    simp
  · change LinearMap.trace ℂ W (conjugatedOperator U A).toLinearMap = 0
    have hc : (conjugatedOperator U A).toLinearMap =
        U.toLinearEquiv.conj (AdjointFiber.toEnd V A).toLinearMap := by
      ext x
      rfl
    rw [hc,LinearMap.trace_conj']
    exact A.property.2

theorem unitaryConjugate_toEnd (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) :
    (AdjointFiber.toEnd W (unitaryConjugate U A)).toLinearMap =
      U.toLinearEquiv.conj (AdjointFiber.toEnd V A).toLinearMap := by
  ext x
  rfl

theorem unitaryConjugate_norm (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) :
    ‖unitaryConjugate U A‖=‖A‖ :=
  norm_eq_of_conjugation V W U.toLinearEquiv A (unitaryConjugate U A)
    (unitaryConjugate_toEnd U A)

theorem unitaryConjugate_inverse (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) :
    unitaryConjugate U.symm (unitaryConjugate U A)=A := by
  apply Subtype.ext
  change conjugatedOperator U.symm (unitaryConjugate U A) = AdjointFiber.toEnd V A
  ext x
  change U.symm (U ((AdjointFiber.toEnd V A) (U.symm (U x)))) = (AdjointFiber.toEnd V A) x
  simp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation.unitaryConjugate
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation.unitaryConjugate_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21AdjointConjugation.unitaryConjugate_inverse
