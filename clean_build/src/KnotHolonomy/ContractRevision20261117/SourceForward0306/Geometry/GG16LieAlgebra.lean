import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint

/-- The literal commutator remains in the SAME original traceless skew-Hermitian
endomorphism submodule. No replacement su(2) carrier or norm is introduced. -/
theorem actualModel_commutator_mem (a b : AdjointModel) :
    (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
      (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) ∈
      AdjointFiber SU2Model := by
  constructor
  · have ha := a.property.1
    have hb := b.property.1
    change ContinuousLinearMap.adjoint (AdjointFiber.toEnd SU2Model a) = -(AdjointFiber.toEnd SU2Model a) at ha
    change ContinuousLinearMap.adjoint (AdjointFiber.toEnd SU2Model b) = -(AdjointFiber.toEnd SU2Model b) at hb
    change ContinuousLinearMap.adjoint
      ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
        (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a)) = _
    simp only [map_sub,ContinuousLinearMap.adjoint_comp,ha,hb,
      ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,neg_neg,neg_sub]
  · change FrobeniusEnd.trace SU2Model
      ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
        (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a)) = 0
    rw [map_sub]
    change (LinearMap.trace ℂ SU2Model)
        ((AdjointFiber.toEnd SU2Model a).toLinearMap * (AdjointFiber.toEnd SU2Model b).toLinearMap) -
      (LinearMap.trace ℂ SU2Model)
        ((AdjointFiber.toEnd SU2Model b).toLinearMap * (AdjointFiber.toEnd SU2Model a).toLinearMap) = 0
    rw [LinearMap.trace_mul_comm]
    exact sub_self _

def actualModelBracket (a b : AdjointModel) : AdjointModel :=
  ⟨(AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
    (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a),
    actualModel_commutator_mem a b⟩

theorem actualModelBracket_toEnd (a b : AdjointModel) :
    AdjointFiber.toEnd SU2Model (actualModelBracket a b) =
    (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
      (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) := rfl

theorem actualModelBracket_antisymm (a b : AdjointModel) :
    actualModelBracket a b = -actualModelBracket b a := by
  apply Subtype.ext
  change (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
    (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) =
    -((AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) -
      (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b))
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModel_commutator_mem
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModelBracket_toEnd
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModelBracket_antisymm
