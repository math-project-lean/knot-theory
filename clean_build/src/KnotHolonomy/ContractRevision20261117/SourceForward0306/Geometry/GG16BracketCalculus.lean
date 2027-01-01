import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16LieAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint

/-- Bounded bilinear calculus for the literal original fibre commutator. -/
def actualBracketLinear : AdjointModel →ₗ[ℝ] AdjointModel →ₗ[ℝ] AdjointModel where
  toFun a := {
    toFun := actualModelBracket a
    map_add' b c := by
      apply Subtype.ext
      change (AdjointFiber.toEnd SU2Model a).comp
        (AdjointFiber.toEnd SU2Model b + AdjointFiber.toEnd SU2Model c) -
        (AdjointFiber.toEnd SU2Model b + AdjointFiber.toEnd SU2Model c).comp
          (AdjointFiber.toEnd SU2Model a) = _
      simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
      change _ = ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
        (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a)) +
        ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model c) -
        (AdjointFiber.toEnd SU2Model c).comp (AdjointFiber.toEnd SU2Model a))
      abel
    map_smul' r b := by
      apply Subtype.ext
      change (AdjointFiber.toEnd SU2Model a).comp (r • AdjointFiber.toEnd SU2Model b) -
        (r • AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a) =
        r • ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
          (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a))
      simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,smul_sub] }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (AdjointFiber.toEnd SU2Model a + AdjointFiber.toEnd SU2Model b).comp
      (AdjointFiber.toEnd SU2Model c) - (AdjointFiber.toEnd SU2Model c).comp
      (AdjointFiber.toEnd SU2Model a + AdjointFiber.toEnd SU2Model b) = _
    simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
    change _ = ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model c) -
      (AdjointFiber.toEnd SU2Model c).comp (AdjointFiber.toEnd SU2Model a)) +
      ((AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model c) -
      (AdjointFiber.toEnd SU2Model c).comp (AdjointFiber.toEnd SU2Model b))
    abel
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change (r • AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
      (AdjointFiber.toEnd SU2Model b).comp (r • AdjointFiber.toEnd SU2Model a) =
      r • ((AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model b) -
        (AdjointFiber.toEnd SU2Model b).comp (AdjointFiber.toEnd SU2Model a))
    simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,smul_sub]

def actualBracketCLM : AdjointModel →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (actualBracketLinear a).toContinuousLinearMap
    map_add' a b := by
      apply ContinuousLinearMap.ext
      intro c
      exact congrArg (fun L : AdjointModel →ₗ[ℝ] AdjointModel => L c) (actualBracketLinear.map_add a b)
    map_smul' r a := by
      apply ContinuousLinearMap.ext
      intro c
      exact congrArg (fun L : AdjointModel →ₗ[ℝ] AdjointModel => L c) (actualBracketLinear.map_smul r a) }

theorem actualBracketCLM_apply (a b : AdjointModel) :
    actualBracketCLM a b = actualModelBracket a b := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualBracketLinear
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualBracketCLM
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualBracketCLM_apply
