import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketCalculus
import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

theorem original_operatorMatrix_commutator (A B : SU2Model →L[ℂ] SU2Model) :
    operatorMatrix (A.comp B-B.comp A) = operatorMatrix A*operatorMatrix B-operatorMatrix B*operatorMatrix A := by
  unfold operatorMatrix
  change (LinearMap.toMatrix _ _) (A.toLinearMap * B.toLinearMap - B.toLinearMap * A.toLinearMap) = _
  rw [map_sub,LinearMap.toMatrix_mul,LinearMap.toMatrix_mul]

/-- Literal matrix equality fixes the Lie normalization, not merely a real
Hilbert-space retag. This retained isometry keeps the original native norm. -/
theorem actualModelBracket_hilbert (a b : AdjointModel) :
    nativeHilbertEquiv (actualModelBracket a b) =
      bracketCoordinates (nativeHilbertEquiv a) (nativeHilbertEquiv b) := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (nativeHilbertEquiv (actualModelBracket a b)) =
    toMatrix (bracketCoordinates (nativeHilbertEquiv a) (nativeHilbertEquiv b))
  rw [toMatrix_bracketCoordinates,toMatrix_nativeHilbertEquiv,toMatrix_nativeHilbertEquiv,
    toMatrix_nativeHilbertEquiv,modelMatrix_eq_operatorMatrix,modelMatrix_eq_operatorMatrix,
    modelMatrix_eq_operatorMatrix,actualModelBracket_toEnd]
  exact original_operatorMatrix_commutator _ _

/-- Jacobi in its derivation form for the ACTUAL endomorphism commutator. -/
theorem actualModelBracket_derivation (a b c : AdjointModel) :
    actualModelBracket a (actualModelBracket b c) =
      actualModelBracket (actualModelBracket a b) c +
      actualModelBracket b (actualModelBracket a c) := by
  apply Subtype.ext
  change (AdjointFiber.toEnd SU2Model a).comp
    (AdjointFiber.toEnd SU2Model (actualModelBracket b c)) -
    (AdjointFiber.toEnd SU2Model (actualModelBracket b c)).comp
    (AdjointFiber.toEnd SU2Model a) =
    (AdjointFiber.toEnd SU2Model (actualModelBracket a b)).comp
      (AdjointFiber.toEnd SU2Model c) -
    (AdjointFiber.toEnd SU2Model c).comp
      (AdjointFiber.toEnd SU2Model (actualModelBracket a b)) +
    ((AdjointFiber.toEnd SU2Model b).comp
      (AdjointFiber.toEnd SU2Model (actualModelBracket a c)) -
    (AdjointFiber.toEnd SU2Model (actualModelBracket a c)).comp
      (AdjointFiber.toEnd SU2Model b))
  simp only [actualModelBracket_toEnd,ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_assoc]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.original_operatorMatrix_commutator
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModelBracket_hilbert
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModelBracket_derivation
