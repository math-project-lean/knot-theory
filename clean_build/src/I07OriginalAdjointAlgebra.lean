import I07OriginalLocalReadback

/-! The literal original traceless skew-Hermitian endomorphism commutator,
retained on AdjointModel. Minimal algebra proofs ported from original GG16
source, with no unrelated geometry modules imported. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointAlgebra
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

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


theorem actualModelBracket_jacobi (a b c : AdjointModel) :
    actualModelBracket a (actualModelBracket b c) +
      actualModelBracket b (actualModelBracket c a) +
      actualModelBracket c (actualModelBracket a b) = 0 := by
  rw [actualModelBracket_derivation a b c,
    actualModelBracket_antisymm (actualModelBracket a b) c,
    actualModelBracket_antisymm c a]
  change -actualModelBracket c (actualModelBracket a b) +
    actualBracketCLM b (actualModelBracket a c) +
    actualBracketCLM b (-actualModelBracket a c) +
    actualModelBracket c (actualModelBracket a b) = 0
  rw [map_neg]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointAlgebra

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointAlgebra
#print axioms actualModelBracket_jacobi
#print KnotHolonomy.FullContracts20261013.ASDAdjoint.deckUnitaryAction
#print KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2
