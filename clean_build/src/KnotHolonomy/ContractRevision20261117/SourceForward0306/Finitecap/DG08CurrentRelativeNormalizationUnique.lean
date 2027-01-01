import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorNormalizationUnique
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeTensorHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped TensorProduct Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

private theorem tensorSSetActual_simplex (X : SSet.{0}) {n : ℕ} (s : X _⦋n⦌) :
    complexify.map (X.ιChainComplex (R := rqCoeff) s) ≫
        (tensorSSetActualNat.app X).hom.f n =
      complexUnitIso.hom ≫ X.ιChainComplex (R := ccCoeff) s := by
  let U := (SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).mapIso complexUnitIso
  have hs := tensorSimplexDegree_inclusion X rqCoeff s
  change _ ≫ ((tensorSimplexChainIso X rqCoeff).inv.f n ≫ ((U.app X).hom).f n) = _
  rw [←hs,Category.assoc]
  have h := congrArg (fun k => HomologicalComplex.Hom.f k n)
    (tensorSimplexChainIso X rqCoeff).hom_inv_id
  change (tensorSimplexDegree X rqCoeff n).hom ≫ (tensorSimplexChainIso X rqCoeff).inv.f n = _ at h
  erw [←Category.assoc (tensorSimplexDegree X rqCoeff n).hom,h]
  simp only [HomologicalComplex.id_f,Category.id_comp]
  change X.ιChainComplex (R := complexify.obj rqCoeff) s ≫ ((U.app X).hom).f n = _
  simp [U,SSet.chainComplexFunctor,SSet.ιChainComplex]

theorem tensorSSetActual_unit (X : SSet.{0}) (n : ℕ) (s : X _⦋n⦌) :
    (tensorSSetActualNat.app X).hom.f n (simplexTensorOne X s) =
      X.ιChainComplex (R:=ccCoeff) s (ULift.up (1:ℂ)) := by
  have h := congrArg (fun f : complexify.obj rqCoeff ⟶ (X.chainComplex ccCoeff).X n =>
    f coefficientTensorOne) (tensorSSetActual_simplex X s)
  change (tensorSSetActualNat.app X).hom.f n (simplexTensorOne X s) =
    X.ιChainComplex (R:=ccCoeff) s (complexUnitIso.hom coefficientTensorOne) at h
  rw [h,complexUnitIso_one]
  norm_num

def relativeSimplexTensorOne (P : SSetPair.{0}) {n : ℕ} (s : P.right _⦋n⦌) :
    (complexifyChain.obj (P.chainComplex rqCoeff)).X n :=
  (complexifyChain.map (P.chainComplexπ rqCoeff)).f n (simplexTensorOne P.right s)

theorem tensorPairChainIso_unit (P : SSetPair.{0}) (n : ℕ) (s : P.right _⦋n⦌) :
    (tensorPairChainIso P).hom.f n (relativeSimplexTensorOne P s) =
      (P.chainComplexπ ccCoeff).f n (P.right.ιChainComplex (R:=ccCoeff) s (ULift.up (1:ℂ))) := by
  have h := congrArg
    (fun f : complexifyChain.obj (P.right.chainComplex rqCoeff) ⟶ P.chainComplex ccCoeff =>
      f.f n (simplexTensorOne P.right s)) (tensorPairChainIso_π P)
  change (tensorPairChainIso P).hom.f n (relativeSimplexTensorOne P s) =
    (P.chainComplexπ ccCoeff).f n ((tensorSSetActualNat.app P.right).hom.f n (simplexTensorOne P.right s)) at h
  rw [h,tensorSSetActual_unit]

/-- Relative uniqueness is checked after the literal quotient onto the
actual pair chains. It is enough to know the normalized units on that
quotient; no arbitrary representative selection is added. -/
theorem tensorPairChain_normalized_unique (P : SSetPair.{0})
    (g : complexifyChain.obj (P.chainComplex rqCoeff) ⟶ P.chainComplex ccCoeff)
    (hg : ∀ (n : ℕ) (s : P.right _⦋n⦌),
      g.f n (relativeSimplexTensorOne P s) =
        (P.chainComplexπ ccCoeff).f n (P.right.ιChainComplex (R:=ccCoeff) s (ULift.up (1:ℂ)))) :
    g = (tensorPairChainIso P).hom := by
  apply (cancel_epi (complexifyChain.map (P.chainComplexπ rqCoeff))).mp
  apply tensorSimplexUnit_hom_ext P.right
  intro n s
  change g.f n (relativeSimplexTensorOne P s) =
    (tensorPairChainIso P).hom.f n (relativeSimplexTensorOne P s)
  exact (hg n s).trans (tensorPairChainIso_unit P n s).symm

theorem tensorPairHomology_normalized_unique (P : SSetPair.{0}) (n : ℕ)
    (g : complexifyChain.obj (P.chainComplex rqCoeff) ⟶ P.chainComplex ccCoeff)
    (hg : ∀ (k : ℕ) (s : P.right _⦋k⦌),
      g.f k (relativeSimplexTensorOne P s) =
        (P.chainComplexπ ccCoeff).f k (P.right.ιChainComplex (R:=ccCoeff) s (ULift.up (1:ℂ))))
    (h : complexify.obj ((P.chainComplex rqCoeff).homology n) ⟶ (P.chainComplex ccCoeff).homology n)
    (h_induced : h = ((tensorHomologyNat n).app (P.chainComplex rqCoeff)).inv ≫
      (complexChainHomology n).map g) :
    h = (tensorPairHomologyIso P n).hom := by
  rw [h_induced,tensorPairChain_normalized_unique P g hg]
  rfl

#print axioms tensorPairChain_normalized_unique
#print axioms tensorPairHomology_normalized_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
