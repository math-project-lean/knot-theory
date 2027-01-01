import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSimplex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentComplexUnit
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology

abbrev actualRationalChains :=
  (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoefficient.{0}

abbrev actualComplexChains :=
  (singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj complexCoefficient

private def singularComplexUnits :
    (singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj (complexify.obj rationalCoefficient.{0}) ≅
      actualComplexChains :=
  (singularChainComplexFunctor (ModuleCat.{0} ℂ)).mapIso complexUnitIso

def actualTensorChainNatIso : actualRationalChains ⋙ complexifyChain ≅ actualComplexChains :=
  (NatIso.ofComponents
    (fun X => tensorSimplexChainIso (TopCat.toSSet.obj X) rationalCoefficient.{0})
    (fun f => tensorSimplexChainIso_natural (TopCat.toSSet.map f) rationalCoefficient)).symm ≪≫
      singularComplexUnits

theorem actualTensorChainNatIso_simplex (X : TopCat.{0}) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    complexify.map ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{0}) s) ≫
      ((actualTensorChainNatIso.app X).hom).f n =
    complexUnitIso.hom ≫ (TopCat.toSSet.obj X).ιChainComplex (R := complexCoefficient) s := by
  have hs := tensorSimplexDegree_inclusion (TopCat.toSSet.obj X) rationalCoefficient.{0} s
  change _ ≫ ((tensorSimplexChainIso (TopCat.toSSet.obj X) rationalCoefficient.{0}).inv.f n ≫
     ((singularComplexUnits.app X).hom).f n) = _
  rw [←hs,Category.assoc]
  have h := congrArg (fun k => HomologicalComplex.Hom.f k n)
    (tensorSimplexChainIso (TopCat.toSSet.obj X) rationalCoefficient.{0}).hom_inv_id
  change (tensorSimplexDegree (TopCat.toSSet.obj X) rationalCoefficient.{0} n).hom ≫
    (tensorSimplexChainIso (TopCat.toSSet.obj X) rationalCoefficient.{0}).inv.f n = _ at h
  erw [←Category.assoc (tensorSimplexDegree (TopCat.toSSet.obj X) rationalCoefficient.{0} n).hom,h]
  simp only [HomologicalComplex.id_f,Category.id_comp]
  change (TopCat.toSSet.obj X).ιChainComplex (R := complexify.obj rationalCoefficient.{0}) s ≫
    ((singularComplexUnits.app X).hom).f n = _
  simp [singularComplexUnits,singularChainComplexFunctor,SSet.chainComplexFunctor,SSet.ιChainComplex]

#print axioms actualTensorChainNatIso
#print axioms actualTensorChainNatIso_simplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
