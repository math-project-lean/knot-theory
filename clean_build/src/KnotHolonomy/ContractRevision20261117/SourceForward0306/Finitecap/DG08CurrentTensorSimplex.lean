import Mathlib.Algebra.Category.ModuleCat.Colimits
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentScalarExactness
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

abbrev complexifyChain := complexify.mapHomologicalComplex (ComplexShape.down ℕ)

/-- The actual simplicial chains are the coproducts of the coefficients
over the simplex set. Exact tensor extension carries these same
coproduct summands, not an isomorphic unrelated chain model. -/
def tensorSimplexDegree (X : SSet.{0}) (R : ModuleCat.{0} ℚ) (n : ℕ) :
    (X.chainComplex (complexify.obj R)).X n ≅ complexify.obj ((X.chainComplex R).X n) :=
  (PreservesCoproduct.iso complexify (fun _ : X _⦋n⦌ => R)).symm

@[reassoc (attr := simp)]
theorem tensorSimplexDegree_inclusion (X : SSet.{0}) (R : ModuleCat.{0} ℚ)
    {n : ℕ} (s : X _⦋n⦌) :
    X.ιChainComplex s ≫ (tensorSimplexDegree X R n).hom =
      complexify.map (X.ιChainComplex s) := by
  simp [tensorSimplexDegree,PreservesCoproduct.inv_hom,SSet.ιChainComplex]

private theorem tensorSimplexDegree_boundary (X : SSet.{0}) (R : ModuleCat.{0} ℚ) (n : ℕ) :
    (tensorSimplexDegree X R (n+1)).hom ≫ complexify.map ((X.chainComplex R).d (n+1) n) =
    (X.chainComplex (complexify.obj R)).d (n+1) n ≫ (tensorSimplexDegree X R n).hom := by
  apply X.chainComplex_hom_ext
  intro s
  simp only [←Category.assoc, tensorSimplexDegree_inclusion, ←Functor.map_comp]
  simp [SSet.ιChainComplex_d,Functor.map_sum,Functor.map_zsmul,Preadditive.sum_comp,
    Preadditive.zsmul_comp,tensorSimplexDegree_inclusion]

def tensorSimplexChainIso (X : SSet.{0}) (R : ModuleCat.{0} ℚ) :
    X.chainComplex (complexify.obj R) ≅ complexifyChain.obj (X.chainComplex R) :=
  HomologicalComplex.Hom.isoOfComponents (tensorSimplexDegree X R) (by
    intro i j hij
    change j+1=i at hij
    subst i
    exact tensorSimplexDegree_boundary X R j)

@[simp] theorem tensorSimplexChainIso_f (X : SSet.{0}) (R : ModuleCat.{0} ℚ) (n : ℕ) :
    (tensorSimplexChainIso X R).hom.f n = (tensorSimplexDegree X R n).hom := rfl

theorem tensorSimplexChainIso_natural {X Y : SSet.{0}} (f : X ⟶ Y) (R : ModuleCat.{0} ℚ) :
    SSet.chainComplexMap f (complexify.obj R) ≫ (tensorSimplexChainIso Y R).hom =
      (tensorSimplexChainIso X R).hom ≫ complexifyChain.map (SSet.chainComplexMap f R) := by
  ext n : 1
  change (SSet.chainComplexMap f (complexify.obj R)).f n ≫ (tensorSimplexDegree Y R n).hom =
    (tensorSimplexDegree X R n).hom ≫ complexify.map ((SSet.chainComplexMap f R).f n)
  apply X.chainComplex_hom_ext
  intro s
  simp only [←Category.assoc,tensorSimplexDegree_inclusion,←Functor.map_comp]
  rw [SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f,tensorSimplexDegree_inclusion]

#print axioms tensorSimplexChainIso_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
