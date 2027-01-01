import KnotHolonomy.ContractRevision20261109.SourceContractiblePairBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceRelativeBoundaryNaturality
open SourceContractiblePairBoundary
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem boundaryTwoIso_naturality {P Q : TopPair.{0}}
    [ContractibleSpace P.fst] [ContractibleSpace Q.fst] (f : P ⟶ Q) (R : C) :
    (boundaryTwoIso P R).inv ≫ TopPair.singularHomologyMap f R 2 ≫
      (boundaryTwoIso Q R).hom =
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R 1 := by
  apply (cancel_epi (boundaryTwoIso P R).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact (TopPair.singularHomologyδ_naturality R f 2 1 rfl).symm

#print axioms boundaryTwoIso_naturality
end KnotHolonomy.ContractRevision20261109.SourceRelativeBoundaryNaturality
