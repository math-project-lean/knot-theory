import PD081057LocalCapLinear
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

noncomputable def actualLocalCapValue (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff)
    (b : (actualLocalSmallChains Y K U).X (p+q)) :
    ((TopCat.toSSet.obj (subsetPair Y U).left).chainComplex coeff).X q :=
  Classical.choose (actual_local_cap_lift Y K U p q a _ ⟨b,rfl⟩)

theorem actualLocalCapValue_spec (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff)
    (b : (actualLocalSmallChains Y K U).X (p+q)) :
    ((qPush (subsetPair Y U).hom).f q).hom (actualLocalCapValue Y K U p q a b) =
      (PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a)).hom
        (((SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q)).hom b) :=
  Classical.choose_spec (actual_local_cap_lift Y K U p q a _ ⟨b,rfl⟩)

def actualLocalCapAdd (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff) :
    (actualLocalSmallChains Y K U).X (p+q) →+
      ((TopCat.toSSet.obj (subsetPair Y U).left).chainComplex coeff).X q where
  toFun := actualLocalCapValue Y K U p q a
  map_zero' := by
    apply actual_subspace_chain_injective Y U q
    simp only [actualLocalCapValue_spec,map_zero]
  map_add' := by
    intro b c
    apply actual_subspace_chain_injective Y U q
    simp only [actualLocalCapValue_spec,map_add]

/-- A genuine rational linear local cap operator on the actual small-chain
complex. Its target is chains on U rather than ambient chains on Y. -/
def actualLocalCapMap (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff) :
    (actualLocalSmallChains Y K U).X (p+q) ⟶
      ((TopCat.toSSet.obj (subsetPair Y U).left).chainComplex coeff).X q :=
  ModuleCat.ofHom (actualLocalCapAdd Y K U p q a).toRatLinearMap

theorem actualLocalCapMap_readback (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff) :
    actualLocalCapMap Y K U p q a ≫ (qPush (subsetPair Y U).hom).f q =
      (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q) ≫
        PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a) := by
  ext b
  exact actualLocalCapValue_spec Y K U p q a b
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
