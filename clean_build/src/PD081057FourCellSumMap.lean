import PD081057FourCellSumLift
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

noncomputable def actualFourSumCapValue (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff)
    (b : (actualFourCellChains Y K L U V).X (p+q)) :
    ((TopCat.toSSet.obj (subsetPair Y (U ∩ V)).left).chainComplex coeff).X q :=
  Classical.choose (actual_four_sum_lift Y K L U V p q a b)

theorem actualFourSumCapValue_spec (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff)
    (b : (actualFourCellChains Y K L U V).X (p+q)) :
    ((qPush (subsetPair Y (U ∩ V)).hom).f q).hom (actualFourSumCapValue Y K L U V p q a b) =
      (PD01Data.actual.cap Y p q (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ a)).hom
        (((actualFourCellForget Y K L U V).f (p+q)).hom b) :=
  Classical.choose_spec (actual_four_sum_lift Y K L U V p q a b)

def actualFourSumCapAdd (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff) :
    (actualFourCellChains Y K L U V).X (p+q) →+
      ((TopCat.toSSet.obj (subsetPair Y (U ∩ V)).left).chainComplex coeff).X q where
  toFun := actualFourSumCapValue Y K L U V p q a
  map_zero' := by
    apply actual_subspace_chain_injective Y (U ∩ V) q
    simp only [actualFourSumCapValue_spec,map_zero]
  map_add' := by
    intro b c
    apply actual_subspace_chain_injective Y (U ∩ V) q
    simp only [actualFourSumCapValue_spec,map_add]

/-- The original sum-relative cochain cap into actual intersection chains, on
the fixed four-cell chain complex. No full-union cochain representative is substituted. -/
def actualFourSumCapMap (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff) :
    (actualFourCellChains Y K L U V).X (p+q) ⟶
      ((TopCat.toSSet.obj (subsetPair Y (U ∩ V)).left).chainComplex coeff).X q :=
  ModuleCat.ofHom (actualFourSumCapAdd Y K L U V p q a).toRatLinearMap

theorem actualFourSumCapMap_readback (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff) :
    actualFourSumCapMap Y K L U V p q a ≫ (qPush (subsetPair Y (U ∩ V)).hom).f q =
      (actualFourCellForget Y K L U V).f (p+q) ≫
        PD01Data.actual.cap Y p q (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ a) := by
  ext b
  exact actualFourSumCapValue_spec Y K L U V p q a b
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
