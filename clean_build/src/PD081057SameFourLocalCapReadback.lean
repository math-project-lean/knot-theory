import PD081057FourCellLocalCap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits TopCat
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- Read the cap of the literal original left restriction of a four-cell chain
back in the ambient chain complex, before imposing cycles or taking homology. -/
theorem actual_four_left_local_chain_readback
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    ((actualFourToLocalLeft Y K L U V).f (p+q) ≫ actualLocalCapMap Y K U p q a) ≫
      (qPush (subsetPair Y U).hom).f q =
    (actualFourCellForget Y K L U V).f (p+q) ≫
      PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a) := by
  have h := congrArg
    (fun (F : actualFourCellChains Y K L U V ⟶ awQChains Y) => F.f (p+q))
    (actual_four_left_forget Y K L U V)
  change (actualFourToLocalLeft Y K L U V).f (p+q) ≫
      (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q) =
    (actualFourCellForget Y K L U V).f (p+q) at h
  rw [Category.assoc, actualLocalCapMap_readback, ← Category.assoc, h]

/-- The literal original right restriction has the corresponding readback.
The minus sign belongs to the original signed middle chain, not this map. -/
theorem actual_four_right_local_chain_readback
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff) :
    ((actualFourToLocalRight Y K L U V).f (p+q) ≫ actualLocalCapMap Y L V p q a) ≫
      (qPush (subsetPair Y V).hom).f q =
    (actualFourCellForget Y K L U V).f (p+q) ≫
      PD01Data.actual.cap Y p q (pairπ (subsetPair Y Lᶜ) p ≫ a) := by
  have h := congrArg
    (fun (F : actualFourCellChains Y K L U V ⟶ awQChains Y) => F.f (p+q))
    (actual_four_right_forget Y K L U V)
  change (actualFourToLocalRight Y K L U V).f (p+q) ≫
      (SSet.chainComplexMap (unionSmallDenominator Y Lᶜ V).ι coeff).f (p+q) =
    (actualFourCellForget Y K L U V).f (p+q) at h
  rw [Category.assoc, actualLocalCapMap_readback, ← Category.assoc, h]

#print axioms actual_four_left_local_chain_readback
#print axioms actual_four_right_local_chain_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
