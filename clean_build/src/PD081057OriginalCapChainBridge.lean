import PD081057LinearClassCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- The current original PD01 cap is literally the original rational AW cap
used in PD06's relativeAWChains. This is not a homology-carrier identification. -/
theorem original_cap_chain_readback (Y : TopCat.{0}) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ coeff) :
    PD01Data.actual.cap Y p q a = rationalAWChains Y p q a := rfl

/-- At the actual ambient chain representative, the older relative cap and
current two-support quotient cap have exactly the same front/cochain/back output. -/
theorem original_relative_public_chain_square (Y : TopCat.{0}) (A B : Set Y) (p q : ℕ)
    (a : (relativeChains Y A).X p ⟶ coeff) :
    pairπ (subsetPair Y A) (p+q) ≫ relativeAWChains (subsetPair Y A) p q a ≫ pairπ (subsetPair Y B) q =
      outputCap Y A B SC20.actual PD01Data.actual p q a := by
  rw [← Category.assoc,relativeAWChains_π]
  rfl

theorem original_relative_union_cap_square (Y : TopCat.{0}) (A B : Set Y) (p q : ℕ)
    (a : (relativeChains Y A).X p ⟶ coeff) :
    degreeπ (unionSmallPair Y A B) (p+q) ≫ unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual p q a =
      pairπ (subsetPair Y A) (p+q) ≫ relativeAWChains (subsetPair Y A) p q a ≫ pairπ (subsetPair Y B) q := by
  rw [unionCap_readback]
  exact (original_relative_public_chain_square Y A B p q a).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
