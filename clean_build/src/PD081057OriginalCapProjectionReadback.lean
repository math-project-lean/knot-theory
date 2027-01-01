import PD081057FourCellSumMap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory TopCat

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Literal original single-set support projection in the local-cap spelling. -/
theorem actual_cap_support_projection_readback
    (Y : TopCat.{0}) (A : Set Y) (k : ℕ) :
    (show (awQChains Y).X k ⟶ (relQ (subsetPair Y A)).X k from
      ((qSubsetPair A).chainComplexπ coeff).f k) =
    pairπ (subsetPair Y A) k := by
  rfl

/-- Both definitions use the same literal small denominator [Kᶜ,Lᶜ]. -/
theorem actual_cap_sum_projection_readback
    (Y : TopCat.{0}) (K L : Set Y) (k : ℕ) :
    (show (awQChains Y).X k ⟶ ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X k from
      ((PD05.ambientSupportSmallPair K L).chainComplexπ coeff).f k) =
    degreeπ (unionSmallPair Y Kᶜ Lᶜ) k := by
  rfl

#print axioms actual_cap_support_projection_readback
#print axioms actual_cap_sum_projection_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
