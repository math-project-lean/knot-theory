import PD081057SameFourAmbientCapSub
import PD081057SameFourLocalCapReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Union-side cap split with both original local terms read back in ambient
chains on the same literal four-cell source. No cycle or witness selection. -/
theorem actual_four_cell_ambient_local_cap_split
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (Gamma : (awQChains Y).X p ⟶ coeff)
    (aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff)
    (hGamma : Gamma =
      (show (awQChains Y).X p ⟶ coeff from pairπ (subsetPair Y Kᶜ) p ≫ aK) -
      (show (awQChains Y).X p ⟶ coeff from pairπ (subsetPair Y Lᶜ) p ≫ aL)) :
    (actualFourCellForget Y K L U V).f (p+(q+1)) ≫
      PD01Data.actual.cap Y p (q+1) Gamma =
    (show (actualFourCellChains Y K L U V).X (p+(q+1)) ⟶ (awQChains Y).X (q+1) from
      ((actualFourToLocalLeft Y K L U V).f (p+(q+1)) ≫
        actualLocalCapMap Y K U p (q+1) aK) ≫ (qPush (subsetPair Y U).hom).f (q+1)) -
    (show (actualFourCellChains Y K L U V).X (p+(q+1)) ⟶ (awQChains Y).X (q+1) from
      ((actualFourToLocalRight Y K L U V).f (p+(q+1)) ≫
        actualLocalCapMap Y L V p (q+1) aL) ≫ (qPush (subsetPair Y V).hom).f (q+1)) := by
  exact (actual_four_cell_ambient_cap_sub Y K L U V p q Gamma
    (pairπ (subsetPair Y Kᶜ) p ≫ aK) (pairπ (subsetPair Y Lᶜ) p ≫ aL) hGamma).trans
    (congrArg₂
      (fun (x y : (actualFourCellChains Y K L U V).X (p+(q+1)) ⟶
        (awQChains Y).X (q+1)) => x - y)
      (actual_four_left_local_chain_readback Y K L U V p (q+1) aK).symm
      (actual_four_right_local_chain_readback Y K L U V p (q+1) aL).symm)

#print axioms actual_four_cell_ambient_local_cap_split

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
