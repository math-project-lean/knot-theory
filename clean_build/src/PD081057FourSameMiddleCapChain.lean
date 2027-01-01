import PD081057FourAmbientLocalSplitV2
import PD081057SameMiddleProjectionReadbackV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev actualMidCapLeft (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inl

private abbrev actualMidCapRight (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inr

/-- The original same-middle Gamma slot relation supplies the precise
difference of local caps on the literal common four-cell complex.
The caller passes the single original a and Gamma; no witness is chosen. -/
theorem actual_four_same_middle_cap_chain
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (Gamma : (awQChains Y).X p ⟶ coeff)
    (hGamma : Gamma =
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Kᶜ).chainComplexπ coeff ≫ actualMidCapLeft Y K L).f p) ≫ a) -
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Lᶜ).chainComplexπ coeff ≫ actualMidCapRight Y K L).f p) ≫ a)) :
    let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (actualMidCapLeft Y K L).f p ≫ a
    let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (actualMidCapRight Y K L).f p ≫ a
    (actualFourCellForget Y K L U V).f (p+(q+1)) ≫
      PD01Data.actual.cap Y p (q+1) Gamma =
    (show (actualFourCellChains Y K L U V).X (p+(q+1)) ⟶ (awQChains Y).X (q+1) from
      ((actualFourToLocalLeft Y K L U V).f (p+(q+1)) ≫
        actualLocalCapMap Y K U p (q+1) aK) ≫ (qPush (subsetPair Y U).hom).f (q+1)) -
    (show (actualFourCellChains Y K L U V).X (p+(q+1)) ⟶ (awQChains Y).X (q+1) from
      ((actualFourToLocalRight Y K L U V).f (p+(q+1)) ≫
        actualLocalCapMap Y L V p (q+1) aL) ≫ (qPush (subsetPair Y V).hom).f (q+1)) := by
  let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (actualMidCapLeft Y K L).f p ≫ a
  let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (actualMidCapRight Y K L).f p ≫ a
  obtain ⟨hk, hl⟩ := actual_same_middle_support_projections Y K L p a
  have hLocal : Gamma =
      (show (awQChains Y).X p ⟶ coeff from pairπ (subsetPair Y Kᶜ) p ≫ aK) -
      (show (awQChains Y).X p ⟶ coeff from pairπ (subsetPair Y Lᶜ) p ≫ aL) :=
    hGamma.trans (congrArg₂ (fun (x y : (awQChains Y).X p ⟶ coeff) => x - y) hk hl)
  exact actual_four_cell_ambient_local_cap_split Y K L U V p q Gamma aK aL hLocal

#print axioms actual_four_same_middle_cap_chain

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
