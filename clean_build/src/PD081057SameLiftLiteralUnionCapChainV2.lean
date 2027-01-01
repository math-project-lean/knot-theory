import PD081057FourCellLiteralUnionRefinement
import PD081057FourSameMiddleCapChain
import PD081057OrdinaryUnionSignedReadbackV2
import PD081057ActualOrdinarySignedMiddleV3

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev unionSupportMidLeft {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inl

private abbrev unionSupportMidRight {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inr

/-- On the identical original four-cell chain, the image of the actual signed
DG08 witness in literal U∪V equals the original local cap of γ there.
Only injectivity on chains is used. -/
theorem actual_same_lift_literal_union_cap_chain
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (γ : (relQ (subsetPair Y (K ∪ L)ᶜ)).X p ⟶ coeff)
    (hGamma : pairπ (subsetPair Y (K ∪ L)ᶜ) p ≫ γ =
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Kᶜ).chainComplexπ coeff ≫ unionSupportMidLeft K L).f p) ≫ a) -
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Lᶜ).chainComplexπ coeff ≫ unionSupportMidRight K L).f p) ≫ a))
    (c : (actualFourCellChains Y K L U V).X (p+(q+1))) :
    let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (unionSupportMidLeft K L).f p ≫ a
    let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (unionSupportMidRight K L).f p ≫ a
    let u := (actualLocalCapMap Y K U p (q+1) aK).hom
      (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
    let v := (actualLocalCapMap Y L V p (q+1) aL).hom
      (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
    ((actualOrdinaryChainToLiteralUnion Y U V).f (q+1)).hom
      (((actualOrdinarySmallRow Y U V).g.f (q+1)).hom
        (actualOrdinarySignedMiddleChain Y U V (q+1) u v)) =
      (actualLocalCapMap Y (K ∪ L) (U ∪ V) p (q+1) γ).hom
        (((actualFourToLocalLiteralUnion Y K L U V).f (p+(q+1))).hom c) := by
  let I := qPush (subsetPair Y (U ∪ V)).hom
  let F := SSet.chainComplexMap (unionSmallDenominator Y (K ∪ L)ᶜ (U ∪ V)).ι coeff
  let R := actualFourToLocalLiteralUnion Y K L U V
  let T := actualOrdinaryChainToLiteralUnion Y U V
  let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (unionSupportMidLeft K L).f p ≫ a
  let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (unionSupportMidRight K L).f p ≫ a
  let u := (actualLocalCapMap Y K U p (q+1) aK).hom
    (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
  let v := (actualLocalCapMap Y L V p (q+1) aL).hom
    (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
  let z := ((actualOrdinarySmallRow Y U V).g.f (q+1)).hom
    (actualOrdinarySignedMiddleChain Y U V (q+1) u v)
  let w := (actualLocalCapMap Y (K ∪ L) (U ∪ V) p (q+1) γ).hom
    ((R.f (p+(q+1))).hom c)
  let Γ := pairπ (subsetPair Y (K ∪ L)ᶜ) p ≫ γ
  let G := (PD01Data.actual.cap Y p (q+1) Γ).hom
    (((actualFourCellForget Y K L U V).f (p+(q+1))).hom c)
  have hw := ConcreteCategory.congr_hom (actualLocalCapMap_readback Y (K ∪ L) (U ∪ V) p (q+1) γ)
    ((R.f (p+(q+1))).hom c)
  change (I.f (q+1)).hom w =
    (PD01Data.actual.cap Y p (q+1) Γ).hom
      ((F.f (p+(q+1))).hom ((R.f (p+(q+1))).hom c)) at hw
  have hf := ConcreteCategory.congr_hom
    (congrArg (fun k => k.f (p+(q+1))) (actual_four_literal_union_forget Y K L U V)) c
  change (F.f (p+(q+1))).hom ((R.f (p+(q+1))).hom c) =
    ((actualFourCellForget Y K L U V).f (p+(q+1))).hom c at hf
  have hw' : (I.f (q+1)).hom w = G := hw.trans (congrArg (PD01Data.actual.cap Y p (q+1) Γ).hom hf)
  have hg := ConcreteCategory.congr_hom (actual_four_same_middle_cap_chain Y K L U V p q a Γ hGamma) c
  change G = (show (awQChains Y).X (q+1) from ((qPush (subsetPair Y U).hom).f (q+1)).hom u) -
    (show (awQChains Y).X (q+1) from ((qPush (subsetPair Y V).hom).f (q+1)).hom v) at hg
  have hz := actual_ordinary_signed_middle_union_readback Y U V (q+1) u v
  change (I.f (q+1)).hom ((T.f (q+1)).hom z) =
    (show (awQChains Y).X (q+1) from ((qPush (subsetPair Y U).hom).f (q+1)).hom u) -
    (show (awQChains Y).X (q+1) from ((qPush (subsetPair Y V).hom).f (q+1)).hom v) at hz
  change (T.f (q+1)).hom z = w
  exact actual_subspace_chain_injective Y (U ∪ V) (q+1) (hz.trans (hg.symm.trans hw'.symm))

#print axioms actual_same_lift_literal_union_cap_chain

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
