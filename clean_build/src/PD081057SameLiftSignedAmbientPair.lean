import PD081057LeftSignedAmbientBoundary
import PD081057RightSignedAmbientBoundary
import PD081057SameMiddleProjectionReadbackV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev pairedBoundaryLeft (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inl

private abbrev pairedBoundaryRight (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inr

private abbrev pairedOriginalB (Y : TopCat.{0}) (K L : Set Y) (p : ℕ)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff) :
    (awQChains Y).X (p+1) ⟶ coeff :=
  ((PD05.ambientSupportSmallPair K L).chainComplexπ coeff).f (p+1) ≫ beta

/-- Both same-lift local cap boundaries are compared to the same actual
intersection chain b built from the same original beta and closed c.
The two ambient d-slot hypotheses are exactly those supplied by the
original dual support lift; no witness is selected here. -/
theorem actual_same_lift_signed_ambient_pair
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff)
    (hK : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Kᶜ).chainComplexπ coeff ≫ pairedBoundaryLeft Y K L).f p) ≫ a) =
      pairedOriginalB Y K L p beta)
    (hL : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Lᶜ).chainComplexπ coeff ≫ pairedBoundaryRight Y K L).f p) ≫ a) =
      pairedOriginalB Y K L p beta)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0) :
    let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (pairedBoundaryLeft Y K L).f p ≫ a
    let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (pairedBoundaryRight Y K L).f p ≫ a
    let beta0 : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff := beta
    let c' := (complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c
    let u := (actualLocalCapMap Y K U p (q+1) aK).hom
      (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
    let v := (actualLocalCapMap Y L V p (q+1) aL).hom
      (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
    let b := (actualFourSumCapMap Y K L U V (p+1) q beta0).hom c'
    (((qPush (subsetPair Y (U ∩ V)).hom).f q).hom b =
      -(((-1 : ℤ)^p) • (((qPush (subsetPair Y U).hom).f q).hom
        (((awQChains (subsetPair Y U).left).d (q+1) q).hom u)))) ∧
    (((qPush (subsetPair Y (U ∩ V)).hom).f q).hom b =
      -(((-1 : ℤ)^p) • (((qPush (subsetPair Y V).hom).f q).hom
        (((awQChains (subsetPair Y V).left).d (q+1) q).hom v)))) := by
  let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (pairedBoundaryLeft Y K L).f p ≫ a
  let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (pairedBoundaryRight Y K L).f p ≫ a
  let beta0 : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff := beta
  obtain ⟨hk, hl⟩ := actual_same_middle_support_projections Y K L p a
  have hB : pairedOriginalB Y K L p beta = degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ beta0 :=
    congrArg (fun (Pj : (awQChains Y).X (p+1) ⟶
        ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1)) => Pj ≫ beta0)
      (actual_cap_sum_projection_readback Y K L (p+1))
  have hK0 : (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y Kᶜ) p ≫ aK) =
      degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ beta0 :=
    (congrArg (fun (f : (awQChains Y).X p ⟶ coeff) => (awQChains Y).d (p+1) p ≫ f)
      hk.symm).trans (hK.trans hB)
  have hL0 : (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y Lᶜ) p ≫ aL) =
      degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ beta0 :=
    (congrArg (fun (f : (awQChains Y).X p ⟶ coeff) => (awQChains Y).d (p+1) p ≫ f)
      hl.symm).trans (hL.trans hB)
  exact ⟨actual_four_left_signed_ambient_boundary Y K L U V p q aK beta0 hK0 c hc,
    actual_four_right_signed_ambient_boundary Y K L U V p q aL beta0 hL0 c hc⟩

#print axioms actual_same_lift_signed_ambient_pair

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
