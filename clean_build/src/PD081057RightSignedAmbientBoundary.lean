import PD081057FourClosedAmbientBoundary
import PD081057SameFourLocalCapReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- The right actual local cap boundary and the original small-sum cap of
the same closed four-cell representative agree in ambient chains with
the original sign. No individual cochain closure is required. -/
theorem actual_four_right_signed_ambient_boundary
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff)
    (beta : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff)
    (hB : (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y Lᶜ) p ≫ a) =
      degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ beta)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0) :
    let c' := (complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c
    let u := (actualLocalCapMap Y L V p (q+1) a).hom
      (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
    let b := (actualFourSumCapMap Y K L U V (p+1) q beta).hom c'
    ((qPush (subsetPair Y (U ∩ V)).hom).f q).hom b =
      -(((-1 : ℤ)^p) • (((qPush (subsetPair Y V).hom).f q).hom
        (((awQChains (subsetPair Y V).left).d (q+1) q).hom u))) := by
  let c' := (complexCast (actualFourCellChains Y K L U V)
    (by omega : p+q+1 = (p+1)+q)).hom c
  let u := (actualLocalCapMap Y L V p (q+1) a).hom
    (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
  let b := (actualFourSumCapMap Y K L U V (p+1) q beta).hom c'
  have hu := ConcreteCategory.congr_hom
    (actual_four_right_local_chain_readback Y K L U V p (q+1) a) c
  change ((qPush (subsetPair Y V).hom).f (q+1)).hom u =
    (PD01Data.actual.cap Y p (q+1) (pairπ (subsetPair Y Lᶜ) p ≫ a)).hom
      (((actualFourCellForget Y K L U V).f (p+(q+1))).hom c) at hu
  have hb := ConcreteCategory.congr_hom
    (actualFourSumCapMap_readback Y K L U V (p+1) q beta) c'
  change ((qPush (subsetPair Y (U ∩ V)).hom).f q).hom b =
    (PD01Data.actual.cap Y (p+1) q (degreeπ (unionSmallPair Y Kᶜ Lᶜ) (p+1) ≫ beta)).hom
      (((actualFourCellForget Y K L U V).f ((p+1)+q)).hom c') at hb
  have hd := ConcreteCategory.congr_hom ((qPush (subsetPair Y V).hom).comm (q+1) q) u
  change ((awQChains Y).d (q+1) q).hom (((qPush (subsetPair Y V).hom).f (q+1)).hom u) =
    ((qPush (subsetPair Y V).hom).f q).hom
      (((awQChains (subsetPair Y V).left).d (q+1) q).hom u) at hd
  have h := actual_four_closed_ambient_coboundary Y K L U V p q
    (pairπ (subsetPair Y Lᶜ) p ≫ a) c hc
  rw [hB, ← hu, hd] at h
  exact hb.trans h

#print axioms actual_four_right_signed_ambient_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
