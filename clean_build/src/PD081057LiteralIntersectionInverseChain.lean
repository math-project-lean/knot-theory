import PD081057FourCellLiteralIntersectionRefinement
import PD081057InverseCapCorrection
import PD081057OriginalCapProjectionReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- The restriction of one full-intersection cochain and that same cochain's
original local cap give the same actual intersection chain on the exact
original four-cell input. This cancels only literal chain inclusion. -/
theorem actual_literal_intersection_restricted_cap_chain
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (θ : (relQ (subsetPair Y (K ∩ L)ᶜ)).X p ⟶ coeff)
    (c : (actualFourCellChains Y K L U V).X (p+q)) :
    let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
      (PD05.ambientSmallToFull K L).op
    let θsmall := actualSumRowCochain Y K L p (F.f p θ)
    (actualFourSumCapMap Y K L U V p q θsmall).hom c =
      (actualLocalCapMap Y (K ∩ L) (U ∩ V) p q θ).hom
        (((actualFourToLocalLiteralIntersection Y K L U V).f (p+q)).hom c) := by
  let Q := PD05.ambientSmallToFull K L
  let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map Q.op
  let θsmall := actualSumRowCochain Y K L p (F.f p θ)
  let R := actualFourToLocalLiteralIntersection Y K L U V
  let I := qPush (subsetPair Y (U ∩ V)).hom
  let E := SSet.chainComplexMap (unionSmallDenominator Y (K ∩ L)ᶜ (U ∩ V)).ι coeff
  let C := actualFourCellForget Y K L U V
  have hp : (PD05.ambientSupportSmallPair K L).chainComplexπ coeff ≫ Q =
      (qSubsetPair (K ∩ L)ᶜ).chainComplexπ coeff := by
    change (PD05.ambientSupportSmallPair K L).chainComplexπ coeff ≫
      PD05.ambientSmallToFull K L = (qSubsetPair (K ∩ L)ᶜ).chainComplexπ coeff
    rw [PD05.ambientSmallToFull_π]
  have hp' := congrArg (fun f => f.f p) hp
  change degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ Q.f p =
    pairπ (subsetPair Y (K ∩ L)ᶜ) p at hp'
  have hθ : degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ θsmall =
      pairπ (subsetPair Y (K ∩ L)ᶜ) p ≫ θ := by
    change degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ (Q.f p ≫ θ) =
      pairπ (subsetPair Y (K ∩ L)ᶜ) p ≫ θ
    rw [← Category.assoc, hp']
  have hC := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (p+q)) (actual_four_literal_intersection_forget Y K L U V)) c
  change (E.f (p+q)).hom ((R.f (p+q)).hom c) = (C.f (p+q)).hom c at hC
  have hs := ConcreteCategory.congr_hom (actualFourSumCapMap_readback Y K L U V p q θsmall) c
  change (I.f q).hom ((actualFourSumCapMap Y K L U V p q θsmall).hom c) =
    (PD01Data.actual.cap Y p q (degreeπ (unionSmallPair Y Kᶜ Lᶜ) p ≫ θsmall)).hom
      ((C.f (p+q)).hom c) at hs
  have hf := ConcreteCategory.congr_hom (actualLocalCapMap_readback Y (K ∩ L) (U ∩ V) p q θ)
    ((R.f (p+q)).hom c)
  change (I.f q).hom ((actualLocalCapMap Y (K ∩ L) (U ∩ V) p q θ).hom ((R.f (p+q)).hom c)) =
    (PD01Data.actual.cap Y p q (pairπ (subsetPair Y (K ∩ L)ᶜ) p ≫ θ)).hom
      ((E.f (p+q)).hom ((R.f (p+q)).hom c)) at hf
  rw [hθ] at hs
  rw [hC] at hf
  exact actual_subspace_chain_injective Y (U ∩ V) q (hs.trans hf.symm)

#print axioms actual_literal_intersection_restricted_cap_chain

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
