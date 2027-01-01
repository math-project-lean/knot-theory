import PD081057ActualDeltaLift
import PD081057DualAmbientSlotsV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD07Reentry1056

private abbrev witnessSupportProjection (Y : TopCat.{0}) (J : Set Y) :
    awQChains Y ⟶ PD05.supportChains J :=
  (qSubsetPair Jᶜ).chainComplexπ coeff

private abbrev witnessSumProjection (Y : TopCat.{0}) (K L : Set Y) :
    awQChains Y ⟶ (PD05.ambientSupportSmallPair K L).chainComplex coeff :=
  (PD05.ambientSupportSmallPair K L).chainComplexπ coeff

private abbrev witnessLeftSlot (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inl

private abbrev witnessRightSlot (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inr

/-- The cochain inputs for the same-four-cell cap comparison, attached to the
very representatives chosen by the actual original finite-support connecting
lift. This does not choose a second lift or establish any cap identity. -/
theorem actual_support_delta_lifts_with_ambient_slots
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (p : ℕ) (x : supportCohomology Y coeff (K ∪ L) p) :
    ∃ (z₃ : (dualSupportRow K L).X₃.cycles p)
      (a : (dualSupportRow K L).X₂.X p)
      (z₁ : (dualSupportRow K L).X₁.cycles (p+1)),
      let gamma := ((dualSupportRow K L).X₃.iCycles p).hom z₃
      let beta := ((dualSupportRow K L).X₁.iCycles (p+1)).hom z₁
      let AK : (awQChains Y).X p ⟶ coeff :=
        ((witnessSupportProjection Y K ≫ witnessLeftSlot Y K L).f p) ≫ a
      let AL : (awQChains Y).X p ⟶ coeff :=
        ((witnessSupportProjection Y L ≫ witnessRightSlot Y K L).f p) ≫ a
      let Gamma : (awQChains Y).X p ⟶ coeff :=
        (witnessSupportProjection Y (K ∪ L)).f p ≫ gamma
      let B : (awQChains Y).X (p+1) ⟶ coeff :=
        (witnessSumProjection Y K L).f (p+1) ≫ beta
      (((dualSupportRow K L).X₃.homologyπ p).hom z₃ = x) ∧
      (((dualSupportRow K L).g.f p).hom a = gamma) ∧
      (((dualSupportRow K L).f.f (p+1)).hom beta =
        ((dualSupportRow K L).X₂.d p (p+1)).hom a) ∧
      (supportCohomologyBoundary K L hK hL p x =
        (supportIntersectionComparisonIso K L hK hL (p+1)).inv
          (((dualSupportRow K L).X₁.homologyπ (p+1)).hom z₁)) ∧
      (Gamma = AK - AL ∧ (awQChains Y).d (p+1) p ≫ AK = B ∧
        (awQChains Y).d (p+1) p ≫ AL = B) := by
  obtain ⟨z₃,a,z₁,hx,hg,hf,hδ⟩ := actual_support_delta_lifts Y K L hK hL p x
  refine ⟨z₃,a,z₁,hx,hg,hf,hδ,?_⟩
  exact actual_support_dual_ambient_slots Y K L p a
    (((dualSupportRow K L).X₃.iCycles p).hom z₃)
    (((dualSupportRow K L).X₁.iCycles (p+1)).hom z₁) hg hf

#print axioms actual_support_delta_lifts_with_ambient_slots

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
