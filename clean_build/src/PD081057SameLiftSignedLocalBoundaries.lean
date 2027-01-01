import PD081057SameLiftSignedAmbientPair
import PD081057SignedSubspaceChainCancelV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev localBoundaryLeft {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inl

private abbrev localBoundaryRight {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inr

private abbrev localOriginalB {Y : TopCat.{0}} (K L : Set Y) (p : ℕ)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff) :
    (awQChains Y).X (p+1) ⟶ coeff :=
  ((PD05.ambientSupportSmallPair K L).chainComplexπ coeff).f (p+1) ≫ beta

/-- Both boundaries in the actual local chain groups are the literal images of
one signed intersection chain. No new lift or homology-level injection. -/
theorem actual_same_lift_signed_local_boundaries
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff)
    (hK : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Kᶜ).chainComplexπ coeff ≫ localBoundaryLeft K L).f p) ≫ a) =
      localOriginalB K L p beta)
    (hL : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Lᶜ).chainComplexπ coeff ≫ localBoundaryRight K L).f p) ≫ a) =
      localOriginalB K L p beta)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0) :
    let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (localBoundaryLeft K L).f p ≫ a
    let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (localBoundaryRight K L).f p ≫ a
    let beta0 : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff := beta
    let c' := (complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c
    let u := (actualLocalCapMap Y K U p (q+1) aK).hom
      (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
    let v := (actualLocalCapMap Y L V p (q+1) aL).hom
      (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
    let b := (actualFourSumCapMap Y K L U V (p+1) q beta0).hom c'
    (((awQChains (subsetPair Y U).left).d (q+1) q).hom u =
      ((qPush (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))).f q).hom
        (((-1 : ℤ)^(p+1)) • b)) ∧
    (((awQChains (subsetPair Y V).left).d (q+1) q).hom v =
      ((qPush (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))).f q).hom
        (((-1 : ℤ)^(p+1)) • b)) := by
  rcases actual_same_lift_signed_ambient_pair Y K L U V p q a beta hK hL c hc with
    ⟨hU, hV⟩
  exact ⟨actual_signed_subspace_chain_cancel Y (U ∩ V) U Set.inter_subset_left p q _ _ hU,
    actual_signed_subspace_chain_cancel Y (U ∩ V) V Set.inter_subset_right p q _ _ hV⟩

#print axioms actual_same_lift_signed_local_boundaries

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
