import PD081057ActualDeltaRepresentative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD07Reentry1056

private abbrev supportProjection (Y : TopCat.{0}) (J : Set Y) :
    awQChains Y ⟶ PD05.supportChains J :=
  (qSubsetPair Jᶜ).chainComplexπ coeff

private abbrev sumProjection (Y : TopCat.{0}) (K L : Set Y) :
    awQChains Y ⟶ (PD05.ambientSupportSmallPair K L).chainComplex coeff :=
  (PD05.ambientSupportSmallPair K L).chainComplexπ coeff

private abbrev leftSlot (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inl

private abbrev rightSlot (Y : TopCat.{0}) (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ :=
  biprod.inr

private theorem union_projection_slots (Y : TopCat.{0}) (K L : Set Y) :
    supportProjection Y (K ∪ L) ≫ (PD05.actualSmallSupportRow K L).f =
      supportProjection Y K ≫ leftSlot Y K L -
      supportProjection Y L ≫ rightSlot Y K L := by
  change supportProjection Y (K ∪ L) ≫ PD05.nativeChainT K L =
    supportProjection Y K ≫ (biprod.inl : PD05.supportChains K ⟶
      PD05.supportChains K ⊞ PD05.supportChains L) -
    supportProjection Y L ≫ (biprod.inr : PD05.supportChains L ⟶
      PD05.supportChains K ⊞ PD05.supportChains L)
  apply biprod.hom_ext
  · simp only [Category.assoc, PD05.nativeChainT, biprod.lift_fst,
      Preadditive.sub_comp, biprod.inl_fst, biprod.inr_fst, Category.comp_id,
      comp_zero, sub_zero]
    exact PD05.restrictionProjection (show K ⊆ K ∪ L from subset_union_left)
  · simp only [Category.assoc, PD05.nativeChainT, biprod.lift_snd,
      Preadditive.comp_neg, Preadditive.sub_comp, biprod.inl_snd, biprod.inr_snd,
      Category.comp_id, comp_zero, zero_sub]
    exact congrArg Neg.neg
      (PD05.restrictionProjection (show L ⊆ K ∪ L from subset_union_right))

private theorem left_projection_slot (Y : TopCat.{0}) (K L : Set Y) :
    (supportProjection Y K ≫ leftSlot Y K L) ≫ (PD05.actualSmallSupportRow K L).g =
      sumProjection Y K L := by
  change (supportProjection Y K ≫
    (biprod.inl : PD05.supportChains K ⟶ PD05.supportChains K ⊞ PD05.supportChains L)) ≫
      PD05.smallSupportF K L = sumProjection Y K L
  rw [Category.assoc, PD05.smallSupportF, biprod.inl_desc]
  exact PD05.leftProjection_toSmall K L

private theorem right_projection_slot (Y : TopCat.{0}) (K L : Set Y) :
    (supportProjection Y L ≫ rightSlot Y K L) ≫ (PD05.actualSmallSupportRow K L).g =
      sumProjection Y K L := by
  change (supportProjection Y L ≫
    (biprod.inr : PD05.supportChains L ⟶ PD05.supportChains K ⊞ PD05.supportChains L)) ≫
      PD05.smallSupportF K L = sumProjection Y K L
  rw [Category.assoc, PD05.smallSupportF, biprod.inr_desc]
  exact PD05.rightProjection_toSmall K L

/-- The two actual dual-row lift equations give the three ambient cochain
identities, with the original PD05 small denominator in the β slot. -/
theorem actual_support_dual_ambient_slots (Y : TopCat.{0}) (K L : Set Y) (p : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (gamma : (dualSupportRow K L).X₃.X p)
    (beta : (dualSupportRow K L).X₁.X (p+1))
    (hg : ((dualSupportRow K L).g.f p).hom a = gamma)
    (hf : ((dualSupportRow K L).f.f (p+1)).hom beta =
      ((dualSupportRow K L).X₂.d p (p+1)).hom a) :
    let AK : (awQChains Y).X p ⟶ coeff :=
      ((supportProjection Y K ≫ leftSlot Y K L).f p) ≫ a
    let AL : (awQChains Y).X p ⟶ coeff :=
      ((supportProjection Y L ≫ rightSlot Y K L).f p) ≫ a
    let Gamma : (awQChains Y).X p ⟶ coeff := (supportProjection Y (K ∪ L)).f p ≫ gamma
    let B : (awQChains Y).X (p+1) ⟶ coeff := (sumProjection Y K L).f (p+1) ≫ beta
    Gamma = AK - AL ∧ (awQChains Y).d (p+1) p ≫ AK = B ∧
      (awQChains Y).d (p+1) p ≫ AL = B := by
  dsimp only
  let S := PD05.actualSmallSupportRow K L
  let P : awQChains Y ⟶ S.X₂ := supportProjection Y K ≫ leftSlot Y K L
  let Q : awQChains Y ⟶ S.X₂ := supportProjection Y L ≫ rightSlot Y K L
  let PK : (awQChains Y).X p ⟶ S.X₂.X p := P.f p
  let PL : (awQChains Y).X p ⟶ S.X₂.X p := Q.f p
  change S.f.f p ≫ a = gamma at hg
  rw [actual_dual_middle_differential Y K L p a] at hf
  change S.g.f (p+1) ≫ beta = S.X₂.d (p+1) p ≫ a at hf
  have hu := congrArg (fun F : awQChains Y ⟶ S.X₂ => F.f p)
    (union_projection_slots Y K L)
  change (supportProjection Y (K ∪ L)).f p ≫ S.f.f p =
    PK - PL at hu
  have hleft := congrArg (fun F : awQChains Y ⟶ S.X₃ => F.f (p+1))
    (left_projection_slot Y K L)
  change P.f (p+1) ≫ S.g.f (p+1) = (sumProjection Y K L).f (p+1) at hleft
  have hright := congrArg (fun F : awQChains Y ⟶ S.X₃ => F.f (p+1))
    (right_projection_slot Y K L)
  change Q.f (p+1) ≫ S.g.f (p+1) = (sumProjection Y K L).f (p+1) at hright
  refine ⟨?_, ?_, ?_⟩
  · change (supportProjection Y (K ∪ L)).f p ≫ gamma = P.f p ≫ a - Q.f p ≫ a
    rw [← hg, ← Category.assoc, hu, Preadditive.sub_comp]
  · change (awQChains Y).d (p+1) p ≫ (P.f p ≫ a) =
      (sumProjection Y K L).f (p+1) ≫ beta
    rw [← Category.assoc, ← P.comm (p+1) p, Category.assoc, ← hf,
      ← Category.assoc, hleft]
  · change (awQChains Y).d (p+1) p ≫ (Q.f p ≫ a) =
      (sumProjection Y K L).f (p+1) ≫ beta
    rw [← Category.assoc, ← Q.comm (p+1) p, Category.assoc, ← hf,
      ← Category.assoc, hright]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
