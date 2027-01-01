import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10OrdinaryMV
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10CapOpenNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open PD08Reentry1057 DG01 DG01.RationalCap
lemma biprodIsoProd_hom_fst (A B : ModuleCat.{0} ℚ) :
    (ModuleCat.biprodIsoProd A B).hom ≫ ModuleCat.ofHom (LinearMap.fst ℚ A B) = biprod.fst := by
  rw [← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc]
lemma biprodIsoProd_hom_snd (A B : ModuleCat.{0} ℚ) :
    (ModuleCat.biprodIsoProd A B).hom ≫ ModuleCat.ofHom (LinearMap.snd ℚ A B) = biprod.snd := by
  rw [← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc]
lemma ordinaryMiddleEquiv_fst (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : (actualOrdinarySmallRow Y U V).X₂.homology q) :
    (ordinaryMiddleEquiv Y U V q z).1 =
      (HomologicalComplex.homologyMap (biprod.fst :
        (actualOrdinarySmallRow Y U V).X₂ ⟶ awQChains (PD03Reentry1024.subsetPair Y U).left) q).hom z := by
  have h : (ordinaryMiddleIso Y U V q).hom ≫ ModuleCat.ofHom
      (LinearMap.fst ℚ (ordinaryOpenH Y U q) (ordinaryOpenH Y V q)) =
      HomologicalComplex.homologyMap biprod.fst q := by
    simp only [ordinaryMiddleIso, Iso.trans_hom, Category.assoc, Functor.mapBiprod_hom]
    erw [biprodIsoProd_hom_fst]
    exact biprod.lift_fst _ _
  exact ConcreteCategory.congr_hom h z
lemma ordinaryMiddleEquiv_snd (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : (actualOrdinarySmallRow Y U V).X₂.homology q) :
    (ordinaryMiddleEquiv Y U V q z).2 =
      (HomologicalComplex.homologyMap (biprod.snd :
        (actualOrdinarySmallRow Y U V).X₂ ⟶ awQChains (PD03Reentry1024.subsetPair Y V).left) q).hom z := by
  have h : (ordinaryMiddleIso Y U V q).hom ≫ ModuleCat.ofHom
      (LinearMap.snd ℚ (ordinaryOpenH Y U q) (ordinaryOpenH Y V q)) =
      HomologicalComplex.homologyMap biprod.snd q := by
    simp only [ordinaryMiddleIso, Iso.trans_hom, Category.assoc, Functor.mapBiprod_hom]
    erw [biprodIsoProd_hom_snd]
    exact biprod.lift_snd _ _
  exact ConcreteCategory.congr_hom h z

lemma ordinaryMiddleEquiv_inl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (u : ordinaryOpenH Y U q) :
    ordinaryMiddleEquiv Y U V q
      ((HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q).hom u) = (u,0) := by
  apply Prod.ext
  · rw [ordinaryMiddleEquiv_fst]
    change ((HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q ≫
      HomologicalComplex.homologyMap biprod.fst q).hom u) = u
    rw [← HomologicalComplex.homologyMap_comp]
    dsimp only [exactOrdinaryMiddleLeft]
    erw [biprod.inl_fst]
    simp
    rfl
  · rw [ordinaryMiddleEquiv_snd]
    change ((HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q ≫
      HomologicalComplex.homologyMap biprod.snd q).hom u) = 0
    rw [← HomologicalComplex.homologyMap_comp]
    dsimp only [exactOrdinaryMiddleLeft]
    erw [biprod.inl_snd]
    simp

lemma ordinaryMiddleEquiv_inr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (v : ordinaryOpenH Y V q) :
    ordinaryMiddleEquiv Y U V q
      ((HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q).hom v) = (0,v) := by
  apply Prod.ext
  · rw [ordinaryMiddleEquiv_fst]
    change ((HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q ≫
      HomologicalComplex.homologyMap biprod.fst q).hom v) = 0
    rw [← HomologicalComplex.homologyMap_comp]
    dsimp only [exactOrdinaryMiddleRight]
    erw [biprod.inr_fst]
    simp
  · rw [ordinaryMiddleEquiv_snd]
    change ((HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q ≫
      HomologicalComplex.homologyMap biprod.snd q).hom v) = v
    rw [← HomologicalComplex.homologyMap_comp]
    dsimp only [exactOrdinaryMiddleRight]
    erw [biprod.inr_snd]
    simp
    rfl

lemma ordinaryMiddleEquiv_symm_apply (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : ordinaryOpenH Y U q × ordinaryOpenH Y V q) :
    (ordinaryMiddleEquiv Y U V q).symm z =
      (HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q).hom z.1 +
      (HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q).hom z.2 := by
  apply (ordinaryMiddleEquiv Y U V q).injective
  rw [LinearEquiv.apply_symm_apply, map_add, ordinaryMiddleEquiv_inl,
    ordinaryMiddleEquiv_inr]
  simp

lemma ordinary_row_intersection_fst (Y : TopCat.{0}) (U V : Set Y) :
    (actualOrdinarySmallRow Y U V).f ≫ biprod.fst =
      qPush (originalOpenInclusion Y (Set.inter_subset_left (s:=U) (t:=V))) := by
  change (biprod.lift _ _) ≫ biprod.fst = _
  rw [biprod.lift_fst]
  rfl

lemma ordinary_row_intersection_snd (Y : TopCat.{0}) (U V : Set Y) :
    (actualOrdinarySmallRow Y U V).f ≫ biprod.snd =
      -qPush (originalOpenInclusion Y (Set.inter_subset_right (s:=U) (t:=V))) := by
  change (biprod.lift _ _) ≫ biprod.snd = _
  rw [biprod.lift_snd]
  rfl

theorem ordinaryIntersectionMap_components (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (z : ordinaryOpenH Y (U ∩ V) q) :
    ordinaryIntersectionMap Y U V q z =
      ((HomologicalComplex.homologyMap
        (qPush (originalOpenInclusion Y (Set.inter_subset_left (s:=U) (t:=V)))) q).hom z,
       -(HomologicalComplex.homologyMap
        (qPush (originalOpenInclusion Y (Set.inter_subset_right (s:=U) (t:=V)))) q).hom z) := by
  apply Prod.ext
  · change (ordinaryMiddleEquiv Y U V q
      ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom z)).1 = _
    erw [ordinaryMiddleEquiv_fst]
    change ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q ≫
      HomologicalComplex.homologyMap biprod.fst q).hom z) = _
    rw [← HomologicalComplex.homologyMap_comp, ordinary_row_intersection_fst]
    rfl
  · change (ordinaryMiddleEquiv Y U V q
      ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q).hom z)).2 = _
    erw [ordinaryMiddleEquiv_snd]
    change ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).f q ≫
      HomologicalComplex.homologyMap biprod.snd q).hom z) = _
    rw [← HomologicalComplex.homologyMap_comp, ordinary_row_intersection_snd]
    simp
    rfl

lemma ordinary_row_union_left (Y : TopCat.{0}) (U V : Set Y) :
    exactOrdinaryMiddleLeft Y U V ≫ (actualOrdinarySmallRow Y U V).g ≫
      actualOrdinaryChainToLiteralUnion Y U V =
        qPush (originalOpenInclusion Y (Set.subset_union_left (s:=U) (t:=V))) := by
  have : Mono (qPush (PD03Reentry1024.subsetPair Y (U ∪ V)).hom) :=
    HomologicalComplex.mono_of_mono_f _ fun q =>
      (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y (U ∪ V) q)
  apply (cancel_mono (qPush (PD03Reentry1024.subsetPair Y (U ∪ V)).hom)).mp
  rw [Category.assoc, Category.assoc, actual_ordinary_chain_to_union_ambient,
    original_open_chain_forget]
  change biprod.inl ≫ biprod.desc _ _ ≫ _ = _
  rw [biprod.inl_desc_assoc]
  ext q : 1
  exact PD03Reentry1024.leftDenominator_factor Y U V q

lemma ordinary_row_union_right (Y : TopCat.{0}) (U V : Set Y) :
    exactOrdinaryMiddleRight Y U V ≫ (actualOrdinarySmallRow Y U V).g ≫
      actualOrdinaryChainToLiteralUnion Y U V =
        qPush (originalOpenInclusion Y (Set.subset_union_right (s:=U) (t:=V))) := by
  have : Mono (qPush (PD03Reentry1024.subsetPair Y (U ∪ V)).hom) :=
    HomologicalComplex.mono_of_mono_f _ fun q =>
      (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y (U ∪ V) q)
  apply (cancel_mono (qPush (PD03Reentry1024.subsetPair Y (U ∪ V)).hom)).mp
  rw [Category.assoc, Category.assoc, actual_ordinary_chain_to_union_ambient,
    original_open_chain_forget]
  change biprod.inr ≫ biprod.desc _ _ ≫ _ = _
  rw [biprod.inr_desc_assoc]
  ext q : 1
  exact PD03Reentry1024.rightDenominator_factor Y U V q

theorem ordinaryUnionMap_components (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (z : ordinaryOpenH Y U q × ordinaryOpenH Y V q) :
    ordinaryUnionMap Y U V hU hV q z =
      (HomologicalComplex.homologyMap
        (qPush (originalOpenInclusion Y (Set.subset_union_left (s:=U) (t:=V)))) q).hom z.1 +
      (HomologicalComplex.homologyMap
        (qPush (originalOpenInclusion Y (Set.subset_union_right (s:=U) (t:=V)))) q).hom z.2 := by
  change (actualAmbientSmallUnionHomologyIso Y U V hU hV q).hom.hom
    ((HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q).hom
      ((ordinaryMiddleEquiv Y U V q).symm z)) = _
  rw [ordinaryMiddleEquiv_symm_apply, map_add, map_add]
  rw [actual_ordinary_union_homology_comparison_readback]
  change ((HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q ≫
      HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q ≫
      HomologicalComplex.homologyMap (actualOrdinaryChainToLiteralUnion Y U V) q).hom z.1) +
    ((HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q ≫
      HomologicalComplex.homologyMap (actualOrdinarySmallRow Y U V).g q ≫
      HomologicalComplex.homologyMap (actualOrdinaryChainToLiteralUnion Y U V) q).hom z.2) = _
  repeat erw [← HomologicalComplex.homologyMap_comp]
  erw [ordinary_row_union_left, ordinary_row_union_right]
  rfl

/-- Readback of the preserved original signed-middle coordinate convention. -/
theorem ordinarySignedMiddleEquiv_symm_apply (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (u : ordinaryOpenH Y U q) (v : ordinaryOpenH Y V q) :
    (ordinarySignedMiddleEquiv Y U V q).symm (u,v) =
      (HomologicalComplex.homologyMap (exactOrdinaryMiddleLeft Y U V) q).hom u -
      (HomologicalComplex.homologyMap (exactOrdinaryMiddleRight Y U V) q).hom v := by
  change (ordinaryMiddleEquiv Y U V q).symm (u,-v) = _
  rw [ordinaryMiddleEquiv_symm_apply]
  simp only [map_neg, sub_eq_add_neg]

#print axioms ordinarySignedMiddleEquiv_symm_apply
#print axioms ordinaryIntersectionMap_components
#print axioms ordinaryUnionMap_components
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
