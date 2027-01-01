import PD081057UnionSmallForget
import PD081057OrdinaryUnionAlignmentV3
import PD081057FourCellSumMap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits TopCat

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

abbrev actualOrdinaryChainToLiteralUnion (Y : TopCat.{0}) (U V : Set Y) :
    (actualOrdinarySmallRow Y U V).X₃ ⟶ awQChains (actualUnionTop Y U V) :=
  actualUnionQFunctor.map (actualUnionSmallToUnion Y U V)

theorem actual_ordinary_chain_to_union_ambient
    (Y : TopCat.{0}) (U V : Set Y) :
    actualOrdinaryChainToLiteralUnion Y U V ≫ qPush (subsetPair Y (U ∪ V)).hom =
      actualUnionQFunctor.map ((Y.smallSingularSubcomplex ![U,V]).ι) := by
  let F := actualUnionQFunctor
  change F.map (actualUnionSmallToUnion Y U V) ≫
    F.map (toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∪ V)))) = _
  rw [← F.map_comp, actual_union_small_forget Y U V]

/-- The literal original two-set union image of the signed middle chain
has the difference of the original inclusions as its ambient readback.
This compares actual chains, not two ambient homology classes. -/
theorem actual_ordinary_signed_middle_union_readback
    (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (u : (awQChains (subsetPair Y U).left).X q)
    (v : (awQChains (subsetPair Y V).left).X q) :
    let S := actualOrdinarySmallRow Y U V
    let iU : awQChains (subsetPair Y U).left ⟶ S.X₂ := biprod.inl
    let iV : awQChains (subsetPair Y V).left ⟶ S.X₂ := biprod.inr
    let H := actualOrdinaryChainToLiteralUnion Y U V ≫ qPush (subsetPair Y (U ∪ V)).hom
    (H.f q).hom ((S.g.f q).hom ((iU.f q).hom u - (iV.f q).hom v)) =
      (show (awQChains Y).X q from ((qPush (subsetPair Y U).hom).f q).hom u) -
        (show (awQChains Y).X q from ((qPush (subsetPair Y V).hom).f q).hom v) := by
  let S := actualOrdinarySmallRow Y U V
  let iU : awQChains (subsetPair Y U).left ⟶ S.X₂ := biprod.inl
  let iV : awQChains (subsetPair Y V).left ⟶ S.X₂ := biprod.inr
  let H := actualOrdinaryChainToLiteralUnion Y U V ≫ qPush (subsetPair Y (U ∪ V)).hom
  let F := actualUnionQFunctor
  let l := F.map (leftDenominator Y U V)
  let r := F.map (rightDenominator Y U V)
  have hHU : iU ≫ S.g = l := by
    change biprod.inl ≫ biprod.desc l r = l
    exact biprod.inl_desc l r
  have hHV : iV ≫ S.g = r := by
    change biprod.inr ≫ biprod.desc l r = r
    exact biprod.inr_desc l r
  have hL : ((iU ≫ S.g) ≫ H).f q = (qPush (subsetPair Y U).hom).f q := by
    change ((iU ≫ S.g) ≫
      (actualOrdinaryChainToLiteralUnion Y U V ≫ qPush (subsetPair Y (U ∪ V)).hom)).f q = _
    rw [hHU, actual_ordinary_chain_to_union_ambient Y U V, HomologicalComplex.comp_f]
    exact leftDenominator_factor Y U V q
  have hR : ((iV ≫ S.g) ≫ H).f q = (qPush (subsetPair Y V).hom).f q := by
    change ((iV ≫ S.g) ≫
      (actualOrdinaryChainToLiteralUnion Y U V ≫ qPush (subsetPair Y (U ∪ V)).hom)).f q = _
    rw [hHV, actual_ordinary_chain_to_union_ambient Y U V, HomologicalComplex.comp_f]
    exact rightDenominator_factor Y U V q
  have hLu := ConcreteCategory.congr_hom hL u
  have hRv := ConcreteCategory.congr_hom hR v
  change (H.f q).hom ((S.g.f q).hom ((iU.f q).hom u)) =
    ((qPush (subsetPair Y U).hom).f q).hom u at hLu
  change (H.f q).hom ((S.g.f q).hom ((iV.f q).hom v)) =
    ((qPush (subsetPair Y V).hom).f q).hom v at hRv
  change (H.f q).hom ((S.g.f q).hom ((iU.f q).hom u - (iV.f q).hom v)) = _
  rw [map_sub, map_sub, hLu, hRv]

#print axioms actual_ordinary_chain_to_union_ambient
#print axioms actual_ordinary_signed_middle_union_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
