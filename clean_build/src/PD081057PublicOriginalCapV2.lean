import PD081057OriginalCapH24Readback
import PD081057EmptyChainIsoV5
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem original_cap_comparison22 (Y : TopCat.{0}) (A : Set Y)
    (a : (relativeChains Y A).X 2 ⟶ coeff) (ha : (relativeChains Y A).d 3 2 ≫ a = 0) :
    HomologicalComplex.homologyMap (originalEmptyComparisonV6 Y A) 4 ≫
      originalRelativeCapHom (subsetPair Y A) a ha =
    smallHomologyCap Y A ∅ SC20.actual PD01Data.actual PD02Data.actual 2 a ha 2 ≫
      (originalAbsoluteOutputIso Y 2).hom := by
  let C := (unionSmallPair Y A ∅).chainComplex coeff
  let T := relativeChains Y ∅
  let L := fun q => unionCap Y A ∅ SC20.actual PD01Data.actual PD02Data.actual 2 q a
  let hL := fun q => unionCap_boundary Y A ∅ SC20.actual PD01Data.actual PD02Data.actual 2 q a ha
  have h : (originalEmptyComparisonV6 Y A).f 4 ≫ relativeAWChains (subsetPair Y A) 2 2 a =
      L 2 ≫ (originalEmptyChainIso Y).inv.f 2 := by
    have hi : (originalEmptyChainIso Y).inv.f 2 ≫ pairπ (subsetPair Y ∅) 2 = 𝟙 _ := by
      change (originalEmptyChainIso Y).inv.f 2 ≫
        ((TopPair.toSSetPair.obj (subsetPair Y ∅)).chainComplexπ coeff).f 2 = _
      rw [← originalEmptyChainIso_hom]
      exact congrArg (fun f => f.f 2) (originalEmptyChainIso Y).inv_hom_id
    have : Mono (pairπ (subsetPair Y ∅) 2) := by
      change Mono (((TopPair.toSSetPair.obj (subsetPair Y ∅)).chainComplexπ coeff).f 2)
      rw [← originalEmptyChainIso_hom]
      infer_instance
    apply (cancel_mono (pairπ (subsetPair Y ∅) 2)).mp
    simp only [Category.assoc,hi,Category.comp_id]
    exact (original_union_cap_empty_factor_v6 Y A 2 2 a).symm
  have hn := shortHomology_natural (originalEmptyComparisonV6 Y A) (originalEmptyChainIso Y).inv
    5 4 3 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))
    ((ComplexShape.down ℕ).prev_eq' (by simp)) ((ComplexShape.down ℕ).next_eq' (by simp))
    (gradedPositiveShortMap C T 2 L hL 1) (originalRelativeCapShort (subsetPair Y A) a ha) h
  rw [originalEmptyChainIso_inverse_homology] at hn
  unfold originalRelativeCapHom smallHomologyCap gradedPositiveHomologyMap
  simp only [Category.assoc]
  exact hn

theorem actualAbsoluteClassCap_eq_original (Y : TopCat.{0}) (A : Set Y) (hA : IsOpen A)
    (a : (relativeChains Y A).X 2 ⟶ coeff) (ha : (relativeChains Y A).d 3 2 ≫ a = 0) :
    actualAbsoluteClassCap Y A hA 2 2 (actualCoclass Y A 2 a ha) =
      originalRelativeCapHom (subsetPair Y A) a ha := by
  have := original_empty_homology_isIso Y A hA 4
  apply (cancel_epi (HomologicalComplex.homologyMap (originalEmptyComparisonV6 Y A) 4)).mp
  exact (original_comparison_absolute_cap Y A hA 2 2 a ha).trans
    (original_cap_comparison22 Y A a ha).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
