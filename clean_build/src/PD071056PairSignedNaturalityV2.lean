import PD071056PairMiddleSystemV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem pair_diagonal_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    supportCohomologyMap coeff q (inter_subset_inter h.1 h.2) ≫
        supportCohomologyDiagonal r.1.val.val r.2.val.val q =
      supportCohomologyDiagonal p.1.val.val p.2.val.val q ≫
        biprod.map (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2) := by
  unfold supportCohomologyDiagonal
  apply biprod.hom_ext
  · rw [Category.assoc,biprod.lift_fst,Category.assoc,biprod.map_fst,← Category.assoc,biprod.lift_fst,supportCohomologyMap_comp,supportCohomologyMap_comp]
  · rw [Category.assoc,biprod.lift_snd,Category.assoc,biprod.map_snd,← Category.assoc,biprod.lift_snd,supportCohomologyMap_comp,supportCohomologyMap_comp]

theorem pair_difference_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ)
    (p r : SupportPairIndex Y U V) (h : p ≤ r) :
    biprod.map (supportCohomologyMap coeff q h.1) (supportCohomologyMap coeff q h.2) ≫
        supportCohomologyDifference r.1.val.val r.2.val.val q =
      supportCohomologyDifference p.1.val.val p.2.val.val q ≫
        supportCohomologyMap coeff q (union_subset_union h.1 h.2) := by
  unfold supportCohomologyDifference
  apply biprod.hom_ext'
  · rw [← Category.assoc,biprod.inl_map,Category.assoc,biprod.inl_desc,← Category.assoc,biprod.inl_desc,supportCohomologyMap_comp,supportCohomologyMap_comp]
  · rw [← Category.assoc,biprod.inr_map,Category.assoc,biprod.inr_desc,← Category.assoc,biprod.inr_desc,Preadditive.comp_neg,Preadditive.neg_comp,supportCohomologyMap_comp,supportCohomologyMap_comp]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
