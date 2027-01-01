import PD071056PairMVMaps
import PD071056PairMiddleComponentsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem pairDiagonal_fst (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    (pairFst Y U V q p).comp (pairDiagonal Y U V q p) =
      (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.1.val.val from Set.inter_subset_left)).hom := by
  have h := biprod.lift_fst (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.1.val.val from Set.inter_subset_left)) (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.2.val.val from Set.inter_subset_right))
  exact congrArg (fun f : supportCohomology Y coeff (p.1.val.val ∩ p.2.val.val) q ⟶
    supportCohomology Y coeff p.1.val.val q => f.hom) h

theorem pairDiagonal_snd (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    (pairSnd Y U V q p).comp (pairDiagonal Y U V q p) =
      (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.2.val.val from Set.inter_subset_right)).hom := by
  have h := biprod.lift_snd (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.1.val.val from Set.inter_subset_left)) (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ∩ p.2.val.val ⊆ p.2.val.val from Set.inter_subset_right))
  exact congrArg (fun f : supportCohomology Y coeff (p.1.val.val ∩ p.2.val.val) q ⟶
    supportCohomology Y coeff p.2.val.val q => f.hom) h

theorem pairDifference_inl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    (pairDifference Y U V q p).comp (pairInl Y U V q p) =
      (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_left)).hom := by
  have h := biprod.inl_desc (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_left)) (-(supportCohomologyMap (Y:=Y) coeff q (show p.2.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_right)))
  exact congrArg (fun f : supportCohomology Y coeff p.1.val.val q ⟶
    supportCohomology Y coeff (p.1.val.val ∪ p.2.val.val) q => f.hom) h

theorem pairDifference_inr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) (p : SupportPairIndex Y U V) :
    (pairDifference Y U V q p).comp (pairInr Y U V q p) =
      -(supportCohomologyMap (Y:=Y) coeff q (show p.2.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_right)).hom := by
  have h := biprod.inr_desc (supportCohomologyMap (Y:=Y) coeff q (show p.1.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_left)) (-(supportCohomologyMap (Y:=Y) coeff q (show p.2.val.val ⊆ p.1.val.val ∪ p.2.val.val from Set.subset_union_right)))
  exact congrArg (fun f : supportCohomology Y coeff p.2.val.val q ⟶
    supportCohomology Y coeff (p.1.val.val ∪ p.2.val.val) q => f.hom) h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
