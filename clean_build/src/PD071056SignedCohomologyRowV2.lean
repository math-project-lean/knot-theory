import PD071056DualMiddleSignsV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def supportCohomologyDiagonal {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    supportCohomology (TopCat.of Y) coeff (K ∩ L) q ⟶
      supportCohomology (TopCat.of Y) coeff K q ⊞ supportCohomology (TopCat.of Y) coeff L q :=
  biprod.lift (supportCohomologyMap coeff q inter_subset_left)
    (supportCohomologyMap coeff q inter_subset_right)

def supportCohomologyDifference {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :
    supportCohomology (TopCat.of Y) coeff K q ⊞ supportCohomology (TopCat.of Y) coeff L q ⟶
      supportCohomology (TopCat.of Y) coeff (K ∪ L) q :=
  biprod.desc (supportCohomologyMap coeff q subset_union_left)
    (-(supportCohomologyMap coeff q subset_union_right))

theorem supportCohomology_diagonal_difference {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (q : ℕ) :
    supportCohomologyDiagonal K L q ≫ supportCohomologyDifference K L q = 0 := by
  unfold supportCohomologyDiagonal supportCohomologyDifference
  rw [biprod.lift_desc,Preadditive.comp_neg,supportCohomologyMap_comp,supportCohomologyMap_comp]
  exact add_neg_cancel _

def signedSupportCohomologyRow {Y : Type} [TopologicalSpace Y] (K L : Set Y) (q : ℕ) :=
  ShortComplex.mk (supportCohomologyDiagonal K L q) (supportCohomologyDifference K L q)
    (supportCohomology_diagonal_difference K L q)

theorem signedSupportCohomologyRow_exact {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ) :
    (signedSupportCohomologyRow K L q).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).mp (dualSupportCohomology_middle_exact K L q)
  refine ShortComplex.isoMk (supportIntersectionComparisonIso K L cK cL q).symm
    (dualSupportMiddleIso K L q) (Iso.refl _) ?_ ?_
  · change (supportIntersectionComparisonIso K L cK cL q).inv ≫ supportCohomologyDiagonal K L q =
      HomologicalComplex.homologyMap (dualSupportRow K L).f q ≫ (dualSupportMiddleIso K L q).hom
    unfold supportCohomologyDiagonal
    rw [← dualSupportMiddle_first]
    change (supportIntersectionComparisonIso K L cK cL q).inv ≫
      (supportIntersectionComparisonIso K L cK cL q).hom ≫ _ = _
    rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  · change (dualSupportMiddleIso K L q).hom ≫ supportCohomologyDifference K L q =
      HomologicalComplex.homologyMap (dualSupportRow K L).g q ≫ 𝟙 _
    unfold supportCohomologyDifference
    rw [← dualSupportMiddle_second,← Category.assoc,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

theorem signedSupport_middle_kernel_witness {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ)
    (z : ↑(supportCohomology (TopCat.of Y) coeff K q ⊞ supportCohomology (TopCat.of Y) coeff L q))
    (hz : (supportCohomologyDifference K L q).hom z = 0) :
    ∃ w : supportCohomology (TopCat.of Y) coeff (K ∩ L) q,
      (supportCohomologyDiagonal K L q).hom w = z :=
  (ShortComplex.moduleCat_exact_iff (signedSupportCohomologyRow K L q)).mp (signedSupportCohomologyRow_exact K L cK cL q) z hz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
