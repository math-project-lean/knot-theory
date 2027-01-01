import PD071056DualRowMapV3
import PD071056SupportComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem dual_support_restriction_readback {Y : Type} [TopologicalSpace Y] {K L : Set Y}
    (h : K ⊆ L) (q : ℕ) :
    HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (PD05.supportRestrictChain h).op) q =
      supportCohomologyMap (Y:=TopCat.of Y) coeff q h := rfl

theorem dualSupportRowMap_first {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    (dualSupportRowMap hK hL).τ₁ =
      (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (smallSupportRestrict hK hL).op := rfl

theorem dualSupportRowMap_third {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    (dualSupportRowMap hK hL).τ₃ =
      (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
        (PD05.supportRestrictChain (Set.union_subset_union hK hL)).op := rfl

theorem supportIntersectionComparison_natural {Y : Type} [TopologicalSpace Y]
    {K K' L L' : Set Y} (hK : K ⊆ K') (hL : L ⊆ L') (q : ℕ) :
    supportIntersectionComparison K L q ≫ HomologicalComplex.homologyMap (dualSupportRowMap hK hL).τ₁ q =
      supportCohomologyMap coeff q (Set.inter_subset_inter hK hL) ≫ supportIntersectionComparison K' L' q := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α:=ℕ) ℚ coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) q
  have e := congrArg (fun f => F.map f.op) (fullIntersection_support_natural hK hL)
  change F.map ((PD05.ambientSmallToFull K L).op ≫ (smallSupportRestrict hK hL).op) =
    F.map ((PD05.supportRestrictChain (Set.inter_subset_inter hK hL)).op ≫
      (PD05.ambientSmallToFull K' L').op) at e
  rw [Functor.map_comp,Functor.map_comp] at e
  rw [dualSupportRowMap_first, ←dual_support_restriction_readback (Set.inter_subset_inter hK hL) q]
  exact e

theorem supportIntersectionInverse_natural {Y : Type} [TopologicalSpace Y]
    {K K' L L' : Set Y} (hK : K ⊆ K') (hL : L ⊆ L')
    (cK : IsClosed K) (cL : IsClosed L) (cK' : IsClosed K') (cL' : IsClosed L') (q : ℕ) :
    (supportIntersectionComparisonIso K L cK cL q).inv ≫
      supportCohomologyMap coeff q (Set.inter_subset_inter hK hL) =
    HomologicalComplex.homologyMap (dualSupportRowMap hK hL).τ₁ q ≫
      (supportIntersectionComparisonIso K' L' cK' cL' q).inv := by
  have e := supportIntersectionComparison_natural hK hL q
  change (supportIntersectionComparisonIso K L cK cL q).hom ≫ _ =
    _ ≫ (supportIntersectionComparisonIso K' L' cK' cL' q).hom at e
  apply (cancel_mono (supportIntersectionComparisonIso K' L' cK' cL' q).hom).mp
  rw [Category.assoc, ← e, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of the actual full-support cohomological connecting morphism. -/
theorem supportCohomologyBoundary_natural {Y : Type} [TopologicalSpace Y]
    {K K' L L' : Set Y} (hK : K ⊆ K') (hL : L ⊆ L')
    (cK : IsClosed K) (cL : IsClosed L) (cK' : IsClosed K') (cL' : IsClosed L') (q : ℕ) :
    supportCohomologyBoundary K L cK cL q ≫
      supportCohomologyMap coeff (q+1) (Set.inter_subset_inter hK hL) =
    supportCohomologyMap coeff q (Set.union_subset_union hK hL) ≫
      supportCohomologyBoundary K' L' cK' cL' q := by
  unfold supportCohomologyBoundary
  rw [Category.assoc, supportIntersectionInverse_natural hK hL cK cL cK' cL',
    ← Category.assoc, dual_support_boundary_natural hK hL q, Category.assoc,
    dualSupportRowMap_third, dual_support_restriction_readback]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.supportCohomologyBoundary_natural
