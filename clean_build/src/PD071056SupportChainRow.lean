import PD071056SmallSupportNaturalityV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01 DG01.RationalCap

theorem left_support_small_natural {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    SSetPair.chainComplexMap (PD05.leftSupportToSmall K' L') coeff ≫ smallSupportRestrict hK hL =
      PD05.supportRestrictChain hK ≫ SSetPair.chainComplexMap (PD05.leftSupportToSmall K L) coeff := by
  apply (cancel_epi ((qSubsetPair K'ᶜ).chainComplexπ coeff)).mp
  rw [←Category.assoc,PD05.leftProjection_toSmall,smallSupportRestrict_π,
    ←Category.assoc,PD05.restrictionProjection,PD05.leftProjection_toSmall]

theorem right_support_small_natural {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    SSetPair.chainComplexMap (PD05.rightSupportToSmall K' L') coeff ≫ smallSupportRestrict hK hL =
      PD05.supportRestrictChain hL ≫ SSetPair.chainComplexMap (PD05.rightSupportToSmall K L) coeff := by
  apply (cancel_epi ((qSubsetPair L'ᶜ).chainComplexπ coeff)).mp
  rw [←Category.assoc,PD05.rightProjection_toSmall,smallSupportRestrict_π,
    ←Category.assoc,PD05.restrictionProjection,PD05.rightProjection_toSmall]

def supportRowMap {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    PD05.actualSmallSupportRow K' L' ⟶ PD05.actualSmallSupportRow K L :=
  ShortComplex.homMk (PD05.supportRestrictChain (Set.union_subset_union hK hL))
    (biprod.map (PD05.supportRestrictChain hK) (PD05.supportRestrictChain hL))
    (smallSupportRestrict hK hL)
    (by
      apply biprod.hom_ext <;>
        simp [PD05.actualSmallSupportRow,PD05.nativeChainT,Category.assoc,PD05.supportRestrictChain_comp])
    (by
      apply biprod.hom_ext'
      · simpa [PD05.actualSmallSupportRow,PD05.smallSupportF,Category.assoc] using (left_support_small_natural hK hL).symm
      · simpa [PD05.actualSmallSupportRow,PD05.smallSupportF,Category.assoc] using (right_support_small_natural hK hL).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print CategoryTheory.ShortComplex.Hom
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.supportRowMap
