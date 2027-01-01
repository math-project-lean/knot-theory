import PD071056DualSupportRow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01 DG01.RationalCap

def supportSmallPairMap {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    PD05.ambientSupportSmallPair K' L' ⟶ PD05.ambientSupportSmallPair K L :=
  PD03Reentry1024.unionSmallMap (𝟙 (TopCat.of Y))
    (fun _ hz hk => hz (hK hk)) (fun _ hz hl => hz (hL hl))

def smallSupportRestrict {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :=
  SSetPair.chainComplexMap (supportSmallPairMap hK hL) coeff

theorem smallSupportRestrict_π {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    (PD05.ambientSupportSmallPair K' L').chainComplexπ coeff ≫ smallSupportRestrict hK hL =
      (PD05.ambientSupportSmallPair K L).chainComplexπ coeff := by
  have e := SSetPair.chainComplexπ_naturality coeff (supportSmallPairMap hK hL)
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map (TopCat.toSSet.map (𝟙 (TopCat.of Y))) ≫
      (PD05.ambientSupportSmallPair K L).chainComplexπ coeff =
    (PD05.ambientSupportSmallPair K' L').chainComplexπ coeff ≫ smallSupportRestrict hK hL at e
  rw [TopCat.toSSet.map_id, ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id,
    Category.id_comp] at e
  exact e.symm

theorem fullIntersection_support_natural {Y : Type} [TopologicalSpace Y] {K K' L L' : Set Y}
    (hK : K ⊆ K') (hL : L ⊆ L') :
    smallSupportRestrict hK hL ≫ PD05.ambientSmallToFull K L =
      PD05.ambientSmallToFull K' L' ≫ PD05.supportRestrictChain (Set.inter_subset_inter hK hL) := by
  apply (cancel_epi ((PD05.ambientSupportSmallPair K' L').chainComplexπ coeff)).mp
  rw [←Category.assoc,smallSupportRestrict_π,PD05.ambientSmallToFull_π,
    ←Category.assoc,PD05.ambientSmallToFull_π,PD05.restrictionProjection]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
