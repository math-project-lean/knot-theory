import PD081057SameFundamentalStageV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem original_support_cochain_readback (Y : TopCat.{0}) {K L : Set Y} (h : K ⊆ L) :
    HomologicalComplex.homologyMap (relCochainMap (PD05.supportRestrictPair h)) 2 =
      supportCohomologyMap coeff 2 (Y:=Y) h := rfl

theorem original_absoluteRestriction_comp (Y : TopCat.{0}) {K L : Set Y} (h : K ⊆ L) :
    PD06.absoluteRestriction Y 4 L ≫ PD05.supportRestrictH 4 h =
      PD06.absoluteRestriction Y 4 K := by
  unfold PD06.absoluteRestriction
  rw [Category.assoc, PD05.supportRestrictH_comp]

theorem original_cap_support_compatibility (Y : TopCat.{0}) {K L : Set Y} (h : K ⊆ L)
    (v : (awQChains Y).homology 4) (c : supportCohomology Y coeff K 2) :
    capH24 (PD05.supportPair K) c (PD06.absoluteRestriction Y 4 K v) =
      capH24 (PD05.supportPair L) (supportCohomologyMap coeff 2 h c)
        (PD06.absoluteRestriction Y 4 L v) := by
  have hq : qPush ((PD05.supportRestrictPair h).right) = 𝟙 (awQChains Y) :=
    (TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id Y
  have hn := capH24_natural (PD05.supportRestrictPair h) c (PD06.absoluteRestriction Y 4 L v)
  rw [original_support_cochain_readback, hq] at hn
  have hr := ConcreteCategory.congr_hom (original_absoluteRestriction_comp Y h) v
  change PD05.supportRestrictH 4 h (PD06.absoluteRestriction Y 4 L v) =
    PD06.absoluteRestriction Y 4 K v at hr
  change capH24 (PD05.supportPair K) c (PD05.supportRestrictH 4 h (PD06.absoluteRestriction Y 4 L v)) = _ at hn
  have hid : HomologicalComplex.homologyMap (𝟙 (awQChains Y)) 2 = 𝟙 _ :=
    (HomologicalComplex.homologyFunctor _ _ 2).map_id (awQChains Y)
  have hid' := ConcreteCategory.congr_hom hid
    (capH24 (PD05.supportPair L) (supportCohomologyMap coeff 2 h c) (PD06.absoluteRestriction Y 4 L v))
  exact (congrArg (capH24 (PD05.supportPair K) c) hr).symm.trans (hn.trans hid')
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
