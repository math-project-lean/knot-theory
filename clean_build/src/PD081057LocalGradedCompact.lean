import PD081057LocalGradedClassMaps
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualLocalGradedCompactStageAdd (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (p q : ℕ) (v : (awQChains Y).homology (p+q)) (K : CompactSupportIndex (TopCat.of U)) :
    SupportStage (TopCat.of U) coeff p K →+ (awQChains (TopCat.of U)).homology q where
  toFun a := (actualLocalGradedSupportLinear Y (imageCompactSupport Y U K).val U
    (imageCompactSupport Y U K).property.isClosed hU (imageCompactSupport_subset Y U K) p q
      ((intrinsicCompactExtension Y U hU K p).hom a)).hom v
  map_zero' := by simp only [map_zero,ModuleCat.hom_zero,LinearMap.zero_apply]
  map_add' a b := by simp only [map_add,ModuleCat.hom_add,LinearMap.add_apply]

def actualLocalGradedCompactStage (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (p q : ℕ) (v : (awQChains Y).homology (p+q)) (K : CompactSupportIndex (TopCat.of U)) :
    SupportStage (TopCat.of U) coeff p K →ₗ[ℚ] (awQChains (TopCat.of U)).homology q :=
  (actualLocalGradedCompactStageAdd Y U hU p q v K).toRatLinearMap

theorem actual_local_graded_compact_stage_compatible (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (p q : ℕ) (v : (awQChains Y).homology (p+q))
    (K L : CompactSupportIndex (TopCat.of U)) (h : K ≤ L)
    (a : SupportStage (TopCat.of U) coeff p K) :
    actualLocalGradedCompactStage Y U hU p q v L (supportStageMap (TopCat.of U) coeff p K L h a) =
      actualLocalGradedCompactStage Y U hU p q v K a := by
  have he := ConcreteCategory.congr_hom (intrinsicCompactExtension_natural Y U hU K L h p) a
  change (supportCohomologyMap coeff p (imageCompactSupport_mono Y U h)).hom
      ((intrinsicCompactExtension Y U hU K p).hom a) =
    (intrinsicCompactExtension Y U hU L p).hom ((supportCohomologyMap coeff p h).hom a) at he
  change (actualLocalGradedSupportClass Y (imageCompactSupport Y U L).val U (imageCompactSupport Y U L).property.isClosed hU (imageCompactSupport_subset Y U L) p q
      ((intrinsicCompactExtension Y U hU L p).hom ((supportCohomologyMap coeff p h).hom a))).hom v = _
  rw [←he]
  exact congrArg (fun f : (awQChains Y).homology (p+q) ⟶
      (awQChains (TopCat.of U)).homology q => f.hom v)
    (actual_local_graded_class_map Y (imageCompactSupport_mono Y U h)
      (imageCompactSupport Y U K).property.isClosed
      (imageCompactSupport Y U L).property.isClosed hU
      (imageCompactSupport_subset Y U L) p q
      ((intrinsicCompactExtension Y U hU K p).hom a)).symm

def actualLocalGradedCompactCap (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (p q : ℕ) (v : (awQChains Y).homology (p+q)) :
    compactSupportCohomology (TopCat.of U) coeff p →ₗ[ℚ] (awQChains (TopCat.of U)).homology q := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq (TopCat.of U)
  exact Module.DirectLimit.lift ℚ (CompactSupportIndex (TopCat.of U))
    (SupportStage (TopCat.of U) coeff p) (supportStageMap (TopCat.of U) coeff p)
    (actualLocalGradedCompactStage Y U hU p q v) (actual_local_graded_compact_stage_compatible Y U hU p q v)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
