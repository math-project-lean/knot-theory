import PD081057LocalGradedCompact
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_local_graded_compact_of_stage (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (p q : ℕ) (v : (awQChains Y).homology (p+q))
    (K : CompactSupportIndex (TopCat.of U)) (a : SupportStage (TopCat.of U) coeff p K) :
    actualLocalGradedCompactCap Y U hU p q v (compactSupportOf (TopCat.of U) coeff p K a) =
      actualLocalGradedCompactStage Y U hU p q v K a := by
  let : DecidableEq (CompactSupportIndex (TopCat.of U)) := supportIndexDecidableEq (TopCat.of U)
  exact Module.DirectLimit.lift_of (actualLocalGradedCompactStage Y U hU p q v)
    (actual_local_graded_compact_stage_compatible Y U hU p q v) a

theorem actual_local_graded_compact_stage_value (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (p q : ℕ) (v : (awQChains Y).homology (p+q))
    (K : CompactSupportIndex (TopCat.of U)) (a : SupportStage (TopCat.of U) coeff p K) :
    actualLocalGradedCompactStage Y U hU p q v K a =
      (actualLocalGradedSupportClass Y (imageCompactSupport Y U K).val U
        (imageCompactSupport Y U K).property.isClosed hU (imageCompactSupport_subset Y U K) p q
        ((intrinsicCompactExtension Y U hU K p).hom a)).hom v := rfl

theorem actual_local_graded_compact_representative (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (p q : ℕ) (v : (awQChains Y).homology (p+q))
    (K : CompactSupportIndex (TopCat.of U)) (a : SupportStage (TopCat.of U) coeff p K) :
    actualLocalGradedCompactCap Y U hU p q v (compactSupportOf (TopCat.of U) coeff p K a) =
      (actualLocalGradedSupportClass Y (imageCompactSupport Y U K).val U
        (imageCompactSupport Y U K).property.isClosed hU (imageCompactSupport_subset Y U K) p q
        ((intrinsicCompactExtension Y U hU K p).hom a)).hom v :=
  (actual_local_graded_compact_of_stage Y U hU p q v K a).trans
    (actual_local_graded_compact_stage_value Y U hU p q v K a)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
