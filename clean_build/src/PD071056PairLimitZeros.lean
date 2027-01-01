import PD071056PairLimitWitnesses
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem pairLimit_diagonal_difference (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :
    (pairLimitDifference Y U V q).comp (pairLimitDiagonal Y U V q) = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  apply directed_limit_composition_zero (pairInterTransition Y U V q) (pairMiddleTransition Y U V q)
    (pairUnionTransition Y U V q) (pairDiagonal Y U V q) (pairDifference Y U V q)
    (pairDiagonal_natural Y U V q) (pairDifference_natural Y U V q)
  intro p
  exact congrArg (fun f => f.hom) (supportCohomology_diagonal_difference p.1.val.val p.2.val.val q)

theorem pairLimit_difference_boundary (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :
    (pairLimitBoundary Y U V q).comp (pairLimitDifference Y U V q) = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  apply directed_limit_composition_zero (pairMiddleTransition Y U V q) (pairUnionTransition Y U V q)
    (pairInterTransition Y U V (q+1)) (pairDifference Y U V q) (pairBoundary Y U V q)
    (pairDifference_natural Y U V q) (pairBoundary_natural Y U V q)
  intro p
  exact congrArg (fun f => f.hom) (supportDifference_boundary_zero p.1.val.val p.2.val.val
    p.1.val.property.isClosed p.2.val.property.isClosed q)

theorem pairLimit_boundary_diagonal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :
    (pairLimitDiagonal Y U V (q+1)).comp (pairLimitBoundary Y U V q) = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  apply directed_limit_composition_zero (pairUnionTransition Y U V q) (pairInterTransition Y U V (q+1))
    (pairMiddleTransition Y U V (q+1)) (pairBoundary Y U V q) (pairDiagonal Y U V (q+1))
    (pairBoundary_natural Y U V q) (pairDiagonal_natural Y U V (q+1))
  intro p
  exact congrArg (fun f => f.hom) (supportBoundary_diagonal_zero p.1.val.val p.2.val.val
    p.1.val.property.isClosed p.2.val.property.isClosed q)

theorem pairLimit_zero_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (z : pairInterLimit Y U V 0) (hz : pairLimitDiagonal Y U V 0 z = 0) : z = 0 := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  apply directed_limit_mono_kernel (pairInterTransition Y U V 0) (pairMiddleTransition Y U V 0)
    (pairDiagonal Y U V 0) (pairDiagonal_natural Y U V 0) _ z hz
  intro p
  let := supportCohomologyDiagonal_zero_mono p.1.val.val p.2.val.val
    p.1.val.property.isClosed p.2.val.property.isClosed
  exact (ModuleCat.mono_iff_injective _).mp inferInstance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
