import PD071056PairLimitMaps
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

/-- Every actual middle kernel class lifts after one finite compact-pair enlargement. -/
theorem pairLimit_middle_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (z : pairMiddleLimit Y U V q) (hz : pairLimitDifference Y U V q z = 0) :
    ∃ w : pairInterLimit Y U V q, pairLimitDiagonal Y U V q w = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact directed_limit_kernel_witness (pairInterTransition Y U V q) (pairMiddleTransition Y U V q)
    (pairUnionTransition Y U V q) (pairDiagonal Y U V q) (pairDifference Y U V q)
    (pairDiagonal_natural Y U V q) (pairDifference_natural Y U V q)
    (fun p => signedSupport_middle_kernel_witness p.1.val.val p.2.val.val
      p.1.val.property.isClosed p.2.val.property.isClosed q) z hz

theorem pairLimit_union_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (z : pairUnionLimit Y U V q) (hz : pairLimitBoundary Y U V q z = 0) :
    ∃ w : pairMiddleLimit Y U V q, pairLimitDifference Y U V q w = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact directed_limit_kernel_witness (pairMiddleTransition Y U V q) (pairUnionTransition Y U V q)
    (pairInterTransition Y U V (q+1)) (pairDifference Y U V q) (pairBoundary Y U V q)
    (pairDifference_natural Y U V q) (pairBoundary_natural Y U V q)
    (fun p => signedSupport_union_kernel_witness p.1.val.val p.2.val.val
      p.1.val.property.isClosed p.2.val.property.isClosed q) z hz

theorem pairLimit_inter_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
    (z : pairInterLimit Y U V (q+1)) (hz : pairLimitDiagonal Y U V (q+1) z = 0) :
    ∃ w : pairUnionLimit Y U V q, pairLimitBoundary Y U V q w = z := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact directed_limit_kernel_witness (pairUnionTransition Y U V q) (pairInterTransition Y U V (q+1))
    (pairMiddleTransition Y U V (q+1)) (pairBoundary Y U V q) (pairDiagonal Y U V (q+1))
    (pairBoundary_natural Y U V q) (pairDiagonal_natural Y U V (q+1))
    (fun p => signedSupport_intersection_kernel_witness p.1.val.val p.2.val.val
      p.1.val.property.isClosed p.2.val.property.isClosed q) z hz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
