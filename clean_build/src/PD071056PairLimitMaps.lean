import PD071056PairMVMaps
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev pairMiddleLimit (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) : Type := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit (PairMiddleStage Y U V q) (pairMiddleTransition Y U V q)
abbrev pairInterLimit (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :=
  pairEndpointLimit Y U V (U ∩ V) q (supportPairInter Y U V)
abbrev pairUnionLimit (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  pairEndpointLimit Y U V (U ∪ V) q (supportPairUnion Y U V)

def pairLimitDiagonal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :
    pairInterLimit Y U V q →ₗ[ℚ] pairMiddleLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairDiagonal Y U V q) (pairDiagonal_natural Y U V q)

def pairLimitDifference (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairMiddleLimit Y U V q →ₗ[ℚ] pairUnionLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairDifference Y U V q) (pairDifference_natural Y U V q)

def pairLimitBoundary (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ) :
    pairUnionLimit Y U V q →ₗ[ℚ] pairInterLimit Y U V (q+1) := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairBoundary Y U V q) (pairBoundary_natural Y U V q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
