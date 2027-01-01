import PD071056PairMiddleComponentsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

abbrev pairLeftLimit (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  pairEndpointLimit Y U V U q (supportPairLeft Y U V)
abbrev pairRightLimit (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :=
  pairEndpointLimit Y U V V q (supportPairRight Y U V)

def pairLimitFst (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairMiddleLimit Y U V q →ₗ[ℚ] pairLeftLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairFst Y U V q) (pairFst_natural Y U V q)
def pairLimitSnd (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairMiddleLimit Y U V q →ₗ[ℚ] pairRightLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairSnd Y U V q) (pairSnd_natural Y U V q)
def pairLimitInl (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairLeftLimit Y U V q →ₗ[ℚ] pairMiddleLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairInl Y U V q) (pairInl_natural Y U V q)
def pairLimitInr (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairRightLimit Y U V q →ₗ[ℚ] pairMiddleLimit Y U V q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit.map (pairInr Y U V q) (pairInr_natural Y U V q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
