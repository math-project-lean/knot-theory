import PD071056PairMiddleLimitIdentitiesV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def pairMiddleProductEquiv (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    pairMiddleLimit Y U V q ≃ₗ[ℚ] (pairLeftLimit Y U V q × pairRightLimit Y U V q) where
  toLinearMap := (pairLimitFst Y U V q).prod (pairLimitSnd Y U V q)
  invFun z := pairLimitInl Y U V q z.1 + pairLimitInr Y U V q z.2
  left_inv := pairLimit_total Y U V q
  right_inv := by
    intro z
    apply Prod.ext
    · change pairLimitFst Y U V q (pairLimitInl Y U V q z.1 + pairLimitInr Y U V q z.2) = z.1
      rw [map_add,pairLimit_fst_inl,pairLimit_fst_inr,add_zero]
    · change pairLimitSnd Y U V q (pairLimitInl Y U V q z.1 + pairLimitInr Y U V q z.2) = z.2
      rw [map_add,pairLimit_snd_inl,pairLimit_snd_inr,zero_add]

def pairMiddleIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    pairMiddleLimit Y U V q ≃ₗ[ℚ]
      (compactSupportCohomology (TopCat.of U) coeff q × compactSupportCohomology (TopCat.of V) coeff q) :=
  (pairMiddleProductEquiv Y U V q).trans
    ((pairLeftIntrinsicEquiv Y U V hU q).prodCongr (pairRightIntrinsicEquiv Y U V hV q))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
