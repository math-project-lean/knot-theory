import PD071056PairMiddleEquivV3
import PD071056PairLimitZeros
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

abbrev OpenCompactH (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :=
  compactSupportCohomology (TopCat.of U) coeff q

def openMVDiagonal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    OpenCompactH Y (U ∩ V) q →ₗ[ℚ] (OpenCompactH Y U q × OpenCompactH Y V q) :=
  (pairMiddleIntrinsicEquiv Y U V hU hV q).toLinearMap.comp
    ((pairLimitDiagonal Y U V q).comp (pairInterIntrinsicEquiv Y U V hU hV q).symm.toLinearMap)

def openMVDifference (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    (OpenCompactH Y U q × OpenCompactH Y V q) →ₗ[ℚ] OpenCompactH Y (U ∪ V) q :=
  (pairUnionIntrinsicEquiv Y U V hU hV q).toLinearMap.comp
    ((pairLimitDifference Y U V q).comp (pairMiddleIntrinsicEquiv Y U V hU hV q).symm.toLinearMap)

def openMVBoundary (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    OpenCompactH Y (U ∪ V) q →ₗ[ℚ] OpenCompactH Y (U ∩ V) (q+1) :=
  (pairInterIntrinsicEquiv Y U V hU hV (q+1)).toLinearMap.comp
    ((pairLimitBoundary Y U V q).comp (pairUnionIntrinsicEquiv Y U V hU hV q).symm.toLinearMap)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
