import Outgoing1030FullTensorV2
import Bilinear1029PullbackV7
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1031
open GG08Reentry1029
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def reframe1031Tensor (r:E≃L[ℝ]E) (g:E→E→L[ℝ]E→L[ℝ]ℝ) : E→E→L[ℝ]E→L[ℝ]ℝ :=
 fun z=>bilinear1029Pullback r.toContinuousLinearMap (g (r z))

theorem reframe1031_apply (r:E≃L[ℝ]E) (g:E→E→L[ℝ]E→L[ℝ]ℝ) (z u v:E) :
 reframe1031Tensor r g z u v=g (r z) (r u) (r v) :=rfl

theorem reframe1031_smoothOn (r:E≃L[ℝ]E) (g:E→E→L[ℝ]E→L[ℝ]ℝ) (U V:Set E)
 (hg:ContDiffOn ℝ ∞ g V) (sub:MapsTo r U V) :
 ContDiffOn ℝ ∞ (reframe1031Tensor r g) U :=by
 have hp : ContDiff ℝ ∞ (fun M:E→L[ℝ]E→L[ℝ]ℝ=>bilinear1029Pullback r.toContinuousLinearMap M) :=
  ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E→L[ℝ]E→L[ℝ]ℝ) (F:=E→L[ℝ]E→L[ℝ]ℝ)
    (bilinear1029Pullback r.toContinuousLinearMap)
 exact hp.comp_contDiffOn (hg.comp r.contDiff.contDiffOn sub)
#print axioms reframe1031_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1031
