import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1029
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bilinear1029Algebraic (L:E→L[ℝ]E) :=
 (ContinuousLinearMap.compL ℝ E (E→L[ℝ]ℝ) (E→L[ℝ]ℝ) ((ContinuousLinearMap.compL ℝ E E ℝ).flip L)).comp
   ((ContinuousLinearMap.compL ℝ E E (E→L[ℝ]ℝ)).flip L)

theorem bilinear1029Algebraic_apply (L:E→L[ℝ]E) (M:E→L[ℝ]E→L[ℝ]ℝ) (u v:E) :
 bilinear1029Algebraic L M u v=M (L u) (L v) :=rfl


theorem bilinear1029_bound (L:E→L[ℝ]E) (M:E→L[ℝ]E→L[ℝ]ℝ) :
 ‖bilinear1029Algebraic L M‖ ≤ (‖L‖*‖L‖)*‖M‖ :=by
 apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
 intro u
 apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
 intro v
 rw [bilinear1029Algebraic_apply]
 calc
  ‖M (L u) (L v)‖ ≤ ‖M (L u)‖ * ‖L v‖ := (M (L u)).le_opNorm (L v)
  _ ≤ (‖M‖*‖L u‖)*‖L v‖ := mul_le_mul_of_nonneg_right (M.le_opNorm (L u)) (norm_nonneg _)
  _ ≤ (‖M‖*(‖L‖*‖u‖))*(‖L‖*‖v‖) :=
   mul_le_mul (mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg M)) (L.le_opNorm v)
    (norm_nonneg _) (by positivity)
  _ = ((‖L‖*‖L‖)*‖M‖*‖u‖)*‖v‖ := by ring

/-- Norm-topology bundling is proved by the operator-norm estimate, not inferred
from the unrelated general pointwise CLM topology. -/
def bilinear1029Pullback (L:E→L[ℝ]E) :
 let B:=E→L[ℝ]E→L[ℝ]ℝ
 let N:NormedAddCommGroup B:=inferInstance
 let V:NormedSpace ℝ B:=inferInstance
 @ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ)
   B N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
     N.toAddCommGroup.toAddCommMonoid
   B N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
     N.toAddCommGroup.toAddCommMonoid V.toModule V.toModule :=by
 let B:=E→L[ℝ]E→L[ℝ]ℝ
 let N:NormedAddCommGroup B:=inferInstance
 let V:NormedSpace ℝ B:=inferInstance
 letI : SeminormedAddCommGroup B:=N.toSeminormedAddCommGroup
 letI : Module ℝ B:=V.toModule
 exact (bilinear1029Algebraic L).toLinearMap.mkContinuous (‖L‖*‖L‖) (bilinear1029_bound L)

theorem bilinear1029Pullback_apply (L:E→L[ℝ]E) (M:E→L[ℝ]E→L[ℝ]ℝ) (u v:E) :
 bilinear1029Pullback L M u v=M (L u) (L v) :=rfl

theorem bilinear1029Pullback_smooth (r:E≃L[ℝ]E) (g:E→E→L[ℝ]E→L[ℝ]ℝ)
 (hg:ContDiff ℝ ∞ g) :
 ContDiff ℝ ∞ (fun z=>bilinear1029Pullback r.toContinuousLinearMap (g (r z))) :=by
 have hp : ContDiff ℝ ∞ (fun M:E→L[ℝ]E→L[ℝ]ℝ=>bilinear1029Pullback r.toContinuousLinearMap M) :=
  (ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E→L[ℝ]E→L[ℝ]ℝ) (F:=E→L[ℝ]E→L[ℝ]ℝ)
   (bilinear1029Pullback r.toContinuousLinearMap))
 exact hp.comp (hg.comp r.contDiff)
#print axioms bilinear1029Pullback_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1029
