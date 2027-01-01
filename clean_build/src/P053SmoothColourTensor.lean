import P053FramedMultilinearPullbackAt

/-! Smooth composition of a moving colour map with a multilinear field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 80000
open scoped ContDiff
namespace P053.SmoothColourTensor
universe u v w t
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smoothAt {q : ℕ} (C : X → W →L[ℝ] V)
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) (z : X)
    (hC : ContDiffAt ℝ ∞ C z) (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (fun y => (C y).compContinuousMultilinearMap (a y)) z := by
  let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => E) W V
  change ContDiffAt ℝ ∞ (fun y => Q (C y) (a y)) z
  exact (Q.contDiff.contDiffAt.comp z hC).clm_apply ha

#print axioms smoothAt
end P053.SmoothColourTensor
