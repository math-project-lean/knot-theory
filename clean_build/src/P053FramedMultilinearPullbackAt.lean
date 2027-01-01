import P053FramedMultilinearPullback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function
open scoped Topology ContDiff
namespace P053.FramedMultilinearPullback
universe u v w t
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smoothAt (q : ℕ) (T : X → W →L[ℝ] V) (J : X → E →L[ℝ] E)
    (a : X → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) (z : X)
    (hT : ContDiffAt ℝ ∞ T z) (hJ : ContDiffAt ℝ ∞ J z)
    (ha : ContDiffAt ℝ ∞ a z) : ContDiffAt ℝ ∞ (value q T J a) z := by
  have hslots := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => E) (fun _ : Fin q => E) W).contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr (fun _ => hJ))
  let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q => E) W V
  exact (Q.contDiff.contDiffAt.comp z hT).clm_apply (hslots.clm_apply ha)

#print axioms smoothAt
end P053.FramedMultilinearPullback
