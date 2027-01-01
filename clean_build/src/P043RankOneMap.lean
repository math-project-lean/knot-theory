import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 100000
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RankOneMap
variable {E V W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def map (L : V→L[ℝ]W) (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1=>E) V) : E→L[ℝ]W :=
  (L.comp (continuousMultilinearCurryFin1 ℝ E V T)).copy
    (fun v => L (T (fun _ => v))) (by
      funext v
      rw [ContinuousLinearMap.comp_apply,continuousMultilinearCurryFin1_apply]
      apply congrArg (fun u : Fin 1→E => L (T u))
      funext j
      fin_cases j
      rfl)

theorem apply (L : V→L[ℝ]W) (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1=>E) V) (v : E) :
    map L T v=L (T (fun _=>v)) := rfl

theorem smoothOn (L : V→L[ℝ]W)
    (T : X→ContinuousMultilinearMap ℝ (fun _ : Fin 1=>E) V) (U : Set X)
    (hT : ContDiffOn ℝ ∞ T U) : ContDiffOn ℝ ∞ (fun z=>map L (T z)) U := by
  have he : (fun z=>map L (T z)) =
      (fun z=>L.comp (continuousMultilinearCurryFin1 ℝ E V (T z))) := by
    funext z
    exact ContinuousLinearMap.copy_eq _ _ _
  rw [he]
  exact contDiffOn_const.clm_comp
    ((continuousMultilinearCurryFin1 ℝ E V).contDiff.comp_contDiffOn hT)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RankOneMap
