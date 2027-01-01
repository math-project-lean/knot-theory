import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialInclusion : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E

def spatialComponent (k : ℕ) (a : (ℝ × E) [⋀^Fin k]→L[ℝ] F) : E [⋀^Fin k]→L[ℝ] F :=
  a.compContinuousLinearMap spatialInclusion

def timeComponent (k : ℕ) (a : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) :
    E [⋀^Fin k]→L[ℝ] F :=
  (a.curryLeft (1, 0)).compContinuousLinearMap spatialInclusion

@[simp] theorem spatialComponent_apply (k : ℕ) (a : (ℝ × E) [⋀^Fin k]→L[ℝ] F)
    (v : Fin k → E) : spatialComponent k a v = a (fun i => (0, v i)) := rfl

@[simp] theorem timeComponent_apply (k : ℕ) (a : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F)
    (v : Fin k → E) :
    timeComponent k a v = a (Matrix.vecCons (1, 0) (fun i => (0, v i))) := rfl

def timeComponentCLM (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F :=
  (compContinuousLinearMapCLM spatialInclusion).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin k]→L[ℝ] F) (1, 0)).comp
      (curryLeftLI (n := k)).toContinuousLinearMap)

@[simp] theorem timeComponentCLM_apply (k : ℕ)
    (a : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) :
    timeComponentCLM k a = timeComponent k a := rfl

omit [NormedSpace ℝ E] in
theorem removeNth_timeVector {k : ℕ} (v : Fin (k + 1) → E) (i : Fin (k + 1)) :
    i.succ.removeNth (Matrix.vecCons (1, 0) (fun j => ((0 : ℝ), v j))) =
      Matrix.vecCons (1, 0) (fun j => ((0 : ℝ), i.removeNth v j)) := by
  exact Fin.cons_comp_succ_succAbove (1, 0) (fun j => ((0 : ℝ), v j)) i

theorem timeComponent_alternatize (k : ℕ)
    (A : (ℝ × E) →L[ℝ] (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) :
    timeComponent (k + 1) (alternatizeUncurryFin A) +
      alternatizeUncurryFin ((timeComponentCLM k).comp (A.comp spatialInclusion)) =
        spatialComponent (k + 1) (A (1, 0)) := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, timeComponent_apply,
    spatialComponent_apply, alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_succ]
  simp [removeNth_timeVector, timeComponentCLM, spatialInclusion, pow_succ,
    Function.comp_def, Finset.sum_neg_distrib]

#print axioms timeComponent_alternatize

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
