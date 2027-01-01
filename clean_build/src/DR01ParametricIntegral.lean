import TauCeti.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Parameter integration needed by DR01

These results use the project's pinned TauCeti and Mathlib declarations.  In
particular, differentiation under the integral is a proved theorem, never a
hypothesis.  The hypotheses below are ambient `ContDiff` hypotheses: this file
does not by itself establish the boundary-chart `ContDiffOn` case required by
the actual SC01 relative complex, and does not assert completion of DR01.

The time integral is oriented from 0 to 1.  The actual GC12 homotopy runs from
the identity to a boundary point, so the DR01 contraction uses its negative.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set MeasureTheory ContinuousAlternatingMap
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual oriented Bochner integral, without a formal antiderivative. -/
def timeIntegral (h : E → ℝ → F) (x : E) : F := ∫ t in (0 : ℝ)..1, h x t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem timeIntegral_eq_setIntegral (h : E → ℝ → F) (x : E) :
    timeIntegral h x = ∫ t in Icc (0 : ℝ) 1, h x t := by
  rw [timeIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

/-- All finite smoothness orders and infinity follow from the pinned integral
smoothness theorem.  No derivative/integral identity is assumed. -/
theorem contDiff_timeIntegral [CompleteSpace F] (n : ℕ∞) (h : E → ℝ → F)
    (hh : ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry h)) :
    ContDiff ℝ (n : WithTop ℕ∞) (timeIntegral h) := by
  change ContDiff ℝ (n : WithTop ℕ∞) (fun x => timeIntegral h x)
  simp_rw [timeIntegral_eq_setIntegral]
  exact contDiff_integral_Icc_of_contDiff n h hh

/-- The derivative in the spatial variable, before integration. -/
def spatialDerivative (h : E → ℝ → F) (x : E) (t : ℝ) : E →L[ℝ] F :=
  (fderiv ℝ (Function.uncurry h) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem hasFDerivAt_timeIntegral (h : E → ℝ → F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) :
    HasFDerivAt (timeIntegral h) (timeIntegral (spatialDerivative h) x) x := by
  change HasFDerivAt (fun y => timeIntegral h y)
    (timeIntegral (spatialDerivative h) x) x
  simp_rw [timeIntegral_eq_setIntegral]
  simpa only [spatialDerivative] using hasFDerivAt_integral_Icc_of_contDiff h hh x

theorem spatialDerivative_eq (h : E → ℝ → F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) (t : ℝ) :
    spatialDerivative h x t = fderiv ℝ (fun y => h y t) x := by
  exact (((hh.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x
    (hasFDerivAt_prodMk_left x t)).fderiv.symm

theorem continuous_spatialDerivative (h : E → ℝ → F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) :
    Continuous (spatialDerivative h x) := by
  exact ((hh.continuous_fderiv (by norm_num)).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem intervalIntegrable_spatialDerivative (h : E → ℝ → F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) :
    IntervalIntegrable (spatialDerivative h x) volume 0 1 :=
  (continuous_spatialDerivative h hh x).intervalIntegrable 0 1

theorem fderiv_timeIntegral (h : E → ℝ → F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) :
    fderiv ℝ (timeIntegral h) x = timeIntegral (spatialDerivative h) x :=
  (hasFDerivAt_timeIntegral h hh x).fderiv

/-- Exterior differentiation commutes with the genuine parameter integral.
This is proved from the Fréchet derivative theorem and continuity/linearity of
alternation, for every degree including degree zero. -/
theorem extDeriv_timeIntegral [CompleteSpace F] {k : ℕ}
    (h : E → ℝ → E [⋀^Fin k]→L[ℝ] F)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) :
    extDeriv (timeIntegral h) x =
      timeIntegral (fun y t => extDeriv (fun z => h z t) y) x := by
  rw [extDeriv, fderiv_timeIntegral h hh x]
  change (alternatizeUncurryFinCLM ℝ E F)
      (∫ t in (0 : ℝ)..1, spatialDerivative h x t) =
    ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (fderiv ℝ (fun z => h z t) x)
  rw [← (alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm
    (intervalIntegrable_spatialDerivative h hh x)]
  congr 1
  funext t
  rw [alternatizeUncurryFinCLM_apply, spatialDerivative_eq h hh x t]

#print axioms contDiff_timeIntegral
#print axioms hasFDerivAt_timeIntegral
#print axioms extDeriv_timeIntegral

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01.Analytic
