import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # The actual exterior product rule for a scalar times a one-form -/
noncomputable section
open scoped ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def covectorAsOneForm (a : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a

theorem covectorAsOneForm_differentiableAt (a : V → V →L[ℝ] ℝ) (x : V)
    (ha : DifferentiableAt ℝ a x) : DifferentiableAt ℝ (fun y => covectorAsOneForm (a y)) x :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp x ha

theorem extDeriv_scalar_covector (f : V → ℝ) (a : V → V →L[ℝ] ℝ) (x : V)
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y => f y • covectorAsOneForm (a y)) x =
      realCovectorWedge (fderiv ℝ f x) (a x) + f x • extDeriv (fun y => covectorAsOneForm (a y)) x := by
  have hω := covectorAsOneForm_differentiableAt a x ha
  have hs : DifferentiableAt ℝ (fun y => f y • covectorAsOneForm (a y)) x := by
    convert! hf.smul hω using 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv_apply hs]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    extDeriv_apply hω, realCovectorWedge_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_one, one_smul, neg_smul, zero_add, add_zero]
  change fderiv ℝ (fun y => f y * a y (v 1)) x (v 0) -
      fderiv ℝ (fun y => f y * a y (v 0)) x (v 1) =
    fderiv ℝ f x (v 0) * a x (v 1) - a x (v 0) * fderiv ℝ f x (v 1) +
      f x * (fderiv ℝ (fun y => a y (v 1)) x (v 0) - fderiv ℝ (fun y => a y (v 0)) x (v 1))
  have h0 : DifferentiableAt ℝ (fun y => a y (v 0)) x := ha.clm_apply (differentiableAt_const _)
  have h1 : DifferentiableAt ℝ (fun y => a y (v 1)) x := ha.clm_apply (differentiableAt_const _)
  have hp0 := hf.hasFDerivAt.mul h0.hasFDerivAt
  have hp1 := hf.hasFDerivAt.mul h1.hasFDerivAt
  change HasFDerivAt (fun y => f y * a y (v 0)) _ x at hp0
  change HasFDerivAt (fun y => f y * a y (v 1)) _ x at hp1
  rw [hp1.fderiv, hp0.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
