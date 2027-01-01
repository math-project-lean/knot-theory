import Mathlib.Analysis.Calculus.FDeriv.Mul


/-! The inverse of an actual frame satisfying the coefficient law is
parallel. Differentiating its genuine inverse identity gives every
directional slot, without imposing a connection identity as a new
geometric assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoefficientInverse
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem inverse_parallel
    (F : E→W→L[ℝ]V) (G : E→V→L[ℝ]W)
    (A : E→E→L[ℝ]W→L[ℝ]W) (z : E)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (hleft : ∀a : W,G z (F z a)=a)
    (hright : ∀ᶠ y in 𝓝 z, ∀b : V,F y (G y b)=b)
    (hcoefficient : ∀v : E,∀a : W,fderiv ℝ F z v a=F z (A z v a))
    (v : E) (b : V) :
    fderiv ℝ (fun y=>G y b) z v+A z v (G z b)=0 := by
  have hGb := hG.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  have hprod := hF.hasFDerivAt.clm_apply hGb
  have he : (fun y=>F y (G y b))=ᶠ[𝓝 z] (fun _=>b) := by
    filter_upwards [hright] with y hy
    exact hy b
  have hd : F z (fderiv ℝ (fun y=>G y b) z v)+fderiv ℝ F z v (G z b)=0 := by
    have hd0 := congrArg (fun L : E→L[ℝ]V=>L v)
      (hprod.fderiv.symm.trans (he.fderiv_eq.trans (hasFDerivAt_const b z).fderiv))
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,map_zero,
      zero_add,hGb.fderiv] using hd0
  rw [hcoefficient] at hd
  have hinj : Function.Injective (F z) := by
    intro a c hac
    have H := congrArg (G z) hac
    simpa only [hleft] using H
  apply hinj
  simpa only [map_add,map_zero] using hd


theorem inverse_parallel_clm
    (F : E→W→L[ℝ]V) (G : E→V→L[ℝ]W)
    (A : E→E→L[ℝ]W→L[ℝ]W) (z : E)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (hleft : ∀a : W,G z (F z a)=a)
    (hright : ∀ᶠ y in 𝓝 z,∀b : V,F y (G y b)=b)
    (hcoefficient : ∀v : E,∀a : W,fderiv ℝ F z v a=F z (A z v a))
    (v : E) (b : V) :
    fderiv ℝ G z v b+A z v (G z b)=0 := by
  have H := inverse_parallel F G A z hF hG hleft hright hcoefficient v b
  have he := hG.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  have hd := congrArg (fun L : E→L[ℝ]W=>L v) he.fderiv
  have hread : fderiv ℝ (fun y=>G y b) z v=fderiv ℝ G z v b := by
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] using hd
  rwa [hread] at H

#print axioms inverse_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoefficientInverse
