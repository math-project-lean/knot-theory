import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Inverting a genuine parallel frame yields the exact coefficient law
needed by all-slot covariant pullback. Only ordinary differentiation of
the two actual inverse identities is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalParallelInverse
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem inverse_coefficient
    (F : E→V→L[ℝ]W) (G : E→W→L[ℝ]V)
    (A : E→E→L[ℝ]W→L[ℝ]W) (z : E)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (hleft : ∀ᶠ y in 𝓝 z, ∀a : V,G y (F y a)=a)
    (hright : ∀b : W,F z (G z b)=b)
    (hparallel : ∀v : E,∀a : V,
      fderiv ℝ (fun y=>F y a) z v+A z v (F z a)=0)
    (v : E) (b : W) :
    fderiv ℝ G z v b=G z (A z v b) := by
  let a := G z b
  have hFa := hF.hasFDerivAt.clm_apply (hasFDerivAt_const a z)
  have hprod := hG.hasFDerivAt.clm_apply hFa
  have he : (fun y=>G y (F y a))=ᶠ[𝓝 z] (fun _=>a) := by
    filter_upwards [hleft] with y hy
    exact hy a
  have hd : G z (fderiv ℝ (fun y=>F y a) z v)+fderiv ℝ G z v (F z a)=0 := by
    have hd0 := congrArg (fun L : E→L[ℝ]V=>L v)
      (hprod.fderiv.symm.trans (he.fderiv_eq.trans (hasFDerivAt_const a z).fderiv))
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,map_zero,
      zero_add,hFa.fderiv] using hd0
  have hp := hparallel v a
  rw [hright] at hd hp
  have hdf : fderiv ℝ (fun y=>F y a) z v= -(A z v b) := eq_neg_of_add_eq_zero_left hp
  rw [hdf,map_neg] at hd
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using hd)

#print axioms inverse_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalParallelInverse
