import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem rectH_fderiv (R : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ) (v : X × ℝ) :
    fderiv ℝ (rectH R f) (x,t) v = rectH R (dx f v.1) (x,t) + v.2 • (f (x,t) - J (rectI R f x) t) := by
  let D := fderiv ℝ (rectH R f) (x,t)
  have h := ((rectH_smooth R f hf).differentiable (by simp) (x,t)).hasFDerivAt
  have hor : HasDerivAt (fun r : ℝ => (x+r • v.1,t)) (v.1,0) 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const ((v.1,0) : X × ℝ)).const_add (x,t)
    convert hh using 1 <;> (first | rfl | simp | (funext r; ext <;> simp))
  have h0 : (x+(0:ℝ) • v.1,t) = (x,t) := by simp
  have hhor : D (v.1,0) = rectH R (dx f v.1) (x,t) := by
    have h' : HasFDerivAt (rectH R f) D (x+(0:ℝ) • v.1,t) := by simpa using h
    have hp : HasDerivAt (fun r : ℝ => rectH R f (x+r • v.1,t)) (D (v.1,0)) 0 := HasFDerivAt.comp_hasDerivAt (l := rectH R f) (f := fun r : ℝ => (x+r • v.1,t)) 0 h' hor
    exact hp.unique (horizontal_H R t f hf x v.1)
  have vert : HasDerivAt (fun r : ℝ => (x,r)) (0,1) t := by
    simpa using ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt
  have hvert : D (0,1) = f (x,t) - J (rectI R f x) t :=
    (h.comp_hasDerivAt t vert).unique (H_hasDerivAt R _ (hf.continuous.comp (continuous_const.prodMk continuous_id)) t)
  change D v = _
  have he : v = (v.1,0) + v.2 • ((0,1) : X × ℝ) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,hhor,hvert]
#print axioms rectH_fderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
