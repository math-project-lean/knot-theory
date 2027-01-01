import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11RectangleAndEvaluation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11ClosedPrimitive
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem H_add (R : ℝ) (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    H R (fun z => f z + g z) t = H R f t + H R g t := by
  simp only [H,I,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),smul_add]
  abel
theorem H_smul (R : ℝ) (c : ℝ) (f : ℝ → E) (hf : Continuous f) (t : ℝ) :
    H R (fun z => c • f z) t = c • H R f t :=
  map_H (c • ContinuousLinearMap.id ℝ E) R f hf t
theorem H_fderiv_vertical (R : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) (x : X)
    (ha : f (x,-R) = 0) (hb : f (x,R) = 0) (t : ℝ) :
    H R (fun s => fderiv ℝ f (x,s) (0,1)) t = f (x,t) := by
  let V := fun s : ℝ => (x,s)
  have hv (s : ℝ) : HasDerivAt V (0,1) s := by
    simpa [V] using ((hasFDerivAt_const x s).prodMk (hasFDerivAt_id s)).hasDerivAt
  have hh (s : ℝ) : HasDerivAt (fun y => f (x,y)) ((fderiv ℝ f (x,s)) (0,1)) s := ((hf.differentiable (by simp) (x,s)).hasFDerivAt).comp_hasDerivAt s (hv s)
  have he : (fun s => fderiv ℝ f (x,s) (0,1)) = deriv (fun y : ℝ => f (x,y)) := funext fun s => (hh s).deriv.symm
  rw [he]
  exact H_deriv R _ (hf.comp (contDiff_const.prodMk contDiff_id)) ha hb t
#print axioms H_fderiv_vertical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
