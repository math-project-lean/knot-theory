import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11ActualRectangularPrimitive
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem H_deriv (R : ℝ) (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (ha : f (-R) = 0) (hb : f R = 0) (t : ℝ) : H R (deriv f) t = f t := by
  have hd := hf.differentiable (by simp)
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have ftc (b : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := b)
    (fun x _ => (hd x).hasDerivAt) (hc.intervalIntegrable (-R) b)
  simp only [H,I,ftc,ha,hb,sub_zero,smul_zero]
theorem H_zero_trace_compact_primitive (R : ℝ) (hR : epsilon ≤ R) (f : ℝ → E) (hf : Continuous f)
    (hs : Function.support f ⊆ Icc (-R) R) (hI : I R f = 0) :
    Function.support (H R f) ⊆ Icc (-R) R ∧ ∀ t, HasDerivAt (H R f) (f t) t := by
  refine ⟨H_support R hR f hf hs,?_⟩
  intro t
  simpa [hI,J] using H_hasDerivAt R f hf t
#print axioms H_deriv
#print axioms H_zero_trace_compact_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
