import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11DirectionalFormula
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11FibrewiseChainRules
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem rectH_full_fderiv (R : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ)
    (ha : f (x,-R) = 0) (hb : f (x,R) = 0) (v : X × ℝ) :
    fderiv ℝ (rectH R f) (x,t) v =
      H R (fun s => fderiv ℝ f (x,s) v) t - v.2 • J (rectI R f x) t := by
  rw [rectH_fderiv R f hf x t v]
  have hv : v = (v.1,0) + v.2 • ((0,1) : X × ℝ) := by ext <;> simp
  have he (s : ℝ) : fderiv ℝ f (x,s) v = dx f v.1 (x,s) + v.2 • fderiv ℝ f (x,s) (0,1) := by
    conv_lhs => rw [hv,map_add,map_smul]
    rfl
  have hc (w : X × ℝ) : Continuous (fun s : ℝ => fderiv ℝ f (x,s) w) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  simp_rw [he]
  rw [H_add R (fun s => dx f v.1 (x,s)) (fun s => v.2 • fderiv ℝ f (x,s) (0,1)) (hc (v.1,0)) (continuous_const.smul (hc (0,1))) t,H_smul R _ _ (hc (0,1)),H_fderiv_vertical R f hf x ha hb t,smul_sub]
  change _ + (_ - _) = (_ + _) - _
  unfold rectH; abel
#print axioms rectH_full_fderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
