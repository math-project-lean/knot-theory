import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseSmoothness
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem H_zero (R t : ℝ) : H R (fun _ => (0:E)) t = 0 := by simp [H,I]
theorem rectH_support (K : Set X) (R : ℝ) (hR : epsilon ≤ R) (f : X × ℝ → E) (hf : Continuous f)
    (hs : Function.support f ⊆ K ×ˢ Icc (-R) R) : Function.support (rectH R f) ⊆ K ×ˢ Icc (-R) R := by
  intro ⟨x,t⟩ h
  have h1 : x ∈ K := by
    by_contra hx
    have hz : (fun u => f (x,u)) = fun _ => 0 := by
      funext u; by_contra hu; exact hx (hs (show (x,u) ∈ Function.support f from hu)).1
    exact h (by simpa only [rectH,hz] using H_zero (E:=E) R t)
  exact ⟨h1,H_support R hR _ (hf.comp (continuous_const.prodMk continuous_id)) (fun u hu => (hs (show (x,u) ∈ Function.support f from hu)).2) h⟩
theorem map_I (L : E →L[ℝ] F) (R : ℝ) (f : ℝ → E) (hf : Continuous f) :
    I R (fun t => L (f t)) = L (I R f) := by
  exact L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
theorem map_H (L : E →L[ℝ] F) (R : ℝ) (f : ℝ → E) (hf : Continuous f) (t : ℝ) :
    H R (fun s => L (f s)) t = L (H R f t) := by
  rw [H,H,map_sub,map_smul,map_I L R f hf,L.intervalIntegral_comp_comm (hf.intervalIntegrable (-R) t)]
#print axioms rectH_support
#print axioms map_H
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
