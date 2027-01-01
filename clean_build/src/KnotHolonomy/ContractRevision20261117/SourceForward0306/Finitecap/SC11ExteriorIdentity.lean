import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11LowerHDifferential
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
open ContinuousAlternatingMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {k : ℕ}
abbrev altL (n : ℕ) := ContinuousAlternatingMap.alternatizeUncurryFinCLM (𝕜:=ℝ) (n:=n) (E:=X × ℝ) (F:=ℂ)
theorem lowerH_ext (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ) :
    lowerH R (extDeriv f) (x,t) = insertT (altL (X:=X) (k+1) (H R (fun s => fderiv ℝ f (x,s)) t)) := by
  let L := (insertT (X:=X) (k:=k+1)).comp (altL (X:=X) (k+1))
  have hc : Continuous (fun s : ℝ => fderiv ℝ f (x,s)) := (hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  let d := fun s : ℝ => fderiv ℝ f (x,s)
  have h := map_H (E := (X × ℝ) →L[ℝ] FibreForm X (k+1)) (F := FibreForm X (k+1)) L R d hc t
  exact h
theorem correction_as_J (g : X → FibreForm X k) (x : X) (t : ℝ) :
    altL (X:=X) k ((ContinuousLinearMap.snd ℝ X ℝ).smulRight (J (g x) t)) = raiseJ g (x,t) := by
  have hscale : (ContinuousLinearMap.snd ℝ X ℝ).smulRight (J (g x) t) = kernel t • (ContinuousLinearMap.snd ℝ X ℝ).smulRight (g x) := by
    apply ContinuousLinearMap.ext; intro v
    exact smul_comm v.2 (kernel t) (g x)
  rw [hscale,_root_.map_smul]
  rfl
theorem Hdiff_at_vertical (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ)
    (ha : f (x,-R) = 0) (hb : f (x,R) = 0) :
    (H R (fun s => fderiv ℝ f (x,s)) t) (0,1) = f (x,t) := by
  have hc : Continuous (fun s : ℝ => fderiv ℝ f (x,s)) := (hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hm := map_H (E := (X × ℝ) →L[ℝ] FibreForm X (k+1)) (F := FibreForm X (k+1)) (ContinuousLinearMap.apply ℝ (FibreForm X (k+1)) ((0,1) : X × ℝ)) R (fun s : ℝ => fderiv ℝ f (x,s)) hc t
  exact hm.symm.trans (H_fderiv_vertical R f hf x ha hb t)
theorem ext_homotopy (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ)
    (ha : f (x,-R) = 0) (hb : f (x,R) = 0) :
    extDeriv (lowerH R f) (x,t) + lowerH R (extDeriv f) (x,t) = f (x,t) - raiseJ (lowerI R f) (x,t) := by
  let Z := H R (fun s => fderiv ℝ f (x,s)) t
  have h1 : extDeriv (lowerH R f) (x,t) = altL (X:=X) k (insertT.comp Z) - raiseJ (lowerI R f) (x,t) := by
    change altL (X:=X) k (fderiv ℝ (lowerH R f) (x,t)) = _
    rw [lowerH_differential R f hf x t ha hb,_root_.map_sub,correction_as_J]
  have hc := cartan_algebra Z
  have hv := Hdiff_at_vertical R f hf x t ha hb
  rw [h1,lowerH_ext R f hf x t,sub_add_eq_add_sub]
  exact congrArg (fun w => w - raiseJ (lowerI R f) (x,t)) (hc.trans hv)
#print axioms ext_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
