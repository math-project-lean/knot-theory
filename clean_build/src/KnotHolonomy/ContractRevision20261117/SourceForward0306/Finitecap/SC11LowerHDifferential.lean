import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11FullDerivativeCommutator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11CartanAlternation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
open ContinuousAlternatingMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {k : ℕ}
theorem lowerH_differential (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : ContDiff ℝ ∞ f) (x : X) (t : ℝ)
    (ha : f (x,-R) = 0) (hb : f (x,R) = 0) :
    fderiv ℝ (lowerH R f) (x,t) =
      insertT.comp (H R (fun s => fderiv ℝ f (x,s)) t) -
      (ContinuousLinearMap.snd ℝ X ℝ).smulRight (J (lowerI R f x) t) := by
  let d := fun s : ℝ => fderiv ℝ f (x,s)
  let Z := H R d t
  let c := J (lowerI R f x) t
  let T := insertT (X:=X) (k:=k)
  have hc : Continuous d := (hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hg : ContDiff ℝ ∞ (fun y => T (f y)) := T.contDiff.comp hf
  have hfd (s : ℝ) : fderiv ℝ (fun y => T (f y)) (x,s) = T.comp (d s) :=
    (T.hasFDerivAt.comp (x,s) (hf.differentiable (by simp) (x,s)).hasFDerivAt).fderiv
  have hD : fderiv ℝ (lowerH R f) (x,t) = T.comp Z - (ContinuousLinearMap.snd ℝ X ℝ).smulRight c := by
    apply ContinuousLinearMap.ext; intro v
    have h := rectH_full_fderiv R (fun y => T (f y)) hg x t (by rw [ha,_root_.map_zero]) (by rw [hb,_root_.map_zero]) v
    have eqfun : (fun s => (fderiv ℝ (fun y => T (f y)) (x,s)) v) = (fun s => T (d s v)) :=
      funext fun s => congrArg (fun z : (X × ℝ) →L[ℝ] FibreForm X k => z v) (hfd s)
    rw [eqfun] at h
    let L := T.comp (ContinuousLinearMap.apply ℝ (FibreForm X (k+1)) v)
    have hm := map_H L R d hc t
    exact h.trans (congrArg (fun z => z - v.2 • c) hm)
  exact hD
#print axioms lowerH_differential
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
