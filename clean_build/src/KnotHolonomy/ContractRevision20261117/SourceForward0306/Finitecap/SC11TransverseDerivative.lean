import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseSmoothness
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def dx (f : X × ℝ → E) (v : X) (p : X × ℝ) := (fderiv ℝ f p) (v,0)
theorem horizontal_interval (a b : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) (x v : X) :
    HasDerivAt (fun r : ℝ => ∫ t in a..b, f (x+r • v,t)) (∫ t in a..b, dx f v (x,t)) 0 := by
  let G := fun z : ℝ × ℝ => f (x + z.1 • v,z.2)
  have hg : ContDiff ℝ ∞ G := hf.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G:=G) isOpen_univ
    (hg.of_le (by simp)).contDiffOn (x₀:=0) (a:=a) (b:=b) (subset_univ _)).2
  have he (t : ℝ) : (fderiv ℝ G (0,t)) (1,0) = dx f v (x,t) := by
    let P := fun z : ℝ × ℝ => (x+z.1 • v,z.2)
    have hh : HasFDerivAt P _ ((0:ℝ),t) := (hasFDerivAt_const x ((0:ℝ),t) |>.add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const v)).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hc := ((hf.differentiable (by simp)) (P (0,t))).hasFDerivAt.comp (0,t) hh
    change (fderiv ℝ (f ∘ P) _) _ = _
    rw [hc.fderiv]
    simp [dx,P]
  simpa only [G,he] using hd
theorem horizontal_H (R t : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) (x v : X) :
    HasDerivAt (fun r : ℝ => rectH R f (x+r • v,t)) (rectH R (dx f v) (x,t)) 0 :=
  (horizontal_interval (-R) t f hf x v).sub ((horizontal_interval (-R) R f hf x v).const_smul (cumulativeMass t))
#print axioms horizontal_interval
#print axioms horizontal_H
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
