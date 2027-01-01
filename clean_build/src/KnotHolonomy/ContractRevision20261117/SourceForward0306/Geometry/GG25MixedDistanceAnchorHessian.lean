import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTwoDistanceIdentity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ}
theorem mixed_anchor_negative (F : Phase m → ℝ) (c v : Coord m)
    (sm : ContDiffAt ℝ ∞ F (c,c))
    (zero : ∀ᶠ y in 𝓝 c, fderiv ℝ F (y,y) (0,v)=0) :
    fderiv ℝ (fderiv ℝ F) (c,c) (v,0) (0,v) = -ordinaryHessian F (c,c) v := by
  let P := fderiv ℝ (fderiv ℝ F) (c,c)
  let L := fun t : ℝ => c + t • v
  have dL : HasDerivAt L v 0 := by simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add c
  have lz : L 0=c := by simp [L]
  have dP : HasFDerivAt (fderiv ℝ F) P (L 0,L 0) := by
    rw [lz]; exact ((sm.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := (dP.comp_hasDerivAt 0 (dL.prodMk dL)).clm_apply (hasDerivAt_const (0:ℝ) ((0,v):Phase m))
  have zz : (fun t => fderiv ℝ F (L t,L t) ((0,v):Phase m)) =ᶠ[𝓝 0] fun _ => 0 :=
    (lz ▸ dL.continuousAt.tendsto : Tendsto L (𝓝 0) (𝓝 c)).eventually zero
  have eq : P (v,v) (0,v) = 0 := by
    simpa only [map_zero,zero_add,add_zero,Function.comp_def] using (h.congr_of_eventuallyEq zz.symm).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have split : ((v,v):Phase m) = (v,0)+(0,v) := by simp
  rw [split,map_add,ContinuousLinearMap.add_apply] at eq
  exact eq_neg_of_add_eq_zero_left eq
#print axioms mixed_anchor_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
