import SC221030ActualLocalOnlyShrunkStokes
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
/-- Closed-parameter continuity of the SAME actual shrunk coefficients,
including epsilon=0, is the precise compact-limit input of CP874. -/
theorem shrunk_joint_smooth (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m)) :
 ContDiffOn ℝ ∞ (fun p : ℝ × IF01.Coordinates m => shrunkCoefficient m k alpha p.1 p.2)
 (Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m) := by
 let S := Icc (0:ℝ) 1 ×ˢ IF01.coordinateSimplex m
 let h := fun p : ℝ × IF01.Coordinates m => affineInnerShrink m p.1 p.2
 have hs : ContDiff ℝ ∞ h := by unfold h affineInnerShrink; fun_prop
 have hm : MapsTo h S (IF01.coordinateSimplex m) := by
   intro p hp
   rcases eq_or_lt_of_le hp.1.1 with he | he
   · simpa only [h,affineInnerShrink,←he,sub_zero,one_smul,zero_smul,add_zero] using hp.2
   · exact interior_subset (affine_inner_shrink_maps m he hp.1.2 hp.2)
 have hA := ha.comp hs.contDiffOn hm
 have hL : ContDiffOn ℝ ∞ (fun p : ℝ × IF01.Coordinates m =>
   (1-p.1) • ContinuousLinearMap.id ℝ (IF01.Coordinates m)) S := by fun_prop
 have hp := SC01.contDiffOn_alternatingPullback hA hL
 apply hp.congr
 intro p _
 simp only [shrunkCoefficient,affine_inner_shrink_deriv,h,Function.comp_apply]

theorem shrunk_zero (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
 (y : IF01.Coordinates m) : shrunkCoefficient m k alpha 0 y = alpha y := by
 simp only [shrunkCoefficient,affine_inner_shrink_deriv,affineInnerShrink,
   sub_zero,one_smul,zero_smul,add_zero]
 rfl

#print axioms shrunk_joint_smooth
#print axioms shrunk_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
