import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

open Set
open scoped Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304ConvexC1LocalInjectivity

theorem convex_contDiffOn_local_injOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (a : E) (hs : Convex ℝ s)
    (hInt : (interior s).Nonempty) (ha : a ∈ s)
    (f : E → F) (hf : ContDiffOn ℝ 1 f s)
    (A : E ≃L[ℝ] F)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] F) s a) :
  ∃ r : ℝ, 0 < r ∧ Set.InjOn f (s ∩ Metric.ball a r) := by
  by_cases hE : Subsingleton E
  · exact ⟨1, zero_lt_one, fun x _ y _ _ => @Subsingleton.elim E hE x y⟩
  have hInvne : (A.symm : F →L[ℝ] E) ≠ 0 := by
    intro hzero
    apply hE
    refine ⟨?_⟩
    intro x y
    have hx : x = 0 := by
      simpa using congrArg (fun L : F →L[ℝ] E => L (A x)) hzero
    have hy : y = 0 := by
      simpa using congrArg (fun L : F →L[ℝ] E => L (A y)) hzero
    exact hx.trans hy.symm
  have hNreal : 0 < ‖(A.symm : F →L[ℝ] E)‖ :=
    norm_pos_iff.mpr hInvne
  have hN : 0 < ‖(A.symm : F →L[ℝ] E)‖₊ := by
    exact_mod_cast hNreal
  let c : NNReal := ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2
  have hcpos : 0 < c := half_pos (inv_pos.mpr hN)
  have hcsmall : c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ :=
    half_lt_self (inv_pos.mpr hN)
  have hcposReal : 0 < (c : ℝ) := by
    exact_mod_cast hcpos
  have hUnique : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hInt
  have hdCont : ContinuousOn (fderivWithin ℝ f s) s :=
    hf.continuousOn_fderivWithin hUnique le_rfl
  have hda : fderivWithin ℝ f s a = (A : E →L[ℝ] F) :=
    hA.fderivWithin (hUnique a ha)
  obtain ⟨r, hr, hest⟩ :=
    (Metric.continuousWithinAt_iff.mp (hdCont a ha)) (c : ℝ) hcposReal
  let t : Set E := s ∩ Metric.ball a r
  have htConvex : Convex ℝ t := hs.inter (convex_ball a r)
  have hder : ∀ x ∈ t,
      HasFDerivWithinAt f (fderivWithin ℝ f s x) t x := by
    intro x hx
    exact ((hf.differentiableOn_one x hx.1).hasFDerivWithinAt).mono
      (show t ⊆ s from inter_subset_left)
  have hbound : ∀ x ∈ t,
      ‖fderivWithin ℝ f s x - (A : E →L[ℝ] F)‖ ≤ (c : ℝ) := by
    intro x hx
    have hb := hest hx.1 (Metric.mem_ball.mp hx.2)
    rw [hda, dist_eq_norm] at hb
    exact le_of_lt hb
  have hApprox : ApproximatesLinearOn f (A : E →L[ℝ] F) t c := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := (A : E →L[ℝ] F)) hder hbound htConvex hy hx
  refine ⟨r, hr, ?_⟩
  exact ApproximatesLinearOn.injOn (f' := A) hApprox (Or.inr hcsmall)

end KnotHolonomy.ProofExecution20261021.Task0304ConvexC1LocalInjectivity
