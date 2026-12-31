import KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
import KnotHolonomy.Handoff20261011.BirthTargetCircleLift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Handoff20261011
open KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
open private expPullback expPullback_deriv_ne_zero from
  KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryReparametrizationHasASmoothLiftWithStrictDerivative

theorem every_smooth_source_circle_change_has_an_actual_smooth_phase_with_one_strict_derivative_sign :
  ∀ (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, Circle.exp (f t) = e (Circle.exp t)) ∧
      ((∀ t, 0 < deriv f t) ∨ (∀ t, deriv f t < 0)) := by
  intro e
  let g := fun t : ℝ => e (Circle.exp t)
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ g :=
    e.contMDiff.comp (contMDiff_circleExp (m := ∞))
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g 0)
  obtain ⟨f, ⟨_hf0, hproj⟩, _huniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hg.continuous⟩ 0 θ hθ
  have hphase (t : ℝ) : Circle.exp (f t) = g t := congrFun hproj t
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) :=
    (continuousCircleLift_contMDiff 𝓘(ℝ, ℝ) g hg f f.continuous hphase).contDiff
  refine ⟨f, hf, hphase, ?_⟩
  let E := fun s : ℝ => (Circle.exp s : ℂ)
  have heq : E ∘ f = expPullback e :=
    funext fun t => congrArg (fun z : Circle => (z : ℂ)) (hphase t)
  have hne (t : ℝ) : deriv f t ≠ 0 := by
    intro ht
    have hE : HasDerivAt E ((Circle.exp (f t) : ℂ) * Complex.I) (f t) := by
      simpa only [E, Circle.coe_exp, id_eq, Complex.ofReal_one, one_mul] using
        (((hasDerivAt_id (f t)).ofReal_comp).mul_const Complex.I).cexp
    have hd := (hE.scomp t ((hf.differentiable (by simp) t).hasDerivAt)).deriv
    rw [heq, ht, zero_smul] at hd
    exact expPullback_deriv_ne_zero e t hd
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
  · right
    intro t
    by_contra h
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc
      (show (0 : ℝ) ∈ Icc (deriv f 0) (deriv f t) from ⟨hneg.le, le_of_not_gt h⟩)
    exact hne s hs
  · left
    intro t
    by_contra h
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc
      (show (0 : ℝ) ∈ Icc (deriv f t) (deriv f 0) from ⟨le_of_not_gt h, hpos.le⟩)
    exact hne s hs

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryReparametrizationHasASmoothLiftWithStrictDerivative
