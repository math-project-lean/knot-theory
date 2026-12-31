import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianCorrection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Genuine real angular-Cartesian parameterization of the actual tube,
preparing native radial-cone change of variables. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- The fixed actual ambient tube with its longitudinal Circle parameter lifted to R. -/
def tubeRealParameter (K : Representative) (x : ℝ × E2) : E4 :=
  ambientTube K (Circle.exp x.1, x.2)

theorem tubeRealParameter_contDiff (K : Representative) : ContDiff ℝ ∞ (tubeRealParameter K) := by
  have h : ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E4) ∞ (tubeRealParameter K) :=
    (ambientTube_contMDiff K).comp
      ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  exact h.contDiff

/-- The lifted angular derivative is the already constructed actual angular tangent. -/
theorem tubeRealParameter_angular_deriv (K : Representative) (theta : ℝ) (v : E2) :
    deriv (fun t : ℝ => tubeRealParameter K (t, v)) theta =
      tubeAngularTangent K (Circle.exp theta, v) := by
  symm
  change deriv (fun t : ℝ => ambientTube K (Circle.exp theta * Circle.exp t, v)) 0 = _
  simp_rw [← Circle.exp_add]
  simpa only [add_zero, tubeRealParameter] using
    deriv_comp_const_add (fun t : ℝ => ambientTube K (Circle.exp t, v)) theta 0

/-- Exact full ordinary derivative of the real angular-Cartesian map. -/
theorem tubeRealParameter_fderiv_apply (K : Representative) (x : ℝ × E2) (a : ℝ) (w : E2) :
    fderiv ℝ (tubeRealParameter K) x (a, w) =
      a • tubeAngularTangent K (Circle.exp x.1, x.2) +
        tubeFiberDerivative K (Circle.exp x.1) x.2 w := by
  have hd := ((tubeRealParameter_contDiff K).differentiable (by simp) x).hasFDerivAt
  have h1 := hd.comp x.1 ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) x.2 x.1))
  have h2 := hd.comp x.2 ((hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2))
  have hl : fderiv ℝ (tubeRealParameter K) x (a, 0) =
      fderiv ℝ (fun t : ℝ => tubeRealParameter K (t, x.2)) x.1 a := by
    have h := congrArg (fun L : ℝ →L[ℝ] E4 => L a) h1.fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Function.comp_def, id_eq] using h.symm
  have hr : fderiv ℝ (tubeRealParameter K) x (0, w) =
      fderiv ℝ (fun v : E2 => ambientTube K (Circle.exp x.1, v)) x.2 w := by
    have h := congrArg (fun L : E2 →L[ℝ] E4 => L w) h2.fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Function.comp_def, id_eq, tubeRealParameter] using h.symm
  calc
    _ = fderiv ℝ (tubeRealParameter K) x (a, 0) + fderiv ℝ (tubeRealParameter K) x (0, w) := by
      rw [← map_add]
      congr 1
      simp
    _ = _ := by
      rw [hl, hr, fderiv_eq_smul_deriv, tubeRealParameter_angular_deriv, ambientTube_fderiv_fiber]

end KnotHolonomy.Dots.Development.SphereIntegration
