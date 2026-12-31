import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceCoefficients

/-! The existing actual angular one-form pulls back to the positive normal
angle covector through the genuine collar map, including its variable radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Radius and the unchanged normal angle before applying the literal polar map. -/
def collarPolarCoordinates (R : ℝ) (w : CollarLogCoordinates) : ℝ × ℝ :=
  (Real.exp (collarRadialCoordinate R w.2.1), w.2.2)

theorem collarPolarCoordinates_contDiff (R : ℝ) : ContDiff ℝ ∞ (collarPolarCoordinates R) :=
  (Real.contDiff_exp.comp ((collarRadialCoordinate_contDiff R).comp
    (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)

theorem collarPolarCoordinates_fderiv_snd (R : ℝ) (w u : CollarLogCoordinates) :
    (fderiv ℝ (collarPolarCoordinates R) w u).2 = u.2.2 := by
  have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp w
    ((collarPolarCoordinates_contDiff R).differentiable (by simp) w).hasFDerivAt
  have he : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (collarPolarCoordinates R) w) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
    exact hh.unique (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  exact DFunLike.congr_fun he u

theorem collarInnerPolar_normal_fderiv (R : ℝ) (w u : CollarLogCoordinates) :
    fderiv ℝ (fun y => (collarInnerPolar R y).2) w u =
      polarDerivative (collarPolarCoordinates R w) (fderiv ℝ (collarPolarCoordinates R) w u) := by
  exact DFunLike.congr_fun ((polarPoint_hasFDerivAt (collarPolarCoordinates R w)).comp w
    ((collarPolarCoordinates_contDiff R).differentiable (by simp) w).hasFDerivAt).fderiv u

/-- Ordinary radial variations do not contribute to the genuine angular form. -/
theorem thetaForm_polarDerivative_positive {p : ℝ × ℝ} (hp : 0 < p.1) (v : ℝ × ℝ) :
    thetaForm (polarPoint p) (polarDerivative p v) = v.2 := by
  rw [thetaForm_eq (polarPoint_ne_zero hp)]
  change ‖polarPoint p‖⁻¹ * angularForm (polarPoint p) (polarDerivative p v) = _
  rw [angularForm_polarDerivative hp, polarPoint_norm, abs_of_pos hp]
  field_simp

/-- Literal native normal velocity of the actual collar parametrization. -/
theorem collarInnerPolar_native_normal (R : ℝ) (w u : CollarLogCoordinates) :
    (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarInnerPolar R) w
      ((NormedSpace.fromTangentSpace w).symm u)).2 =
        fderiv ℝ (fun y => (collarInnerPolar R y).2) w u := by
  have hd := mvfderiv_comp_apply w
    (g := (Prod.snd : Source → E2)) mdifferentiableAt_snd
    ((collarInnerPolar_contMDiff R w).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace w).symm u)
  rw [mvfderiv_eq_fderiv] at hd
  simpa only [mvfderiv, mfderiv_snd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using! hd.symm

/-- The original source angular form has exactly the positive normal angle
coefficient, after the actual native tangent pullback. -/
theorem sourceAngularForm_collarInnerPolar (R : ℝ) (w u : CollarLogCoordinates) :
    sourceAngularForm (collarInnerPolar R w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarInnerPolar R) w
        ((NormedSpace.fromTangentSpace w).symm u)) = u.2.2 := by
  rw [sourceAngularForm_eq_normalTheta, collarInnerPolar_native_normal, collarInnerPolar_normal_fderiv]
  change thetaForm (polarPoint (collarPolarCoordinates R w))
    (polarDerivative (collarPolarCoordinates R w) (fderiv ℝ (collarPolarCoordinates R) w u)) = _
  rw [thetaForm_polarDerivative_positive (Real.exp_pos _), collarPolarCoordinates_fderiv_snd]

end KnotHolonomy.Dots.Development.FlatCorrespondence
