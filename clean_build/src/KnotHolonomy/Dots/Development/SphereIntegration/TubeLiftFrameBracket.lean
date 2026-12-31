import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCover
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrameCalculus
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Explicit actual derivatives of the lifted true-speed product frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Real angular coordinate coefficients retain the variable inverse speed. -/
def tubeLiftFrame (c : ℝ → ℝ) (nu : ℝ) (i : Fin 3) (q : ℝ × E2) : ℝ × E2 :=
  ![(c q.1, 0), (0, NormalCone.radialUnit q.2), (0, NormalCone.coneAngularUnit nu q.2)] i

theorem tubeLiftLongitude_fderiv (c : ℝ → ℝ) (q u : ℝ × E2)
    (hc : DifferentiableAt ℝ c q.1) :
    fderiv ℝ (fun w : ℝ × E2 => (c w.1, (0 : E2))) q u =
      (fderiv ℝ c q.1 u.1, 0) := by
  have h := (hc.hasFDerivAt.comp q hasFDerivAt_fst).prodMk (hasFDerivAt_const (0 : E2) q)
  have he := congrArg (fun L : (ℝ × E2) →L[ℝ] (ℝ × E2) => L u) h.fderiv
  exact he

theorem tubeLiftNormal_fderiv (f : E2 → E2) (q u : ℝ × E2)
    (hf : DifferentiableAt ℝ f q.2) :
    fderiv ℝ (fun w : ℝ × E2 => ((0 : ℝ), f w.2)) q u =
      (0, fderiv ℝ f q.2 u.2) := by
  have h := (hasFDerivAt_const (0 : ℝ) q).prodMk (hf.hasFDerivAt.comp q hasFDerivAt_snd)
  have he := congrArg (fun L : (ℝ × E2) →L[ℝ] (ℝ × E2) => L u) h.fderiv
  exact he

/-- Longitude-radial commutation is derived because each coefficient depends on its own factor. -/
theorem tubeLiftFrame_longitude_radial (c : ℝ → ℝ) (nu : ℝ) (q : ℝ × E2)
    (hc : DifferentiableAt ℝ c q.1) (hq : q.2 ≠ 0) :
    VectorField.lieBracket ℝ (tubeLiftFrame c nu 0) (tubeLiftFrame c nu 1) q = 0 := by
  change fderiv ℝ (fun w : ℝ × E2 => ((0 : ℝ), NormalCone.radialUnit w.2)) q (c q.1, 0) -
    fderiv ℝ (fun w : ℝ × E2 => (c w.1, (0 : E2))) q (0, NormalCone.radialUnit q.2) = 0
  rw [tubeLiftNormal_fderiv _ q _ ((NormalCone.radialUnit_contDiffAt hq).differentiableAt (by simp)),
    tubeLiftLongitude_fderiv c q _ hc]
  simp

/-- Longitude-angular commutation retains an arbitrary differentiable longitudinal coefficient. -/
theorem tubeLiftFrame_longitude_angular (c : ℝ → ℝ) (nu : ℝ) (q : ℝ × E2)
    (hc : DifferentiableAt ℝ c q.1) (hq : q.2 ≠ 0) :
    VectorField.lieBracket ℝ (tubeLiftFrame c nu 0) (tubeLiftFrame c nu 2) q = 0 := by
  change fderiv ℝ (fun w : ℝ × E2 => ((0 : ℝ), NormalCone.coneAngularUnit nu w.2)) q (c q.1, 0) -
    fderiv ℝ (fun w : ℝ × E2 => (c w.1, (0 : E2))) q (0, NormalCone.coneAngularUnit nu q.2) = 0
  rw [tubeLiftNormal_fderiv _ q _ ((NormalCone.coneAngularUnit_contDiffAt nu hq).differentiableAt (by simp)),
    tubeLiftLongitude_fderiv c q _ hc]
  simp

/-- The genuine radial-angular bracket keeps precisely the polar inverse-radius term. -/
theorem tubeLiftFrame_radial_angular (c : ℝ → ℝ) (nu : ℝ) (q : ℝ × E2) (hq : q.2 ≠ 0) :
    VectorField.lieBracket ℝ (tubeLiftFrame c nu 1) (tubeLiftFrame c nu 2) q =
      -‖q.2‖⁻¹ • tubeLiftFrame c nu 2 q := by
  change fderiv ℝ (fun w : ℝ × E2 => ((0 : ℝ), NormalCone.coneAngularUnit nu w.2)) q (0, NormalCone.radialUnit q.2) -
    fderiv ℝ (fun w : ℝ × E2 => ((0 : ℝ), NormalCone.radialUnit w.2)) q (0, NormalCone.coneAngularUnit nu q.2) = _
  rw [tubeLiftNormal_fderiv _ q _ ((NormalCone.coneAngularUnit_contDiffAt nu hq).differentiableAt (by simp)),
    tubeLiftNormal_fderiv _ q _ ((NormalCone.radialUnit_contDiffAt hq).differentiableAt (by simp))]
  apply Prod.ext
  · simp [tubeLiftFrame]
  · exact NormalCone.radial_angular_bracket nu hq

end KnotHolonomy.Dots.Development.SphereIntegration
