import KnotHolonomy.Geometry.OrientedSphereChart
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304AmbientSphereRadialOrthogonality
open KnotHolonomy.Geometry.OrientedSphereChart

theorem ambientMap_fderiv_radial_orthogonal
    (x v : KnotHolonomy.Geometry.OrientedSphereChart.R3) :
  ⟪KnotHolonomy.Geometry.OrientedSphereChart.ambientMap x,
    fderiv ℝ KnotHolonomy.Geometry.OrientedSphereChart.ambientMap x v⟫_ℝ = 0 := by
  have hnorm (y : R3) : ‖ambientMap y‖ = 1 := by
    have hy : dist (ambientMap y) (0 : E4) = 1 := (embedding y).property
    simpa only [dist_zero_right] using hy
  have hconst : (fun y : R3 => ‖ambientMap y‖ ^ 2) = (fun _ : R3 => (1 : ℝ)) := by
    funext y
    rw [hnorm y]
    norm_num
  have hdiff := ambientMap_contDiff.differentiable (by simp)
  have hderiv := (hdiff x).hasFDerivAt.norm_sq
  have hclm : fderiv ℝ (fun y : R3 => ‖ambientMap y‖ ^ 2) x =
      (2 : ℝ) • (innerSL ℝ (ambientMap x)).comp (fderiv ℝ ambientMap x) :=
    by simpa only [two_smul] using hderiv.fderiv
  rw [hconst] at hclm
  have hscalar := congrArg (fun L : R3 →L[ℝ] ℝ => L v) hclm
  have hzero : (0 : ℝ) = 2 * ⟪ambientMap x, fderiv ℝ ambientMap x v⟫_ℝ := by
    simpa only [fderiv_const_apply, _root_.zero_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] using hscalar
  linarith

end KnotHolonomy.ProofExecution20261021.Task0304AmbientSphereRadialOrthogonality
