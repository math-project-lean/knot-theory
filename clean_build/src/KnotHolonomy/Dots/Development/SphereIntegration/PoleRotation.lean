import KnotHolonomy.Dots.Development.SphereIntegration.NativeProperties
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A literal determinant-positive ambient rotation carrying the fixed north
pole to any actual unit sphere point. The two-reflection formula keeps the
orientation sign explicit, with an identity branch at the original pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting

/-- The fixed second coordinate axis, perpendicular to the frozen north pole. -/
def poleCorrectionNormal : E4 := EuclideanSpace.single 1 1

theorem poleCorrectionNormal_ne_zero : poleCorrectionNormal ≠ 0 := by
  intro h
  have hc := congrArg (fun v : E4 => v 1) h
  simp [poleCorrectionNormal] at hc

/-- This fixed hyperplane reflection fixes the north pole and reverses ambient orientation. -/
def poleCorrectionReflection : E4 ≃ₗᵢ[ℝ] E4 :=
  (ℝ ∙ poleCorrectionNormal)ᗮ.reflection

theorem poleCorrectionReflection_north :
    poleCorrectionReflection (SphereChart.northPole : E4) = SphereChart.northPole := by
  apply Submodule.reflection_mem_subspace_eq_self
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  simp [poleCorrectionNormal, SphereChart.northPole, EuclideanSpace.inner_single_left]

theorem hyperplaneReflection_det (v : E4) (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearMap) = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv]
  simp

/-- A two-reflection SO(4) rotation. The correcting reflection is applied first,
so its fixed north pole is then sent to the prescribed point by reflection_sub. -/
def poleRotation (p : S3) : E4 ≃ₗᵢ[ℝ] E4 :=
  if p = SphereChart.northPole then LinearIsometryEquiv.refl ℝ E4 else
    poleCorrectionReflection.trans
      ((ℝ ∙ ((SphereChart.northPole : E4) - (p : E4)))ᗮ.reflection)

theorem poleRotation_north (p : S3) :
    poleRotation p (SphereChart.northPole : E4) = (p : E4) := by
  by_cases hp : p = SphereChart.northPole
  · simp [poleRotation, hp]
  · rw [poleRotation, ite_eq_right hp, LinearIsometryEquiv.trans_apply, poleCorrectionReflection_north]
    apply Submodule.reflection_sub
    have hn : ‖(SphereChart.northPole : E4)‖ = 1 := by simp [SphereChart.northPole]
    have hpn : ‖(p : E4)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
    rw [hn, hpn]

/-- The actual ambient determinant is +1, including at the identity branch. -/
theorem poleRotation_det (p : S3) : (poleRotation p).toLinearMap.det = 1 := by
  by_cases hp : p = SphereChart.northPole
  · simp [poleRotation, hp]
  · have hv : (SphereChart.northPole : E4) - (p : E4) ≠ 0 := by
      intro h
      apply hp
      exact Subtype.ext (sub_eq_zero.mp h).symm
    rw [poleRotation, ite_eq_right hp]
    change LinearMap.det (((ℝ ∙ ((SphereChart.northPole : E4) - (p : E4)))ᗮ.reflection.toLinearMap).comp
      poleCorrectionReflection.toLinearMap) = 1
    rw [LinearMap.det_comp, hyperplaneReflection_det _ hv]
    change -1 * LinearMap.det ((ℝ ∙ poleCorrectionNormal)ᗮ.reflection.toLinearMap) = 1
    rw [hyperplaneReflection_det _ poleCorrectionNormal_ne_zero]
    norm_num

/-- The corresponding actual sphere isometry sends the omitted pole to p. -/
theorem poleRotation_sphere_north (p : S3) :
    (poleRotation p).unitSphereIsometryEquiv SphereChart.northPole = p := by
  apply Subtype.ext
  exact poleRotation_north p

end KnotHolonomy.Dots.Development.SphereIntegration
