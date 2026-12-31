import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthChart

/-! The full actual native arclength covector, with true positive longitudinal speed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence

theorem tubeArclengthChart_angularDirection (K : Representative) (c : Circle) {s : Circle}
    (hs : s ∈ (tubeArclengthChart K c).source) :
    mvfderiv (𝓡 1) (tubeArclengthChart K c) s (DiagramReparametrization.angularDirection s) =
      tubeLongitudinalSpeed K s := by
  have h := tubeArclengthChart_unitLongitude K c hs
  rw [map_smul, smul_eq_mul] at h
  have hm := congrArg (fun x : ℝ => tubeLongitudinalSpeed K s * x) h
  rw [← mul_assoc, mul_inv_cancel₀ (tubeLongitudinalSpeed_pos K s).ne', one_mul, mul_one] at hm
  exact hm

/-- The entire genuine differential equals speed times the fixed angular covector. -/
theorem tubeArclengthChart_mvfderiv (K : Representative) (c : Circle) {s : Circle}
    (hs : s ∈ (tubeArclengthChart K c).source) :
    mvfderiv (𝓡 1) (tubeArclengthChart K c) s = tubeLongitudinalSpeed K s • tubeLongitudeForm s := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (mvfderiv (𝓡 1) (tubeArclengthChart K c) s) (tubeLongitudeForm_expansion s v)
  rw [map_smul, tubeArclengthChart_angularDirection K c hs, smul_eq_mul] at h
  change mvfderiv (𝓡 1) (tubeArclengthChart K c) s v = tubeLongitudinalSpeed K s * tubeLongitudeForm s v
  exact h.symm.trans (mul_comm _ _)

end KnotHolonomy.Dots.Development.SphereIntegration
