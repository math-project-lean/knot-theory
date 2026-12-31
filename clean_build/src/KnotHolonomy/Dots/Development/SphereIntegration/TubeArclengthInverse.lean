import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthPrimitive
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! A constructed smooth arclength inverse, using the proved uniform positive knot speed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff Interval
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

theorem tubeArclength_surjective (K : Representative) (c : Circle) : Surjective (tubeArclength K c) := by
  obtain ⟨m, hm, hs⟩ := tubeLongitudinalSpeed_uniform_lower K
  intro y
  let R : ℝ := |y| / m + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hmR : m * R = |y| + m := by dsimp [R]; field_simp
  have hp := tubeArclength_lower K c hs (a := 0) (b := R) hR
  have hn := tubeArclength_lower K c hs (a := -R) (b := 0) (neg_nonpos.mpr hR)
  rw [tubeArclength_zero] at hp hn
  have hy0 : tubeArclength K c (-R) ≤ y := by nlinarith [neg_abs_le y]
  have hy1 : y ≤ tubeArclength K c R := by nlinarith [le_abs_self y]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
    (tubeArclength_contDiff K c).continuous.continuousOn ⟨hy0, hy1⟩
  exact ⟨x, hx⟩

/-- Actual globally defined increasing arclength homeomorphism on the angular covering line. -/
def tubeArclengthHomeomorph (K : Representative) (c : Circle) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (tubeArclength K c) (tubeArclength_strictMono K c)
    (tubeArclength_surjective K c)).toHomeomorph

theorem tubeArclengthHomeomorph_apply (K : Representative) (c : Circle) (t : ℝ) :
    tubeArclengthHomeomorph K c t = tubeArclength K c t := rfl

theorem tubeArclengthInverse_contDiff (K : Representative) (c : Circle) :
    ContDiff ℝ ∞ (tubeArclengthHomeomorph K c).symm :=
  (tubeArclengthHomeomorph K c).contDiff_symm_deriv
    (fun t => (tubeAngularSpeed_pos K c t).ne') (tubeArclength_hasDerivAt K c)
    (tubeArclength_contDiff K c)

/-- The inverse derivative is exactly reciprocal actual speed, with positive orientation. -/
theorem tubeArclengthInverse_hasDerivAt (K : Representative) (c : Circle) (s : ℝ) :
    HasDerivAt (tubeArclengthHomeomorph K c).symm
      (tubeAngularSpeed K c ((tubeArclengthHomeomorph K c).symm s))⁻¹ s :=
  (tubeArclengthHomeomorph K c).toOpenPartialHomeomorph.hasDerivAt_symm (mem_univ s)
    (tubeAngularSpeed_pos K c _).ne' (tubeArclength_hasDerivAt K c _)

theorem tubeArclength_image_Ioo (K : Representative) (c : Circle) (a b : ℝ) :
    tubeArclength K c '' Ioo a b = Ioo (tubeArclength K c a) (tubeArclength K c b) :=
  (tubeArclength_contDiff K c).continuous.image_Ioo_of_strictMono (tubeArclength_strictMono K c)

end KnotHolonomy.Dots.Development.SphereIntegration
