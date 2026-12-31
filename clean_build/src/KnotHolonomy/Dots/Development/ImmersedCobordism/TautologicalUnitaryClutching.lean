import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalHermitianMetric

/-! # Actual unit-frame change, distinct from the fiber-coordinate change

The coordinate direction is w = lambda*u. The unit-frame direction below is
e_south = (|lambda|/lambda)*e_north. An oriented boundary convention is still
required before any clutching degree can be identified with a characteristic class.
-/
noncomputable section
open Set Function
open scoped ComplexConjugate
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem tautologicalFrameScale_inverse (z : ℂ) (hz : z ≠ 0) :
    tautologicalFrameScale z⁻¹ = ‖z‖ * tautologicalFrameScale z := by
  have hq : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hs := tautologicalFrameScale_sq z⁻¹
  rw [Complex.normSq_inv] at hs
  have hs' : tautologicalFrameScale z⁻¹ ^ 2 * (1 + Complex.normSq z) = Complex.normSq z := by
    field_simp [hq] at hs
    simpa only [one_div, add_comm] using hs
  have hn := tautologicalFrameScale_sq z
  have heq : tautologicalFrameScale z⁻¹ ^ 2 = Complex.normSq z * tautologicalFrameScale z ^ 2 := by
    nlinarith [congrArg (fun t : ℝ => t * tautologicalFrameScale z ^ 2) hs',
      congrArg (fun t : ℝ => t * tautologicalFrameScale z⁻¹ ^ 2) hn]
  apply (sq_eq_sq₀ (tautologicalFrameScale_pos z⁻¹).le
    (mul_nonneg (norm_nonneg z) (tautologicalFrameScale_pos z).le)).mp
  rw [mul_pow, Complex.sq_norm]
  exact heq

def tautologicalUnitFramePhase (z : ℂ) : ℂ := (‖z‖ : ℂ) / z

theorem tautologicalUnitFramePhase_norm (z : ℂ) (hz : z ≠ 0) :
    ‖tautologicalUnitFramePhase z‖ = 1 := by
  rw [tautologicalUnitFramePhase, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

theorem tautological_unit_frames_transition (z : ℂ) (hz : z ≠ 0) :
    tautologicalSouthUnitValue z⁻¹ = tautologicalUnitFramePhase z • tautologicalNorthUnitValue z := by
  rw [tautologicalSouthUnitValue, tautologicalNorthUnitValue, tautologicalFrameScale_inverse z hz]
  apply Prod.ext
  · change z⁻¹ * ((‖z‖ * tautologicalFrameScale z : ℝ) : ℂ) =
      ((‖z‖ : ℂ) / z) * (tautologicalFrameScale z : ℂ)
    push_cast
    ring
  · change ((‖z‖ * tautologicalFrameScale z : ℝ) : ℂ) =
      ((‖z‖ : ℂ) / z) * ((tautologicalFrameScale z : ℂ) * z)
    push_cast
    field_simp [hz]

theorem tautological_unit_frame_phase_equator (z : ℂ) (hz : ‖z‖ = 1) :
    tautologicalUnitFramePhase z = z⁻¹ := by
  simp [tautologicalUnitFramePhase, hz]

theorem tautological_unit_frame_same_base (z : ℂ) (hz : z ≠ 0) :
    southSphere z⁻¹ = northSphere z := by
  rw [← southSlope_northSphere z hz]
  exact southSphere_southSlope _ (fun h => hz ((northSphere_height_eq_one_iff z).mp h))

end KnotHolonomy.Dots.Development.ImmersedCobordism
