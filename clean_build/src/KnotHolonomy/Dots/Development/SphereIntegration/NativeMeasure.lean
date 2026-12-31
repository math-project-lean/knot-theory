import KnotHolonomy.Dots.Development.SphereIntegration.RadialMeasure
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Identification with Mathlib's existing Haar-to-sphere measure. The literal
normalization pushforward and the native radial-cone construction are proved
equal on the fixed actual E4/S3, so no parallel surface measure is assumed equal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped ENNReal Pointwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

/-- Positive scalar radial normalization of an actual sphere point is exact. -/
theorem radialDirection_pos_smul (r : ℝ) (hr : 0 < r) (p : S3) :
    radialDirection (r • (p : E4)) = p := by
  have hp : ‖(p : E4)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hn : ‖r • (p : E4)‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, mul_one]
  have hz : r • (p : E4) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hr)
  apply Subtype.ext
  rw [radialDirection_coe_of_ne_zero hz, hn, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]

/-- The literal unit-ball radial preimage, after deleting only zero, is the
exact native open unit cone used by Measure.toSphere. -/
theorem radialSector_eq (s : Set S3) :
    (radialDirection ⁻¹' s ∩ Metric.ball (0 : E4) 1) \ {0} =
      Ioo (0 : ℝ) 1 • (((↑) : S3 → E4) '' s) := by
  ext x
  constructor
  · rintro ⟨⟨hxs, hxb⟩, hx0⟩
    have hn : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hxb
    have hx : x ≠ 0 := hx0
    refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx, hn⟩, (radialDirection x : E4),
      ⟨radialDirection x, hxs, rfl⟩, ?_⟩
    change ‖x‖ • (radialDirection x : E4) = x
    rw [radialDirection_coe_of_ne_zero hx, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  · rintro ⟨r, hr, z, ⟨p, hp, rfl⟩, rfl⟩
    have hn : ‖r • (p : E4)‖ = r := by
      have hp1 : ‖(p : E4)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hp1, mul_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change radialDirection (r • (p : E4)) ∈ s
      rw [radialDirection_pos_smul r hr.1 p]
      exact hp
    · simpa only [Metric.mem_ball, dist_zero_right, hn] using hr.2
    · exact norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hr.1)

/-- Exact identification with the native ambient-Haar sphere measure. -/
theorem sphereSurfaceMeasure_eq_toSphere :
    sphereSurfaceMeasure = (volume : Measure E4).toSphere := by
  ext s hs
  rw [sphereSurfaceMeasure, Measure.smul_apply,
    Measure.map_apply radialDirection_measurable hs,
    unitBallVolume, Measure.restrict_apply (radialDirection_measurable hs),
    Measure.toSphere_apply' _ hs]
  simp only [E4, finrank_euclideanSpace_fin]
  change (4 : ENNReal) * (volume : Measure E4) (radialDirection ⁻¹' s ∩ Metric.ball 0 1) =
    4 * (volume : Measure E4) (Ioo (0 : ℝ) 1 • (((↑) : S3 → E4) '' s))
  congr 1
  rw [← radialSector_eq s, measure_sdiff_null (measure_singleton (0 : E4))]

end KnotHolonomy.Dots.Development.SphereIntegration
