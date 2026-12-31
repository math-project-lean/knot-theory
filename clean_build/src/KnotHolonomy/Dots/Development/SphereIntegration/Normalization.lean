import KnotHolonomy.Dots.Development.SphereIntegration.NullPoints
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The constructed unit-sphere measure has its actual nonzero total mass 2π²,
computed from the existing four-dimensional Euclidean ball-volume theorem. -/
noncomputable section
open Set MeasureTheory Metric Module
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration

/-- The actual radial-cone construction has the radius-one S3 total mass. -/
theorem sphereSurfaceMeasure_total :
    sphereSurfaceMeasure univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hb : (volume : Measure E4) (Metric.ball (0 : E4) 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [E4]) (0 : E4) 1]
    norm_num
  rw [sphereSurfaceMeasure_univ, hb]
  calc
    (4 : ENNReal) * ENNReal.ofReal (Real.pi ^ 2 / 2) =
        ENNReal.ofReal (4 * (Real.pi ^ 2 / 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    _ = ENNReal.ofReal (2 * Real.pi ^ 2) := congrArg ENNReal.ofReal (by ring)

/-- In particular this is genuinely nonzero measure, not a vacuous invariant measure. -/
theorem sphereSurfaceMeasure_total_pos : 0 < sphereSurfaceMeasure univ := by
  rw [sphereSurfaceMeasure_total]
  exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))

end KnotHolonomy.Dots.Development.SphereIntegration
