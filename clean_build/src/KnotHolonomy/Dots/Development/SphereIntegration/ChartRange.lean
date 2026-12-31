import KnotHolonomy.Dots.Development.SphereIntegration.RadialCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.NullPoints

/-! The actual positive-orientation sphere chart covers precisely the complement
of its actual north pole. Its positive-radius extension covers the unit ball
except an actual zero-volume radial fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

/-- The genuine inverse of the supplied corrected chart, on its actual image. -/
def orientedChartInverse (p : S3) : R3 :=
  OrientedSphereChart.targetCoordinates.symm
    ((stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole) p)

theorem orientedChart_ne_north (x : R3) :
    OrientedSphereChart.chartMap x ≠ KnotHolonomy.Unknotting.SphereChart.northPole := by
  have h := (stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole).map_target
    (show OrientedSphereChart.targetCoordinates x ∈
      (stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole).target by simp)
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff,
    ← OrientedSphereChart.chartMap_stereographic] using h

theorem orientedChart_right_inv (p : S3)
    (hp : p ≠ KnotHolonomy.Unknotting.SphereChart.northPole) :
    OrientedSphereChart.chartMap (orientedChartInverse p) = p := by
  rw [OrientedSphereChart.chartMap_stereographic, orientedChartInverse,
    ContinuousLinearEquiv.apply_symm_apply]
  apply (stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole).left_inv
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hp

theorem orientedChart_left_inv (x : R3) :
    orientedChartInverse (OrientedSphereChart.chartMap x) = x := by
  apply OrientedSphereChart.chartMap_injective
  exact orientedChart_right_inv _ (orientedChart_ne_north x)

/-- Literal radius-first assembly, without an implicit permutation of coordinates. -/
def packRadial (r : ℝ) (x : R3) : R4 := Fin.cons r x

@[simp] theorem radialPart_packRadial (r : ℝ) (x : R3) : radialPart (packRadial r x) = r := rfl
@[simp] theorem angularPart_packRadial (r : ℝ) (x : R3) : angularPart (packRadial r x) = x := rfl

/-- The actual positive unit radial interval, with all angular coordinates allowed. -/
def radialSlab : Set R4 := {y | 0 < radialPart y ∧ radialPart y < 1}

/-- Exact geometric image of the actual radial parametrization. -/
theorem radialCone_image_slab : radialCone '' radialSlab =
    {z : E4 | z ≠ 0 ∧ ‖z‖ < 1 ∧
      radialDirection z ≠ KnotHolonomy.Unknotting.SphereChart.northPole} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖radialCone y‖ = radialPart y := by rw [radialCone_norm, abs_of_pos hy.1]
    refine ⟨norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hy.1), ?_, ?_⟩
    · simpa only [hn] using hy.2
    · rw [radialDirection_radialCone y hy.1]
      exact orientedChart_ne_north _
  · rintro ⟨hz, hn, hp⟩
    refine ⟨packRadial ‖z‖ (orientedChartInverse (radialDirection z)), ?_, ?_⟩
    · exact ⟨norm_pos_iff.mpr hz, hn⟩
    · have hc : OrientedSphereChart.ambientMap (orientedChartInverse (radialDirection z)) =
          (radialDirection z : E4) := by
        simpa only [OrientedSphereChart.ambientMap, OrientedSphereChart.embedding_apply] using
          congrArg (fun p : S3 => (p : E4)) (orientedChart_right_inv (radialDirection z) hp)
      rw [radialCone, radialPart_packRadial, angularPart_packRadial, hc,
        radialDirection_coe_of_ne_zero hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- The part of the actual ambient unit ball omitted by the radial chart is
contained in the genuine north-pole radial fiber. -/
theorem unitBall_diff_radialCone_subset :
    Metric.ball (0 : E4) 1 \ (radialCone '' radialSlab) ⊆
      radialDirection ⁻¹' {KnotHolonomy.Unknotting.SphereChart.northPole} := by
  intro z hz
  change radialDirection z = KnotHolonomy.Unknotting.SphereChart.northPole
  by_contra hp
  apply hz.2
  rw [radialCone_image_slab]
  refine ⟨?_, ?_, hp⟩
  · intro h
    exact hp (by rw [h, radialDirection_zero])
  · simpa only [Metric.mem_ball, dist_zero_right] using hz.1

/-- No missing mass is hidden at the omitted radial axis. -/
theorem unitBall_diff_radialCone_volume_zero :
    (volume : Measure E4) (Metric.ball 0 1 \ radialCone '' radialSlab) = 0 :=
  measure_mono_null unitBall_diff_radialCone_subset
    (radialDirection_fiber_volume_zero KnotHolonomy.Unknotting.SphereChart.northPole)

end KnotHolonomy.Dots.Development.SphereIntegration
