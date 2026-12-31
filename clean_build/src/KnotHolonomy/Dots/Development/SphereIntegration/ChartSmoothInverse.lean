import KnotHolonomy.Dots.Development.SphereIntegration.RotatedChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Point-local smoothness of the genuine inverse chart, only away from its
actual omitted pole. No global smoothness of a totalized inverse is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

theorem orientedChartInverse_contMDiffAt (p : S3) (hp : p ≠ SphereChart.northPole) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, R3) ∞ orientedChartInverse p := by
  have ha : stereographic' 3 SphereChart.northPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    IsManifold.subset_maximalAtlas ⟨SphereChart.northPole, rfl⟩
  have hs : p ∈ (stereographic' 3 SphereChart.northPole).source := by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hp
  exact OrientedSphereChart.targetCoordinates.symm.contDiff.contMDiff.contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas ha hs)

theorem rotatedChartInverse_contMDiffAt (p q : S3) (hq : q ≠ p) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, R3) ∞ (rotatedChartInverse p) q := by
  have hn : (sphereRotation (poleRotation p)).symm q ≠ SphereChart.northPole := by
    intro h
    apply hq
    calc
      q = sphereRotation (poleRotation p) ((sphereRotation (poleRotation p)).symm q) :=
        (sphereRotation (poleRotation p)).apply_symm_apply q |>.symm
      _ = p := by rw [h]; exact poleRotation_sphere_north p
  exact (orientedChartInverse_contMDiffAt _ hn).comp q
    (sphereRotation (poleRotation p)).symm.contMDiff.contMDiffAt

end KnotHolonomy.Dots.Development.SphereIntegration
