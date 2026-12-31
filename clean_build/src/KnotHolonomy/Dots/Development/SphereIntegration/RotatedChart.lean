import KnotHolonomy.Dots.Development.SphereIntegration.PoleRotation
import KnotHolonomy.Dots.Development.SphereIntegration.ChartBochner

/-! Actual smooth rotations of the fixed sphere chart, with the native positive
measure transported by the already-proved ambient orthogonal invariance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped ENNReal Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

/-- The genuine sphere diffeomorphism induced by an actual ambient linear isometry. -/
def sphereRotation (e : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := e.unitSphereEquiv
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    exact e.contDiff.contMDiff.comp contMDiff_coe_sphere
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    exact e.symm.contDiff.contMDiff.comp contMDiff_coe_sphere

@[simp] theorem sphereRotation_coe (e : E4 ≃ₗᵢ[ℝ] E4) (p : S3) :
    (sphereRotation e p : E4) = e (p : E4) := rfl

/-- The chart's omitted point is moved by the explicit determinant-one rotation. -/
def rotatedChart (p : S3) (x : R3) : S3 :=
  sphereRotation (poleRotation p) (OrientedSphereChart.chartMap x)

def rotatedChartInverse (p q : S3) : R3 :=
  orientedChartInverse ((sphereRotation (poleRotation p)).symm q)

theorem rotatedChart_contMDiff (p : S3) :
    ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ (rotatedChart p) :=
  (sphereRotation (poleRotation p)).contMDiff.comp OrientedSphereChart.chartMap_contMDiff

theorem rotatedChart_injective (p : S3) : Injective (rotatedChart p) :=
  (sphereRotation (poleRotation p)).injective.comp OrientedSphereChart.chartMap_injective

theorem rotatedChart_ne_pole (p : S3) (x : R3) : rotatedChart p x ≠ p := by
  intro h
  apply orientedChart_ne_north x
  apply (sphereRotation (poleRotation p)).injective
  exact h.trans (poleRotation_sphere_north p).symm

theorem rotatedChart_right_inv (p q : S3) (hq : q ≠ p) :
    rotatedChart p (rotatedChartInverse p q) = q := by
  have hn : (sphereRotation (poleRotation p)).symm q ≠ SphereChart.northPole := by
    intro h
    apply hq
    calc
      q = sphereRotation (poleRotation p) ((sphereRotation (poleRotation p)).symm q) :=
        (sphereRotation (poleRotation p)).apply_symm_apply q |>.symm
      _ = p := by rw [h]; exact poleRotation_sphere_north p
  rw [rotatedChart, rotatedChartInverse, orientedChart_right_inv _ hn,
    (sphereRotation (poleRotation p)).apply_symm_apply]

theorem rotatedChart_left_inv (p : S3) (x : R3) :
    rotatedChartInverse p (rotatedChart p x) = x := by
  apply rotatedChart_injective p
  exact rotatedChart_right_inv p _ (rotatedChart_ne_pole p x)

theorem rotatedChart_range (p : S3) : range (rotatedChart p) = {p}ᶜ := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact rotatedChart_ne_pole p x
  · intro hq
    exact ⟨rotatedChartInverse p q, rotatedChart_right_inv p q hq⟩

/-- Rotations retain the same literal density because they preserve the native
ambient-derived measure; their positive determinant was proved separately. -/
theorem toSphere_eq_map_rotatedChart (p : S3) :
    (volume : Measure E4).toSphere = Measure.map (rotatedChart p)
      ((volume : Measure R3).withDensity (fun x => ENNReal.ofReal (chartDensity x))) := by
  change (volume : Measure E4).toSphere =
    Measure.map ((poleRotation p).unitSphereIsometryEquiv ∘ OrientedSphereChart.chartMap) _
  rw [← Measure.map_map (poleRotation p).unitSphereIsometryEquiv.continuous.measurable
      OrientedSphereChart.chartMap_isEmbedding.continuous.measurable,
    ← toSphere_eq_map_orientedChart, toSphere_map_orthogonal]

end KnotHolonomy.Dots.Development.SphereIntegration
