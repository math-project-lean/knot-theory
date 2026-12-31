import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.TubeHaarNormalization
import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanTubeCoordinates

/-! The actual native tube measure on the exact real/Euclidean and normalized
longitudinal Haar carriers. The sealed explicit Euclidean split is reused. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Compatibility with the already sealed actual Euclidean normal-plane split. -/
theorem tubeBaseSplit_apply (x : R3) :
    EuclideanTubeCoordinates.tailSplit x = (x 0, tubeBaseNormalCoordinates x) := by
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

/-- Actual Pi-coordinate volume splits into real longitude and Euclidean E2,
with no identification of the incompatible source norms. -/
theorem tubeCartesianBase_lintegral_prod (R : ℝ) (F : ℝ × E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ x in tubeCartesianBase R, F (x 0, tubeBaseNormalCoordinates x)) =
      ∫⁻ theta in Ioc (-Real.pi) Real.pi, ∫⁻ v in Metric.ball (0 : E2) R, F (theta, v) := by
  have he : EuclideanTubeCoordinates.tailSplit ⁻¹'
      (Ioc (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) R) = tubeCartesianBase R := by
    ext x
    simp [tubeBaseSplit_apply, tubeCartesianBase, Metric.mem_ball, dist_zero_right]
  have h := EuclideanTubeCoordinates.tailSplit_measurePreserving.setLIntegral_comp_preimage
    (s := Ioc (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) R)
    (measurableSet_Ioc.prod measurableSet_ball) hF
  rw [he] at h
  calc
    _ = ∫⁻ p in Ioc (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) R, F p := by
      simpa only [tubeBaseSplit_apply] using h
    _ = _ := by
      change (∫⁻ p in Ioc (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) R,
        F p ∂(volume : Measure ℝ).prod (volume : Measure E2)) = _
      rw [← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]

/-- The native sphere tube integral, with genuine Euclidean normal measure. -/
theorem toSphere_lintegral_tube_product (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      ∫⁻ theta in Ioc (-Real.pi) Real.pi, ∫⁻ v in Metric.ball (0 : E2) R,
        ENNReal.ofReal (tubeCartesianJacobian K (Circle.exp theta, v)) * f (tubeMap K (Circle.exp theta, v)) := by
  have hs : Continuous (fun p : ℝ × E2 => (Circle.exp p.1, p.2)) :=
    (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd
  have hF : Measurable (fun p : ℝ × E2 => ENNReal.ofReal (tubeCartesianJacobian K (Circle.exp p.1, p.2)) *
      f (tubeMap K (Circle.exp p.1, p.2))) :=
    ((tubeCartesianJacobian_continuous K).comp hs).measurable.ennreal_ofReal.mul
      (hf.comp ((tubeMap_contMDiff K).continuous.comp hs).measurable)
  rw [toSphere_lintegral_tubeCartesian K hR f hf]
  exact tubeCartesianBase_lintegral_prod R _ hF

/-- Longitudinal quotient volume is converted to the normalized Haar factor,
with its exact 2pi coefficient, on the same actual tube map. -/
theorem toSphere_lintegral_tube_haarCartesian (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s : TubeAngle, (∫⁻ v in Metric.ball (0 : E2) R,
        ENNReal.ofReal (tubeCartesianJacobian K (AddCircle.homeomorphCircle' s, v)) *
          f (tubeMap K (AddCircle.homeomorphCircle' s, v))) ∂AddCircle.haarAddCircle := by
  let F : TubeAngle → ENNReal := fun s => ∫⁻ v in Metric.ball (0 : E2) R,
    ENNReal.ofReal (tubeCartesianJacobian K (AddCircle.homeomorphCircle' s, v)) *
      f (tubeMap K (AddCircle.homeomorphCircle' s, v))
  have h := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) F
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, tubeAngle_volume_eq_haar,
    lintegral_smul_measure] at h
  rw [toSphere_lintegral_tube_product K hR f hf]
  simpa only [F, tubeAngle_homeomorphCircle_mk, smul_eq_mul] using h

end KnotHolonomy.Dots.Development.SphereIntegration
