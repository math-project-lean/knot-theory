import KnotHolonomy.Dots.Development.SphereIntegration.TubeRadialFubini

/-! Actual native sphere-volume density in a complete angular fundamental
interval and Cartesian normal coordinates. The measure equality is derived
from the genuine radial-cone Jacobian and Tonelli, not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood

/-- Literal full real-angle/normal-plane source map into the original tube source. -/
def tubeCartesianSource (x : R3) : Source := (Circle.exp (x 0), tubeBaseNormalCoordinates x)

theorem tubeCartesianSource_contMDiff :
    ContMDiff 𝓘(ℝ, R3) sourceModel ∞ tubeCartesianSource :=
  (contMDiff_circleExp.comp (ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).contMDiff).prodMk
    tubeBaseNormalCoordinates.contMDiff

def tubeSphereParameter (K : Representative) (x : R3) : S3 := tubeMap K (tubeCartesianSource x)

theorem tubeSphereParameter_contMDiff (K : Representative) :
    ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ (tubeSphereParameter K) :=
  (tubeMap_contMDiff K).comp tubeCartesianSource_contMDiff

/-- The true native measure formula on the actual tube image. The factor four
in Haar-to-sphere measure cancels the proved radius-cube integral 1/4. -/
theorem toSphere_lintegral_tubeCartesian (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      ∫⁻ x in tubeCartesianBase R, ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x)) *
        f (tubeSphereParameter K x) := by
  let G : R3 → ENNReal := fun x => ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x)) *
    f (tubeSphereParameter K x)
  have hG : Measurable G :=
    ((tubeCartesianJacobian_continuous K).comp tubeCartesianSource_contMDiff.continuous).measurable.ennreal_ofReal.mul
      (hf.comp (tubeSphereParameter_contMDiff K).continuous.measurable)
  rw [toSphere_lintegral_tubeCone_coordinates K hR f hf]
  have he : (fun y : R4 => ENNReal.ofReal (|y 0| ^ 3) *
      (ENNReal.ofReal (tubeCartesianJacobian K (Circle.exp (y 1), tubeNormalCoordinates y)) *
        f (tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y)))) =
      (fun y : R4 => ENNReal.ofReal (|y 0| ^ 3) * G (angularPart y)) := by
    funext y
    dsimp [G, tubeCartesianSource, tubeSphereParameter]
    rw [tubeBaseNormalCoordinates_angularPart]
  rw [he, tubeConeSlab_lintegral_factor R G hG, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Equality with the existing native restricted sphere measure. The source
density is the proved absolute actual Cartesian frame Jacobian. -/
theorem toSphere_restrict_tubeBall_eq_map (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K) :
    ((volume : Measure E4).toSphere).restrict (tubeBallImage K R) =
      Measure.map (tubeSphereParameter K)
        (((volume : Measure R3).restrict (tubeCartesianBase R)).withDensity
          (fun x => ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x)))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hj : Measurable (fun x : R3 => ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x))) := by
    simpa only [Function.comp_def] using ((tubeCartesianJacobian_continuous K).comp
      tubeCartesianSource_contMDiff.continuous).measurable.ennreal_ofReal
  rw [lintegral_map hf (tubeSphereParameter_contMDiff K).continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul ((volume : Measure R3).restrict (tubeCartesianBase R))
      (g := fun x => f (tubeSphereParameter K x)) hj
      (hf.comp (tubeSphereParameter_contMDiff K).continuous.measurable)]
  exact toSphere_lintegral_tubeCartesian K hR f hf

end KnotHolonomy.Dots.Development.SphereIntegration
