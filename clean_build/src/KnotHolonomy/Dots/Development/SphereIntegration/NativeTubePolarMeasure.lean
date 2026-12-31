import KnotHolonomy.Dots.Development.SphereIntegration.NormalHaarIntegration

/-! The actual native round tube-volume formula on normalized longitudinal
and meridional Haar coordinates, with every geometric and 2pi factor retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Exact native sphere tube integral in the same two normalized Haar circles
used by the model. This follows from proved native Cartesian measure transfer
and genuine Euclidean polar integration; it is not a declared model density. -/
theorem toSphere_lintegral_tube_haarPolar (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ s : TubeAngle,
        (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r *
          (∫⁻ z : TubeAngle, ENNReal.ofReal (tubeCartesianJacobian K
            (AddCircle.homeomorphCircle' s, r • circleCoordinates (AddCircle.homeomorphCircle' z))) *
              f (tubeMap K (AddCircle.homeomorphCircle' s,
                r • circleCoordinates (AddCircle.homeomorphCircle' z))) ∂AddCircle.haarAddCircle))
          ∂AddCircle.haarAddCircle := by
  rw [toSphere_lintegral_tube_haarCartesian K hR f hf]
  have hF (s : TubeAngle) : Measurable (fun v : E2 =>
      ENNReal.ofReal (tubeCartesianJacobian K (AddCircle.homeomorphCircle' s, v)) *
        f (tubeMap K (AddCircle.homeomorphCircle' s, v))) := by
    have hs : Continuous (fun v : E2 => (AddCircle.homeomorphCircle' s, v)) :=
      continuous_const.prodMk continuous_id
    exact ((tubeCartesianJacobian_continuous K).comp hs).measurable.ennreal_ofReal.mul
      (hf.comp ((tubeMap_contMDiff K).continuous.comp hs).measurable)
  have he (s : TubeAngle) := normal_ball_lintegral_haar R _ (hF s)
  simp_rw [he]
  rw [lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)) _ ENNReal.ofReal_ne_top, ← mul_assoc]
  congr 1
  rw [pow_two]
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)).symm

end KnotHolonomy.Dots.Development.SphereIntegration
