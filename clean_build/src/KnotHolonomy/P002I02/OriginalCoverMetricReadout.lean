import KnotHolonomy.P002I02.OriginalCoverMetricPullback
import KnotHolonomy.P002I02.OriginalCoverMetricPhysical
import KnotHolonomy.P002I02.OriginalCoverMetricAlgebra

/-! Smooth full-uniformizer metric from the SAME original metric data,
together with its exact physical pullback identity. The isometry statement
is proved from the original cone normal form and atlas reduction. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Exact pullback of the original twisted cone tensor under the ORIGINAL
radius-preserving uniformizer, for arbitrary off-axis tangent directions. -/
theorem originalConeTensor_uniformizing_pullback (nu : ℕ) (hnu : nu ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor nu b a (ASDGeometry.normalUniformizingCoordinates nu z)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z u)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z v) =
      originalCoverMetricTensor nu b a z u v := by
  have hw : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) ≠ 0 := by
    rw [originalNormalUniformizingCoordinates_normalProjection]
    exact NormalCone.coverMap_ne_zero nu hz
  unfold ASDGeometry.coneTensor originalCoverMetricTensor
  rw [originalBaseCoordinates_uniformizing,
    originalBaseCoordinates_uniformizing_fderiv nu z u hz,
    originalBaseCoordinates_uniformizing_fderiv nu z v hz,
    originalRadialCoefficient_eq_radialForm, originalRadialCoefficient_eq_radialForm,
    originalAngularCoefficient_eq_thetaForm _ _ hw,
    originalAngularCoefficient_eq_thetaForm _ _ hw,
    originalNormalRadius_eq_norm,
    originalNormalUniformizingCoordinates_normalProjection,
    originalNormalProjection_uniformizing_fderiv nu z u hz,
    originalNormalProjection_uniformizing_fderiv nu z v hz,
    add_assoc]
  congr 1
  exact originalTwistedCone_pullback nu hnu (ASDGeometry.normalProjection z)
    (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v) hz
    (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u))
    (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The full-cover metric selected from the original surface metrics and
original normal connections in this same S. -/
def originalFullCoverMetric (p : Completion.Surface d) :
    Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  originalCoverMetricBilinear nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)

theorem originalFullCoverMetric_smooth (hS : S.GeometryConditions) (p : Completion.Surface d) :
    ContDiff ℝ ∞ (originalFullCoverMetric S p) :=
  originalCoverMetricBilinear_smooth nu _ _ (hS.metric.2.1.2.1 p)

theorem originalFullCoverMetric_symmetric (p : Completion.Surface d) (z u v : Model 4) :
    originalFullCoverMetric S p z u v = originalFullCoverMetric S p z v u :=
  originalCoverMetricTensor_symmetric nu _ _ z u v

theorem originalFullCoverMetric_positive (p : Completion.Surface d) (z u : Model 4)
    (hu : u ≠ 0) : 0 < originalFullCoverMetric S p z u u :=
  originalCoverMetricTensor_positive nu _ _ z u hu

/-- The proved physical metric identity uses the actual original covering
tangent and the exact original S.metricData.metric. -/
theorem originalFullCoverMetric_eq_original (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (u v : Model 4) :
    originalFullCoverMetric S p z.val u v =
      S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
        (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z u)
        (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v) := by
  rw [originalMetric_coverTangent_eq_cone S hS p z u v]
  exact (originalConeTensor_uniformizing_pullback nu (Nat.ne_of_gt hS.metric.1)
    _ _ z.val u v (originalOffAxis_normalProjection_ne_zero S.bundle (S.atlas.charts p) z)).symm

#print axioms originalConeTensor_uniformizing_pullback
#print axioms originalFullCoverMetric
#print axioms originalFullCoverMetric_smooth
#print axioms originalFullCoverMetric_symmetric
#print axioms originalFullCoverMetric_positive
#print axioms originalFullCoverMetric_eq_original

end KnotHolonomy.P002I02
