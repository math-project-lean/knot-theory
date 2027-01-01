import KnotHolonomy.P002I02.OriginalNativeMetric
import I06956ActualMetricProjection
import KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
import KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure

/-! Exact original retained metric Gram and normal/regular density readbacks.
The finite covering order is retained separately from the metric density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function MeasureTheory
open scoped Topology ENNReal Manifold
namespace P053.RetainedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetric
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure

theorem originalCoverMetricBilinear_actual (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) :
    originalCoverMetricBilinear n b a z = actualCoverMetricTensor n b a z := by
  ext u v
  rw [originalCoverMetricBilinear_apply,actualCoverMetricTensor_apply]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

theorem singular_metricGram (s : Completion.Surface d) (z : Model 4) :
    SourcePositiveMetricGram.metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      ((originalNativeMetric S hS).tensor (Sum.inl s) z) =
      actualCoverMetricGram n (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z := by
  ext i j
  change originalCoverMetricBilinear n (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) = _
  rw [originalCoverMetricBilinear_actual]
  rfl

theorem singular_metricDensity (s : Completion.Surface d) (z : Model 4) :
    NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl s) z =
      (n : ℝ) * actualNormalSurfaceDensity n (S.metricData.surfaceMetrics s) z := by
  exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt M.det)
    (singular_metricGram S hS s z)).trans
      (actualCoverMetricGram_sqrt_det n (S.atlas.charts s).positive_order _ _ z)

theorem singular_normalizedDensity (s : Completion.Surface d) (z : Model 4) :
    (n : ℝ)⁻¹ * NativeChartWeakJets.nativeMetricDensity
      (originalNativeMetric S hS) (Sum.inl s) z =
      actualNormalSurfaceDensity n (S.metricData.surfaceMetrics s) z := by
  have hn : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (S.atlas.charts s).positive_order)
  exact (congrArg (fun r : ℝ => (n : ℝ)⁻¹ * r) (singular_metricDensity S hS s z)).trans
    (inv_mul_cancel_left₀ hn _)

theorem regular_metricGram (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    SourcePositiveMetricGram.metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      ((originalNativeMetric S hS).tensor (Sum.inr a) z) =
      ASDGeometry.chartMetricGram S.completion S.metricData.metric a z := by
  ext i j
  exact originalPreferredChartTensor_basis S a z i j

theorem regular_metricDensity (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inr a) z =
      originalChartDensity S a z := by
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt M.det)
    (regular_metricGram S hS a z)

end P053.RetainedMeasure
#print axioms P053.RetainedMeasure.originalCoverMetricBilinear_actual
#print axioms P053.RetainedMeasure.singular_normalizedDensity
#print axioms P053.RetainedMeasure.regular_metricDensity
