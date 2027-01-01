import I07I06FibreMaps
import KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

/-! The literal density of the original full normal-cover metric, and its
positive square-root factor used by I06. Both square roots are retained:
the metric density is sqrt(det Gram), and localization uses sqrt(density). -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace I07OriginalCoverDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverMetricGram NativeNormalCoverLeviCivita NativeCovariantCalculus
open NativeSmoothNormalCoverMetric NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def density (s : Completion.Surface disk) (z : Model 4) : ℝ :=
  Real.sqrt (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z).det

theorem density_positive (s : Completion.Surface disk) (z : Model 4) :
    0 < density S s z :=
  Real.sqrt_pos.mpr (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z)

include hS in
theorem density_contDiff (s : Completion.Surface disk) :
    ContDiff ℝ ∞ (density S s) :=
  (actualCoverMetricGram_det_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)).sqrt
    (fun z => (actualCoverMetricGram_det_pos nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z).ne')

theorem density_original_chart (s : Completion.Surface disk) (q z : Model 4) :
    density S s z =
      Real.sqrt (chartMetric (actualAtlasCoverSmoothMetric S hS s) q z).det := by
  rw [actualAtlasCoverSmoothMetric, actualSmoothNormalCoverMetric_chartMetric]
  rfl

include hS in
theorem density_original_normal (s : Completion.Surface disk) (z : Model 4) :
    density S s z =
      (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z :=
  actualCoverMetricGram_sqrt_det nu hS.metric.1 (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z

def sqrtDensity (s : Completion.Surface disk) (z : Model 4) : ℝ :=
  Real.sqrt (density S s z)

theorem sqrtDensity_positive (s : Completion.Surface disk) (z : Model 4) :
    0 < sqrtDensity S s z := Real.sqrt_pos.mpr (density_positive S s z)

include hS in
theorem sqrtDensity_contDiff (s : Completion.Surface disk) :
    ContDiff ℝ ∞ (sqrtDensity S s) :=
  (density_contDiff S hS s).sqrt (fun z => (density_positive S s z).ne')

include hS in
theorem sqrtDensity_differentiableAt (s : Completion.Surface disk) (z : Model 4) :
    DifferentiableAt ℝ (sqrtDensity S s) z :=
  (sqrtDensity_contDiff S hS s).differentiable (by simp) z

include hS in
theorem inverseSqrtDensity_differentiableAt
    (s : Completion.Surface disk) (z : Model 4) :
    DifferentiableAt ℝ (fun y => (sqrtDensity S s y)⁻¹) z :=
  (sqrtDensity_differentiableAt S hS s z).inv (ne_of_gt (sqrtDensity_positive S s z))

end I07OriginalCoverDensity
