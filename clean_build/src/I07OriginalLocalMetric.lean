import I07OriginalMetricDeck
import I07OriginalLocalAtlas

/-! The actual original full-cover metric, with its normal-connection shear,
packaged on the literal local atlas. Its Gram determinant and I06 density are
read back, rather than identifying independently supplied metric parameters. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open I07OriginalLocalAtlas I07OriginalMetricDeck

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)

def metric : NativeMetricData (atlas S s) where
  tensor _ := actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  smooth _ := (actualCoverMetricTensor_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)).contDiffOn
  symmetric _ z _ u v := actualCoverMetricTensor_symmetric nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z u v
  positive _ z _ u hu := actualCoverMetricTensor_positive nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z u hu
  deck_covariant _ a z _ u v := actualCoverMetricTensor_deck nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) a z u v
  arrow_covariant a z _ u v := actualCoverMetricTensor_deck nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) a z u v

theorem tensor_original (i : (atlas S s).Chart) (z : Model 4) :
    (metric S s hS).tensor i z = actualCoverMetricTensor nu
      (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z := rfl

theorem gram_original (i : (atlas S s).Chart) (z : Model 4) :
    metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((metric S s hS).tensor i z) =
      actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z := by
  ext a b
  rfl

theorem density_original (i : (atlas S s).Chart) (z : Model 4) :
    NativeChartWeakJets.nativeMetricDensity (metric S s hS) i z =
      I07OriginalCoverDensity.density S s z := by
  exact congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt m.det)
    (gram_original S s hS i z)

theorem sqrtDensity_original (i : (atlas S s).Chart) (z : Model 4) :
    Real.sqrt (NativeChartWeakJets.nativeMetricDensity (metric S s hS) i z) =
      I07OriginalCoverDensity.sqrtDensity S s z := by
  rw [density_original]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalMetric
