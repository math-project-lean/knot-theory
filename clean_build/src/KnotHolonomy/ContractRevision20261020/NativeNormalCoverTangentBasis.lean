import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
import KnotHolonomy.ContractRevision20261020.NativeHodgeArbitraryBasis

/-! The genuine tangent basis supplied by the SAME literal normal-cover
differential. Its Gram matrix is the already identified smooth full-cover
metric. Neither the basis nor its orientation is selected independently
of the original covering map. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeNormalCoverLeviCivita NativeReferenceCoverEnergy NativeMetricPullbackTensorNorm
open NativeNormalCoverMetricGram NativeNormalCoverMetricRegularity NativeMetricCoordinates
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualAtlasCoverTangent_bijective (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    Bijective (coverTangent nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply actualMetricPullback_bijective_of_positive S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
  intro v hv
  change 0 < S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z v) (coverTangent nu (S.atlas.charts s).chart z v)
  rw [actualAtlasCover_metric S hS]
  exact actualCoverMetricTensor_positive nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z.val v hv

def actualAtlasCoverTangentBasis (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (LinearEquiv.ofBijective (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
      (actualAtlasCoverTangent_bijective S hS s z))

theorem actualAtlasCoverTangentBasis_apply (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) :
    actualAtlasCoverTangentBasis S hS s z i =
      coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i) := rfl

theorem actualAtlasCoverTangentBasis_gram (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (actualMetricBilinear S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z)).toMatrix
      (actualAtlasCoverTangentBasis S hS s z) =
        actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,actualAtlasCoverTangentBasis_apply,
    actualAtlasCoverTangentBasis_apply]
  exact actualAtlasCover_metric S hS s z _ _

#print axioms actualAtlasCoverTangent_bijective
#print axioms actualAtlasCoverTangentBasis_gram

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis
