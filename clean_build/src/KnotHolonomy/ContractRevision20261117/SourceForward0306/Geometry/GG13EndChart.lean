import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical

/-! Same-unit GG13 physical end-chart curvature calculation. The map is the
actual native physicalEndBoundary composed with the actual physical end chart
inverse. It is not an arbitrary smooth map supplied as an input. hAb is the
original boundary condition. Full selected-cover Cartan matching is separate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Actual physical end boundary map in the actual original 4D end chart. -/
def actualEndChartBoundary (side : Bool)
    (a : physicalEndOpen S.completion side) :
    EuclideanSpace ℝ (Fin 4) →
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact physicalEndBoundary S.completion side ∘ (extChartAt (𝓡 4) a).symm

/-- C∞ uses the actual physical end-boundary map, not a new smoothness premise. -/
theorem actualEndChartBoundary_smooth (side : Bool)
    (a : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 3) ∞ (actualEndChartBoundary S side a)
      (extChartAt (𝓡 4) a).target := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (physicalEndBoundary_contMDiff S.completion side).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm a)

/-- All four physical chart tangent slots, not only the original spatial pair.
There is no new hFlat, connection, profile, solution, or arbitrary chosen frame. -/
theorem original_physical_end_chart_curvature_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (a : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ z ∈ (extChartAt (𝓡 4) a).target,
      ∀ v w : EuclideanSpace ℝ (Fin 4),
        matrixFormCurvature
          (coordinatePullback (𝓡 3) (S.boundary side).val
            (actualEndChartBoundary S side a)) z v w = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro z hz v w
  exact original_boundary_pullback_flat S hAb side (actualEndChartBoundary S side a)
    (extChartAt (𝓡 4) a).target (isOpen_extChartAt_target a)
    (actualEndChartBoundary_smooth S side a) z hz v w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart.actualEndChartBoundary_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart.original_physical_end_chart_curvature_zero
