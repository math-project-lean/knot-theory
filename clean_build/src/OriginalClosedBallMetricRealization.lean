import CompatibleFiniteMetric
noncomputable section
set_option autoImplicit false
open KnotHolonomy.Geometry.SeifertRadialPushIn
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
@[instance_reducible] def originalClosedBall_toMetric (D : EMetricSpace ClosedBall4)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4)) : MetricSpace ClosedBall4 := by
  letI := originalClosedBall_preconnected
  exact compatibleEMetric_toMetric D same

theorem originalClosedBall_metric_realization (D : EMetricSpace ClosedBall4)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4)) :
    ∃ M : MetricSpace ClosedBall4,
      M.toEMetricSpace.edist=D.edist ∧
      M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4) ∧
      ∃ C : ℝ,0≤C ∧ ∀ a b,D.edist a b≤ENNReal.ofReal C := by
  exact ⟨originalClosedBall_toMetric D same,rfl,same,originalClosedBall_compatible_uniform_bound D same⟩
#print axioms originalClosedBall_toMetric
#print axioms originalClosedBall_metric_realization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
