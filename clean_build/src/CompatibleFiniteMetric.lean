import ConnectedEMetricFinite
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {X : Type*} [T : TopologicalSpace X] [PreconnectedSpace X]
@[instance_reducible] def compatibleEMetric_toMetric (D : EMetricSpace X)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) : MetricSpace X :=
  @EMetricSpace.toMetricSpace X D (compatibleEMetric_finite D same)
theorem compatibleEMetric_toMetric_edist (D : EMetricSpace X)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) :
    (compatibleEMetric_toMetric D same).toEMetricSpace.edist=D.edist := rfl
theorem compatibleEMetric_toMetric_topology (D : EMetricSpace X)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) :
    (compatibleEMetric_toMetric D same).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=T := same

theorem compatibleCompactEMetric_uniform_bound [CompactSpace X] (D : EMetricSpace X)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) :
    ∃ C : ℝ,0≤C ∧ ∀ a b,D.edist a b≤ENNReal.ofReal C := by
  let M := compatibleEMetric_toMetric D same
  have old : @CompactSpace X T := inferInstance
  have hc : @CompactSpace X M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := same.symm ▸ old
  have cp := @isCompact_univ X M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hc
  have bd := @IsCompact.isBounded X M.toPseudoMetricSpace univ cp
  obtain ⟨C,hC⟩ := (@Metric.isBounded_iff X M.toPseudoMetricSpace univ).mp bd
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro a b
  have h := hC (mem_univ a) (mem_univ b)
  calc
    D.edist a b = ENNReal.ofReal (@dist X M.toDist a b) := @edist_dist X M.toPseudoMetricSpace a b
    _ ≤ ENNReal.ofReal (max 0 C) := ENNReal.ofReal_le_ofReal (h.trans (le_max_right _ _))

open KnotHolonomy.Geometry.SeifertRadialPushIn
 theorem originalClosedBall_compatible_uniform_bound (D : EMetricSpace ClosedBall4)
    (same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace ClosedBall4)) :
    ∃ C : ℝ,0≤C ∧ ∀ a b,D.edist a b≤ENNReal.ofReal C := by
  letI := originalClosedBall_preconnected
  letI := originalClosedBall_compact
  exact compatibleCompactEMetric_uniform_bound D same
#print axioms compatibleEMetric_toMetric
#print axioms compatibleEMetric_toMetric_edist
#print axioms compatibleEMetric_toMetric_topology
#print axioms compatibleCompactEMetric_uniform_bound
#print axioms originalClosedBall_compatible_uniform_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
