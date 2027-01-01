import Incoming716EMetric
import Physical707BoundarySmallDiameter
import PhysicalImageTopology
import CompatibleFiniteMetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [T : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [SigmaCompactSpace M] [T2Space M]

theorem locallyCompactPhysicalTopologyEq
    (G : ∀ p : M,TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (pos : ∀ p v,v≠0 → 0<G p v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) :
    (locallyCompactPhysicalEMetric I G pos cg).toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T := by
  apply image_metric_topology_eq_original (id : M→M) IsQuotientMap.id (ambientIntrinsic I G univ) _
    (fun _ _ => le_rfl) _ (originalOpen_isLocallyCompactPhysicalEMetricOpen I G pos cg)
  intro p ε he
  obtain ⟨U,hU,hp,h⟩ := boundaryPhysicalSmallDiameter I G cg p ε he
  exact ⟨U,hU,hp,h p hp⟩

variable [PreconnectedSpace M]
@[instance_reducible] def locallyCompactPhysicalMetric
    (G : ∀ p : M,TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (pos : ∀ p v,v≠0 → 0<G p v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) : MetricSpace M :=
  compatibleEMetric_toMetric (locallyCompactPhysicalEMetric I G pos cg)
    (locallyCompactPhysicalTopologyEq I G pos cg)

theorem locallyCompactPhysicalMetric_spec
    (G : ∀ p : M,TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (pos : ∀ p v,v≠0 → 0<G p v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) :
    (locallyCompactPhysicalMetric I G pos cg).toEMetricSpace.edist=ambientIntrinsic I G univ ∧
    (locallyCompactPhysicalMetric I G pos cg).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=T :=
  ⟨rfl,locallyCompactPhysicalTopologyEq I G pos cg⟩
#print axioms locallyCompactPhysicalTopologyEq
#print axioms locallyCompactPhysicalMetric
#print axioms locallyCompactPhysicalMetric_spec
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
