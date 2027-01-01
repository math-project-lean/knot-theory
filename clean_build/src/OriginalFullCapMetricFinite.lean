import OriginalFullCapConnected
import OriginalFullTopologyPair
import CompatibleFiniteMetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalFullCap_physicalMetricFinite (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ p,∀ v : TangentSpace (𝓡∂ 4) p,v≠0 → 0<g p v v) →
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    (∀ a b,ambientIntrinsic (𝓡∂ 4) g univ a b≠⊤) ∧
    ∃ M : MetricSpace (CapFilledCarrier x d n),
      (∀ a b,M.toEMetricSpace.edist a b=ambientIntrinsic (𝓡∂ 4) g univ a b) ∧
      M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (CapFilledCarrier x d n)) ∧
      ∃ C : ℝ,0≤C ∧ ∀ a b,ambientIntrinsic (𝓡∂ 4) g univ a b≤ENNReal.ofReal C := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  letI := originalFullCap_preconnected x d n
  intro pos cg
  let A := compactPhysicalEMetric (𝓡∂ 4) g pos cg
  have top : A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (CapFilledCarrier x d n)) :=
    physicalTopologyEq (𝓡∂ 4) g pos cg
  exact ⟨compatibleEMetric_finite A top, compatibleEMetric_toMetric A top, fun _ _=>rfl,
    top,compatibleCompactEMetric_uniform_bound A top⟩
#print axioms originalFullCap_physicalMetricFinite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
