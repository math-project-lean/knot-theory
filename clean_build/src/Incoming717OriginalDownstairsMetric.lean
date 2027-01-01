import Incoming717ProjectedTopology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u

open SourceActualIncomingMetricDeck001 SourceActualIncomingBallCover001

theorem originalIncomingOrbitMetricRealization (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n) :
    let ρ := ambientIntrinsic (𝓘(ℝ,E4)) (incomingGlobalTensor x d S hn) univ
    let T := incomingMetricDeck n 1
    let f := incomingNativeBallMap n
    ∃ D : MetricSpace incomingCapBall,
      (∀ a b,D.toEMetricSpace.edist (f a) (f b)=finiteDeckDistance n T ρ a b) ∧
      D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace incomingCapBall) ∧
      (∀ a r,f '' {b | ρ a b<r}={y | D.toEMetricSpace.edist (f a) y<r} ∧
        f '' {b | ρ a b≤r}={y | D.toEMetricSpace.edist (f a) y≤r}) := by
  obtain ⟨E,up,et⟩ := originalIncomingPhysicalMetricRealization x d S hS hn
  obtain ⟨D,pull,balls⟩ := originalIncomingOrbitEMetric x d S hS hn
  have same : D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace incomingCapBall) := by
    apply projectedBalls_topology_eq (incomingNativeBallMap n) (actualIncomingBall_quotient n hn)
      (actualIncomingBall_openMap n hn) E.toEMetricSpace D et
    intro a r
    rw [up]
    exact (balls a r).1
  let : PreconnectedSpace incomingCapBall := originalIncoming_preconnected
  exact ⟨compatibleEMetric_toMetric D same,pull,same,balls⟩
#print axioms originalIncomingOrbitMetricRealization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
