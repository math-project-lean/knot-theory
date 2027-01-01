import Incoming714RelativePhysicalPerturbation
import Incoming716Topology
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

theorem originalIncoming_preconnected : PreconnectedSpace incomingCapBall := by
  exact isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:E4) (1:ℝ)).isPreconnected

theorem originalIncomingPhysicalMetricRealization (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n) :
    let I := 𝓘(ℝ,E4)
    let G := incomingGlobalTensor x d S hn
    ∃ D : MetricSpace incomingCapBall,
      D.toEMetricSpace.edist=ambientIntrinsic I G univ ∧
      D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace incomingCapBall) := by
  let : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  let : PreconnectedSpace incomingCapBall := originalIncoming_preconnected
  exact ⟨locallyCompactPhysicalMetric (𝓘(ℝ,E4)) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous,
    locallyCompactPhysicalMetric_spec (𝓘(ℝ,E4)) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous⟩
#print axioms originalIncoming_preconnected
#print axioms originalIncomingPhysicalMetricRealization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
