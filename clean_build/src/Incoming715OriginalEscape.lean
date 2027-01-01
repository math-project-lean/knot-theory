import Incoming714RelativePhysicalPerturbation
import Incoming715LocalEscape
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

theorem originalIncomingActualLocalEscape (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (p : incomingCapBall) (U : Set incomingCapBall) (op : IsOpen U) (hp : p∈U) :
    let I := 𝓘(ℝ,E4)
    let G := incomingGlobalTensor x d S hn
    ∃ V : Set incomingCapBall, IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b l, ambientPathLength I G univ a b l → l<eps →
        ambientPathLength I G U a b l := by
  let : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  exact locallyCompactManifoldActualEscape (𝓘(ℝ,E4)) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous p U op hp
#print axioms originalIncomingActualLocalEscape
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
