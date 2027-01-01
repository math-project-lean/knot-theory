import Incoming727RelativeMiddleTwoSided
import Incoming714RelativeConnector
import OriginalLengthInfimumCriterion
import FullCapIntrinsicMetricLaws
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
theorem originalIncoming727_relativeEndpointFixedTwoSided (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (V : Set E4) (ov : IsOpen V) (vball : V⊆(incomingCapBall : Set E4))
    (a b : incomingCapBall) (avV : a.val∈V) (bvV : b.val∈V) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor)
    {l:ℝ} (path : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val ⁻¹' V : Set incomingCapBall) a b l)
    (eps:ℝ) (he:0<eps) :
    ∃ j,ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) {z : incomingCapBall | z.val∈V ∧ z∉incomingCapDivisor} a b j ∧ |j-l|<eps := by
  obtain ⟨w,k,mid,budget,ta,tb,ca,cb⟩ := incoming727RelativeMiddleTwoSided x d S hS hn V ov vball a b avV bvV ha hb path eps he
  let I := 𝓘(ℝ,E4)
  let G := incomingGlobalTensor x d S hn
  have start := originalIncomingRelativeEndpointConnector a a V vball G w ta ca
  have finish := ambientPathLength_reverse I G _ (originalIncomingRelativeEndpointConnector a b V vball G w tb cb)
  refine ⟨_,(start.join mid).join finish,?_⟩
  simpa only [add_assoc,add_comm,add_left_comm] using budget
#print axioms originalIncoming727_relativeEndpointFixedTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
