import IncomingPhysicalMiddle
import Incoming713ActualConnector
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
theorem originalIncoming_endpointFixedPuncturedApprox (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (a b : incomingCapBall) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor)
    {l:ℝ} (path : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) univ a b l)
    (eps:ℝ) (he:0<eps) :
    ∃ j,ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (incomingCapDivisorᶜ) a b j ∧ j<l+eps := by
  obtain ⟨w,k,mid,budget,ta,tb,ca,cb⟩ := incomingPhysicalMiddleAndBudget x d S hS hn a b ha hb path eps he
  let I := 𝓘(ℝ,E4)
  let G := incomingGlobalTensor x d S hn
  have start := originalIncomingEndpointConnector a a G w ta ca
  have finish := ambientPathLength_reverse I G _ (originalIncomingEndpointConnector a b G w tb cb)
  refine ⟨_,(start.join mid).join finish,?_⟩
  linarith only [budget]
theorem originalIncoming_actualAxisDistance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (a b : incomingCapBall) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor) :
    ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (incomingCapDivisorᶜ) a b =
    ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) univ a b :=
  truePathInfimum_eq_of_endpointApprox _ _ _ _ (subset_univ _) a b
    (fun _ p ε he=>originalIncoming_endpointFixedPuncturedApprox x d S hS hn a b ha hb p ε he)
#print axioms originalIncoming_actualAxisDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
