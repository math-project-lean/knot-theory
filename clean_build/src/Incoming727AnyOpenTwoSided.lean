import Incoming727RelativeReassembly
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
theorem originalIncoming727_anyOpenTwoSided (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (U : Set incomingCapBall) (op : IsOpen U)
    (a b : incomingCapBall) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor)
    (l : ℝ) (path : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) U a b l)
    (ε : ℝ) (he : 0<ε) :
    ∃ j,ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (U \ incomingCapDivisor) a b j ∧ |j-l|<ε := by
  obtain ⟨T,ot,hT⟩ := isOpen_induced_iff.mp op
  let V : Set E4 := T ∩ (incomingCapBall : Set E4)
  have ov : IsOpen V := ot.inter incomingCapBall.isOpen
  have sub : V⊆(incomingCapBall:Set E4) := inter_subset_right
  have rep (q : incomingCapBall) : q.val∈V ↔ q∈U := by
    change q.val∈T ∧ q.val∈(incomingCapBall:Set E4) ↔ _
    rw [←hT]
    exact and_iff_left q.property
  have vdom : (Subtype.val ⁻¹' V : Set incomingCapBall)=U := Set.ext rep
  have pdom : {q:incomingCapBall | q.val∈V ∧ q∉incomingCapDivisor}=U \ incomingCapDivisor := by
    ext q
    exact and_congr_left (fun _=>rep q)
  have ends := ambientPathLength_endpoints 𝓘(ℝ,E4) path
  have vp : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val ⁻¹' V : Set incomingCapBall) a b l := by
    rwa [vdom]
  obtain ⟨j,hj,hb⟩ := originalIncoming727_relativeEndpointFixedTwoSided x d S hS hn V ov sub a b
    ((rep _).2 ends.1) ((rep _).2 ends.2) ha hb vp ε he
  exact ⟨j,by rwa [pdom] at hj,hb⟩
#print axioms originalIncoming727_anyOpenTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
