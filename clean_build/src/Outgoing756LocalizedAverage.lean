import Outgoing756CyclicAverage
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod


theorem outgoing756_localized_average (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (a : CapFilledCarrier x d n)
    (U : Set ClosedBall4) (hU : IsOpen U) (ha : capBranchedProjection x d n a∈U) :
    letI := capFilledChartedSpace x d n hn
    ∃ (F : CapFilledCarrier x d n → ℝ) (Q : Set (CapFilledCarrier x d n)),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F ∧ (∀ q,F (capFilledPositiveDeck x d n q)=F q) ∧
      F a=0 ∧ IsCompact Q ∧ Q⊆(capBranchedProjection x d n) ⁻¹' U ∧ (∀ q∉Q,F q=1) := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨f,sf,fa,C,hC,cU,out⟩ := outgoing756_localized_cutoff x d n hn a U hU ha
  let D := capFilledPositiveDeck x d n
  let F := outgoing756Average x d n f
  let Q := ⋃ j : Fin n, (D^[j.val]) ⁻¹' C
  have cd : Continuous D := (capFilledPositiveDeck_smooth x d n hn).continuous
  have hQ : IsCompact Q := isCompact_iUnion (fun j : Fin n=>(hC.isClosed.preimage (cd.iterate j.val)).isCompact)
  have subQ : Q ⊆ (capBranchedProjection x d n) ⁻¹' U := by
    intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    have h := cU hj
    change capBranchedProjection x d n (D^[j.val] q)∈U at h
    change capBranchedProjection x d n q∈U
    simpa only [D,originalFullCapProjection_iterate] using h
  have oF : ∀ q∉Q,F q=1 := by
    intro q hq
    apply outgoing756Average_one x d n hn f q
    intro j hj
    apply out
    intro h
    exact hq (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  exact ⟨F,Q,outgoing756Average_smooth x d n hn f sf,
    outgoing756Average_invariant x d n hn f,outgoing756Average_zero x d n f a fa,hQ,subQ,oF⟩
#print axioms outgoing756_localized_average
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
