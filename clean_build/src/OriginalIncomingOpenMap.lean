import OriginalIncomingQuotient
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
open SourceActualIncomingMetricDeck001
theorem actualIncomingBall_saturation (n:ℕ) (hn:0<n) (U:Set incomingCapBall) :
    (incomingNativeBallMap n) ⁻¹' ((incomingNativeBallMap n) '' U)=
      ⋃ k:ℤ,(incomingMetricDeck n k) '' U := by
  ext q
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨k,hk⟩:=(actualIncomingBallProjection_fibre_int n hn a q).1 eq.symm
    exact mem_iUnion.mpr ⟨k,a,ha,hk.symm⟩
  · intro h
    obtain ⟨k,a,ha,rfl⟩:=mem_iUnion.mp h
    exact ⟨a,ha,(incomingMetricDeck_cover n hn k a).symm⟩
theorem actualIncomingBall_openMap (n:ℕ) (hn:0<n) : IsOpenMap (incomingNativeBallMap n) := by
  intro U op
  apply (actualIncomingBall_quotient n hn).isOpen_preimage.mp
  rw [actualIncomingBall_saturation n hn U]
  exact isOpen_iUnion fun k=>(incomingMetricDeck n k).toHomeomorph.isOpenMap U op
#print axioms actualIncomingBall_openMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
