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
theorem actualIncomingFullProjection_openMap (n:ℕ) (hn:0<n): IsOpenMap (incomingNativeBallMap n) := by
  let P:=incomingNativeBallMap n
  let D:=incomingMetricDeck n 1
  intro U ou
  apply (actualIncomingBall_quotient n hn).isOpen_preimage.mp
  have sat : P ⁻¹' (P '' U)=⋃ j:Fin n,(D^[j.val]) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨b,hb,e⟩
      obtain ⟨j,hj⟩:=(actualIncomingBallProjection_fibre_fin n hn z b).mp e
      exact mem_iUnion.mpr ⟨j,by change (incomingMetricDeck n 1)^[j.val] z∈U; rwa [←hj]⟩
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact ⟨(D^[j.val]) z,hj,(actualIncomingBallProjection_fibre_fin n hn z _).mpr ⟨j,rfl⟩⟩
  change IsOpen (P ⁻¹' (P '' U))
  rw [sat]
  exact isOpen_iUnion (fun j=>ou.preimage ((incomingMetricDeck n 1).toHomeomorph.continuous.iterate j.val))
#print axioms actualIncomingFullProjection_openMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
