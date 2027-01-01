import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OriginalFilledProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074
open SourceCapFullDiskTransition SourceCapPositiveDeckMonodromy SourceCapFilledPositiveDeckHomeomorphism074
open GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact
#check IsClosedMap.isQuotientMap
#check capFilledPositiveDeckHomeomorph
#print SourceCapComplement
theorem outgoingProjection_onto : Surjective (capBranchedProjection x d n) := by
  intro p
  by_cases h : p.val ∈ sourceCapDivisor x d
  · obtain ⟨a,ha⟩ := h
    exact ⟨.inr a,Subtype.ext ((capBranchedProjection_axis x d n a).trans ha)⟩
  · let b : SourceCapComplement x d := ⟨p,h⟩
    obtain ⟨u,hu⟩ := capCyclicCoverProjection_surjective x d n b
    exact ⟨.inl u,congrArg Subtype.val hu⟩
include hn in
theorem outgoingProjection_quotient : IsQuotientMap (capBranchedProjection x d n) := by
  letI := capFilled_compactSpace x d n hn
  have hc := capBranchedProjection_continuous x d n
  have closed : IsClosedMap (capBranchedProjection x d n) := fun C hC => (hC.isCompact.image hc).isClosed
  exact closed.isQuotientMap hc (outgoingProjection_onto x d n)
include hn in
theorem outgoingProjection_open : IsOpenMap (capBranchedProjection x d n) := by
  intro U hU
  apply (outgoingProjection_quotient x d n hn).isOpen_preimage.mp
  let T := capFilledPositiveDeck x d n
  have sat : capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' U) =
      ⋃ k : Fin n,(T^[k.val]) ⁻¹' U := by
    ext r
    constructor
    · rintro ⟨s,hs,eq⟩
      obtain ⟨k,hk,h⟩ := (outgoingProjection_fibres x d n hn r s).mp eq.symm
      refine mem_iUnion.mpr ⟨⟨k,hk⟩,?_⟩
      change (capFilledPositiveDeck x d n)^[k] r ∈ U
      rwa [h]
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨T^[k.val] r,hk,outgoingProjection_iterate x d n k.val r⟩
  rw [sat]
  exact isOpen_iUnion (fun k => hU.preimage ((capFilledPositiveDeckHomeomorph x d n hn).continuous.iterate k.val))
#print axioms outgoingProjection_open
#print axioms outgoingProjection_quotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
