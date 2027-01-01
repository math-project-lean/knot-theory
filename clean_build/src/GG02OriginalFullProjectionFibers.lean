import GG02OriginalProjectionFibers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalFullCapProjection_fiber_iff_orbit (hn : 0<n) (a b : CapFilledCarrier x d n) :
    capBranchedProjection x d n a=capBranchedProjection x d n b ↔
      ∃ j : Fin n,a=(capFilledPositiveDeck x d n)^[j.val] b := by
  constructor
  · intro h
    cases a with
    | inl e =>
      cases b with
      | inl f =>
        have hc : capCyclicCoverProjection x d n e=capCyclicCoverProjection x d n f := Subtype.ext h
        obtain ⟨j,hj⟩ := originalCapCover_sameFiber_orbit x d n hn e f hc
        refine ⟨j,?_⟩
        change capCoverInclusion x d n e=(capFilledPositiveDeck x d n)^[j.val] (capCoverInclusion x d n f)
        rw [capFilledPositiveDeck_iterate_cover,hj]
      | inr p =>
        have hval := congrArg Subtype.val h
        change (capCyclicCoverProjection x d n e).val.val=(sourceCap x d).map p at hval
        exact False.elim ((capCyclicCoverProjection x d n e).property (hval.symm ▸ mem_range_self p))
    | inr p =>
      cases b with
      | inl e =>
        have hval := congrArg Subtype.val h.symm
        change (capCyclicCoverProjection x d n e).val.val=(sourceCap x d).map p at hval
        exact False.elim ((capCyclicCoverProjection x d n e).property (hval.symm ▸ mem_range_self p))
      | inr q =>
        have hval := congrArg Subtype.val h
        have hpq : p=q := (sourceCap x d).isClosedEmbedding.injective hval
        subst q
        exact ⟨⟨0,hn⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact originalFullCapProjection_iterate x d n b j.val
#print axioms originalFullCapProjection_fiber_iff_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
