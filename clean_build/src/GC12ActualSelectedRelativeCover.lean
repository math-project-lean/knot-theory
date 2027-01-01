import GC12ActualV5RationalH0ClassifiedFace

set_option autoImplicit false

open Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Relative openness and coverage of the literal clips of the already
selected original balls, on exactly the original finite label set. -/
theorem actualSelectedRelativeOpenCover
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (hOpen : ∀ p, IsOpen (S p))
    (hCover : range (inclusion (actualBoundary x d n hn) true) ⊆ ⋃ p ∈ a, S p) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    (∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  change (∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i
  constructor
  · intro i
    exact (hOpen i.val).preimage continuous_subtype_val
  · intro q _
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hCover q.property)
    obtain ⟨hpa,hq⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨p,hpa⟩,hq⟩

#print axioms actualSelectedRelativeOpenCover

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
