import GC12ActualSelectedRelativeCover

noncomputable section
set_option autoImplicit false

open Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The original ambient clip and the relative intersection use the same
selected labels. The homeomorphism only changes subtype nesting. -/
def actualSelectedIntersectionCarrierHomeomorph
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    ↥((⋂ p ∈ J, S p) ∩ F) ≃ₜ ↥(⋂ i ∈ Ja, Q i) := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let W := (⋂ p ∈ J, S p) ∩ F
  let V := ⋂ i ∈ Ja, Q i
  change ↥W ≃ₜ ↥V
  let forward : ↥W → ↥V := fun z => ⟨⟨z.val,z.property.2⟩, by
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro hi
    exact mem_iInter.mp (mem_iInter.mp z.property.1 i.val) hi⟩
  let backward : ↥V → ↥W := fun z => ⟨z.val.val, by
    refine ⟨?_,z.val.property⟩
    apply mem_iInter.mpr
    intro p
    apply mem_iInter.mpr
    intro hp
    let i : ↥a := ⟨p,hJa hp⟩
    have hi : i ∈ Ja := hp
    exact mem_iInter.mp (mem_iInter.mp z.property i) hi⟩
  refine
    { toEquiv :=
        { toFun := forward
          invFun := backward
          left_inv := fun z => Subtype.ext (show (backward (forward z)).val = z.val from rfl)
          right_inv := fun z => Subtype.ext (Subtype.ext
            (show (forward (backward z)).val.val = z.val.val from rfl)) }
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The carrier map commutes with the original ambient inclusion and
therefore reads the exact same distinguished face on either presentation. -/
theorem actualSelectedIntersectionCarrier_overAmbient
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a)
    (z : ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true))) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let U := range (actualInteriorInclusion x d n hn)
    let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
    (e z).val.val = z.val ∧ ((e z).val.val ∈ F \ U ↔ z.val ∈ F \ U) :=
  ⟨rfl,Iff.rfl⟩

#print axioms actualSelectedIntersectionCarrierHomeomorph
#print axioms actualSelectedIntersectionCarrier_overAmbient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
