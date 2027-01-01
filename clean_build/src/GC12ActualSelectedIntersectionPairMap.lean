import GC12ActualSelectedIntersectionCarrier

noncomputable section
set_option autoImplicit false

open CategoryTheory Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The checked canonical carrier map, as a map of the two literal clipped
pairs with their original distinguished face inclusions. -/
def actualSelectedIntersectionPairMap
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let U := range (actualInteriorInclusion x d n hn)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    let X := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
    let Y := TopCat.of ↥(⋂ i ∈ Ja, Q i)
    let E : Set X := {z | z.val ∈ F \ U}
    let E' : Set Y := {z | z.val.val ∈ F \ U}
    TopPair.ofSubset (X := X) E ⟶ TopPair.ofSubset (X := Y) E' := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let U := range (actualInteriorInclusion x d n hn)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let X := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
  let Y := TopCat.of ↥(⋂ i ∈ Ja, Q i)
  let E : Set X := {z | z.val ∈ F \ U}
  let E' : Set Y := {z | z.val.val ∈ F \ U}
  change TopPair.ofSubset (X := X) E ⟶ TopPair.ofSubset (X := Y) E'
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  let f : X ⟶ Y := TopCat.ofHom ⟨e,e.continuous⟩
  have hf : MapsTo f E E' := by
    intro z hz
    change (e z).val.val ∈ F \ U
    exact (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa z).2.mpr hz
  exact TopPair.ofSubsetMap f hf

#print axioms actualSelectedIntersectionPairMap

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
