import GC12ActualSelectedIntersectionPairMap

noncomputable section
set_option autoImplicit false

open CategoryTheory Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The inverse of the original canonical pair map comes from the exact
same carrier homeomorphism and the original literal face predicates. -/
def actualSelectedIntersectionPairIso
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
    TopPair.ofSubset (X := X) E ≅ TopPair.ofSubset (X := Y) E' := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let U := range (actualInteriorInclusion x d n hn)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let X := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
  let Y := TopCat.of ↥(⋂ i ∈ Ja, Q i)
  let E : Set X := {z | z.val ∈ F \ U}
  let E' : Set Y := {z | z.val.val ∈ F \ U}
  change TopPair.ofSubset (X := X) E ≅ TopPair.ofSubset (X := Y) E'
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  have he : ∀ z : X, z ∈ E ↔ e z ∈ E' := by
    intro z
    exact (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa z).2.symm
  exact TopPair.ofSubsetIso e he

/-- Both pair identities use the exact existing forward map and the inverse
of the canonical pair isomorphism, not an independently selected map. -/
theorem actualSelectedIntersectionPairInverse_identities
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
    let f := actualSelectedIntersectionPairMap x d n hn S a J hJa
    let I := actualSelectedIntersectionPairIso x d n hn S a J hJa
    f ≫ I.inv = 𝟙 (TopPair.ofSubset (X := X) E) ∧
      I.inv ≫ f = 𝟙 (TopPair.ofSubset (X := Y) E') := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let U := range (actualInteriorInclusion x d n hn)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let X := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
  let Y := TopCat.of ↥(⋂ i ∈ Ja, Q i)
  let E : Set X := {z | z.val ∈ F \ U}
  let E' : Set Y := {z | z.val.val ∈ F \ U}
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  have he : ∀ z : X, z ∈ E ↔ e z ∈ E' := by
    intro z
    exact (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa z).2.symm
  let f := actualSelectedIntersectionPairMap x d n hn S a J hJa
  let I := actualSelectedIntersectionPairIso x d n hn S a J hJa
  have hI : I.hom = f := by
    change (TopPair.ofSubsetIso (B := E) (B' := E') e he).hom = f
    have hIso := TopPair.ofSubsetIso_hom (B := E) (B' := E') e he
    refine hIso.trans ?_
    apply TopPair.hom_ext_of_fst
    ext z
    rfl
  change f ≫ I.inv = 𝟙 (TopPair.ofSubset (X := X) E) ∧
    I.inv ≫ f = 𝟙 (TopPair.ofSubset (X := Y) E')
  constructor
  · calc
      f ≫ I.inv = I.hom ≫ I.inv := congrArg (· ≫ I.inv) hI.symm
      _ = 𝟙 _ := I.hom_inv_id
  · calc
      I.inv ≫ f = I.inv ≫ I.hom := congrArg (I.inv ≫ ·) hI.symm
      _ = 𝟙 _ := I.inv_hom_id

#print axioms actualSelectedIntersectionPairIso
#print axioms actualSelectedIntersectionPairInverse_identities

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
