import GC12ActualSelectedIntersectionPairInverse

noncomputable section
set_option autoImplicit false

open CategoryTheory Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Carry the established ordinary rational relative H₀ vanishing from
the original ambient clip to the literal same-label physical intersection. -/
theorem actualSelectedPhysicalIntersection_rationalRelativeH0_isZero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a)
    (b : ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)))
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true))).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)) b))
    (hb : b.val ∈ range (inclusion (actualBoundary x d n hn) true) \
      range (actualInteriorInclusion x d n hn))
    (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)),
      q.2.val ∈ range (inclusion (actualBoundary x d n hn) true) \
        range (actualInteriorInclusion x d n hn) →
      (H q).val ∈ range (inclusion (actualBoundary x d n hn) true) \
        range (actualInteriorInclusion x d n hn)) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let U := range (actualInteriorInclusion x d n hn)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    let X : TopCat.{0} := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
    let Y : TopCat.{0} := TopCat.of ↥(⋂ i ∈ Ja, Q i)
    let E : Set X := {z | z.val ∈ F \ U}
    let E' : Set Y := {z | z.val.val ∈ F \ U}
    let _A := TopPair.ofSubset (X := X) E
    let A' := TopPair.ofSubset (X := Y) E'
    CategoryTheory.Limits.IsZero (A'.singularHomology DG01.coeff 0) := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let U := range (actualInteriorInclusion x d n hn)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let X : TopCat.{0} := TopCat.of ↥((⋂ p ∈ J, S p) ∩ F)
  let Y : TopCat.{0} := TopCat.of ↥(⋂ i ∈ Ja, Q i)
  let E : Set X := {z | z.val ∈ F \ U}
  let E' : Set Y := {z | z.val.val ∈ F \ U}
  let A := TopPair.ofSubset (X := X) E
  let A' := TopPair.ofSubset (X := Y) E'
  let G := TopPair.singularHomologyFunctor DG01.coeff 0
  let I : A ≅ A' := actualSelectedIntersectionPairIso x d n hn S a J hJa
  have hZ : CategoryTheory.Limits.IsZero (G.obj A) :=
    clippedWitnessPairK_rational_relative_h0_isZero F U S J b hb H hH
  change CategoryTheory.Limits.IsZero (G.obj A')
  exact hZ.of_iso (G.mapIso I).symm

#print axioms actualSelectedPhysicalIntersection_rationalRelativeH0_isZero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
