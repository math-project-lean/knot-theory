import GC12ActualSelectedSameHConjugation

noncomputable section
set_option autoImplicit false

open CategoryTheory Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The exact conjugated H gives the original TopPair homotopy on the
physical intersection, with the same image of the original face point b. -/
def actualSelectedIntersectionTransportedPairH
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
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    let V := ⋂ i ∈ Ja, Q i
    let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
    let U := range (actualInteriorInclusion x d n hn)
    let Y : TopCat.{0} := TopCat.of ↥V
    let E : Set Y := {y | y.val.val ∈ F \ U}
    let A := TopPair.ofSubset (X := Y) E
    let k : Y ⟶ Y := TopCat.ofHom (ContinuousMap.const ↥V (e b))
    let e_b_in_face : e b ∈ E :=
      (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa b).2.mpr hb
    TopPair.Homotopy
        (TopPair.ofSubsetMap (𝟙 Y) (fun (y : Y) (hy : y ∈ E) => hy) : A ⟶ A)
        (TopPair.ofSubsetMap k (fun _ _ => e_b_in_face)) :=
  let F := range (inclusion (actualBoundary x d n hn) true)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let V := ⋂ i ∈ Ja, Q i
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  let U := range (actualInteriorInclusion x d n hn)
  let Y : TopCat.{0} := TopCat.of ↥V
  let E : Set Y := {y | y.val.val ∈ F \ U}
  let k : Y ⟶ Y := TopCat.ofHom (ContinuousMap.const ↥V (e b))
  let H' : (TopCat.Hom.hom (𝟙 Y)).Homotopy k.hom :=
    actualSelectedIntersectionConjugateH x d n hn S a J hJa b H
  let hE : ∀ (t : unitInterval) (y : Y), y ∈ E → H' (t,y) ∈ E :=
    fun t y hy =>
      (actualSelectedIntersectionConjugateH_sameWitness x d n hn S a J hJa b H hb hH).2.2
        (t,y) hy
  TopPair.ofSubsetHomotopy H' hE

#print axioms actualSelectedIntersectionTransportedPairH

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
