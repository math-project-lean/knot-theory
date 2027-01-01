import GC12RigidPairPiAdapter

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The exact supplied H, equipped with its original face law, as a homotopy
of the clipped pair. The result type is inferred from ofSubsetHomotopy to
avoid spelling its endpoint membership proofs a second time. -/
def clippedWitnessPairK
    {M : Type} [TopologicalSpace M]
    (F U : Set M) (S : F → Set M) (J : Set F)
    (b : ↥((⋂ p ∈ J, S p) ∩ F))
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ F)).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ F) b))
    (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J, S p) ∩ F),
      q.2.val ∈ F \ U → (H q).val ∈ F \ U) :=
  let W := (⋂ p ∈ J, S p) ∩ F
  let X : TopCat.{0} := TopCat.of ↥W
  let E : Set X := {x | x.val ∈ F \ U}
  let k : X ⟶ X := TopCat.ofHom (ContinuousMap.const ↥W b)
  let H' : (TopCat.Hom.hom (𝟙 X)).Homotopy k.hom := H
  let hE : ∀ (t : unitInterval) (x : X), x ∈ E → H' (t,x) ∈ E :=
    fun t x hx => hH (t,x) hx
  TopPair.ofSubsetHomotopy H' hE

#print axioms clippedWitnessPairK

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
