import GC12ConcreteClippedKCtor

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The terminal map of the same original clipped-pair homotopy factors
through its literal face at its original endpoint b. -/
theorem clippedWitnessPairK_endpoint_factor
    {M : Type} [TopologicalSpace M]
    (F U : Set M) (S : F → Set M) (J : Set F)
    (b : ↥((⋂ p ∈ J, S p) ∩ F))
    (hb : b.val ∈ F \ U)
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ F)).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ F) b))
    (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J, S p) ∩ F),
      q.2.val ∈ F \ U → (H q).val ∈ F \ U) :
    let W := (⋂ p ∈ J, S p) ∩ F
    let X : TopCat.{0} := TopCat.of ↥W
    let E : Set X := {x | x.val ∈ F \ U}
    let A : TopPair.{0} := TopPair.ofSubset (X := X) E
    let k : X ⟶ X := TopCat.ofHom (ContinuousMap.const ↥W b)
    let f : A ⟶ A := TopPair.ofSubsetMap k (fun _ _ => hb)
    let _K : TopPair.Homotopy
        (TopPair.ofSubsetMap (𝟙 X) (fun (x : X) (hx : x ∈ E) => hx)) f :=
      clippedWitnessPairK F U S J b H hH
    ∃ g : A.fst ⟶ A.snd, g ≫ A.map = TopPair.Hom.fst f := by
  let W := (⋂ p ∈ J, S p) ∩ F
  let X : TopCat.{0} := TopCat.of ↥W
  let E : Set X := {x | x.val ∈ F \ U}
  let A : TopPair.{0} := TopPair.ofSubset (X := X) E
  let g : A.fst ⟶ A.snd := TopCat.ofHom (ContinuousMap.const X (⟨b,hb⟩ : ↥E))
  refine ⟨g,?_⟩
  ext x
  rfl

#print axioms clippedWitnessPairK_endpoint_factor

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
