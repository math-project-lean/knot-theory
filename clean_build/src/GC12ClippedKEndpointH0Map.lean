import GC12ClippedKEndpointFactor

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The terminal endpoint of the exact supplied clipped-pair homotopy
induces zero in degree zero of ordinary rational relative singular homology. -/
theorem clippedWitnessPairK_endpoint_h0_map_zero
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
    A.singularHomologyMap f DG01.coeff 0 = 0 := by
  let W := (⋂ p ∈ J, S p) ∩ F
  let X : TopCat.{0} := TopCat.of ↥W
  let E : Set X := {x | x.val ∈ F \ U}
  let A : TopPair.{0} := TopPair.ofSubset (X := X) E
  let k : X ⟶ X := TopCat.ofHom (ContinuousMap.const ↥W b)
  let f : A ⟶ A := TopPair.ofSubsetMap k (fun _ _ => hb)
  obtain ⟨g,hg⟩ := clippedWitnessPairK_endpoint_factor F U S J b hb H hH
  exact TopPair.singularHomologyMap_eq_zero_of_fac f DG01.coeff g hg 0

#print axioms clippedWitnessPairK_endpoint_h0_map_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
