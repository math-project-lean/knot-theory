import GC12ClippedKEndpointH0Map

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The exact supplied clipped-pair homotopy compares the identity and
terminal induced maps on ordinary rational relative degree-zero homology. -/
theorem clippedWitnessPairK_initial_h0_eq_terminal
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
    𝟙 (A.singularHomology DG01.coeff 0) = A.singularHomologyMap f DG01.coeff 0 := by
  let W := (⋂ p ∈ J, S p) ∩ F
  let X : TopCat.{0} := TopCat.of ↥W
  let E : Set X := {x | x.val ∈ F \ U}
  let A : TopPair.{0} := TopPair.ofSubset (X := X) E
  let k : X ⟶ X := TopCat.ofHom (ContinuousMap.const ↥W b)
  let f : A ⟶ A := TopPair.ofSubsetMap k (fun _ _ => hb)
  let K : TopPair.Homotopy
      (TopPair.ofSubsetMap (𝟙 X) (fun (x : X) (hx : x ∈ E) => hx)) f :=
    clippedWitnessPairK F U S J b H hH
  have h := K.congr_singularHomologyMap DG01.coeff 0
  rw [TopPair.ofSubsetMap_id (B := E) (fun _ hx => hx),
    TopPair.singularHomologyMap_id] at h
  exact h

#print axioms clippedWitnessPairK_initial_h0_eq_terminal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
