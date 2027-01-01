import GC12ClippedKEndpointH0Map
import GC12ClippedKInitialH0Compare

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The original clipped pair has zero ordinary rational relative H₀, for
the same supplied homotopy and original face endpoint. -/
theorem clippedWitnessPairK_rational_relative_h0_isZero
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
    CategoryTheory.Limits.IsZero (A.singularHomology DG01.coeff 0) := by
  have hi := clippedWitnessPairK_initial_h0_eq_terminal F U S J b hb H hH
  have hz := clippedWitnessPairK_endpoint_h0_map_zero F U S J b hb H hH
  exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr (hi.trans hz)

#print axioms clippedWitnessPairK_rational_relative_h0_isZero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
