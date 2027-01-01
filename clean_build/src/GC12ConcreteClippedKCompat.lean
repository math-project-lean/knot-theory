import GC12ConcreteClippedKCtor

noncomputable section
set_option autoImplicit false

open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- Apply the rigid degree-(0,1) adapter to the named K, not to a freshly
elaborated concrete construction. -/
theorem clippedWitnessPairK_pairπ_zero_one
    {M : Type} [TopologicalSpace M]
    (F U : Set M) (S : F → Set M) (J : Set F)
    (b : ↥((⋂ p ∈ J, S p) ∩ F))
    (_hb : b.val ∈ F \ U)
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ F)).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ F) b))
    (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J, S p) ∩ F),
      q.2.val ∈ F \ U → (H q).val ∈ F \ U) :
    let W := (⋂ p ∈ J, S p) ∩ F
    let X : TopCat.{0} := TopCat.of ↥W
    let E : Set X := {x | x.val ∈ F \ U}
    let A : TopPair.{0} := TopPair.ofSubset (X := X) E
    let K := clippedWitnessPairK F U S J b H hH
    DG01.RationalCap.pairπ A 0 ≫ (K.singularChainComplexMap DG01.coeff).hom 0 1 =
      (K.fst.toSSet.chainComplexMap DG01.coeff).hom 0 1 ≫
        DG01.RationalCap.pairπ A 1 :=
  let W := (⋂ p ∈ J, S p) ∩ F
  let X : TopCat.{0} := TopCat.of ↥W
  let E : Set X := {x | x.val ∈ F \ U}
  let A : TopPair.{0} := TopPair.ofSubset (X := X) E
  let K := clippedWitnessPairK F U S J b H hH
  rigidPairπ_hom_zero_one A K

#print axioms clippedWitnessPairK_pairπ_zero_one

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
