import P013OriginalPairHomotopy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  (R : C)

/-- Our explicit cokernel descent is exactly the original relative prism,
not merely a homotopy with the same endpoints. -/
theorem originalPairPrism_eq {P Q : SSetPair.{0}} {f g : P ⟶ Q}
    (H : SSetPair.Homotopy f g) (p q : ℕ) :
    (PairHomotopy.relativeHomotopy R (ofOriginalPairHomotopy H)).hom p q =
      (H.chainComplexMap R).hom p q := by
  apply (cancel_epi ((P.chainComplexπ R).f p)).1
  rw [PairHomotopy.relativeHomotopy_π, SSetPair.Homotopy.chainComplexMap_hom]
  rfl

/-- In particular the original clipped and transported TopPair prisms
are recovered exactly after inclusion and the original rational quotient. -/
theorem originalTopPairPrism_eq {P Q : TopPair.{0}} {f g : P ⟶ Q}
    (H : TopPair.Homotopy f g) (p q : ℕ) :
    (PairHomotopy.relativeHomotopy R (ofOriginalPairHomotopy H.toSSetPair)).hom p q =
      (H.singularChainComplexMap R).hom p q :=
  originalPairPrism_eq R H.toSSetPair p q

#print axioms originalPairPrism_eq
#print axioms originalTopPairPrism_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible
