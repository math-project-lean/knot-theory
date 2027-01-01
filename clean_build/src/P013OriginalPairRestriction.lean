import P013AdmissibleHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD01

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
open CategoryTheory Opposite
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible

variable {P Q : SSetPair.{0}} (K : P.right.Subcomplex) (L : Q.right.Subcomplex)
  {f g : P ⟶ Q}
  (hf : K ≤ L.preimage f.right) (hg : K ≤ L.preimage g.right)
  (H : PairHomotopy f g)
  (hH : ∀ (n : ℕ) (i : Fin (n+1)) (s : P.right _⦋n⦌),
    s ∈ K.obj (op ⦋n⦌) → H.total.h i s ∈ L.obj (op ⦋n+1⦌))

/-- Restriction uses the exact same pair construction as original SC20.
The boundary subcomplex is the literal preimage of admissibility. -/
def restrictOriginalPairHomotopy :
    PairHomotopy (SSetPair.restrictMap f hf) (SSetPair.restrictMap g hg) where
  total := restrictHomotopy K L f.right g.right hf hg H.total hH
  boundary := restrictHomotopy (K.preimage P.hom) (L.preimage Q.hom) f.left g.left
    (by
      intro a s hs
      change Q.hom.app a (f.left.app a s) ∈ L.obj a
      have he := ConcreteCategory.congr_hom (congrArg (fun j : P.left ⟶ Q.right => j.app a) f.hom.w) s
      change Q.hom.app a (f.left.app a s) = f.right.app a (P.hom.app a s) at he
      rw [he]
      exact hf a hs)
    (by
      intro a s hs
      change Q.hom.app a (g.left.app a s) ∈ L.obj a
      have he := ConcreteCategory.congr_hom (congrArg (fun j : P.left ⟶ Q.right => j.app a) g.hom.w) s
      change Q.hom.app a (g.left.app a s) = g.right.app a (P.hom.app a s) at he
      rw [he]
      exact hg a hs)
    H.boundary (by
      intro n i s hs
      change Q.hom.app _ (H.boundary.h i s) ∈ L.obj _
      have he := ConcreteCategory.congr_hom (H.compat n i) s
      change Q.hom.app _ (H.boundary.h i s) = H.total.h i (P.hom.app _ s) at he
      rw [he]
      exact hH n i (P.hom.app _ s) hs)
  compat n i := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.compat n i) s.val

/-- Both absolute and boundary staircases commute with the original
restriction inclusions, on the nose. -/
theorem restrictOriginalPairHomotopy_total_ι (n : ℕ) (i : Fin (n+1)) :
    (restrictOriginalPairHomotopy K L hf hg H hH).total.h i ≫
      (Q.restrictι L).right.app (op ⦋n+1⦌) =
    (P.restrictι K).right.app (op ⦋n⦌) ≫ H.total.h i := rfl

#print axioms restrictOriginalPairHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible
