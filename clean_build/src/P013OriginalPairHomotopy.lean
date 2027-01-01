import P013OriginalPairRestriction
import P023HistoricalDR03

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible

/-- The combinatorial staircase of the actual pair homotopy; both pair
components retain the original maps and the same interval simplex. -/
def ofOriginalPairHomotopy {P Q : SSetPair.{0}} {f g : P ⟶ Q}
    (H : SSetPair.Homotopy f g) : PairHomotopy f g where
  total := H.right.toSimplicialObjectHomotopy
  boundary := H.left.toSimplicialObjectHomotopy
  compat n i := by
    ext s
    change Q.hom.app _
      ((SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ H.left.h).app _
        (SSet.prodStdSimplex₁.nonDegenerateEquiv i).val) =
      (SSet.yonedaEquiv.symm (P.hom.app _ s) ▷ Δ[1] ≫ H.right.h).app _
        (SSet.prodStdSimplex₁.nonDegenerateEquiv i).val
    change ((SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ H.left.h ≫ Q.hom).app _)
      (SSet.prodStdSimplex₁.nonDegenerateEquiv i).val = _
    rw [← H.w, ← Category.assoc, ← comp_whiskerRight]
    have hy : SSet.yonedaEquiv.symm s ≫ P.hom =
        SSet.yonedaEquiv.symm (P.hom.app (op ⦋n⦌) s) := by
      exact SSet.yonedaEquiv_symm_comp s P.hom
    rw [hy]
    rfl

#print axioms ofOriginalPairHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible
