import GC12RigidPairPiAlias
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

set_option autoImplicit false

open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The original rational pair quotient commutes with the degree-(0,1)
component of the original pair chain homotopy, on a rigid pair. -/
theorem rigidPairπ_hom_zero_one
    (P : TopPair.{0}) {f g : P ⟶ P} (K : TopPair.Homotopy f g) :
    DG01.RationalCap.pairπ P 0 ≫ (K.singularChainComplexMap DG01.coeff).hom 0 1 =
      (K.fst.toSSet.chainComplexMap DG01.coeff).hom 0 1 ≫
        DG01.RationalCap.pairπ P 1 := by
  rw [rigidPairπ_alias P 0, rigidPairπ_alias P 1]
  exact TopPair.Homotopy.singularChainComplexMap_hom
    (P := P) (P' := P) (f := f) (g := g) K DG01.coeff 0 1

#print axioms rigidPairπ_hom_zero_one

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
