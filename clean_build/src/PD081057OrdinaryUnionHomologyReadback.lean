import PD081057UnionSmallForget
import PD081057OrdinaryUnionAlignmentV3

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap

/-- The forward direction of the actual ordinary union homology comparison
is induced by the original map from small chains into the literal U∪V.
There is no ambient homology cancellation. -/
theorem actual_ordinary_union_homology_comparison_readback
    (Y : TopCat.{0}) (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    (actualAmbientSmallUnionHomologyIso Y U V hU hV n).hom =
      HomologicalComplex.homologyMap
        (actualUnionQFunctor.map (actualUnionSmallToUnion Y U V)) n := by
  let Q := actualUnionQFunctor
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
  let X := actualUnionTop Y U V
  let U' := actualUnionLeft Y U V
  let V' := actualUnionRight Y U V
  let A := (actualUnionSmallChainIso Y U V).hom
  let B := Q.map ((X.smallSingularSubcomplex ![U',V']).ι)
  have hB : (actualOrdinarySmallIso X U' V' (hU.preimage continuous_subtype_val)
        (hV.preimage continuous_subtype_val) (actual_union_cover Y U V) n).hom = H.map B := by
    unfold actualOrdinarySmallIso
    exact TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  have hAB : A ≫ B = Q.map (actualUnionSmallToUnion Y U V) := by
    change Q.map (actualUnionSmallIso Y U V).hom ≫ Q.map ((X.smallSingularSubcomplex ![U',V']).ι) =
      Q.map ((actualUnionSmallIso Y U V).hom ≫ (X.smallSingularSubcomplex ![U',V']).ι)
    exact (Q.map_comp _ _).symm
  change H.map A ≫ (actualOrdinarySmallIso X U' V' (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (actual_union_cover Y U V) n).hom =
      H.map (Q.map (actualUnionSmallToUnion Y U V))
  calc
    _ = H.map A ≫ H.map B := congrArg (fun k => H.map A ≫ k) hB
    _ = H.map (A ≫ B) := (H.map_comp A B).symm
    _ = H.map (Q.map (actualUnionSmallToUnion Y U V)) := congrArg (fun k => H.map k) hAB

#print axioms actual_ordinary_union_homology_comparison_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
