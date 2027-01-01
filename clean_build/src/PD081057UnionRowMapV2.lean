import PD081057SignedPushoutMapV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 DG08.CurrentMVShortExact

abbrev actualUnionQFunctor := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff

def actualUnionSmallChainIso (Y : TopCat.{0}) (U V : Set Y) :
    (actualOrdinarySmallRow Y U V).X₃ ≅
      (actualOrdinarySmallRow (actualUnionTop Y U V)
        (actualUnionLeft Y U V) (actualUnionRight Y U V)).X₃ :=
  actualUnionQFunctor.mapIso (actualUnionSmallIso Y U V)

/-- A morphism of the two ORIGINAL (+,−)/(+,+) ordinary rows, induced by
literal subtype homeomorphisms and the actual small-cover pushout comparison. -/
def actualUnionRowMap (Y : TopCat.{0}) (U V : Set Y) :
    actualOrdinarySmallRow Y U V ⟶
      actualOrdinarySmallRow (actualUnionTop Y U V) (actualUnionLeft Y U V) (actualUnionRight Y U V) := by
  refine actualSignedPushoutMap _ _
    (qPush (actualUnionIntersectionIso Y U V).inv)
    (qPush (actualUnionLeftIso Y U V).inv)
    (qPush (actualUnionRightIso Y U V).inv)
    (actualUnionSmallChainIso Y U V).hom ?_ ?_ ?_ ?_
  · change actualUnionQFunctor.map (toSSet.map _) ≫ actualUnionQFunctor.map (toSSet.map _) =
      actualUnionQFunctor.map (toSSet.map _) ≫ actualUnionQFunctor.map (toSSet.map _)
    rw [←Functor.map_comp,←Functor.map_comp,←Functor.map_comp,←Functor.map_comp]
    rfl
  · change actualUnionQFunctor.map (toSSet.map _) ≫ actualUnionQFunctor.map (toSSet.map _) =
      actualUnionQFunctor.map (toSSet.map _) ≫ actualUnionQFunctor.map (toSSet.map _)
    rw [←Functor.map_comp,←Functor.map_comp,←Functor.map_comp,←Functor.map_comp]
    rfl
  · change actualUnionQFunctor.map (leftDenominator Y U V) ≫
      actualUnionQFunctor.map (actualUnionSmallIso Y U V).hom =
      actualUnionQFunctor.map (toSSet.map (actualUnionLeftIso Y U V).inv) ≫
      actualUnionQFunctor.map _
    have h := congrArg (fun f => actualUnionQFunctor.map f) (actual_union_small_left Y U V)
    simpa only [actualUnionNestedLeft,Functor.map_comp] using h
  · change actualUnionQFunctor.map (rightDenominator Y U V) ≫
      actualUnionQFunctor.map (actualUnionSmallIso Y U V).hom =
      actualUnionQFunctor.map (toSSet.map (actualUnionRightIso Y U V).inv) ≫
      actualUnionQFunctor.map _
    have h := congrArg (fun f => actualUnionQFunctor.map f) (actual_union_small_right Y U V)
    simpa only [actualUnionNestedRight,Functor.map_comp] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
