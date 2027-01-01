import TE06ActualDiagonalTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalRawCrossFunctional (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    RationalFunctional (actualProduct X Y) (p+q) :=
  (originalTensorPairing X Y p q a b).comp ((actualAWChainMap X Y).f (p+q)).hom

theorem originalRawCross_generator (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (z : originalSimplex (actualProduct X Y) (p+q)) :
    originalRawCrossFunctional X Y p q a b (originalUnit (actualProduct X Y) z) =
      a (originalUnit X (selectedSimplex X (originalSimplexPush (actualProductFst X Y) z) (awFront p q))) *
      b (originalUnit Y (selectedSimplex Y (originalSimplexPush (actualProductSnd X Y) z) (awBack p q))) := by
  change tensorRationalFunctional X Y p q a b
    (awTotalComponent X Y (p+q) ⟨(p,q),rfl⟩
      ((actualAWChainMap X Y).f (p+q) (originalUnit (actualProduct X Y) z))) = _
  rw [actualAWChainMap_original_unit_component]
  change tensorRationalFunctional X Y p q a b
    (originalUnit X (selectedSimplex X (originalSimplexPush (actualProductFst X Y) z) (awFront p q)) ⊗ₜ[ℚ]
      originalUnit Y (selectedSimplex Y (originalSimplexPush (actualProductSnd X Y) z) (awBack p q))) = _
  exact tensorRationalFunctional_pure X Y p q a b _ _

def originalRawCupFunctional (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q) : RationalFunctional X (p+q) :=
  originalRationalPull (originalDiagonal X) (p+q) (originalRawCrossFunctional X X p q a b)

private theorem diagonal_fst_simplex (X : TopCat.{0}) (n : ℕ) (s : originalSimplex X n) :
    originalSimplexPush (actualProductFst X X) (originalSimplexPush (originalDiagonal X) s) = s := by
  apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro v
  change TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)
    (mapOriginalSimplex (actualProductFst X X) (mapOriginalSimplex (originalDiagonal X) s)) v = _
  rw [mapOriginalSimplex_coordinates_apply, mapOriginalSimplex_coordinates_apply]
  rfl

private theorem diagonal_snd_simplex (X : TopCat.{0}) (n : ℕ) (s : originalSimplex X n) :
    originalSimplexPush (actualProductSnd X X) (originalSimplexPush (originalDiagonal X) s) = s := by
  apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro v
  change TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)
    (mapOriginalSimplex (actualProductSnd X X) (mapOriginalSimplex (originalDiagonal X) s)) v = _
  rw [mapOriginalSimplex_coordinates_apply, mapOriginalSimplex_coordinates_apply]
  rfl

theorem originalRawCup_generator (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q) (s : originalSimplex X (p+q)) :
    originalRawCupFunctional X p q a b (originalUnit X s) =
      a (originalUnit X (selectedSimplex X s (awFront p q))) *
      b (originalUnit X (selectedSimplex X s (awBack p q))) := by
  change originalRawCrossFunctional X X p q a b
    ((originalChainPush (originalDiagonal X)).f (p+q) (originalUnit X s)) = _
  rw [originalChainPush_unit, originalRawCross_generator, diagonal_fst_simplex, diagonal_snd_simplex]

#print axioms originalRawCross_generator
#print axioms originalRawCup_generator

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
