import TE06OriginalFlipOnAllShuffle
import TE06OriginalCochainHomotopy
import TE06ActualDiagonalTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalCrossAt_is_cocycle (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle Y c.1.2 b) :
    OriginalRationalCocycle (actualProduct X Y) r (originalCrossAt X Y r c a b) := by
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=r at h
  subst r
  exact originalCrossAWFunctional_is_cocycle X Y p q (actualAWChainMap X Y) a b ha hb

theorem originalRationalPull_cocycle {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (a : RationalFunctional Y r) (ha : OriginalRationalCocycle Y r a) :
    OriginalRationalCocycle X r (originalRationalPull f r a) := by
  have hδ : originalRationalDelta Y r a = 0 := LinearMap.ext ha
  have h : originalRationalDelta X r (originalRationalPull f r a) = 0 := by
    rw [← originalRationalPull_delta, hδ]
    simp only [originalRationalPull, LinearMap.zero_comp]
  exact fun z => congrArg (fun M : RationalFunctional X (r+1) => M z) h

def originalCrossFlipDifference (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) :
    RationalFunctional (actualProduct X Y) r :=
  originalRationalPull (originalFactorFlip X Y) r (originalCrossAt Y X r (originalReversedTag c) b a) -
    ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCrossAt X Y r c a b

theorem originalCrossFlipDifference_is_cocycle (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle Y c.1.2 b) :
    OriginalRationalCocycle (actualProduct X Y) r (originalCrossFlipDifference X Y r c a b) := by
  have hl := originalRationalPull_cocycle (originalFactorFlip X Y) r _
    (originalCrossAt_is_cocycle Y X r (originalReversedTag c) b a hb ha)
  have hr := originalCrossAt_is_cocycle X Y r c a b ha hb
  intro z
  change (originalRationalPull (originalFactorFlip X Y) r (originalCrossAt Y X r (originalReversedTag c) b a))
      ((chainComplexQ (actualProduct X Y)).d (r+1) r z) -
    ((-1 : ℤ)^(c.1.1*c.1.2)) • (originalCrossAt X Y r c a b)
      ((chainComplexQ (actualProduct X Y)).d (r+1) r z) = 0
  rw [hl z, hr z, smul_zero, sub_zero]

theorem originalCrossFlipDifference_zero_on_shuffle (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (z : awTotal X Y r) :
    originalCrossFlipDifference X Y r c a b ((actualShuffleChainMap X Y).f r z) = 0 := by
  change originalCrossAt Y X r (originalReversedTag c) b a
      ((originalChainPush (originalFactorFlip X Y)).f r ((actualShuffleChainMap X Y).f r z)) -
    ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCrossAt X Y r c a b ((actualShuffleChainMap X Y).f r z) = 0
  rw [originalCrossAt_flip_all_shuffle, sub_self]

theorem originalCrossFlipDifference_boundary_exact (X Y : TopCat.{0}) (m : ℕ)
    (c : Bidegree (m+1)) (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (ha : OriginalRationalCocycle X c.1.1 a) (hb : OriginalRationalCocycle Y c.1.2 b) :
    originalCrossFlipDifference X Y (m+1) c a b =
      originalRationalDelta (actualProduct X Y) m
        ((originalCrossFlipDifference X Y (m+1) c a b).comp
          ((originalProductHomotopy X Y).hom m (m+1)).hom) := by
  let A := originalCrossFlipDifference X Y (m+1) c a b
  let H := originalProductHomotopy X Y
  have hz : A.comp ((originalShAWMap X Y).f (m+1)).hom = 0 := by
    apply LinearMap.ext
    intro z
    change A ((actualShuffleChainMap X Y).f (m+1) ((actualAWChainMap X Y).f (m+1) z)) = 0
    exact originalCrossFlipDifference_zero_on_shuffle X Y (m+1) c a b _
  have h := rationalCochain_difference_of_actual_homotopy H m A
    (originalCrossFlipDifference_is_cocycle X Y (m+1) c a b ha hb)
  change A.comp LinearMap.id - A.comp ((originalShAWMap X Y).f (m+1)).hom =
    originalRationalDelta (actualProduct X Y) m (A.comp (H.hom m (m+1)).hom) at h
  rw [LinearMap.comp_id, hz, sub_zero] at h
  exact h

#print axioms originalCrossAt_is_cocycle
#print axioms originalRationalPull_cocycle
#print axioms originalCrossFlipDifference_zero_on_shuffle
#print axioms originalCrossFlipDifference_boundary_exact

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
