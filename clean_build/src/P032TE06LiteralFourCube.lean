import TE06OriginalPD04PrefixReadback
import TE06OriginalShuffleRelativeCongruence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeClosedCochainValue

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Convexity DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW DG01.RationalCap
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalPlaneTop : TopCat.{0} := TopCat.of (PD04.V 2)
abbrev originalFourTop : TopCat.{0} := TopCat.of (PD04.V 4)

def originalPositiveTriangle (b : Bool) : originalSimplex originalPlaneTop 2 :=
  (integralSingularSimplexEquiv 2 (PD04.V 2)).symm
    (PD04.vertexMap (cubeVertex 2 (PD04.planePerm b)))

def originalBlockSplit : originalFourTop ⟶ actualProduct originalPlaneTop originalPlaneTop :=
  TopCat.ofHom ((PD04.blockProj false).prodMk (PD04.blockProj true))

def originalFourSimplex (π : Equiv.Perm (Fin 4)) : originalSimplex originalFourTop 4 :=
  (integralSingularSimplexEquiv 4 (PD04.V 4)).symm (PD04.fourOriginal π)

theorem originalFourSimplex_is_shuffle (u : PD04.Shuffle22Index) :
    originalSimplexPush originalBlockSplit (originalFourSimplex (PD04.orderedBlock22 u)) =
      shuffleSimplex originalPlaneTop originalPlaneTop
        (originalPositiveTriangle u.2.1) (originalPositiveTriangle u.2.2)
        (original22Word u.1) := by
  apply (TopCat.toSSetObjEquiv _ (Opposite.op ⦋4⦌)).injective
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · ext i
    change cubeSimplexValue 4 (PD04.orderedBlock22 u) t (PD04.lrAxis false i) =
      cubeSimplexValue 2 (PD04.planePerm u.2.1)
        (StdSimplex.map (shuffleLeft (original22Word u.1)).toOrderHom t) i
    have h : ⇑(shuffleLeft (original22Word u.1)).toOrderHom = PD04.prefix22 u.1 false :=
      funext (original22_pd04_left u.1)
    rw [h]
    exact PD04.actual_four_cube_is_product_simplex u t false i
  · ext i
    change cubeSimplexValue 4 (PD04.orderedBlock22 u) t (PD04.lrAxis true i) =
      cubeSimplexValue 2 (PD04.planePerm u.2.2)
        (StdSimplex.map (shuffleRight (original22Word u.1)).toOrderHom t) i
    have h : ⇑(shuffleRight (original22Word u.1)).toOrderHom = PD04.prefix22 u.1 true :=
      funext (original22_pd04_right u.1)
    rw [h]
    exact PD04.actual_four_cube_is_product_simplex u t true i

/-- The original oriented two-square chain, retaining its two literal triangles. -/
def originalPositiveSquareChain : (chainComplexQ originalPlaneTop).X 2 :=
  originalUnit originalPlaneTop (originalPositiveTriangle false) -
    originalUnit originalPlaneTop (originalPositiveTriangle true)

/-- Rationalization and actual coordinate splitting of the fixed PD04 four-cube. -/
def originalPositiveFourCubeChain :
    (chainComplexQ (actualProduct originalPlaneTop originalPlaneTop)).X 4 :=
  (originalChainPush originalBlockSplit).f 4
    (fromIntegerBasis 4 (cubeChain 4 PD04.fourOriginal))

theorem originalPositiveFourCube_expansion :
    originalPositiveFourCubeChain =
      ∑ u : PD04.Shuffle22Index,
        (PD04.blockSign u.2.1 * PD04.blockSign u.2.2 * original22Coefficient u.1) •
          originalUnit (actualProduct originalPlaneTop originalPlaneTop)
            (shuffleSimplex originalPlaneTop originalPlaneTop
              (originalPositiveTriangle u.2.1) (originalPositiveTriangle u.2.2)
              (original22Word u.1)) := by
  unfold originalPositiveFourCubeChain
  rw [PD04.original_four_cube_shuffle_expansion, map_sum]
  simp only [map_zsmul, fromIntegerBasis_simplex]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_zsmul]
  change (PD04.blockSign u.2.1 * PD04.blockSign u.2.2 * PD04.shuffleSign22 u.1) •
    (originalChainPush originalBlockSplit).f 4
      (originalUnit originalFourTop (originalFourSimplex (PD04.orderedBlock22 u))) = _
  rw [originalChainPush_unit, originalFourSimplex_is_shuffle]
  rfl

/-- The twenty-four fixed cube terms are exactly the signed six shuffles of
the two original positive squares.  No homology generator is scaled here. -/
theorem original_two_squares_shuffle_literal_four_cube :
    original22ShuffleCycleChain originalPlaneTop originalPlaneTop
      originalPositiveSquareChain originalPositiveSquareChain = originalPositiveFourCubeChain := by
  rw [originalPositiveFourCube_expansion]
  change originalShufflePure originalPlaneTop originalPlaneTop 4 2 2 rfl
    (originalUnit originalPlaneTop (originalPositiveTriangle false) -
      originalUnit originalPlaneTop (originalPositiveTriangle true))
    (originalUnit originalPlaneTop (originalPositiveTriangle false) -
      originalUnit originalPlaneTop (originalPositiveTriangle true)) = _
  rw [originalShufflePure_sub_left, originalShufflePure_sub_right,
    originalShufflePure_sub_right]
  have hu (a b : originalSimplex originalPlaneTop 2) :
      originalShufflePure originalPlaneTop originalPlaneTop 4 2 2 rfl
        (originalUnit originalPlaneTop a) (originalUnit originalPlaneTop b) =
        shuffleAtUnits originalPlaneTop originalPlaneTop a b :=
    actualShuffleChainMap_original_units originalPlaneTop originalPlaneTop 2 2 a b
  simp only [hu, original22_exact_signed_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, PD04.blockSign,
    Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul, neg_neg,
    mul_neg, mul_one, neg_zsmul]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  abel

#print axioms originalFourSimplex_is_shuffle
#print axioms original_two_squares_shuffle_literal_four_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
