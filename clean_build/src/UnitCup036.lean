import P040SigmaTE12Call
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306 TE06 TE03.PureAW TE05
open KnotHolonomy.Topology.SingularLoopClass
attribute [local implicit_reducible] OriginalRationalCocycle
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩


open KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE06 TE03.PureAW TE05 DG01 DG01.RationalCap
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private def unitCup_hom (X : TopCat.{0}) : (chainComplexQ X).X 0 ⟶ ModuleCat.of ℚ ℚ :=
  Sigma.desc (fun _ : originalSimplex X 0 => fromCoefficient (N := ModuleCat.of ℚ ℚ) 1)

def cup_one (X : TopCat.{0}) : RationalFunctional X 0 :=
  (unitCup_hom X).hom

theorem unitCup_eval (X : TopCat.{0}) (s : originalSimplex X 0) :
    cup_one X (originalUnit X s) = 1 := by
  have h : (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) s ≫ unitCup_hom X =
      fromCoefficient (N := ModuleCat.of ℚ ℚ) 1 := by
    simp [unitCup_hom, SSet.ιChainComplex]
  exact (ConcreteCategory.congr_hom h (ULift.up (1 : ℚ))).trans (fromCoefficient_one _)

private theorem unitCup_ext (X : TopCat.{0}) (r : ℕ)
    {a b : RationalFunctional X r}
    (h : ∀ s : originalSimplex X r, a (originalUnit X s) = b (originalUnit X s)) :
    a = b := by
  have h' : (ModuleCat.ofHom a : (chainComplexQ X).X r ⟶ ModuleCat.of ℚ ℚ) =
      ModuleCat.ofHom b :=
    shuffleOriginalChainHom_ext_units X r h
  exact congrArg (fun f : (chainComplexQ X).X r ⟶ ModuleCat.of ℚ ℚ => f.hom) h'

theorem cup_one_closed (X : TopCat.{0}) : OriginalRationalCocycle X 0 (cup_one X) := by
  let b : (chainComplexQ X).X 1 ⟶ ModuleCat.of ℚ ℚ :=
    (chainComplexQ X).d 1 0 ≫ unitCup_hom X
  have hb : b = 0 := by
    apply shuffleOriginalChainHom_ext_units X 1
    intro s
    change cup_one X ((chainComplexQ X).d 1 0 (originalUnit X s)) = 0
    rw [originalUnitBoundary X 0 s, map_sum]
    simp only [map_zsmul, unitCup_eval]
    change (∑ x : Fin 2, (-1 : ℤ) ^ x.val • (1 : ℚ)) = 0
    rw [Fin.sum_univ_two]
    norm_num
  intro u
  exact ConcreteCategory.congr_hom hb u

private theorem unitCup_back : TE03.PureAW.awBack 0 2 = 𝟙 ⦋2⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  change 0 + j.val = j.val
  exact Nat.zero_add _

private theorem unitCup_front : TE03.PureAW.awFront 2 0 = 𝟙 ⦋2⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  rfl

private theorem unitCup_select_id (X : TopCat.{0}) {n : ℕ} (s : originalSimplex X n) :
    selectedSimplex X s (𝟙 ⦋n⦌) = s := by
  change (TopCat.toSSet.obj X).map (𝟙 ⦋n⦌).op s = s
  simp

theorem cup_one_left (X : TopCat.{0}) (a : RationalFunctional X 2) :
    originalRawCupFunctional X 0 2 (cup_one X) a = a := by
  apply unitCup_ext X 2
  intro s
  rw [originalRawCup_generator, unitCup_eval, unitCup_back, unitCup_select_id, one_mul]

theorem cup_one_right (X : TopCat.{0}) (a : RationalFunctional X 2) :
    originalRawCupFunctional X 2 0 a (cup_one X) = a := by
  apply unitCup_ext X 2
  intro s
  rw [originalRawCup_generator, unitCup_eval, unitCup_front, unitCup_select_id, mul_one]

#print axioms cup_one
#print axioms unitCup_eval
#print axioms cup_one_closed
#print axioms cup_one_left
#print axioms cup_one_right

end Knot036.Two

end
