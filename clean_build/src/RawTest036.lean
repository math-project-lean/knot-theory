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
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open CategoryTheory

namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306 TE06 TE03.PureAW TE05
open KnotHolonomy.Topology.SingularLoopClass
attribute [local implicit_reducible] OriginalRationalCocycle
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩


open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Topology.SingularLoopClass
open TE03.PureAW TE06 TE08 TE05 DG01 DG01.RationalCap

private theorem eval_graded_four (X : TopCat.{0}) (a b : RationalFunctional X 4)
    (h : originalGradedCohomologous X
      (⟨4, a⟩ : OriginalGradedCochain X) (⟨4, b⟩ : OriginalGradedCochain X))
    (z : (chainComplexQ X).X 4) (hz : (chainComplexQ X).d 4 3 z = 0) :
    a z = b z := by
  obtain ⟨_, hEval⟩ := h
  change OriginalCohomologous X 4 a b at hEval
  exact cohomologous_eval_on_closed X 3 a b hEval z hz

private theorem scaled_graded_four (X : TopCat.{0}) (a b : RationalFunctional X 4)
    (m : ℤ) (h : originalGradedCohomologous X ⟨4,a⟩ (originalGradedScale X m ⟨4,b⟩))
    (z : (chainComplexQ X).X 4) (hz : (chainComplexQ X).d 4 3 z = 0) :
    a z = m • (b z) := by
  let L : (chainComplexQ X).X 4 →ₗ[ℚ] ℚ := b
  have he := eval_graded_four X a (m • L) h z hz
  k036_done he

theorem raw_test_20_20 (X : TopCat.{0})
    (a : RationalFunctional X 2) (b : RationalFunctional X 0)
    (c : RationalFunctional X 2) (d : RationalFunctional X 0)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 0 b)
    (hc : OriginalRationalCocycle X 2 c) (hd : OriginalRationalCocycle X 0 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 2 0 c d) z =
      originalRawCrossFunctional X X 4 0
        (originalRawCupFunctional X 2 2 a c) (originalRawCupFunctional X 0 0 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 2 0 c d)
  let right := originalRawCrossFunctional X X 4 0
    (originalRawCupFunctional X 2 2 a c) (originalRawCupFunctional X 0 0 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((0 : ℕ) * 2))
    (originalGradedRawCross_cup_Koszul X X
      (⟨2, a⟩ : OriginalGradedCochain X) (⟨2, c⟩ : OriginalGradedCochain X)
      (⟨0, b⟩ : OriginalGradedCochain X) (⟨0, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((0 : ℕ) * 2) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_20_11 (X : TopCat.{0})
    (a : RationalFunctional X 2) (b : RationalFunctional X 0)
    (c : RationalFunctional X 1) (d : RationalFunctional X 1)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 0 b)
    (hc : OriginalRationalCocycle X 1 c) (hd : OriginalRationalCocycle X 1 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 1 1 c d) z =
      originalRawCrossFunctional X X 3 1
        (originalRawCupFunctional X 2 1 a c) (originalRawCupFunctional X 0 1 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 1 1 c d)
  let right := originalRawCrossFunctional X X 3 1
    (originalRawCupFunctional X 2 1 a c) (originalRawCupFunctional X 0 1 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((0 : ℕ) * 1))
    (originalGradedRawCross_cup_Koszul X X
      (⟨2, a⟩ : OriginalGradedCochain X) (⟨1, c⟩ : OriginalGradedCochain X)
      (⟨0, b⟩ : OriginalGradedCochain X) (⟨1, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((0 : ℕ) * 1) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_20_02 (X : TopCat.{0})
    (a : RationalFunctional X 2) (b : RationalFunctional X 0)
    (c : RationalFunctional X 0) (d : RationalFunctional X 2)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 0 b)
    (hc : OriginalRationalCocycle X 0 c) (hd : OriginalRationalCocycle X 2 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 0 2 c d) z =
      originalRawCrossFunctional X X 2 2
        (originalRawCupFunctional X 2 0 a c) (originalRawCupFunctional X 0 2 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 2 0 a b) (originalRawCrossFunctional X X 0 2 c d)
  let right := originalRawCrossFunctional X X 2 2
    (originalRawCupFunctional X 2 0 a c) (originalRawCupFunctional X 0 2 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((0 : ℕ) * 0))
    (originalGradedRawCross_cup_Koszul X X
      (⟨2, a⟩ : OriginalGradedCochain X) (⟨0, c⟩ : OriginalGradedCochain X)
      (⟨0, b⟩ : OriginalGradedCochain X) (⟨2, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((0 : ℕ) * 0) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_11_20 (X : TopCat.{0})
    (a : RationalFunctional X 1) (b : RationalFunctional X 1)
    (c : RationalFunctional X 2) (d : RationalFunctional X 0)
    (ha : OriginalRationalCocycle X 1 a) (hb : OriginalRationalCocycle X 1 b)
    (hc : OriginalRationalCocycle X 2 c) (hd : OriginalRationalCocycle X 0 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 2 0 c d) z =
      originalRawCrossFunctional X X 3 1
        (originalRawCupFunctional X 1 2 a c) (originalRawCupFunctional X 1 0 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 2 0 c d)
  let right := originalRawCrossFunctional X X 3 1
    (originalRawCupFunctional X 1 2 a c) (originalRawCupFunctional X 1 0 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((1 : ℕ) * 2))
    (originalGradedRawCross_cup_Koszul X X
      (⟨1, a⟩ : OriginalGradedCochain X) (⟨2, c⟩ : OriginalGradedCochain X)
      (⟨1, b⟩ : OriginalGradedCochain X) (⟨0, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((1 : ℕ) * 2) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_11_11 (X : TopCat.{0})
    (a : RationalFunctional X 1) (b : RationalFunctional X 1)
    (c : RationalFunctional X 1) (d : RationalFunctional X 1)
    (ha : OriginalRationalCocycle X 1 a) (hb : OriginalRationalCocycle X 1 b)
    (hc : OriginalRationalCocycle X 1 c) (hd : OriginalRationalCocycle X 1 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 1 1 c d) z =
      -(originalRawCrossFunctional X X 2 2
        (originalRawCupFunctional X 1 1 a c) (originalRawCupFunctional X 1 1 b d) z) := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 1 1 c d)
  let right := originalRawCrossFunctional X X 2 2
    (originalRawCupFunctional X 1 1 a c) (originalRawCupFunctional X 1 1 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((1 : ℕ) * 1))
    (originalGradedRawCross_cup_Koszul X X
      (⟨1, a⟩ : OriginalGradedCochain X) (⟨1, c⟩ : OriginalGradedCochain X)
      (⟨1, b⟩ : OriginalGradedCochain X) (⟨1, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((1 : ℕ) * 1) = -1 := by norm_num
  rw [hSign,neg_one_zsmul] at h
  exact h

theorem raw_test_11_02 (X : TopCat.{0})
    (a : RationalFunctional X 1) (b : RationalFunctional X 1)
    (c : RationalFunctional X 0) (d : RationalFunctional X 2)
    (ha : OriginalRationalCocycle X 1 a) (hb : OriginalRationalCocycle X 1 b)
    (hc : OriginalRationalCocycle X 0 c) (hd : OriginalRationalCocycle X 2 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 0 2 c d) z =
      originalRawCrossFunctional X X 1 3
        (originalRawCupFunctional X 1 0 a c) (originalRawCupFunctional X 1 2 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 1 1 a b) (originalRawCrossFunctional X X 0 2 c d)
  let right := originalRawCrossFunctional X X 1 3
    (originalRawCupFunctional X 1 0 a c) (originalRawCupFunctional X 1 2 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((1 : ℕ) * 0))
    (originalGradedRawCross_cup_Koszul X X
      (⟨1, a⟩ : OriginalGradedCochain X) (⟨0, c⟩ : OriginalGradedCochain X)
      (⟨1, b⟩ : OriginalGradedCochain X) (⟨2, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((1 : ℕ) * 0) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_02_20 (X : TopCat.{0})
    (a : RationalFunctional X 0) (b : RationalFunctional X 2)
    (c : RationalFunctional X 2) (d : RationalFunctional X 0)
    (ha : OriginalRationalCocycle X 0 a) (hb : OriginalRationalCocycle X 2 b)
    (hc : OriginalRationalCocycle X 2 c) (hd : OriginalRationalCocycle X 0 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 2 0 c d) z =
      originalRawCrossFunctional X X 2 2
        (originalRawCupFunctional X 0 2 a c) (originalRawCupFunctional X 2 0 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 2 0 c d)
  let right := originalRawCrossFunctional X X 2 2
    (originalRawCupFunctional X 0 2 a c) (originalRawCupFunctional X 2 0 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((2 : ℕ) * 2))
    (originalGradedRawCross_cup_Koszul X X
      (⟨0, a⟩ : OriginalGradedCochain X) (⟨2, c⟩ : OriginalGradedCochain X)
      (⟨2, b⟩ : OriginalGradedCochain X) (⟨0, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((2 : ℕ) * 2) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_02_11 (X : TopCat.{0})
    (a : RationalFunctional X 0) (b : RationalFunctional X 2)
    (c : RationalFunctional X 1) (d : RationalFunctional X 1)
    (ha : OriginalRationalCocycle X 0 a) (hb : OriginalRationalCocycle X 2 b)
    (hc : OriginalRationalCocycle X 1 c) (hd : OriginalRationalCocycle X 1 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 1 1 c d) z =
      originalRawCrossFunctional X X 1 3
        (originalRawCupFunctional X 0 1 a c) (originalRawCupFunctional X 2 1 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 1 1 c d)
  let right := originalRawCrossFunctional X X 1 3
    (originalRawCupFunctional X 0 1 a c) (originalRawCupFunctional X 2 1 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((2 : ℕ) * 1))
    (originalGradedRawCross_cup_Koszul X X
      (⟨0, a⟩ : OriginalGradedCochain X) (⟨1, c⟩ : OriginalGradedCochain X)
      (⟨2, b⟩ : OriginalGradedCochain X) (⟨1, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((2 : ℕ) * 1) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

theorem raw_test_02_02 (X : TopCat.{0})
    (a : RationalFunctional X 0) (b : RationalFunctional X 2)
    (c : RationalFunctional X 0) (d : RationalFunctional X 2)
    (ha : OriginalRationalCocycle X 0 a) (hb : OriginalRationalCocycle X 2 b)
    (hc : OriginalRationalCocycle X 0 c) (hd : OriginalRationalCocycle X 2 d)
    (z : (chainComplexQ (actualProduct X X)).X 4)
    (hz : (chainComplexQ (actualProduct X X)).d 4 3 z = 0) :
    originalRawCupFunctional (actualProduct X X) 2 2
      (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 0 2 c d) z =
      originalRawCrossFunctional X X 0 4
        (originalRawCupFunctional X 0 0 a c) (originalRawCupFunctional X 2 2 b d) z := by
  let left := originalRawCupFunctional (actualProduct X X) 2 2
    (originalRawCrossFunctional X X 0 2 a b) (originalRawCrossFunctional X X 0 2 c d)
  let right := originalRawCrossFunctional X X 0 4
    (originalRawCupFunctional X 0 0 a c) (originalRawCupFunctional X 2 2 b d)
  have h := scaled_graded_four (actualProduct X X) left right ((-1 : ℤ) ^ ((2 : ℕ) * 0))
    (originalGradedRawCross_cup_Koszul X X
      (⟨0, a⟩ : OriginalGradedCochain X) (⟨0, c⟩ : OriginalGradedCochain X)
      (⟨2, b⟩ : OriginalGradedCochain X) (⟨2, d⟩ : OriginalGradedCochain X) ha hb hc hd) z hz
  have hSign : (-1 : ℤ) ^ ((2 : ℕ) * 0) = 1 := by norm_num
  rw [hSign,one_zsmul] at h
  exact h

#print axioms raw_test_20_20
#print axioms raw_test_20_11
#print axioms raw_test_20_02
#print axioms raw_test_11_20
#print axioms raw_test_11_11
#print axioms raw_test_11_02
#print axioms raw_test_02_20
#print axioms raw_test_02_11
#print axioms raw_test_02_02

end Knot036.Two

end
