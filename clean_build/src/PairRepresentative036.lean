import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import RationalAW036
import BallAngles036
import RatKronecker036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open CT06NativeCapHomology CT06IntersectionPreservation

theorem q_transfer (Y : TopCat.{0}) (a : ((qDual Y).sc 2).g.hom.ker)
    (v : ((awQChains Y).sc 4).g.hom.ker) (w : ((awQChains Y).sc 2).g.hom.ker)
    (hw : w.val = (rationalAWChains Y 2 2 a.val).hom v.val)
    (b : Cs (TopCat.toSSet.obj Y) 2) (hb : ClosedC b) :
    let S := TopCat.toSSet.obj Y
    let A := fromRat (S:=S) (n:=2) a.val
    let hA := fromRat_closed (S:=S) (n:=2) a.val (rationalCocycleRepresentative_closed Y a)
    period (awCup S 2 2 A b) (aw_closed A b hA hb)
      (moduleHomologyClass ((awQChains Y).sc 4) v) =
      period b hb (moduleHomologyClass ((awQChains Y).sc 2) w) := by
  intro S A hA
  have hl := cocycleEvaluation_moduleClass (awQChains Y) 4 (M:=complexCoeff)
    (awCup S 2 2 A b) (aw_closed A b hA hb) v
  have hr := cocycleEvaluation_moduleClass (awQChains Y) 2 (M:=complexCoeff) b hb w
  rw [hw] at hr
  exact hl.trans ((aw_cap_read Y a.val b v.val).trans hr.symm)

theorem from_integer_dual (P : TopPair.{0}) (z : HabsoluteFour P) (a : Hco ℤ P) :
    let S := TopCat.toSSet.obj P.right
    ∃ (A : Cs S 2) (hA : ClosedC A),
      (∀ v : Habs ℤ P, period A hA ((homologyCoefficientMap P.right 2).hom v) =
        ((CT06AbsoluteEvaluation.absoluteEvaluate P
          ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a) v : ℤ) : ℂ)) ∧
      (∀ (b : Cs S 2) (hb : ClosedC b),
        period (awCup S 2 2 A b) (aw_closed A b hA hb)
          ((homologyCoefficientMap P.right 4).hom z) =
          period b hb ((homologyCoefficientMap P.right 2).hom (D_X P z a))) := by
  intro S
  obtain ⟨aQ,zQ,bQ,ha,hz,hb,hbc⟩ := ct06_cap_coefficient_representatives P z a
  let A := fromRat (S:=S) (n:=2) aQ.val
  let hA := fromRat_closed (S:=S) (n:=2) aQ.val (rationalCocycleRepresentative_closed P.right aQ)
  refine ⟨A,hA,?_,?_⟩
  · intro v
    refine (scalar_kronecker P.right aQ _).trans ?_
    rw [ct06RationalEvaluation_ofRepresentative P a aQ ha,ct06RationalEvaluation,
      ct06AbsoluteEvaluation_coefficient]
    simp
  · intro b h
    have ht := q_transfer P.right aQ zQ bQ hb b h
    dsimp only at ht
    rw [hz,hbc] at ht
    exact ht

#print axioms q_transfer
#print axioms from_integer_dual
end Knot036.Pairing
end
