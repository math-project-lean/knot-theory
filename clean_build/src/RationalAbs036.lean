import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import OrdinarySlots
import SlidePoint036
import TwoOrientation036
import AbsolutePair036
import TwoLinear036
import SectionPath036
import PointSplit036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CastTwo036
import BallAngles036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩



open PD05 PD06
def rat_abs (X : TopCat.{0}) (K : Set X) (a : (dualQ (supportPair K)).X 2) :
    RationalFunctional X 2 :=
  originalCochainDown X 2 ((qSubsetπ Kᶜ).f 2 ≫ a)

theorem rat_abs_closed (X : TopCat.{0}) (K : Set X) (a : (dualQ (supportPair K)).X 2)
    (ha : ((dualQ (supportPair K)).d 2 3).hom a = 0) :
    OriginalRationalCocycle X 2 (rat_abs X K a) := by
  have h : ((relQ (supportPair K)).d 3 2 ≫ a : (relQ (supportPair K)).X 3 ⟶ coeff) = 0 := ha
  apply originalCochainDown_cocycle
  have e := (qSubsetπ Kᶜ).comm 3 2
  let P : awQChains X ⟶ relQ (supportPair K) := qSubsetπ Kᶜ
  change (awQChains X).d 3 2 ≫ P.f 2 ≫ a = 0
  rw [← Category.assoc,← P.comm,Category.assoc,h,Limits.comp_zero]

theorem pair_at_pi (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) (z : (relQ P).cycles 2) :
    ((P.singularKronecker (R:=coeff) (M:=coeff) ℚ 2
      (cohomologyClass2 P a ha)).hom ((HomologicalComplex.homologyπ (relQ P) 2).hom z)).down =
    (a.hom (((relQ P).iCycles 2).hom z)).down := by
  let C := relQ P
  let D := dualQ P
  let b : D.cycles 2 := D.moduleCatCyclesMk a 3 (by simp) ha
  have hb : (D.homologyπ 2).hom b = cohomologyClass2 P a ha := rfl
  have hi : (D.iCycles 2).hom b = a := by
    dsimp only [b]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := congrArg (fun f : C.cycles 2 ⟶ coeff => f z)
    (TauCeti.ChainComplex.kronecker_homologyπ (k:=ℚ) (X:=C) (Y:=coeff) 2 b)
  change (P.singularKronecker (R:=coeff) (M:=coeff) ℚ 2 ((D.homologyπ 2).hom b))
    ((C.homologyπ 2).hom z) = ((D.iCycles 2).hom b).hom ((C.iCycles 2).hom z) at h
  rw [hb,hi] at h
  exact congrArg ULift.down h

theorem asC_abs_cup (X : TopCat.{0}) (K : Set X) (a : (dualQ (supportPair K)).X 2)
    (b : RationalFunctional X 2) :
    SC20Actual.relativeForget (TopPair.toSSetPair.obj (supportPair K)) 4
      (P040SigmaCup.relativeRationalCup (supportPair K) a (asC X 2 b)) =
    asC X 4 (originalRawCupFunctional X 2 2 (rat_abs X K a) b) := by
  unfold P040SigmaCup.relativeRationalCup
  refine (SC24.relativeAWCup_forget (TopPair.toSSetPair.obj (supportPair K)) 2 2
    (a ≫ PD12.originalRationalValueCast) (asC X 2 b)).trans ?_
  k036_done asC_cup X 2 2 (rat_abs X K a) b
#print axioms rat_abs
#print axioms rat_abs_closed
#print axioms pair_at_pi
#print axioms asC_abs_cup
end Knot036.Two
end
