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
import ClassEquivalence036
import PointSplit036
import SurfaceRep036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import UnitCup036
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



theorem raw_two_push (X Y : TopCat.{0}) (g : X ⟶ Y)
    (a b : RF Y 2) (h : OriginalCohomologous Y 2 a b)
    (z : (chainComplexQ X).X 2) (hz : (chainComplexQ X).d 2 1 z = 0) :
    originalRationalPull g 2 a z = originalRationalPull g 2 b z := by
  have hb : ∃ u : RF Y 1, a - b = originalRationalDelta Y 1 u := by k036_done h
  obtain ⟨u,hu⟩ := hb
  let F := originalChainPush g
  have he : (chainComplexQ Y).d 2 1 (F.f 2 z) = 0 := by
    have h₀ := ConcreteCategory.congr_hom (F.comm 2 1) z
    refine h₀.trans ?_
    change (F.f 1).hom ((chainComplexQ X).d 2 1 z) = 0
    rw [hz,map_zero]
  have hk := congrArg (fun w : RF Y 2 => w (F.f 2 z)) hu
  change a (F.f 2 z) - b (F.f 2 z) = u ((chainComplexQ Y).d 2 1 (F.f 2 z)) at hk
  rw [he,map_zero] at hk
  k036_done sub_eq_zero.mp hk

theorem raw_four_test (Y : TopCat.{0}) (a b c : RF Y 2)
    (h : OriginalCohomologous Y 2 a b) (hc : OriginalRationalCocycle Y 2 c)
    (z : (chainComplexQ Y).X 4) (hz : (chainComplexQ Y).d 4 3 z = 0) :
    originalRawCupFunctional Y 2 2 a c z = originalRawCupFunctional Y 2 2 b c z := by
  k036_done cohomologous_eval_on_closed Y 3 (originalRawCupFunctional Y 2 2 a c)
    (originalRawCupFunctional Y 2 2 b c)
    (originalRawCupAt_cohomologous_left Y 4 ⟨(2,2),rfl⟩ a b c h hc) z hz

theorem raw_four_plus (Y : TopCat.{0}) (a b c : RF Y 2) (z : (chainComplexQ Y).X 4) :
    originalRawCupFunctional Y 2 2 (a+b) c z =
    originalRawCupFunctional Y 2 2 a c z + originalRawCupFunctional Y 2 2 b c z := by
  let L : RF Y 2 →ₗ[ℚ] RF Y 4 := originalRawCupAt_leftLinear Y 4 ⟨(2,2),rfl⟩ c
  k036_done congrArg (fun w : RF Y 4 => w z) (L.map_add a b)
#print axioms raw_two_push
#print axioms raw_four_test
#print axioms raw_four_plus
end Knot036.Two
end
