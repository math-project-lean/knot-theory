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



theorem cast_read (X : TopCat.{0}) (p : ℕ) (c : (awQChains X).homology p)
    (w : SC20Actual.Cochain (TopCat.toSSet.obj X) p)
    (hw : (awQChains X).d (p+1) p ≫ w = 0)
    (a : RationalFunctional X p)
    (z : (awQChains X).cycles p) (t : (awQChains X).X p)
    (hc : c = ((awQChains X).homologyπ p).hom z)
    (hz : ((awQChains X).iCycles p).hom z = t)
    (he : w = asC X p a) :
    (cocycleEvaluation (C:=awQChains X) p w hw).hom c = (a t : ℂ) := by
  rw [hc,cocycleEvaluation_π,hz,he]
  rfl

theorem abs_cross_closed (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q)
    (ha : OriginalRationalCocycle X p a) (hb : OriginalRationalCocycle X q b) :
    OriginalRationalCocycle X (p+q) (originalRawCupFunctional X p q a b) := by
  k036_done originalRawCupAt_cocycle X (p+q) ⟨(p,q),rfl⟩ a b ha hb
#print axioms cast_read
#print axioms abs_cross_closed
end Knot036.Two
end
