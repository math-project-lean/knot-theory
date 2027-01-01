import ZeroPatch036
import ScaledDerivative036
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import NormalCover036
import PostedDerivative
import OutgoingWindow
import InversePath036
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

def asC (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p) :
    SC20Actual.Cochain (TopCat.toSSet.obj X) p :=
  ModuleCat.ofHom (((originalCoefficientEquiv.symm : ℚ ≃ₗ[ℚ] coeff).toLinearMap).comp a) ≫
    PD12.originalRationalValueCast

theorem asC_value (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p)
    (u : (chainComplexQ X).X p) :
    (asC X p a).hom u = (a u : ℂ) := by rfl

theorem asC_unit (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p) (s : originalSimplex X p) :
    SC24.simplexValue (TopCat.toSSet.obj X) p (asC X p a) s = (a (originalUnit X s) : ℂ) := by rfl

theorem asC_closed (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p)
    (ha : OriginalRationalCocycle X p a) :
    SC20Actual.cochainD (TopCat.toSSet.obj X) p (asC X p a) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  change (asC X p a).hom ((chainComplexQ X).d (p+1) p u) = 0
  rw [asC_value,ha u,Rat.cast_zero]

theorem asC_cup (X : TopCat.{0}) (p q : ℕ) (a : RationalFunctional X p)
    (b : RationalFunctional X q) :
    SC24.awCup (TopCat.toSSet.obj X) p q (asC X p a) (asC X q b) =
      asC X (p+q) (originalRawCupFunctional X p q a b) := by
  apply shuffleOriginalChainHom_ext_units X (p+q)
  intro s
  change SC24.simplexValue (TopCat.toSSet.obj X) (p+q)
    (SC24.awCup _ p q (asC X p a) (asC X q b)) s = _
  rw [SC24.awCup_simplex]
  have hc := asC_value X (p+q) (originalRawCupFunctional X p q a b) (originalUnit X s)
  rw [originalRawCup_generator,Rat.cast_mul] at hc
  k036_done hc.symm

theorem asC_cross (X : TopCat.{0}) (p q : ℕ) (a : RationalFunctional X p)
    (b : RationalFunctional X q) :
    SC20Actual.cochainPullback (DG07.ordinaryProductSimplices X) (p+q)
      (DG07.actualCrossCup (TopCat.toSSet.obj X) p q (asC X p a) (asC X q b)) =
      asC (actualProduct X X) (p+q) (originalRawCrossFunctional X X p q a b) := by
  apply shuffleOriginalChainHom_ext_units (actualProduct X X) (p+q)
  intro s
  change SC24.simplexValue (TopCat.toSSet.obj (actualProduct X X)) (p+q)
    (SC20Actual.cochainPullback _ _ (DG07.actualCrossCup _ _ _ _ _)) s = _
  unfold DG07.actualCrossCup
  rw [SC24.simplexValue_pullback,SC24.awCup_simplex,SC24.simplexValue_pullback,
    SC24.simplexValue_pullback]
  have hc := asC_value (actualProduct X X) (p+q)
    (originalRawCrossFunctional X X p q a b) (originalUnit (actualProduct X X) s)
  rw [originalRawCross_generator,Rat.cast_mul] at hc
  k036_done hc.symm
#print axioms asC
#print axioms asC_value
#print axioms asC_unit
#print axioms asC_closed
#print axioms asC_cup
#print axioms asC_cross
end Knot036.Two
end
