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



def repr_two (X : TopCat.{0}) (a : RF X 2) (ha : OriginalRationalCocycle X 2 a) :
    actualOrdinaryCohomology X 2 :=
  ordinaryClassOfRationalCocycle X 2 a ha

theorem cy_plus (X : TopCat.{0}) (a b : RF X 2)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 2 b) :
    OriginalRationalCocycle X 2 (a+b) := by
  intro v
  change (a + b) _ = 0
  rw [LinearMap.add_apply,ha v,hb v,add_zero]

theorem cy_zero (X : TopCat.{0}) : OriginalRationalCocycle X 2 (0 : RF X 2) := by
  intro v
  rfl

theorem repr_plus (X : TopCat.{0}) (a b : RF X 2)
    (ha : OriginalRationalCocycle X 2 a) (hb : OriginalRationalCocycle X 2 b) :
    repr_two X (a+b) (cy_plus X a b ha hb) = repr_two X a ha + repr_two X b hb := by
  let D := (chainComplexQ X).linearYonedaObj ℚ coeff
  let f := ordinaryRationalCocycleCycle X 2 a ha
  let g := ordinaryRationalCocycleCycle X 2 b hb
  let h := ordinaryRationalCocycleCycle X 2 (a+b) (cy_plus X a b ha hb)
  have he : h = f + g := by
    apply D.moduleCat_iCycles_injective 2
    rw [map_add]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (originalCoefficientEquiv.{0}).injective
    change (ordinaryCocycleFunctional X 2 h) v = originalCoefficientEquiv
      ((((D.iCycles 2).hom f).hom v) + (((D.iCycles 2).hom g).hom v))
    rw [map_add]
    change ordinaryCocycleFunctional X 2 h v =
      ordinaryCocycleFunctional X 2 f v + ordinaryCocycleFunctional X 2 g v
    simp only [h,f,g,ordinaryRationalCocycleCycle_functional]
    rfl
  change (D.homologyπ 2).hom h = (D.homologyπ 2).hom f + (D.homologyπ 2).hom g
  rw [he,map_add]

theorem repr_zero (X : TopCat.{0}) : repr_two X (0 : RF X 2) (cy_zero X) = 0 := by
  have h := repr_plus X 0 0 (cy_zero X) (cy_zero X)
  simp only [zero_add] at h
  exact add_left_cancel (by rw [add_zero]; exact h : repr_two X 0 (cy_zero X) + 0 =
      repr_two X 0 (cy_zero X) + repr_two X 0 (cy_zero X)) |>.symm
#print axioms repr_two
#print axioms cy_plus
#print axioms cy_zero
#print axioms repr_plus
#print axioms repr_zero
end Knot036.Two
end
